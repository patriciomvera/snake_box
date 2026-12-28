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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 46574649350)) (leaf 139103322218701)) (.fork (leaf 866625127531762202371785605150) (leaf 42414448713))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4260113)) (leaf 1084509830362490931463398277174)) (.fork (leaf 53959077) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1064700371882249584611597336622)) (leaf 4358463)) (.fork (leaf 4325729) (leaf 41743278143))) (.fork (.fork (leaf 55530505183301) (leaf 85221614641283)) (.fork (leaf 4227373) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 15971647750865510403)) (leaf 136904835801289)) (.fork (leaf 57662313) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4473257)) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 464584073995)) (leaf 95115071070253)) (.fork (leaf 4588027) (leaf 43354087511))) (.fork (.fork (leaf 69827243728991) (leaf 1010224360840251973481186525208)) (.fork (leaf 668530540958600925356459376646) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 130306155323469)) (leaf 58006419)) (.fork (leaf 4489679) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4260137) (leaf 53975463)) (leaf 125909315919971)) (.fork (leaf 4424105) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 135804250415303)) (leaf 1030033819615609697566438064160)) (.fork (leaf 439213826761) (leaf 5014111))) (.fork (.fork (leaf 4538769) (leaf 125907840344261)) (.fork (leaf 35737416605737) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4358443)) (leaf 87421443301511)) (.fork (leaf 140204578660475) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 48934106603593) (leaf 56351433)) (.fork (leaf 68727329169461) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 633)) (leaf 132506789159081)) (.fork (leaf 4260169) (leaf 226))) (.fork (.fork (leaf 7194383321030331514884) (leaf 68725987057741)) (.fork (leaf 129208120270947) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4555237)) (leaf 56171187)) (.fork (leaf 812149115309177476872504115208) (leaf 4276553))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1262776220732490710621275799678)) (leaf 136903762026697)) (.fork (leaf 56908557) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 46173003905)) (leaf 4210959)) (.fork (leaf 4489725) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 122) (leaf 1109271653573446052925511303232)) (.fork (leaf 4522421) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4563499)) (leaf 58384685)) (.fork (leaf 127008828317795) (leaf 4456873))) (.fork (.fork (leaf 4456857) (leaf 122606218076311)) (.fork (leaf 52883652708) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 836910939368709853920291733522)) (leaf 123709890928845)) (.fork (leaf 68727597867061) (leaf 38521659407))) (.fork (.fork (leaf 57465681) (leaf 4235779)) (.fork (leaf 68725718556749) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4538831)) (leaf 639)) (.fork (leaf 457201197817) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 56924943)) (leaf 72018749874179)) (.fork (leaf 4473315) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 69827109511223)) (leaf 990414901474535384244131266576)) (.fork (leaf 464449839883) (leaf 4260121))) (.fork (.fork (leaf 136901614280873) (leaf 18143888220177)) (.fork (leaf 54303183) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 65427854876743)) (leaf 39035280089091)) (.fork (leaf 53008689) (leaf 58384657))) (.fork (.fork (leaf 94018647187587) (leaf 96218610196615)) (.fork (leaf 4309265) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 99517815234611)) (leaf 140204444672231)) (.fork (leaf 53332287348809) (leaf 69825498701903))) (.fork (.fork (leaf 4292909) (leaf 4358465)) (.fork (leaf 95111849811981) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 72019286745091)) (leaf 4309253)) (.fork (leaf 53330676293661) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4506097) (leaf 931005867666333557036501762104)) (leaf 4456945)) (.fork (leaf 99517816021045) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509319876720754696)) (leaf 58383297)) (.fork (leaf 124805644050563) (leaf 4334095))) (.fork (.fork (leaf 4374827) (leaf 68725718491165)) (.fork (leaf 56631493189671) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 85221748859011)) (leaf 4260161)) (.fork (leaf 140203907735727) (leaf 4424081))) (.fork (.fork (leaf 141304224686273) (leaf 110510650499207)) (.fork (leaf 1059748007188411278803332268172) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 125909316690019)) (leaf 4571537)) (.fork (leaf 631) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 96217938927759)) (.fork (leaf 29140078370853) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53332287299657)) (leaf 4587989)) (.fork (leaf 131403384971431) (leaf 4407751))) (.fork (.fork (.fork (leaf 58384681) (leaf 585)) (leaf 732911280207620468745741565960)) (.fork (leaf 140204713140347) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 140202699514015)) (leaf 30238650343447)) (.fork (leaf 53332555767837) (leaf 125906229502117))) (.fork (.fork (leaf 112706183635021) (leaf 69825498701855)) (.fork (leaf 139100905971885) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58384737)) (leaf 436126442177)) (.fork (leaf 117111747322053) (leaf 734096635537178628))) (.fork (.fork (leaf 106115288719541) (leaf 4211007)) (.fork (leaf 1129071441495703231432567619656) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 66528305913909)) (leaf 671)) (.fork (leaf 132505178595533) (leaf 50467438656))) (.fork (.fork (leaf 4276601) (leaf 4473289)) (.fork (leaf 137997233119347) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 767577834835439091427274276902)) (leaf 87420906365063)) (.fork (leaf 106115691372719) (leaf 4227345))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115288703129)) (leaf 139104127393965)) (.fork (leaf 46734143692805) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 124806046703747)) (leaf 111610833232003)) (.fork (leaf 53823291506) (leaf 120406925860891))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4309291)) (.fork (leaf 114912724033613) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1109271653573455062323789299776)) (leaf 4358525)) (.fork (leaf 1247920940039705221736103870584) (leaf 4391245))) (.fork (.fork (leaf 54352341) (leaf 35737416605713)) (.fork (leaf 635) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1158785629363652716749034913876)) (leaf 4227333)) (.fork (leaf 4506031) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 43085619283)) (.fork (leaf 4587977) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53332287348821)) (leaf 4530727)) (.fork (leaf 55528894341157) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4407779)) (leaf 56630151028807)) (.fork (leaf 138003407855771) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4465183)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4358441) (leaf 132506789404873))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 66526963769417)) (.fork (leaf 58186665) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53025075)) (leaf 461765157637)) (.fork (leaf 4374789) (leaf 4440549))) (.fork (.fork (leaf 4440523) (leaf 55827081)) (.fork (leaf 732911281978543928618877485064) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 1129071441495734758279226654792)) (leaf 4473301)) (.fork (leaf 132506789388457) (leaf 467671458581))) (.fork (.fork (leaf 47834058006599) (leaf 72022508003331)) (.fork (leaf 57731273482279) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 123709085556937)) (leaf 52822711)) (.fork (leaf 92918464454791) (leaf 53401953))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 54499815)) (leaf 970605442699177659059233914888)) (.fork (leaf 4211023) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141304358904033)) (leaf 931005867666333555936184696888)) (.fork (leaf 443643552467) (leaf 53188935))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 827006209390692394298373619726)) (.fork (leaf 940910596906454227163330347068) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 457335431929)) (leaf 45631544647683)) (.fork (leaf 99509896388629) (leaf 4243813))) (.fork (.fork (leaf 39034206347267) (leaf 767577834835439091427274276886)) (.fork (leaf 665) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 47380054034)) (leaf 4596271)) (.fork (leaf 52212482138) (leaf 29140078338053))) (.fork (.fork (leaf 55614063) (leaf 4342113)) (.fork (leaf 4505993) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 21442020302851)) (leaf 4555181)) (.fork (leaf 100617059377319) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4358521) (leaf 473711993635)) (leaf 792339655980340863884071403552)) (.fork (leaf 130) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 643)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 4456911))) (.fork (.fork (leaf 40132468775) (leaf 452771472107)) (.fork (leaf 812149115899509316028228730888) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 1247920940039705221737177874552)) (leaf 629)) (.fork (leaf 4522451) (leaf 463107498759))) (.fork (.fork (leaf 70927023808577) (leaf 106115691372703)) (.fork (leaf 57449295) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 437468783299)) (leaf 136901614280857)) (.fork (leaf 53331750035473) (leaf 4473299))) (.fork (.fork (leaf 54663675) (leaf 136903761928345)) (.fork (leaf 4210987) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 42334217674757)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 4571545))) (.fork (.fork (.fork (leaf 4292893) (leaf 85218258296859)) (leaf 4227357)) (.fork (leaf 4424129) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 443777786579)) (leaf 53332287299617)) (.fork (leaf 127007083520135) (leaf 26941055115281))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 990414902064898750246649135120)) (.fork (leaf 434515632827) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 112706183602251)) (leaf 4522491)) (.fork (leaf 4292907) (leaf 70925010083873))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1064700371882249584611865968782)) (.fork (leaf 455456154355) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 130304812884013)) (leaf 18144022437905)) (.fork (leaf 4407711) (leaf 4505987))) (.fork (.fork (leaf 107211712913411) (leaf 57731139051561)) (.fork (leaf 4497955) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127005338443943)) (leaf 114912455172233)) (.fork (leaf 647) (leaf 44025258081))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489665)) (leaf 4309293)) (.fork (leaf 101716973494325) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53332555702301)) (leaf 4391251)) (.fork (leaf 4325697) (leaf 66527500509225))) (.fork (.fork (leaf 44964896879) (leaf 88521357615255)) (.fork (leaf 53331750395977) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 5021876)) (leaf 138004616012003)) (.fork (leaf 112707257344069) (leaf 4243757))) (.fork (.fork (leaf 139104664330421) (leaf 4325657)) (.fork (leaf 792339658304644129070137081888) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 89619258433539)) (leaf 74225826193411)) (.fork (leaf 85214097530891) (leaf 432904823479))) (.fork (.fork (leaf 4276503) (leaf 132505178579089)) (.fork (leaf 688339999733990172990170652690) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4358445)) (leaf 4588031)) (.fork (leaf 1064685864255900868649226977326) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 470893077275) (leaf 7129)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 106115557138605)) (leaf 136905372803301)) (.fork (leaf 4235779) (leaf 57252663))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4538755)) (.fork (leaf 55401045) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 139104664461493)) (leaf 114912724066449)) (.fork (leaf 99515801968661) (leaf 139105066262651))) (.fork (.fork (leaf 4325659) (leaf 35736342700049)) (.fork (leaf 69827243729007) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 737863646672391243276268879882)) (leaf 103915996749877)) (.fork (leaf 437334549187) (leaf 4440499))) (.fork (.fork (leaf 4424177) (leaf 475322802985)) (.fork (leaf 66528440279095) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(limitC h true)⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 461630923525)) (leaf 693292364427837485998026178568)) (.fork (leaf 4276505) (leaf 55990941))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 109410601984131)) (leaf 4301323)) (.fork (leaf 4555201) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53762445)) (leaf 42336097181701)) (.fork (leaf 4374813) (leaf 96218744414351))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 139103053717709)) (.fork (leaf 5014110) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 48934106112023)) (leaf 67627683438675)) (.fork (leaf 14844279480323) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 43756789853) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 57432909)) (leaf 54122937)) (.fork (leaf 100617059360903) (leaf 452637237995))) (.fork (.fork (leaf 72022507954179) (leaf 46732801155093)) (.fork (leaf 58384717) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53221707)) (leaf 1143928535060736335292688089166)) (.fork (leaf 113811198697607) (leaf 133))) (.fork (.fork (.fork (leaf 4563499) (leaf 657)) (leaf 463241732871)) (.fork (leaf 935920755438411884356153589818) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4268551)) (leaf 53332689952847)) (.fork (leaf 31339638497305) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 49796268086) (leaf 172)) (.fork (leaf 1064700371365736244199323451438) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 990414902064898750246649167888)) (leaf 51944013910)) (.fork (leaf 58384725) (leaf 470624609051))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 812149115899509319876720771140)) (.fork (leaf 437603017411) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 135805726941411)) (leaf 70926889394241)) (.fork (leaf 76425118900227) (leaf 54893079))) (.fork (.fork (leaf 56548065) (leaf 140202699579551)) (.fork (leaf 464718308107) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 70927023808609)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905641205941) (leaf 39192829977))) (.fork (.fork (.fork (leaf 435992208065) (leaf 140204577906811)) (leaf 4522389)) (.fork (leaf 4432411) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4506057)) (leaf 841863303177095435342177665044)) (.fork (leaf 137997098901619) (leaf 668530540958600925356526526474))) (.fork (.fork (leaf 139105067245789) (leaf 4456919)) (.fork (leaf 54494462076) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 112707257475149)) (leaf 140200686117039)) (.fork (leaf 4407767) (leaf 24740957921293))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 43488321625)) (.fork (leaf 103915460059181) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 132507057823917)) (leaf 57731273269289)) (.fork (leaf 655) (leaf 48933972287513))) (.fork (.fork (leaf 453979579121) (leaf 1158778375661147563935220793428)) (.fork (leaf 134705812644067) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4227369)) (leaf 965653078595662189055595044870)) (.fork (leaf 623) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1105924)) (leaf 31339772813337)) (.fork (leaf 56628540153895) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53332287234073)) (leaf 445254361817)) (.fork (leaf 45636067449) (leaf 84122371432583))) (.fork (.fork (leaf 129207851573347) (leaf 440690401997)) (.fork (leaf 134705007239381) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 136904835915945)) (leaf 120407194820635)) (.fork (leaf 575) (leaf 4456897))) (.fork (.fork (leaf 57285435) (leaf 41877512257)) (.fork (leaf 871577492225609516479488393248) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 29139004465157)) (leaf 4325755)) (.fork (leaf 1158785629363652716749034520660) (leaf 440556167885))) (.fork (.fork (leaf 66527500754985) (leaf 460288582399)) (.fork (leaf 645) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 105014032031887)) (leaf 107211175518211)) (.fork (leaf 44535388905489) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4309327)) (leaf 46440415236)) (.fork (leaf 58384761) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 693292363247137775041065943048)) (leaf 99513654485013)) (.fork (leaf 69827109511271) (leaf 54319569))) (.fork (.fork (leaf 134702591025205) (leaf 117110136316053)) (.fork (leaf 68726792233005) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 137996964618331)) (leaf 454248047345)) (.fork (leaf 95115071037453) (leaf 139104127590573))) (.fork (.fork (leaf 118211661586583) (leaf 673482905652448238364382052360)) (.fork (leaf 1228113899115955198964373258352) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 110512261243017)) (leaf 56138415)) (.fork (leaf 138004481728715) (leaf 140204578791547))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 99513654485043)) (.fork (leaf 54876693) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 454113813233)) (leaf 4260193)) (.fork (leaf 1010214688548219814063071363096) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 70926889590881)) (leaf 89620063739907)) (.fork (leaf 30238247673863) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 113810124972175)) (leaf 101717107974313)) (.fork (leaf 693292364427837485998026178580) (leaf 141304224751857))) (.fork (.fork (leaf 4571561) (leaf 54431396159491)) (.fork (leaf 615) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 34636696870927)) (leaf 72022507970563)) (.fork (leaf 990414902064898750246514917392) (leaf 58384765))) (.fork (.fork (leaf 56367819) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 58384705)) (leaf 91819355463811)) (.fork (leaf 1228113899115946189564484649072) (leaf 99513654517813))) (.fork (.fork (leaf 67626206978075) (leaf 693292364427729395758477246472)) (.fork (leaf 99509627953173) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 53331750395921)) (leaf 35737953542169)) (.fork (leaf 4522423) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4588005) (leaf 47832447000599)) (leaf 4407803)) (.fork (leaf 4506001) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 57629541)) (leaf 55056939)) (.fork (leaf 29138736029701) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 112705109794829)) (.fork (leaf 4407759) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440501)) (leaf 4342043)) (.fork (leaf 53330676293663) (leaf 95119232573485))) (.fork (.fork (leaf 53926305) (leaf 476799378221)) (.fork (leaf 80814775779332) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 119311441666201)) (leaf 473980461859)) (.fork (leaf 70927023611969) (leaf 4407687))) (.fork (.fork (leaf 4243837) (leaf 4374825)) (.fork (leaf 70926889607285) (leaf 4374835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 27 8 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4440571)) (leaf 66526426865737)) (.fork (leaf 21441483431939) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 127005338427527)) (leaf 106113677910169)) (.fork (leaf 583) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1010224360840251973481320742936)) (leaf 85214231765019)) (.fork (leaf 58022805) (leaf 87421577519247))) (.fork (.fork (leaf 4424185) (leaf 38655893521)) (.fork (leaf 4424165) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 827006209981051255601953849414)) (leaf 4276521)) (.fork (leaf 464852542219) (leaf 451160662759))) (.fork (.fork (leaf 119311441764505) (leaf 435857973953)) (.fork (leaf 4424149) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 54843921)) (leaf 452368769771)) (.fork (leaf 110511187435657) (leaf 139104933028021))) (.fork (.fork (leaf 53565813) (leaf 124805778268291)) (.fork (leaf 4506061) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4555241)) (leaf 69827243532351)) (.fork (leaf 141304358985951) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4489723) (leaf 138003542139035)) (leaf 132505178595473)) (.fork (leaf 4243835) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4456841)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4432411) (leaf 476665144109))) (.fork (.fork (leaf 57056031) (leaf 5021748)) (.fork (leaf 124801482793059) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 72018481422339)) (leaf 53330676293649)) (.fork (leaf 50601672770) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 70925010280529) (leaf 113811198828687)) (.fork (leaf 4391241) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 1228113899115955198962762645616)) (leaf 69823350956087)) (.fork (leaf 931005867408065628105368862776) (leaf 116008879808643))) (.fork (.fork (leaf 58384665) (leaf 56711925)) (.fork (leaf 1247920940039705215139034103928) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 92919001325703)) (leaf 443509318355)) (.fork (leaf 70927023349823) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4227393) (leaf 871577492225609516479219892256)) (leaf 87421577486363)) (.fork (leaf 55073325) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 58039191)) (leaf 53942691)) (.fork (leaf 641) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4571585) (leaf 1247920940039705221737177612408)) (.fork (leaf 122606352326811) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 46734412161093)) (leaf 121510330736837)) (.fork (leaf 1049843277800734667185862017064) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4587983) (leaf 119311441764553)) (.fork (leaf 35737953558581) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 70927023824991)) (leaf 53332287332425)) (.fork (leaf 141303956250817) (leaf 47782756376))) (.fork (.fork (leaf 130307497500845) (leaf 66524279119913)) (.fork (leaf 132507192058031) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 140204578889967)) (leaf 53332555767885)) (.fork (leaf 4587981) (leaf 57826173))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4456849)) (leaf 4506085)) (.fork (leaf 48934106505241) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 18144022454287)) (leaf 250)) (.fork (leaf 123709085556881) (leaf 55810695))) (.fork (.fork (leaf 4424109) (leaf 141304358969537)) (.fork (leaf 4301323) (leaf 53332690001999))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 35736342732825)) (leaf 673482905652376172523805573128)) (.fork (leaf 66526426865689) (leaf 55417431))) (.fork (.fork (leaf 112707257344075) (leaf 668530539777937239348428750854)) (.fork (leaf 72019286728707) (leaf 119311441666247)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 4309321)) (leaf 69827243728959)) (.fork (leaf 136901614297269) (leaf 4342021))) (.fork (.fork (leaf 4473317) (leaf 141304224768245)) (.fork (leaf 44535388905541) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4325753)) (leaf 57088803)) (.fork (leaf 53205321) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 53598585) (leaf 732911281978543932467369508872)) (leaf 53582199)) (.fork (leaf 473577759523) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4473303)) (leaf 4407799)) (.fork (leaf 1143928535577249675705230868558) (leaf 53328528777233))) (.fork (.fork (leaf 450892194535) (leaf 136905641074869)) (.fork (leaf 4210967) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 649)) (leaf 46843117578)) (.fork (leaf 4530727) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407727) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4374849)) (leaf 4555235)) (.fork (leaf 118208171548823) (leaf 4538829))) (.fork (.fork (leaf 31339772813353) (leaf 681)) (.fork (leaf 53778831) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 16084304263614980227)) (leaf 4440573)) (.fork (leaf 58203051) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 103916265447477)) (leaf 54680061)) (.fork (leaf 4555177) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 66524279119897)) (leaf 56892171)) (.fork (leaf 57613155) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 138003407790235) (leaf 14844413698051)) (.fork (leaf 1010224360840251973481320841240) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1049843277800703140339202981928)) (leaf 110512261111943)) (.fork (leaf 70926889607261) (leaf 4342033))) (.fork (.fork (leaf 128108608430249) (leaf 124801348558915)) (.fork (leaf 80823433846787) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 112713163448397)) (leaf 871577492225609516479488393296)) (.fork (leaf 105015642808479) (leaf 124808731320451))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440451)) (.fork (leaf 132505178546321) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 625)) (leaf 69823350956063)) (.fork (leaf 673482905652448238364382035976) (leaf 56498907))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 136904835899561)) (leaf 1129071441495734758279361364040)) (.fork (leaf 48856629288) (leaf 4210947)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53331750412305)) (leaf 653)) (.fork (leaf 66527500738601) (leaf 4587991))) (.fork (.fork (leaf 95111044505613) (leaf 55024167)) (.fork (leaf 35736342732817) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 56875785)) (leaf 1158785629363639204299945443412)) (.fork (leaf 137997233119323) (leaf 64328208916533))) (.fork (.fork (leaf 106115691307167) (leaf 141304224751809)) (.fork (leaf 4391263) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 141304224768237)) (leaf 112707257376845)) (.fork (leaf 4210951) (leaf 17044242358287))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 55777923)) (.fork (leaf 52229017165851) (leaf 4489633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 58219437)) (leaf 439079592649)) (.fork (leaf 53795217) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 55531042086981)) (leaf 4268551)) (.fork (leaf 593) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 99509896421429)) (leaf 4456953)) (.fork (leaf 129207986053219) (leaf 54628696190))) (.fork (.fork (leaf 44535523156041) (leaf 467805692693)) (.fork (leaf 99517413531813) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 34638307581975)) (leaf 4473241)) (.fork (leaf 57105189) (leaf 4227453))) (.fork (.fork (leaf 4571523) (leaf 15976151900248694787)) (.fork (leaf 54532587) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 51129505521691)) (leaf 4440493)) (.fork (leaf 16079734143533146123) (leaf 112706183602245))) (.fork (.fork (leaf 51407077454) (leaf 58384695)) (.fork (leaf 124808194449539) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 30 11 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4292989)) (leaf 70926620958785)) (.fork (leaf 4210971) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332287348761)) (leaf 67626341195803)) (.fork (leaf 4538827) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4366867)) (leaf 55958169)) (.fork (leaf 53332690018391) (leaf 12645390409731))) (.fork (.fork (leaf 58384741) (leaf 132507191861423)) (.fork (leaf 24740152582149) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 577)) (leaf 4391289)) (.fork (leaf 48051224604) (leaf 4522489))) (.fork (.fork (leaf 16079800114231795843) (leaf 121510062301261)) (.fork (leaf 66527500755017) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 137997098901595)) (leaf 599)) (.fork (leaf 121509793800269) (leaf 51132995575837))) (.fork (.fork (leaf 88521357598865) (leaf 4522493)) (.fork (leaf 57645927) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 445120127705)) (leaf 1084509830362490931464203714614)) (.fork (leaf 132506789404841) (leaf 4309263))) (.fork (.fork (.fork (leaf 51809779796) (leaf 112705378295877)) (leaf 58384669)) (.fork (leaf 55530505150469) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4440525)) (leaf 129207851311203)) (.fork (leaf 4456905) (leaf 141304358985967))) (.fork (.fork (leaf 136905372803241) (leaf 53002939)) (.fork (leaf 96217938911367) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 125908377215173)) (leaf 822024830477183337389646970892)) (.fork (leaf 1079557465668652625655670014100) (leaf 4260217))) (.fork (.fork (leaf 4407775) (leaf 4506063)) (.fork (leaf 56531679) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4571567)) (leaf 53331750412365)) (.fork (leaf 58399683) (leaf 134702322327605))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 47245819920)) (.fork (leaf 98) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53328528744465)) (leaf 53331750412361)) (.fork (leaf 444985893593) (leaf 54483429))) (.fork (.fork (.fork (leaf 54696447) (leaf 33538661785629)) (leaf 14844816416771)) (.fork (leaf 4497955) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4555261)) (leaf 134705544077493)) (.fork (leaf 128106594902153) (leaf 56335047))) (.fork (.fork (leaf 4506083) (leaf 742796666782183246296282071052)) (.fork (leaf 66526426767385) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55040553)) (leaf 47833655336967)) (.fork (leaf 44) (leaf 89619526868995))) (.fork (.fork (leaf 476933612333) (leaf 4506089)) (.fork (leaf 121509793341517) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 118207768879239)) (leaf 85218258313243)) (.fork (leaf 18143888236565) (leaf 58384719))) (.fork (.fork (leaf 4374801) (leaf 53746059)) (.fork (leaf 46732801122309) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4342041)) (leaf 4325661)) (.fork (leaf 106113677861009) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 841863304062557166928214392852)) (leaf 55433817)) (.fork (leaf 136905372803273) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140203907735783)) (leaf 139105067163771)) (.fork (leaf 58384693) (leaf 4473271))) (.fork (.fork (leaf 4440533) (leaf 698225385127853240133640929290)) (.fork (leaf 457066963705) (leaf 4374837))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 88521357615247)) (leaf 124802288115811)) (.fork (leaf 56187573) (leaf 4555189))) (.fork (.fork (leaf 48453926946) (leaf 1183547452611514839356069757022)) (.fork (leaf 138004481663099) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 56515293)) (leaf 455590388467)) (.fork (leaf 112711552868493) (leaf 141304358969585))) (.fork (.fork (leaf 42334217707533) (leaf 100615582834823)) (.fork (leaf 98416693764227) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b42590cad30bc62b4258fcad311e22b4258ecad30472097a58dcad30d8a097a4d3c9a715a52c66569824d15a12c5e1ef8ad2962b02d45694b1391862b4a588c5ed15a52c3e1598ad2961b1ccc5694b0b8c3a06b2584c5d7091e138c34f82150f9e04bc3c087f5077e019a56dcadb020d2c1e38f89cf04d52c16568875106821e6c2e08b0380222bfe18f8476958b2b14560890d005613cc1458299044e057c3128aca959f2b8c24d88ad0152141c4728ace960329fc3f085eb094e2bf428683cf16022b044868ac514ee089c0af8aef0c4a0b1456583dd05320c442798241021a050c57f4b0185160d1c4e6829895ff16dc57a4afd94ee154c57b4afb846a1b045328a690f952be62a98a7915ef1be457ac9c906a12bce4a4894f12a625543344aef958224344f889ed044e057c3128ac895e32634578898915de093a578ca3b11892bbe18086c30a0e239451e820715a92bb6427858b04a52b5643c8ad512862514400844700e6101256acabf0f82037437a80731002252c2234aeb95c62bac24d88ad0a0e02a456a4aeb95c6126c0548987049d2ba62ef8ae383962b9e3a9820710f22b94573894512962b8a573cae704e21a143a982cd040e23140398a13088d2b9e06e84050f822afc4a188011416283422388c50b5e0b343424ae5928e2534571c903157e2004570c6f50f812b7e1458347079d2b764a4894f0cd205fa56dc3c7060203c435189050a4e02ec42f80d30f652b664a4894f12062afc40080530f821bd456bc395088d2b565678a3d11ca111c103807295a321d45684ad38b562b4635083ac959f28ec127898511892b361de89e90d6d2b2e4f589ef15930ef455086b6958f0a644f587e115460ef2562c89b158720dc560c90d05dd2afe30e8522957b1ddc25d4abb907612ea55cc22b09752ade35784ba956b06f425d4ab3806212ea558c8d709752abe2fd84ba955b07bc25d4aab89760dfc0c84aa9897609840c84aa789761b8c0c84aa589761e9c0c84aa3897612fc0c84aa189760ca40c84a9f8a32167254ec1db0b392a6e331859c95330db42ce4a978096167254ac8fd0b392a4e370861309752a4637082e309752a3e370876109752a36370847509752a2e01a86e0951323743704a8787fa1b82542c0cf0dc12a0e32386e095031b8425783ee94ff1b840c183ee94fb1b8412883ee94f71b841f083ee94f31b8405c83ee94ef1b8446483ee94eb1b8415b83ee94e71b8439b83ee94e312ec0d380c294df12ec19c80c294db12ec00b80c294d712ec49580c294d31b84373832494cf1b841fb832494cb1b84065832494c71b843d7832494c322342ce4a5f8692167252ec59d005e097a52dc59d11aa097a52cc59d0ce6097a52bc59d06fa097a52ac32501321b82529c32511321b82528c3250b961b82527c32505121b82526c8230185292e2a880c294931a2c0614a478736030a522c0790185290e43f80c2948316d40614a3f8186110c3d14a3d81861fec3d14a3b8186146c3d14a3981861bac1924a3781860ffc1924a35818603441924a3381861edc1924a3185fe1672517c3250932030a516c32502e2030a515c3251092030a514c3250b02030a513c0db064928962698324944724b41924a218c820c9250fc7930649287619281130001286e19287f70001286619285130001285e19281d500012856192865f0001284e19283670001284619280470001283e19288f500012836192860d0001282e19282dd000128262158190940f13ec0c84a0583820642501c34d03212806019819093ff236c0c849fd84ce06424fdc3f3032127e60c8893d097527de0c8864d097527d618e819093e7064443184ba93e3064412b84ba93df06441f484ba93db064446784ba93d7064415e84ba93d3064439f84ba93cf06443aa83ee93cb064423683ee93c70e8c12f49e1810e097a4efc38907dd277603283ee93b721c41f749d987f20fba4ebc0cd07dd27563d883ee93a70fbc3ff86e093a30fbc29086e0939f0fbc3b486e0939b0fbc23f86e093970fbc2b386e093930fbc1d586e0938f064408787a2938b06443f887a29387064428787a2938306440e987a2937f0fbc2c98000937b247c12f49bb8ab2097a4dcc69504bd26de1d0825e936b167c12f49b384be098c2ce49b184be0fc42ce49af84be13042ce49ad84be065c2ce49ab84be001c2ce49a984be02f42ce49a78792097a4d2c8530f45268e36b87a293430f5c3d1499f815e1e8a4cec8bb0f45266e47b87a29333183c3d1499785be1e8a4cac7a30d32030a4c9c7a3010a030a4c8c5bf0f45263e3d18703018526363d180e70185262e3d184df018526263d189150185261e3d182f5018526163d187790185260e3d1848b018526063d18445000125fe3d18117000125f63d187fd000125ee3d1851f000125e609b825e92ef205412f49758a82097a4b9c1ff04bd25c633e825e92df0e3c12f496d800201b43d1496b8002169c3d14969800209b43d1496788e200024b2c1450001258e412800092c3082c000495f8d1e00024aec00108460c924adc0010fb60c924acc00109ea0c924abc1b900012556000802d0649254e00085f90649254600087410649253e00084530649253600088090649252e00085310649252600081ed0649251e000837b06492516000805f0649250e000886b0649) (q (ReplayFast.packedGroup 6 0x2e9c28587969983298c5328660980b01646024ca5993e0f3c1b2850d11661f846528298995b16846564af594f22b1c57a4cbf976e24fa65ec4a5033532ee23186e89973170c383862d0ac21aec1b78101160209aa602cb610b1e1384602803e996f2bf42534cb5978e1a9a659c5610e0e07da636cc6d0fc132c63d986ed096532be04f83bd15821732656cb8d0c5630b2655c67f16e532a627c831f0155329e57c84a6994b24945538ca388421adc650c7730771327e244822705160d1c14c4c8d880e2b1c2a9835114ea3232645cbd10aa6101c18885eb07ba129c16287c519161a3261dc4cb187530e60c38c38959f087c5674ac5958a092a563cac70b6d3016602825a990b32143ec4c9d9166249414c4c9b84d6326627f867a992f2e2454f8b930fba30241488c95863e13e2649c763192310e40014c8f977e18cc4ff81b2991b0a643f0834718d9322e5528aab077a0a643f085730cba108449288b2991322e40df8c08990f1e041df4c6998d219e2642c6b70ee61aaa641c0b1190304741934c7f976a29ba63ec31f0bd131c64f78aa515522aac1de86b718e21f82565c489077215cc3b98aca959310841dc85730ee62b22616cb63185931d64378c7498f70c7c4434bd197a20a6263ccbd105313126624829898ef11e42084c7596c62b443bf8c2c98b318b462c4c73848e22f2638cbcd0a1a15cc1e784210c7531be32e868c98db0f3c2864c0b9816217a635cb890fb931a638d850895cb2d845724c67867a09f2632c11f00ae20ba631c8c111fd2b164988277158f050c5638ac50481318631686ba989f313c2b64c5f8c5a0dbc62ec5610821316e61485e898b308c40334ac3868e2b0c04f4c5790a21ca262ac4a50c29314e46c8ad30bf9314636e8738989f015c3d9811f0dda12cc1f14c4d87c6047c02b4c4b867a051a624caa515560ef456fc7e115822b7c2864a6f947229a45378198988f038442b4c45828e0cf40e64c4390be310635180bb0a4e241261fc6f9094d2b1e0e8810d158e0f3a61ec1bb14bd30b603488f9185a19e261dc5971873232c0f2861f07622b3a61bc903100130d60978067105a0efc619c7cf0f0130c62528192985f241c4ec8528985b1c6c1574c2b975a12b429c869a98530c7c3f64c2788720422600ca31180130965b0818c984728cc51b8a3916e61d14610c67f023a03ea60fc219183b1ecc0ce86ed0f39305660a894310021014575841b0d46241429380bb10be034c3d94c1b93ee0e1260ccb6314f229dc18a8643055622e439684f716ae28a45168a5e982f12e4510825a933b05544ce8216982b2afc3e080dd15d6106c35189050a4e02ec42f80d30f65304e57488c498231a8c3d9890501a6149c42f80ba981f282c2234c0d8a0e1b0c1274c0b81a61eca603c70d040a15c45188b6305f217d4603818c97c72f8c4a04c09976e09a43fa8b5d0259301e1938bef030930165fd87ec95cb2e0c3d04ad792a22b5c5724bf7974e042c5fb4c038ae21e82600c5f503092ffe5088a1715a92fbe42881a097fb28c415d8bfd17de21725feca31153e100415d872693572c4c4d58979137a14bc02e80eb03ae1bdc5854bfb863e25025fcc71b115d2fde0ab879697eb19245f9c33d07652fc6428832c97df22bc38d893a97db12942644beb8bea1c9a5f4c2af17cf1c6c0df4be58bd22f8e18f801097c30ccc21c800a97bf25045eec31f12692f6e456850695d323941034acf89da2b3c3e9817315d12b3e567817f040e2f665078a1515a92bde2a98af6958f1f845518aa7158e2f3435b89e913de2f5a563c63b0842089c2b9828b068e2b1a5ebc3bd05322b045eac28b068d2f4e5e686b697a3089c1458347079e0d9428688b30fc224945518bcf884215cc1de4bcd921a1892560cac102bd2b0e561809a95c702a45714ae78fd62b9a5e5c09311212f262e38282978f1c2c20a4bc581de1f425e1c4e903692f061a28026977f247431a4bbd85fa1e225ddc49702d92ee6423857c976f0f0c0534bb5914a17625d9c29b0e452ec62188102975f0d6401c4bad91c218025d5c2c90e992ea62328138974f205c2a14ba584061a025d1c39300dd2e8606c87bc973f133c0d24b9d866e00525cdc9290c792e66185878e972f213c2c54b9584861b42568c49f15a12e4e0ba8ad0972321345684b8f8b0e2b425c6c23d15a12e2e3658ad097132b441d4859c94c329845684b8789ca2b425c2c1b115a12e0e1a08ad09703008c5684b7f92322b425bec63115a12dee17d8ad096f31e145684b7789262b425bac16915a12dce1378ad095a72b443778ad296e32b4406a8ad296df2b442668ad296db2b440d18ad296d72b4419a8ad296d32b440098ad296cf2b444938ad296cb2b441848ad296c72b44354859c96c32b441db859c96bf18740354b5d8b462b425adc61d0fd12d6630e850496af187421e832496ab195c5694b5386c22b4a5a8c03d15a52d3e4748ad2969b181c5694b4b85a22b4a5a4cad30052097a4dec9bd15a52d1e569863704bd2d164538ad29687176c5694b41853a2b4a59fc72515a52cf62198ad2967704145694b398fce2b4a59bc50315a52cd60e38ad296670d6c5694b3195a218fc5694b2f95a20c345694b2d8f222b4a595cad309462b42594cad3048a2b42593cad30da62b42592cad107a62b4a591cad3116e) (ReplayFast.packedGroup 6 0x27443cc4d7d92b21d6a6bdcb9708f535e65cb85629aef2e5c0aa4d75976216126b9cbb1109535c65d886c89adf2d8c0344d6d975a19826b5cbc5007d35a65cb818499c327e44884d53968e354a66fc99308c22dfc1d781570a16337c3ac8ce10629350e5308d429acf26e46174d65937a075a661cb7f198533065d68cc099d32eb46744ceb974e33aa572cba115c9314e5db8c5299ff2f2467f4d63973634da5afca3316bd2c2e58d8b0a98372d2460d4acd97922b32693cb9b1a4d35865db87a5165612f25fbca6117ed357e5bf8cde991727346454d239a460dca6aecbb71382271418c8b170979356e5308b7f1a8535665e282d29aaf04bc41687ce9aab10e42b74d53974e015410d85249aa32f043824d4196ba350268acad70a0e287468a828502fd353e5d187209a3f17d45188aec95f32e8c2174c0396c22e841028c0297bb2f743cf4af595ea0c442f583dd094e0b145558af8986f0c7c35f494b96ae0cf43964d118efe2f1454e89d1172205246884c0f8b5e09c42028c0f1296251461b4c0f981e347a672c6dd0e720ddc6724aeb804209fc560c153191b0774562cac501660c44646828b1582101c5758552987730ec3d94a0b86220f72574c6171a9b023c583c4e31a13123c2eb8c9999320e346844afd826a253e4a78afd1a3a2c1a575cd1d0589253e5558afc993300dc33d83551931305660a867b09fe286c4a7826a95bb2b745068aea982b2b745068c1495bb28640bf4c9999322b744a4890318293266686826a959718ec5658420942f285c64c8d4c942f285c574826a95c32b845058aeb9a3e106c5754d4d95c2282c60a4ae1942a05fa55fcae1157d256e56c8107078e0c041428adc95b32b644a7c949129e254c1b94ae99292253c0294d259a9634942834d4b9a962ba44ad89451a91352e4a88d23118935264818ad49a1b28746864d239a4635240618827064935266a487a30efa030a6a4c00110820c92691cd231a9200042bb83249a931e8c17b80c29a47030c0a7832495b3254c4aa8d2315b12b764a9895515b9351e5e4825895af2ffc1038a1b142e1814472881d15ae23126a2ca111a3e2bac50e841b02fd350e5d3859097d7299c5318bea9a832edc5348a6302222e3c3a24c798e1a15c46814c8d939a3232681cba116c22e5c681879a979b2f145cb858f012e00fc69c85949a5b169418d49b3936626bc094805d163630bc5928b0a9a3b27cc4f889ed1a3934865d1881895c72b8c1274c699736084a688c1231a2231a416949d5979212144ea862095ef2874579826b15ee04044f689f10d76348457c8d2d0d6e2f344e68c789a4334843164d3f94a2293c0d78b85097130e60698c389a7b2f245958b25121129be5da87a914dd34ee5188a990bea06141698d3998ae068269bc69d16d6222a57ec9cf15f934d6472854a9a67227433a89b4933f200c225828d0776083c39a81e300aa267c4cc89909a6314b42254d2f97461512691cd23103934b657c89cd19c5310e39888fe95e32bc43d98c4301e134ae34f87ce95872b0c14c4d298c3a0722619c0a10d3e30ca68bc5eb06de1584208862d0d762aa44a7895904d604040bf853f182a19ec27f80a10f021f3c34f88ff11820b145788d170f65349e2168b250ba534065d08d0097d72a645f54d25930e345407886a3120a149c05d885f01a61eca691c35d11892bf62a98407062202cc0ee815304fe00842bc87e30e3e1aec135862d15fa348620884a70ac217ac1b74d1f81ba10143e0880112862afa68ecbd1193f338c5e94af7943a29e45798af504d60c4408086bb0c5a10442b0836f0bd60f7425382c515562bda565cacb193d346e34483709a3313fc0fe4d178dda0a142598c4d989a15b2511cbad11f2288c28b4d1586021b0c1274c2f9742269c6174d139742269c0e18b4303cd34465b185a100d1343e5308ba70f2d2f565338a63153e16b43934aef93e62bbc5ea82989a1b284460a817e9a1729845d3810b10b12b3602d8b270ed52b065548aa5044e2b045e68acc9887034c6214d0998761eca683c4390665341612486909a072f8c3d04d018ea22b9267fc3eb16da219267ccba7168e33e267ecbc51532092404088ea99f72f1454c8249110a23aa67cc7c3167a149267bcb610f422f8c5764cf599d22f945764bef865a2fbc5764cf3972e180c2268a310b922eb46748be5030933c640986e899df089c2e64ced82ce1dc44334ceb94c2164408c879699d3298c53281d899cf0aac49c8a8299cb056444a4c5f863e1e7a583c2c5158a07740a9827f004215e43f18b070d762c0462f4ce395422a9c56fc3bd15be0a62614cc290f3d338619e82d499bf055c6614cdd974e298423e8081049212ac4758cdb984e002a610cc2116e5336657f893499af1fd45ae83210ca2000c19382ab1172091c42880c7037e1d8c0588c53011a07645da816314dd32364e48c8c994b32944f48bd0989328ec51e815719860c5449a82ab07aa1cb44a08b570ae22b92555caab0fc2143462483ce98cb0f8c6328316998b2e8c6624cd5867a028a624caa91891334e5ae87f50b81312662489e913d61adc14c8bcd18e30d1c113828a989331c46244cd196a624fa667c421077215cc3b98acc999b1a7c0744ccb851a00244fa4cc98f8a129a661ca611985331e5478a930aa933163a587209987))) (q (q (ReplayFast.packedGroup 6 0x360a775c9f113da12245644cd7931a262474f8a3d147635246068c12976f2eb45db8cd6985b27445d68c2c960b2e6c5824cf7974233da624cba116fa312263ac9d1152a31d2603cb971742301a6f0c053088e2004462835d1bc12afe0298447100217bc01d8abe99bb2f1466e4ee993521a242cc88cc98d727dc08e889f18d53b9e58f80b70fe6182a772c9a9016e06244664ee39352223c43088cc9aff26a42e883e511992c7658e85370c8a35fa770c9f70e36109c6354da98e361b346d44edf963a063c6bf4edd935209544664edb93ee0a446354ed993ee02746354ed793ee173c6354d37839e2e6c34184611a6d33ee39e8cfa99db2d845d0846719d9325e4fb85ad192d3b565e3815c9da72eac53286b29da3269c5d083789d9f269c5d0866c9d9b269c5d089069d9725ac5ca83c09d9325ac5ca857a9d8f2e9404a4ec5977629ac2a34ec3973225f43d64ec1968e2e9c3354ebf968e2e9c02a4ebd968e2e9c1ba4ebb934e2e844834eb9934e2e842944eb7968e2e9c0f14eb5968e2e9c2924eb3974e29842554eb1974e298442c4eaf974e29840be4a6d977a29b42bf4ead96c22e843d04c259742309260bcba116c2305a5dacba116c2096a538cba116c212e2600cb9718012ebe5338baf14e21b624dfc9bf176a26044684eab80a6111c40086051bc12d7e58c853d16bd34fe5d08d3e9adf274408e88111add3aa64e884390a7635ba753c9d1063e07ec6b74ea593a21c6c33c8d6e9d4727441c58d6e9d4327440998d6e95fb1ecc0ce8afd0b4a192a61cc7b318720672696c7b315fa34b2628c31718a20ddc2414acf862e2b3c05d852699cb33940bf4e9f82fe0a141804e9d82fe106c24d4e9b833a1ee43ce4e99849e1b6c2c1843695cf093c36d86c315cd34661278583020d31c66388298958f0a6418382a694170d441628ac7141530fe61f8350988f311c1a84d4d858a11746a688c1009931de16284071415318e63182c495d32ba415882c49a1304bc0fb8d09105a03a2583cb07042a04ba646c12f191a31da560cac10b8607da666c1f7199a3422575c26b00ce2bac4228100987709ac3748d19187531861358c6102013a5e1de809f0ae61c52642cc850779328604f86b719421c52677ccef013d2b16562851d08b93a56332845c990f019c6438c9898df31bc3f0494f8fc2010c03d4cbb929e32ea4dac6890a6a26d2585c68908122c2a749c68912453a46344862e9d1f1a2447d4e8d8d121cea745c52d01c62c2a744c52d03d13a1e29686109d0b14b41164e838a5a07d2556c11d0e862ab2541c11d098e2a0a655c11d1955297e08e842514bd3a0608e882a9cff10e40cf8a829cfb10e407c8a5e96af10e436a8b569cf710e42af4e7988720b6273bc439078939d621c83ca9ce70c7c1988a829ce30c7c3724b2d816e1efc5964991816e1d7c4c84d65816e0ab46b24e6f816e09e45854e6d816e231a735c0b70be539a605b81de93eb223c3d589f49ccf223c40689b49837223c22c8c1a9ccb223c0924e63911e17c2730c88f0571397e262871914bd3976262817716ad396e26287129cb313144774ce1867a006c6704e57867a14cc5564dc9867a0b546e44959867a1bcc4ac4e55867a121a729c33d02dd394619e80c69c9f0cf43144e4d8ba2083c4c84d7d8ba20b5c6be49578ba21c5c4ab4e4b8ba20c12724c5d10ad1391e2e883869c8b17442484e438a6e0cac4fa4e418a6e07cc60d4e3f8a6e1fe46b24e3d8a6e1f1c5854e3b8db608dc1504e398db60f1c21b4e378db622b45734d35918a17bc1ae813c981f23142f78d35181d38d638d880b155938ce38d800f15052dce38d887316e538c638d84f714bd38be38d85e716ad38b638d874e9c571c6c0bc4e298e8e306a713c80f1835389633b8c1a9c47194c60d4e21819227d270fc4c313e9387615f8b2c9c3707c44da4e19870226d270bc4511369385608a8d649c2710fc6b24e118e5e3592707c5151ac938362978d649c1705344c84e0988e62642703c6fb1615381626c8b0a9c0701745854e01881a33826ffc12b155937f61608aac9bf711545564df98f6a2a0a6fbc39116e537d60208dc89be701c44ac4df18b1a2d5a6f7c78d116537b6476868c9bd706ac42b4de98f0202826f3c7b90965379607883009bc70f1c0834acf920a2b3a55fc469157d378640e8abf872a2afa610cbb7184204b267acbad19e930165d08c0497fb2e5c5fe4c23976e308a615c1b7185532b65d689d1153a32b24cecb971339334e5cd8cd299a32edc6684ddf978a23aa6eecbc50cb5376e5e286089bb32f141b14bb197620a1a6ebcbb1083937565d887109ba72e6c4514dd1972e12c26e7cb9710b937365cb85949b972e5c3cd4dc993261d626e3cb970ec937165ce84a097472e8c2804dc3979212126e0cbb708ad36fe5db87449b7b2edc0964dbb976e0b0a6dccb9b074d36de5cd808c9b6b2eb41b44db3975a23e26d8cbad03b136be5cd85c09b5b2eb428b495992b2100a6d5cbc9121136a652a80ac9b4f2f242cd4da5979202fa6d1cbbf123536865cd80fc9b3f2e6c1494d9d977e06ca6cdcbbf09cd36665df83429b2f2edc0ca4d9597920baa6c9cbc90c4136465d680889b1f2eb41d24d8d975a22226c5cbad042136265df86329b0f2efc0124d85972e085a6c1cbad0ab936065d6869a9aff) (ReplayFast.packedGroup 6 0x319c6a08c53158616b43ae8e2317ad3efe2448acb18da32dc6318d2b1bd20714678850b1c72243c03f8d4d19de2bec5c08697197a0b6c7594c679bd234ac5c1836f18ba2ee4214834b18aa319c6db8afb11c63efa7dec9711b093e764e68f9d1f7a31347e18f9d1a3a2aac53f8c6d1f762f5c6388ce317a63ef46268cb10a7e07146f48d2b18c63e2c580836f18ba2b2c43488d317722a7c7e08d5709b603143e48c591b0e2b0c2268a0917163b0419f8b2f0d263d827e1c10b1ec53f065188de91a562c041b78c5d177229a453185ad18a61f7c1a58e7518ce2f545208a47089a2bec7dfcc5905e23a527c6caab14fe31b45eb8c7119c62f4c7de8c4d196214fc0e28de91a5a2b2c4698b0106de2ee459e8d53136e314454f80e500fe355c56185ad170a3e327deca7f18da2b2c56b8a1d1e7a3c0c5868fa29f7729fc7ce8c6d15963e547cd8c4d15ae287479e8fb71e053e6e0858f629f732bec74a4f9594fe31b46968acb17722b5c50e8f95135e26dc2fa8a991f723edc79e8c511f363db27dccd2d15963c0c6288f9b1ed93e5653f8c6d143a34b467289211596234c56b84dd1d7e2c9459e81cf1f463a627dbc5891f613e6e63889e917a62cc45a58ac30dfe2e1478cc1af1ec13c0e56b8a1d1d3e073c71c4f9d9f3a29ac6868ad7143a29040e78a4702163c0c65b85eb06de31747bf8f1b139a32745dc8d0d12ba313c631853f1e2a3c64441890f00fe316474a8f0f15f63e6c0414f039a5637a40e2853f19e23c0c6f4895d1a1a3c547bf8f1b139a327465b8bb9167a220c487807f1eae353457d808318e63edc6f481c50a7e3dfc78d8c9d1a8a234c7ca8fb90c063eac26e82f31e193ee65328a63089a36c27dbc4891f2a33ba7dac3d116a6388a7d9ca311f2d3ec658689791c193ebe4f18e229f5b2c947064f95867e3e527d5cebf136e32c46324f9b98e60cfc7ca4f9d996e17ac1b78c5d177225745348a631f3a07146f48d2b147e29040e78a4718c63c64072890f1f023e6c74a4f9d996e14fc6278d2b1bd214fc50e8cb715ae29040e78a471f3a3c0a7d4cfa517ad313e51f8c4f18c53e9e6578cef1f4b27a45e94fa392f222d47064fa189ba0bcc7cfcbd3179d3c0e7818e389f3b25746868f15147e2ee45348a6301ca243c7c08d4d1f37314c7cccafb18ce0d2a7cbca6714c62a643934f9594ca298c6da84351b593e4e0948d3115921cd475f4f4390fa3d0a7c8cc8317692b2624484dd05e62b227c7ca7f18da2b2c4698d1d137634b46268cb10a7e07146f48d2b18c63e2c75f8f33165e2cfc59d8bd718a22a7c7c6cbd715861a4c5c581af1dc212dc6d24f8b94fe32dc63684dd05e6273464f8c709f1314fc6318c33986607127c3cc4d1d3d3e1650d8bff14222afe69a8947129a254455f4f83961e3dea5adc80519d12f766ab84db18b1351e5c087d50b76351c5ee8f6899d331cc73b8a6514c628446748dad053e2d6a7c0cb0106de34344ae8b071aae3c867908c629eff34344ae8c4315d234ac7904f7d94d2298c5c98dc09ef712b47014f1b94fe29dc78d4f79939230fa7bbc22514e13dd654e80631d513dce5a08ed09ee328f451d8e2e9edf240c0298d231cb93db62f084dd1c453dae2e48dca9ed311f47594f67906a29c27b2c6ff15853d8e65d8cb095bb28fc72b4ae19a8a2b8456e8e2e9ec336946148d5894bf297c0d04f5f9bca3d7c5098e3910f630327afce9d1c6e21ec5714f5d8bd627245058c3f1556154a7adc58f1ad53d662c78dde9eaf321c6958a3f18c53d564b7892f133930d674e8ae29933326400684ad18692c265848c989dab228476a4f5385ce353a7a8ccd51a9d3d3e2b88b8310363ab46498c689e9b3a7c5734f479e8e2b927a5c5a91b313d2659e8da09e8f25641904f4596763ae27a1cd7f00ee34ca7a0ca51141e22ac3288ead14e20a7c5ac4f3f9bce313479ece9f18193cee6f2839718193ce65c28c169e6f2e146014f35928e25344818eaa95d328fc5744f3391a6278c2f0846b1c462c9c75f4f318b12306a797cc0b159d2d565aa8ede9e5b25dc58b8e0295eb17ac57a8d1d194d3cae04b8dce95f3295452880f515f1333e2448cce9e532f3c4f78bd29e4f3794792cc0b1881284e5078d4b1426251c4a68eaa94f32a0453c8f1a9e472bcc5078c4315d234ac5788f219bd23c5278dcc6f1e353c7e46984891cda2f3c677801d169638a278eca791bda3c6e4e48c469e33318456b8f091242262474c4ded9dd627cc4f889ed1bda31bc5638aa3154e3212775ceeb13e6327278bcf09124226344c48f171d32284a78bce9f13122b9a77cc9c11386367432a8d9a9df726245718a3b131a3a7477c8efa9e2b071464d853f189f313c68a4f1395ae284c7194f0b9e162f5a782cc4d18c23c12788ca33146a31a2787c9f113da3c366778caf1e172a845e94a1394323bea506ccbb196231344c48ef91882302c6788af71ddd303e6078a0d0bde181409e4a0d941a284c56a4f099a5a1c3c6728c4d1e0f2bdc782c53f19613c0e6278e9e9e0335846464eff931a262457b8bd90a7e34d46588d19189a1c3c4904efd883211846e58b0318d13bee6098bd89df326246f28c0c9def2df47564ef58b723bce1e68acc9de33ab45ef8d0e9a2b262468a4eef9d3e3032776c5b91382270c6cd85c5050239947478acd13b6)) (q (ReplayFast.packedGroup 6 0x30ce51f810b18653e766548a6b1f3a31340858f629f3b3e747dc8ca9196e029453f8c6d15963ec47814ca9939a3ee44c48ca919d227f46264ce9995229ac7dc89891f3a2ecc5dc8d0d15ae287474f8a3f1482291c6318d2b1bd20714678850b1c7220a44878f571a9a33a40418afa93fb28fc7e0cc6319623e366958fb398f614fa619cc63186633c263dcde9038932a65358fb9130a3e745d98bb91f7e248450d8a7f14d2298c5ff8cb7155631b45808acb06de317441480a5195231346588f630a7e07146f48c591a562904523850b19d21f7c0418afb1d2a189c41c890f1586355c71d8b8f1a6a36fc4b88b191c1932a67ce8fb9130a287450d8bff1d3e378c4198d3494d727345354f9581e63332535ca6b038a14fc7dc89891f2a28fc6318f9d19522ecc2778ccd18f632c46264c7b977229945338f031482291c521890f1baa35341108c7b15f529ae7dc89891f2a3e742f5836f19523dfc78d8c9d17662ee46f48d2b18c629ac5528aa9199e3e8c5348a63162a3ecc6ab4f9599523ee453f8cb7155631b47ca8acb1f1a2f5c7818c4d196214fc0e28fa31bd22c041b78b151f82355a654cf7f1e3632747dc898513123e745d98bb914ca286c5338a6317fe32a44fe81c5147e14fc6318f871a6a3e6c7ab816b014a225c7d68ccd0912163c5208a471762088463e8c7b1b5a2bec19f8d4d0c4e33ba7cdcfb9130a3e7450d8bff044634d27c3ca1d1bc632c47c34fd198ae377a4fec9891bd234ac51f8c6299533ee47ce8a1d14fe32dc5558c6d16022b2c1b78c5d105205ac0528fad1f0a378c74f8c4d196214fc6548a1d1f7229fc65b8c6d15963e744fe816b014a3eb47c28de31d3e34b45d38bb3177236d46e28ce901ed32a662c81c49f5b234c4dd89711f5a3afa4feccb71f7228744fe8cb715562c041b78c5d1f3a2ecc5dc8fbf124229a45318de91a561fbc5208a471952291c5208de91a5632dc5558b0106de2ee47df892114d2298c7e888331f393f467c28e3b0dfa0cec6ab8e9515f616f45f384d118a532a662c8ce90fbe020c57d8e9519523e1471d87751fa2355a4fec1c50a7e32c46268e9f0fde27f2654c8331f3927f653f8c6d1596234c638898515ae286c5ff8de31c7234d45868b3d137625c47068ebf1aa627f464f4fb99f7e248468c8fb9139a32a456b8a1d1e7a3e6c6264ca99f7e248468c8fb915ae287479e8c4d1f3a3dfc78d8d0d12ba32747dd88d3195232dc2f5836f18ba28fc5ad8f15039e34b474c8b3d01ca01fc414816b1d7e3e047878c59136e31442888cf296b728fc6548cb715ae287479e8c4d18c634ac6f481c50a7e32c27ccc0971ad132a67df89211a323ee456b8f951f1a073c74c4fb39f6632a46294fb99f3a20cc7c24fcb91c630127e7cb251c053e767ce8fcf1f963f346968a1d1bc63a7c6268a3f19622c0429f836f038a31746f48d2b1f7229fc4e68fbf1f9628fc4c48de91a56318c65b8c6d16020dbc5238a4112422ee444184db05e216e471d8d571d2a2b0c7cc8d409f7331647dc8f9d139a3efc7e58de3147e3dfc78d8c9d143a3a7c6268fbb03d62c045238a4112423f3c5dc87ef1c762c3459e8dd310da3a5457d8b5b01053ee67ce89cd1f7e3f2c6f18a3f1312318c65b8b01148e290450e8e9f12423f3c5d38bb91f1636d46e28e3b0fae243c63d8fb89f9b3dfc78d89cd193a3e144dd89711f7a19c433389011cc62b2475f8b25116a38fa4face6313122c3459e8e3f1d7e354c4fe89f49b6b29fc6368f7f1e3632746268fbb11a636d475f89b718a22e0c4718fcc9b6b2cbc59f8b3b158631443e688e31b693f462688c529f973e744e68fbf12423f3c7bf8f1b193a34647c289bb15ae287479e8c4d1f7619c44b98d849a8f36dc5698da49f8f26ec4b98d849f7f28746968ce49f9f3f3c7df8c4d038a14fc6584fcf9efe3c6c4e68c9d1f7e31347dd886917722b5c6f48d2b1f9e3efc6268f631f3a3dfc78d89cd193a31347dd8de91f8e3e1465b8aab16020dbc696867114ca286c53f8a67142235e45ca896b1a8e26147de89b918a22df454c89ab1bc21f9465982e90b1e33746eb86a5106238d462b8fca9a8f27346f48a1d196e34b46728921155629fc6368d4715ad3f3e2f58c4f1f9e32ec4e1898913823c244908a451482291c2858e99121e01fc6c38e951e1e2f2c57d8b810d2e32f47594fcf9bd234ac51f8c629f9b13846da4fcb8292377a6a3c50b1a8e3a645c0807f1585351e50e8d2d19ca2484580836f1a562ee456b8a6914c629145208a470a163a64072890f00fe355c74a8ac315f62e3c34b85bd197a2f9c6298d4715663aca6a3ca7f1a8e38d27e4c58f1bad3f1e50e89cd196e34b4672892115562c041b78a7f18da34ac5dc8a6914c629145208a470a1638ec072890f00fe355c74a8ac315f62e045c78d470d2e16f465e8be71c6a3acc5598c529b6b29945318f911b6935e66bc89ad1af53f166298d569f773dfc78d8a7f15963bac6368cb1196e14fc0e28fc39bd234ac6318aa51552333a7dfcf7f1e36273464e8bb91a1a2b5c50e8a7f1a2a3a7c51f8a451482291c7df8a3f16020dbc7ce8a1d1d3e378c7c28a4714822b5c79e89cd177234346a28a7f14d2298c3388fbd135e26e47d188b516562c6458a8b0d1c72142c7b18cbb19e231940e28de91a56355c6278cb718da) (ReplayFast.packedGroup 6 0x39d476b4ff7952e3fd65c58ee09fe720f465b8ad7143a3cf46268cb10a7e07146f48d2b14fe31b4565886915562c047e68fbf1242323c6c3807f0c4e2ef474c8e951ab60b1c0ab85c91b920c527f8cfe91aad3fbe6a08d569fdb1eec74a4feb997232ca7f4ccb715562c041b78c5d14fe31b45658869139a31c45348a631a822b0c7f08ce317ae2f4c5c98dbf17721fd464783b518b13f9e4198f849fcb37a462e8fbf12422b5c03f85b90f923a6462c8c971aad3f8e53f8cb718da2b2c4698f8b1d793f862f089e312262d2c7114b5b955a03ea7efc9791fbd3ef67de8f8499f7315c67d4cd190b63342654c2cb19e932e67e4809702b62fb46e74fd1997a055c7584bf5867e2a966ac8c5b1b5930ce4b982231b093ee62b58dd699e72df46a14d1d838a33c2781cda30de232ca7e6cfcd1e06347467989891f723dfc78d8d0d18662a947e689891a3a3c0c6868cf318662c347dc81eb1e912a964e68c9d1592260e59e8b0d130622d44bc8e111aca38fc7318aa5111e1202552c09106ae1ac47608d891b32367c50484ef154a24cc7634aa5977a270c1004f039f9a34746798f03189a042c6278f7f1e36273464e8aa51f7621a446989891a5a3ee47d188b5164a362475f8bb3076a13bc4db8f5718a228c43018bf51f4328fc7904aa5931232c429f81c51bd234ac6318aa51f41347653f8cb718da2b2c7e68d1d161a3e8a68eccb714fe31b45658869139a31c47e68cf31f723c0c626810b1ec63e2c45a8d991fbb234c7d18b2b164a3afc76089af14123db464f4fcd99e63f347ee810b189d291e040814905b63e9a7c8c3e716fa3e427eecfcd15ae287479e8c4d139a3dfc78d8c9d1f7621a47dc8a3f1fba2a6467985f515ae287479e8c4d139a3dfc78d8c9d1f7621a47dc8d0d12ba2f2c5238f151df232c46f4853f1a3a163c7e88fc89a3b34742a98407062202cc0ee8153132a32e427781f6948f3f3456b8a1d1e7a313451f8c631a5637a40e2853f19613f76658853f038a37a46958c63138627046cc4f918c063e427d0caa91f413c862f5836f1a1a25746668cb31e413f367df892115ae28747e68fdd1e7a3a6465b8c4d196214fc0e28de917662aac580836f18ba29fc6368acb11a634b46798a6514ce13bc1da8cb318b2291c521810b1baa3d8c0ad8f8b167a2fb475f89b718a2180c6004fc994ca299c04b8fc897eb299453380970b1e35a45fa8dd69fbb3f3453f8cb718da2b2c43488d3139a31c46798fb91f7e248456b8a1d02163cf474c8c4d1ec62cf47c58da31b123b042f08a09193d3f360e78cf29fb7052471a4fd19fa220c27acca991eb133ce6798fdb131228fc6318d2b1bd2071429f8f871f0a20cc7ed898919e628fc6318d2b1bd2071429f8f871f0a2b5c50e8cb1189a3a7c7e6850b1c722c3452289791f723dfc78d8d451882273464e8fdd091222d470a8e85195236846328b2f168a2cdc6778b5b18393f764c389850ce207ac7de8d791a4e26ac7ee4fcd9fb626246798a3f18c634ac6f481c50a7e3e1c7c28c4f10663f327efcb150d9e38327eec95f03c13f6e6798fb91efe3c6c56b8a1d1f3a3e1451f8f3d189a273464e8fbb10d220cc7eb8c631a5637a40e2853f19613f6621d8cbe9faf270c4e08d9c989f343465d8cf1038a37a46278d2a9f3b3efc4908d1899532d046d04cf399e632a47ce8fd710663e127ebca7f196e31b45658fbf12423e1c65d850b1c763f565868fa299e732a47ce8cf314fe32dc6368acb10d219c45558b0106de27346968c711f722b5c50e8a451f4622d458a8b0d1b12323c5e58bd319c6244c5618fd50a162e0471c8eb31f7a3a7c00589b9184e31440d78a991fa53f566868ad71a8a28746788f63038a31347de8de91d3e26e46ab8e3918ca35040d78a9904921f7c6138dd899e732a47ce8cb714fe31b456581eb139a3ee47df8921143a3e146f18f871d3e32ec522850b1c762c346798da09fa709246ec4cf394fe31b46268d2d165e2d045a28b3718a22b0c57e8b5b85b606bc5efceb317be3dda654cf9d1f723efc4908ad7143a3cf468c8c4d1f0a3d8c2858e99106632dc5558b0106de31744e68c4d196214fc0e28a7f18da2b2c6548c5912e621a40f586711a5a31c46bc8d851a4e25ac4dc897d12be31440f08b7d02462a645878cdd1c062f4c37b8c8e9f231384660cf9119812ec62c782e91bad320e5da8c831ad93e6e5878ce992ee3dea654c97303d619c450d8a111af2349c4b5897d12be3e0c6f04c0588820b6c6ac4e5b835e3dda7e3cf6318993e7665b8aab16020dbc53f8c6d159621a47dc8a1d14ca299c5d38a4714863e747c58fc7116a36246cc8fad176612747c28de31f0e3a7c29f81c51bd232cc6ea815b1cb636d46e24fc79f1632dc5558b0106de317453f8c6d1596234c6968fbf12422b5c50e8f3d1a3231347c28cb1137614fc75f81c5165e2cec59e8de918a23a647e3876d112e188c62c8c0519653f1e65b8a7f18da2b2c3388fc69b6b37a47c58cb715562c041b78c5d139a34b453f8c6d15963e8c1da8b1518b2355c3fa8db4980b238c54c8c049f3b3ee47df89210fde3e746548e3b1f9a20cc7c24f9d996e29fc6368acb0ce23efc4908d191f0a20cc7e34ca9996e29fc6368acb03d62c347a44a6b967e354c75f8bd3003a338a7dccd0d1f7226245358ca91f3a)))) (q (q (ReplayFast.packedGroup 6 0x347c69c8d58931b26344fe4a6b9cc6384267dcb251d7d3cc67988e109a2b28fc68a4fc18d9e2c5471f4d159a2a3f025fec2bb146229fc5338a630b922ff46e78649034233ec56e4f8997c63ab27c3cfbf124234647c389891f113ffe7c289bb1f793db64f18f6c92bb180c67a4c9399262b92686c5eb06de3174686895d18b23c547ab4f1f93c63c7a785cc7105e613747854db5936e2cec6a94ffd98e205240408fa89ff708646874d0994fe32dc63689cd1a123fec7bf8f1b193a2b2c0a48aab148d3d9663885bb0aae3ea2555cfe117ad3fee65b89cd14fe31b45658d091ff628c45558fcd0bea17246e7864912762fe45f58ab317ae395c7f08f649ff73fec0e28a7f196e31b45658fbf124228747fe88330eae3e146f18d191b6a3e1a7fecd09179629fc65b8c6d1596234c4e68c711f7e24847fe8c4d1ec63ffc68c8f85137629ac7998ac30d262f5a7fecffb038a37a46958d09179629fc65b8c6d159621a43388aab16020dbc56b8d45143a3a7c79e8de31ffa3e8c45a8fdf1f623ef47c28f63163236246c38d571c7226e45de828f1fd2319474a82c718cd342665b8aab16020dbc7e68d09176620cc3ab83b509de400463d8cb714fe3424800875715562c041b78c6d15963f347df89211a323e1c7d18fdf1f6214fc58c8e3b038a3f446f484291fe131ee7c28a3118f628c45558b0106de29fc6368acb1f9a2b5c50e8e9f1e7a3ec471c8d5b0016341c68f8dcf0596224c7f65001996e34242778bb315562c041b78fcd200228c463d8fcd1a122ecc2778cb714fe40045188feb1f162a6426b83b50eae31b4565886915562c041b789cd18e22b5c50e8e9f1e7a3e8c7ef8fb11fba2cac71c8d991eda2ee45eb8bd51aae32a464350019a121d5c4198a7f196e31b45658fbf124228747c28ffb1bc634647c381c51b6b3a7c7d88cbb1b6a38ea63dcc4d196232e429f8cb318f53fae65b8aab16020dbc6868cf1038a3fac6f44d099f9a342480089cd196e3f44214823b14fe31b46388acb1cea2b0c7f08ce317a62f5c64f8a310bea2fac65c8bbb1f1e3fca73ad0011a123f345c08d430016341c5188fcd0b9217d46e74d0994fe32dc6368acb10d2234c5558b0106de27346388d0915863f8464f8ce317ae2f4c73a8c4d19623d8c29f8b3f1ffe07147608fe51412368a73accb7139a29fc6368c711a122b0c64f8acb1a1a2b5c50e8f3d1cea3ffc68e4d09a00228c453f8cb718da2b2c4348aab16020dbc4e68c711f9a2a642fa8d09189a32c47b18cb90a7e3e2c0e28de9196617246e7893b03422fe462b8beb1bbe2eec1248f191b0d342656b8a1d1d3e29fc65b8c6d15963cf445a8fb11c723f7c80085f5153228c45df8aab16020dbc4e68c711f9a343465c85c91b9e24ec0d08bf917ce38b462b8beb1a82377c7628d57049237a45e981c51f1e3e2c6784f198de22f4a800ca9914fe32dc6368acb10d22aac580836f139a31c47e68ad7143a40047e88429054a3c647e690011fa20a9454c8cb715562c041b78c5d14fe31b45658869139a31c45088b811a86002c32189351cee2bfc6849001196e2aac4e68fcd1702350c3218157126a2bfc0058e77062a3f44152842915322c041b78c5d14fe31b4565886918e229a45318a110246153c7fb8bd71bfa17841248dd9035e34a47008c4d196214fc0e28de918b2367426d8bb91f89380653f8cb718da2b2c7e68ad7143a3a7c79e8fa31f6e2c6471c8c691b5e292c0938e009a1333746ac8bd31c6a0cfc0d78ff71a522eec2d68c8f177234246268cb10a7e07145ee8de89a1329fc65b8c6d15963f3456b8a1d1d3e3cf47d18fb1163236bc71c4f1995863f8464f8ce317ae2f4c78c89cd14fe32dc6368c7115963f846718bd317ae327c54c886915562c041b78ad7143a0ba42a78ed9172634247814f199bbe163c7818f8f996e2aac580836f14fe31b45658fa31a122c647bec5ad1ef93c0e79e8c4d196214fc0e28de91fca3c0a684c869116a3f7c6c386f11a11400653f8cb718da2b2c46989cd18e23efc49090011ff607147c78cb714fe31b45658671139a31c47df89211e3231347b18f8b1ffe34647c289731376361278ccffb038a37a454c8a7f196e31b4565867115562c041b78ad71a8a287474f8f3d1bc63ff47d18fdf1f0a3ef47b18b0d1aae26e471c8b8f18ca2e1c0888f189f1f2b0c64f8e75189a3d8c5358fff137634647c24e7594fe32dc63689cd15963f845eb8de915562c041b78c5d10d231c456b8a1d1d3e3cf47d188b51fbe2c3473a8d571c7216e464b8c58a0030ba42a78cb715562c041b78a7f18da2b2c43489cd18e23efc4908ffb038a37a46599001189a3d8c7c58fff1a323e147c789bb1e662ee47f18ce31b4628245e9500194fe32dc6368acb0ce22b5c50e8e9f1e7a378c4c289871f463e1458981e10fca35e27ffc869116a3f746c34ffd9f1629fc65b8c6d15962b5c6f18c0d1f0a22d47d64fb98b1e3ee27fdcd0d15ae287429f8cf119623e2c6268ffb116a3cf27fdca7f196e31b45658d0d15ae287429f8cf119623e1c6268f851f5a3cf25faca6514c62a645fa4ff98b5a3b6a7f6ccb3190d338656b888309b63fbc71c4c9f922620f464f4d9d97022a64695836f191e36745e98bbd0492337467082e90faa3fb46594e75991e36245e9891319c52f565c98bd50b5a) (q (ReplayFast.packedGroup 6 0x373c5f28db097a32b2c244836518da2f446f78aa3154e27bc6425025922e305c6188ea0994b12246525023a0463bda7a9ca5514a23d4a756cead20470a7c53850218ae22d84518844d0a9235a449d801103422fec6018c2516ce401c0b3801f15053c0e5b28f02a03f36f43d48dc0a03b04a475d501b847e372c6838b7f0016343a80ccbcf003a33ba80bc44d15d93c9e54e85a11add3c967928a131e4e38e2792cf251c6d40561908c4b0aa9404e2ff8f029b5333646344b1f963e36a27f5ca991fd5404607f821d12b1403e6088fa0a01b2f6c792cf251d392b9640d857115c9402e40d8ae4a0130c64701500795262a34718500592063782801c2e719893f8e0b28ca29e070bb46a74cc594aa29446624c49941e206c6244bdd8252380c75d8ba9178236ca649c81b08c215c46498d629aeb07e46ba4fc5852a25626ceca991ab1380674c8a131e993e865718de51d3a30345094d039706340a5d8ceb50caa3ada7f6c683170631e27d8ce310c853cd679a8c129953073c3418d371606372a633cd1915f62b6c626895b19353df660a8a1715b2326c6928c0f1efa2f6c4c28c0b1a6a310456a8a0f1d393df656c8c9b1a4a303c6068de51bae3102607cf35181d3f5e6088efa9baf302c68c8ad91935314e784892113123a62790c5b11f093cb60068f2c94d32b2c0948bc1067e3aec5a18ac29f7f13844718cc09f9b216c26d8d8c9a13278476f4fef9fde2b0a7dec9cd1f793ffe1548e0c9f7b3ef47ff8d091f9a29fc51881570b92373c32481a117e2315c6858cfd02922b727c5c5c91abe2f846e74f8f9462055c2e48dcf03422fc462b8d0b19fa3e3a4d5cb651a9d2f5653f8c6d17ae2a647fe8bd499a72dfc6af8cd919a53f763a88bb496ab27845aa4fbd8bea34225f7cd5b05962fba78cc5e11696244c7204d299b1a3644256874903c127f66ab8de89ff72dd47fd4f8796861ad475d4d099a123e1c7ce88331f093e7650e8de31f3a3a7c4c489fd18993dfe03f8da09f0f342451f8f871f0a3dfc78d8c9d1ffe2b5c50e89731a5219c44808e6909123eec6268e9f1e7a22d47e08e3f1f022cac58c8b0d1c723c642148cbd1abd34a66848a3f1f0e3e147bf8f1b193a3ffc7e68ad71a8a28746948d091efe3c6c64e8fbd1a2a26348008d09147e3e1c7c289731a5a3ffc7e68a7f15323f7454c8fff1a1228fc7c38f8512e634b47e68a7f1b0a35e40ab89b918a22df468789ab0016190c18a8c2717ce3e2c43480c112e634247df892115ae29a4531854f05d23c843f281e1095a380c7968b0f1f023a646298bb902963f5c6eb4f8b99ba2b747c584ad1c063cb458c8f7d1f013e2e0a481e11bbe1f947c54fdd9a1a048c0ab8fdd1372319c628814901022df456e8ca89f7b342451f8f871f0a3dfc78d8c9d1ffe2b5c6a28a1d14fe313474f8f3d1f7a3f7c45a8fa313723e047d88b1918ca38e45be8d5f0c860c545f38f7d15ba3ffc6848a9913563fb466e4d299f76313479e8fbd116a26e40ab8a9918ca2df4687800b1aaa34a44c3898512e634245328a671af22e547f981e10fca2ec47d04d299a1a048c63d8cdd1f1d3c666a08f7d19de2f3c4898ff09a3b350c6758f8f8292333a7f9cb13095a39d65858e1299530c546874fdd9b0a3e127c5c58f1f41375e6c581f91a9931ee5be84e118f6350a4d5c8b51ffe21a43388f851a123f345328a67135635e45ca8fa10b1e0ba46eb815b197a350c5e58a470b7236227f5c12309c235627f6c1231a19396e2dc883d1b452bee4c489fc98cf34b44dc8c5102ae13847588c7b99b63562800c98f13f926ae3388f85130a261c7de8d7913561f940f04fe796763afa681c7511a053ffe4e68ffe9fd331546dc4fff9a12313c7e68f7f1e362b5c50e8c9d1ffe34247f4898913fa3fa47d18b0d164a2c647ef88b51312234c3388d09189e3f3456b8d45143a313474f8de31c7228fc6318f811a5637a40e2853f1fce2e5c51885c9200228c47bf8f1b193a0bcc26e840f0bea3c346e78c7b1a8140067d59001160a0ed45844fff9f76313474f8f3d1bc628fc7ff8bb3106613bc7c28c671e413ffe51f88b512f228747bf8f1b193a3eec6268e9f1bc62b2477584891ffe28fc45a89791a122b5c5348a630892398c7368e3f0b8a2cac58c8b15161a361c6c48f811c722ef41478bb91a9a0b1c7f88afb179e16f45c98be71b7d3ffe7ff85c9159228747dd8c4d1d3e378c7ff8a311efe3c6c7758d0918c634ac6f481c50a7e12247e68d45153217d46e7893b002206845fc8bfb18ae2fac72d8ebf1d823eac4d78fed091234244fb8ccf0492377c6b586ff09c233bc6868b4b0b72390467d4fed979e2a842d68ca31f02282458a8fed1b0d3b8e7088ee31ccd3fb66b2809099f7104c6c44e5b98822cbc59f8b33167633bc60e8e5b18c93ffe7ff8f85137633ea7f8c9e31c5133ee33389011cc633ec71f4c7b992a0042800cb9710d2234c6c48fab17722c127f3cfe71ffd3fa66848fcd1f7e248468c8a3f1fd22ecc41984ef1f0a319c7904fe99a122b5c50e8f3d189a28fc7df89211a3221a43388f7f1e3632746278fcd1fd234246278973137636127f4cf85146217d42e48dcf12762fe45f38beb177627f44e18ef91b0e2ee43ae8bcb1e1e2fd47f48d0c98cf28c465c4fe99f7e248456b888309b63a646a08f809a73) (ReplayFast.packedGroup 6 0x55c1d789451326119c8138c85064232045ce8a41189637cc67c901111022eac30c8cb31786392c0798d7294b3316440f8c32965338042308c490a162dfc6af8c65001624d482b8e7915fe2a4c4a78cd318b2088c2568d7718562ca458c8b25162e31a46dc8d5714422ee40a58111041a3a544d4903314b226cc4f94c2b895a25dc71e84fd1855334e6af893515fe2dfc285846112ee04ec669903118d2355c5dc8b19001a37ba563cb0f1326415c40f8cf8a0e72c5c6f7cdef1ac13df64a48a3b147a326c6d88d2b20963cd456a8f7d20e6302c6208e9d158e42047be904b1292326c51890731816310474e8a3d14763cd456a84191fae15242268d690c9200440d08c4b17f63b0c51e8a3b1e6a2b5420c8549146211346b481a117e228fc0858f8b17ee38dc5978be49d8730ec4db8acf0ae241946128167003e2a0a563cc87158e12b45188b13083225dc0ab8e8b20f63b0a563d07f187542067be904b1292326c51890731816310474e8a3d14763cd456a8db11a5642047be904b1292326c51890731816310474e8a3d14763cd456a84191b6215242268d690c9200440d08c4b17f62b1c51e8a3b1e6a2b5420c8549146211346b481a117e23f5c51f810b1abe2fdc71b8b2f17c92b1e61d8ac708321524518844d1ad2068462b801115fe19247298bad162625dc4c98b3b1d0611840e78ca9161223cc82e86cf04123f045358449174a3afc6e48bcb1eb229b2741ce371ebe3a0a563cacf0ae230948328167003e2a0a840cc87210228c420c81571de22b3c5638ec2a10330ec8408acf1fda3d7c6565081895a2c4c4bb8b3b1c0e39846174ec3a0f238da563c977095a2c4c7038e61168230ba741cb3b162625dc4a188b520f629ac7418e851a62374c5638ee510ee3b0a5f2cb1312ee41ec03a8e851d1636845638ba917722f946a64a6b94d63ad283fc977041222d47f94b71839e2da45b88efc9de3055c0858ef0a0f701d445a8e14a0e7252464d8fa11816310283cc68320353fb60e78fec9efb412c4a48c9b147a28ec79a8ad51a5a33944908c671efa41e4605907320fa26e44dd907b159d41ce4a48c9b20f2302c6208d2d19ca24846338f7d209636c4695897720e639d44dc89bb159e30ec83f815716fa28f451d8f3515aa15c41d78a3f204619441908bfb189624d48328eb3029238d283fcc87116a3fca83ec6871ce941ee6248c3a9857250c170878318563b2a83cc94919363e846058c40a0ef25dc8288e3d160e12b45ae8b091b7130ce4bb8c32a0eb275c6c550739d3a3e842d88e36a0df25dc8375067889a419a838c917108638ca837c2231b0941b609d90110642402a5eecb3d161e07ac4db8f4917722f72835cf351a913c4e5d08b3b1f5533ee71f8cfa995b2c4c4de8977163625142568ff31d1621f476e8e1a9de308142b88b7d1de1311e59e8b0f1bd6253c4a389b7188e36846e98bb900fe2e644f98fc5195a3c4a834cf3515a9419e6b4905580222fb45fd8c2502ce4152827cb0f12ee413a623cb41107e39846174ded9bda29d46234a9395262a3c03e506595262a3c1ce4ee5967a26dc75c50638ae208143868a310bea301c60090630c9230941178ce69c4325dc58d89451996388470f8e051dca09d44da4ced96fa33b2831cbfb002241863868d68a0bf1c346e64c33895a30cc745804ea0bb04ec3958d629ceb2c4c4bc8e751b0a240471e86f71c7d39d65898979035224bc73a4e699cd202446c38bcb1fd5415e4dc8977128a186433389011afe398482b8e3d164a359a82bce6112ee2c6c13a90571ccd416e6ae8d5699f325dc4a18dc71b0a03cc4978ecb1c8a38124d2c2f309ba332a4cec4d5168e26ec4ce8dc709ae26948298cf8a0b32d046175057964630ba82ac01f1bf133b6687800b126a32446768c17003e39ca829c11b056a35fc4da505192ee003458b8e3c9d0f013c7438d8aa09f12b4585504d935208324d1cdbd1b82156c63f4f5593722d04587897709aa3d545a086671cc2359a7aacdc71eaa268c58585751ba5412e4a48c9b2019412613a8e3c94b3386c6988c2e9807073c2308051075e2e0c7f68571180629641908c4b1b922af42aa50478ce225e470687951b0941164b98223133932965bc8ca49e532dfc67549eb93d63ca2652c5ff18d12f465e889eb1949289651288809ca324ec5f386491ca229be6e08a6f1b79410e58789770b62380c37b8e0c9eab26e47aa504198960c8281fc10b16fa33aa81ecb7d182d40ee6ef8cdb1d6540e67368090a06f2a641ed8d6aa06b2ca471e4ca1949e294c5c48a9f1c613bfe50c8efe9cef294464890231ced2b1e6d0886d1ba527ce4f98ca1158d40ce7c386b51cc201240988d909abb2c5c6ae503188c2357c66c8d62982717ac1b78c5d205e28fc6314f359e6a2544609502f9312335c6268cb10a7e318468c8ad89d2f40b44c48a3f18c5311e4e48c46994312244f889ed19422a8474b502d996240ae6268eeea05328f451d8f3515a9409e2b89022990b2df451e8a3b02ae3cd46878ad5001615c464890229abb0c646ae8def9cde01826d8cfd7147e318a77bcb89153e39f25accb590d613e26518844d0c063e246b44b5990f620fc4e689f4966f2cdc1898dd29cef29445078c911cee2d6477b502396fa408a779c39f1de53f164858fc497cb28c422685490e3a))) (q (q (ReplayFast.packedGroup 6 0x3c24490902f13722b1a6f5cb711552345c631898f0bd60dbc62e8f09124240bc4c4894918c214fc8168cb1189a40a46d88c9b1bd225dc5538c431bd6253c3b38ced16fa316467582230016190c49a8c9115fe305c5e0907113e63c5c230881b18d2358c5ae8bb920b527ce2568977161e3e0c71e89f305c20e7c6c64c33973a17ac1b78c5d16e22aa468b8c631e122484817894918c214fc6588c4d131e262481690291b62326c2858b7d1e2e2c3c6198a8318b13cfe386857120aa372a68bcb711a2e34ac6f481c5142e305429f8f3f16e234ac6f4904b1292326c4a29079181e28c47028c3b168e014450b8c151e6a2b541d78fd712ee2c6c4c98d1715522ef45b88d2b1bd2412c4a48c9b128a41e46078a311c0a30ec50b8c151e6a2b541d78fd7128e264c4fc8aa720ce2c3c5cd8b471fae26dc6058c411f423d7c4bb8b1b128a273471089e30b123b8a833cb29040a15c48338c87209e41fc7054bbd9e4a11840e78683180632a46e58b290c9226dc6258dc9177a17744548abd1a9a333403e888113522e7c7a288030242391472590511a663b2458484d702f635d279fcd491e6a3cfc64d895b1962313279fc9031a4a3cfc4c28adb1bc141f65ce88831e9141e66958de91292381461d89bb1a5a33944908ded1f42375c6204e0596e234ac6f4904b1292326c50b8c151e6a2b541d78fd712ee251c4a289931c0a2dc46958de92096252464d8a17182a3cd456a907920fa37a450b8c151e6a2b541d789770b6239d44dc8b291efa321c45a8ff2a0fb3c946248b29137241f283ccd2b1bd234b467289211f42375c6204e05981e28c40858a251b961a0c2a48f25190e2c3c2568e8b1c0a41ec7264a25821601441d786490342312c5f88d0b15722adc5128dc895072a6409184e1182e30c41528feb156e35aa6f6c3971ce92ca66058ace9d2f09246ef4c138ae2419a7bec57108fa409c5be832117f6312c49a8881156e3aca5b8cb711efa37a46958c131e1224827beca3b147a2dc46a48f351a5a33944908c6715b2326c8064ad395a631a25b8cb710bd60dbc62e894918c214fc7be8de91a563a5c4a28b29181e28c451f8c631962313451e8a3b1e6a2b5477d8989188636c46968ce5124225dc6f68b710bd60dbc62e894918c214fc7be8de91a563a5c4a28b29181e28f451d8f3515aa28fc6318cb11df636c45418c65075e1524518844d1ad206845f88649189626dc678810b02ae3ac4549814915b937b662c8ded135e28c41d7853f196231344c489b719e2055c83c84ad138e27044bb8b0f1cde19641da846ea0f341e47004ded98ca3fb47008f831bda418a541c3af0a9228c42268d6900222fec3248c4b034215c4612906502ce007c5414b718bd60dbc62e894918c214fc7be8de91a563a5c4a28b29181e28c451e8a3b1e6a2b541d78a3f18c632c46268efb1312310c6f58db11a5a3394490897716e217ac1b78c5d1292318429f8f7d1bd234ac74b89451652303c5188a3d14763cd456a83af147e318c6588c4d138226244e28d2d19ca24844bb90730bd60dbc62e894918c214fc7be8de91a563a5c4a28b29181e28f451d8f3515aa0ebc2a48a31089a35a40088c7d0c9224ec51f8c6319623bec6d88c4320422c3c0d08bf10c92312c1d78efb12ee28fc0ab8ef117ee2a4c6328b6b16da2cbc70381a1175200346ab8e510b5a2ab2703ce071cc230ba810ccf1204204fc4bb8bdd1bda311a810d02118c941ce7008ca917721fd46ab800d20e52dc662c8b71095a3bec4bb8b0f1f06381c6f68e6120c631945a08c2e96e3380423081cf0d0632a45b88fed1b962ee4632893b002206846ae8aff17e2355c6af8b5d029604446788c691d2a2d9c803894f076a3be4819886913e5311e4bb8bdd188d330e0ab8cc316fe36a2840c6671cc230ba594c5eb06de31744a48c610a7e28fc7be8de91a56318c6588c4d147a28ec74b8f3515aa3bec4e389c11312270c6d88d2d19ca24844bb8945165226bc4dc89bb18ca33c46248e01161e42040ab8b7d147a28ec79a8ad50ae20ebc695836f08ce409c642832117f62e745208c4b12b2404449a888117561c746598eb310662f0c74a8bcb1ae6243c6d18e93050142067618c58965328fc7be8de91a56318c77d85eb06de31744a48c610a7e32c46968ce5124228f451d8e971e6a2b546268db1165233c48408c650ae22d1c1d7898913262964700846110362e0c8058321192225643b18bab192628fc7be8de91a56318c6968ce5124217ac1b78c5d1292318429f8e971df632c451e8a3b1e6a2b546268db1165233c48408c650ae2264c4c48a591c02402c61882a508c227044e1897720da32cc079846b1cd237ba649cc59044612b46498b191e9e36dc5ce8bb91d0e41ba761c223095a39bc32c846e992712b411183af08c215c440d900b064225645d58977209239bc6c2836b173a362c5dc8c929ccf2e44752504992ee2c6c4a2904894b32d1c4bb8b1b128a2c3c52c90498c32199c4808d7f2092399a840c97720ae37be419846b1b092966587854d19f12ca651e8a3b1e6a2b541d785eb06de31744a48c610a7e28fc6f48d2b18c632c46268efb138226244e28c431bd625dc58d899302ae2ca42f5836f18ba2524630853f147e37a46958c6319623bec4e389c3161e2b1c6328a59147a28ec79a8ad50ae2) (ReplayFast.packedGroup 6 0x3d7c5ac88831b412ac62e481570216298451f8dcf0c9224ec0d08c4b1c622fc42aa8d0b156e2ac471a4fdb979635627d8ca4f14a6347454c8fb09dff2abc6674a1596e2284c5798a5114a6283c2f5836f142a26544e189c715e23c547918de91e3a19c436f8eff12e63f6c4af8a0d137637ba7edceff12e626547918f1d0ce2284c7ed8af70a7e32c46268f171dfe26547918f1d10d23bec4e089c302ae3e0c4dc8c6516fa39dc40f800b1d662f2c4198d869f072bdc29f8cb1189a3c5c77f8973132a3c8c78e8671103e20cc6c24a1596e228545078ad515e628647c19077189a1c3c4908a3f1326318c6958de91936319c6928abf204619a46e38dd31b8e2dc45798a3f18c634ac6f48c9b142a283c56a8a1920ee3134387892118ce2afc4b98a5114a62dfc7ca899316e22bcc51f8c631a5637a464d90230c32349472689011b8e28545078ad5143241dc626870f1242319c55f8973160e1a1c7e04b0795d229e433889cd193a2dfc5308a3f18c629545278a5114a62c1c5ae81571abe002c3218e7916e61a445c98249199d3e567ca89b91e5e35ec6058c409af73e840ab8d5f0016324473c8ead041a3d5c5ca82230d0e35ea7cacb71147e318c5288a5312e6055c6af800b1cf208345ca856b1f2a35da6e9cc3b1ba626ec4b98d2515d229e452a8a4f0ce218643338901091239247308e63139a393464e83971f8233345838cef16ba2e1c0888b8f1d8e3cbc69f81af0ca230c45b98005171227d46d24dd392e626ec6f7495f9abe055c0058e79041a1a445ca856b178632cc0798d709fb728344dd8dee9e8326e482c49f58dfe333a763cb3b1b6a37b47638eb4999b2cfc6a98ebf003a332a6f6cb351bd9371e7c18b7115e628fc6318d2b1bd2326c69290230cd228545078ad5143241dc626870f1242319c55f89731326284c6088dc716e22bcc51f8c631a5637a464d8a15141e2b5450c9077189a1c3c4908c67157e33345098c11147e2a046058c411f42055c4fa89b91e5e39dc5be8f4100163f6c75949f58b6225cc4198d849b8f30ec4dd854d1b8e349430c8667120227344fa8e4c9b8f371c4af8dd31f42375c6204dd3967a2c345ac8dd29fb702047ed5023930a403a67ccc411f4133365098c1112e6346c6058c411f4216c458688b51c2541de5b88af70a7e32c26f6c78b1d713e0e7c18de91a5628fc6314f839f062dc450a8a0f15aa284c5798a19147e326c6318de7189a1c3c4908c67157e30446f68b7f0a1625dc5288a53181631047d081571abe2c4c00589351cf22bfc1068b95149215ac83b8ccd120203cc3438d7a9bdb30ec4dd8ded1f42302c6205047937625dc5898397208d304671c8c111bc9411e8238e029f972e0c7e54f839f0637a46958a3f18c53e0e7c18b9b16e22ba453c8a15141e2b545798a191936379c626870f1242319c55f899d187633e46058c4099f33e8482185b1181633e456789cd16fa39dc64e800b1a393e0e587897716e22ba453c8f83204637a46958a3f18c5408e5ce8b71142a283c56a8af3143229445298c9b1bce31343878921148a290c6338abf19f2267461d8f2f20460c84625820c9f073d5c2568f831d16273464e8fc316e22bcc64d8c0b188241ec7d0499d968e2c3c4bb8b1b128a26ec824899d14b133e658789b916823d548408cf896e317ac1b78c5d16e22aa468b8db118c626244c78f091df62484817894918c2326c29f8de9205a32c462690291316303c20c8a3100a2413c6e485eb06de31745b88aa91a2e318c7848921205e2c3c82789891292318429f902d131e262c6078cb11df601445189029083236c464d89771dca17ac1b78c5d16e22aa468b8c631e122484817904f13122524630853f205a263c4c58c0f146232c477d9029083236c46218aa70a9211346e88f3f0c9224ec0088a2518ca31f4678813f188d3b9662c84ad1c7a048412485f51b9e19245128c4b19e222045cf85711dca31926e4cf1708c21a0c6018ca92036372c6328bb919e219246258dc911522af46598881173e26dc7a28e6109de171477c504f8bd60dbc62e8b711552345c6318f09124240bc4a48c611b62262429f902d131e262c607810b19e232c462681cf1e2e2e7477d8a312052106464d8c43154e413c62c8549089a35a4324893b002231f46238c1318c9413e587904f0aea41f26e8ca31089a37424c5cb711552345c63185eb06de31747848921205e2524630853f19623bec028898f131240b46269029075e36c44c5894f2016253c5b88aa91a2e318c2f5836f18ba3c24490902f1292318429f8cb11df601444c78989205a313481483af1b62326c6f489771382262c4e28deb18ca26e482b8ac71e2e11847948cdf19a6002c55e8c591cf2088c4408d77144230ac58c8cc2a01733c44dd8a591e2e118480589bb12ee415c6f7500b98ca15c480583211896372455e8880929f2dc45548d1718c617ac1b78c5d1e122484817894918c214fc6588efb00a2263c4c4902d189a40a41d78977131636c44a78b711552345c631898f0bd60dbc62e8f09124240bc4c4894918c214fc8168cb1189a40a477d83af1b62326c4bb89c71382142c78b8b0f158e31947be8c3318b226bc761494f99e226ec52c8f170492253c82b8c650ae24104805494f937637ba820d04111012b1e5b88aa91a2e318c2f5836f18ba)) (q (ReplayFast.packedGroup 6 0x41de59d89b7185d29e66968ad7143a3ef46a28c6518a23d8c70ec2091ddd2f566218ffb1df20b2c7de8ad7143a273465b8c9d1a2a313c6868b3b136e13f475d81291f7631341048eee9ff73be47de8b9d14623e2a82cc149199d25fe6218a47193927ae7fe8149010227aa52fcfbd15ae287403a8eee9df334b47de8b9d1a8a2b5c50e8a7f1df2273465b8c6d18e2297c6328c5119623a7c29f8e39038a25fc6f48f631ffa41647fd8d431d622bf45978b8108fa2b0c5ea8bd292ff3ef456b8a1d10f63bba4bdc97b12fe387252fcef914be29fc77c8cb718da27347de8b9d1ffa41640ab8eb094bf40ac65b8ad7143a2f440948e391d3e31347b18b3b136e30ba815cad7143a3ef409f80751ec640aa82cca311f7a2e740058d070b92373a5eaca3f14fe32dc63689cd146231c45e8832316020dbc4f488b117aa355c13d8b4f193e364a77ccad7143a3be474f8e391f7a01d479e4d159a5a35146328c511a293be67838a3f189a3ef45ce8ad714fe28c457d85c91d32373c49d81a1027e2fc462b8c4f19fa055c71a81491a152d5649b8b549e531bc46cd4c3d8b423a927bacad11ee931a629c834f1b2140965c28b8d2049257e5a2881f1efd3f8e10c8eb2941b2d3414b832f1dbd3f3e0948fcf1acd2bc64bb8f7b16562ba27d8cfb11b493c765c68a951ec1352655f8d489fff1a1c7ff4f2393be3b424cacb0f1c05314e1518acc92a31fd46464eab887632327ebcb8317693f6658b800d169e1f247ec4f158c062ed250fcdcf143e2bb2574c1811a1133962468b871b49332610285711849303e6a58c0e98df2f6c4ad8c411d393c6e63b8c6d0aa5310e1b285531392310c78d8b7118de29d461f4c6f98863c6c5b88c6f19913c1e490870f189a3c1c6968ce49887310c6958de915d2273c78a8fd69f3b3e745b8494d929a251c48189511d55329e6538a8118d9329e50e8ca716e12d6650b8c1520d53ec675284b6942b254c4c38f059e0a3bba4adccbb181632c46788c4d12b631826f3cde7139e326a5b8c5eb06de2dc450a8fb114262d6462981cf15ee14fc65889951e463c740948efb14a228c45788a0d0b92340c7f18c649f633ec45b88af3147e318c6958de91936257c50a81cf149e29445298a3118d22dfc5308a31039e293c5408a53187a32843218d5e987b30f4794800b1cfa20847c54c69987631a40948fe295e3293c5408a5114a62ac25acca1316b228344ca8f231e3a21a45078af115e63c5462e8ef915ee14fc6588efb132a293c5408a5114a6172482c8c650c06297c7c94ef998b20ed44418ef894bf297c3248c4b14f2395a5acca4f150229445298ab0a0b326547918f1d025226dc82c4c1192f22c4c7bd4b6f8bea28c4650893b0b92373a53cc0510419297e54f8b891462297c7c94fb196e22bcc51f8c631a5637a464d895f142a073c5748a4f14a2294c5188fb118d2302c6208fa112f226f453c89cd193a122469289a7136e3f8c40181211a621cd45b78a79139a32745508ca3041236d25b7cbcf13c635fc6994fb196e22ba453c8a3f18c634ac6f48af3187629844e68c9d142a28c44af81cf16fe3ec2634cf2f170634043a88d0319ee19446488a49104238c43b18b6f18d1408e54f8b891462297c68f4fb593c63ed27f1cb3b136e30ba80cc489203233bc5508fe29eaf2d4c7f8495f92be3d5c5b88af3147e318c6958de91936408c5098c111a4a28545ac9077189a1c3c4908ae914f2293461d8f831c7e2ddc5c289cd193a3cc47cd866919f221ec7af8dd7188133e60f58cf9073e32bc7db900e9c7f3e0c51f8c631a5637a45b88af3142a2d6464d8a131822257c5268c3b1eae41dc626870f12422ba471f903f10f63d7c6eb8c40a07f2dc45798a3f18c634ac6f48c9b204634947ab8f9b0cd221a406081eb142a29442fa8a99076a220c81f8d27178225945388d8b18621bdc1528fdb1b1138fe53c89cd193a284c6088489179e302c6208fa11ebe25e458685891c7e1ac44418f489e6330442448bcf203233bc60589e3169631047d08f5f12f22c342c48f309f0728fc6318d2b1bd22dc45798a1516b2326c5098c1112be293461d8a311eae408c6928ae9194219447c18b77130607ac7cd86691d362dc45798a3f18c634ac6f48c9b1426304450a8b59149a04fc61d4e9b910633e66938f4906262c3474d8cf89f0728c465086512046284c6088d2514a229c45e0898303d603047cd8669027e40fe1da88831a4e25946c8498394f2273464e8aa1142630442448ca3181631047d08f5f1a7e33bc1cf8165130529365188a4f1502294c530810b16fa293461e903f00162a6473e4a4d96fa328432181491a8530f60858a61146228fc71a8add1276190c61e8d0f104229346e7495f96b228543018b7114a23e4c0088bfb09c230927c9c44d1462405c5218d6896b328545b88a1315e6293c5408a5114a628fc6318d2b1bd2326c6088f2f16822d640948ab1187626dc6174ab18b9228c45308157156208344108c4b18792d665b88af3147e318c6958de919363cbc5098c11168228546058c411f4225e45868b5916e2284c5798a3f18c634ac6f48c9b1822302c6208ae914f2273464e8f2f168228547c98ae9021629e44e68c9d089a3e3a7c9cc3b136e3d7c7c98c2e96b33d5c5ac8a4f150229445298a310bea2ac25accc3b136e) (ReplayFast.packedGroup 6 0x3be2508cffd17a232dc68a8fe91f3a3e144dc89cd193a286c508898d1f7637847968f81185e2f4465b8afb17fe35146868d15139a3ef45ce8ad7165e2cd45a08b3b15fa3a64627874b0aca1fd45ae897f1d5e33646dc4bff97fe3ff67f489cd193a04a47dd8c4d1df12ffe5e88cb71a2a070c5a18fe91f3a3e144dc8eba97a32f444348a7f18da35147f48b0106de31747de8b9d14362ffc50889cd18e23be47d98c4d1a5a32c47b1853f038a37a462c8ffd203a3fec5bf8d5b0016190c6aa8a6913722fd45328a6700b23ee25facbf5157e32cc54c8123158634642778cdd193e266c5e98e350de2325c6028d9a94d33fa47d98ef9189a3d8c53f89cd18da31c47de8b9d1ffa40747fd8d5b0016309c580836f18ba3514658853f038a31646f48bf502463d645618cb3193e13bc7f48fb31df231347b18a7f139a31b46968ffd16020dbc62e8d45196214fc0e28c591f7a2e7450d8bff142229a47f48fb31df231347b18a7f139a31b46388fbd173a3ff440f8ffb1ab6002c613864316fe1a1c580836f18ba3514658853f038a31646f48bd110d22a640918f5919ba35646598bd31c6a0cfc3788c971586355c7f28f8694d32afc68c80751c76356c0058c271532048c5348d58980b1f246ab501d9f7a286c5ff8a1120392fd67de8b9d1702350c0058c271532048c6028bf49f0f10ec6cd4ffd94fe3ff4636501d80ea207c80e4fb39f7a286c5ff8a1108d6082480e49999fd23ef450d8bff142225cc4cc901d9a322afa6a2cfe91a8a313477c4d459a8a34547f48f9d1f0a26e41118973175a273480e9001131a32745928fbb09fa3dec33881291d9e07844b08d769a8b35146588fb3196e2f4409486711fd22b5c7c38f211a5a13f45f58f871f7a346403a8e3a97d73e144b98223137235dc75d8ecf168225845f58e989a8b32dc5e881290ce23fa47de8d4515ae28746268c651d3e3cf427e8de313322fac7c28223137235dc4b08ece9e433ef456b8a1d1d3e3cf46f18f211c713e1e65b8bd1018204a453f8c6d139a3fa4580836f1f7a2e7477c83b51a5a13f453c8f6302ae2dfc687864317ce3e1c27e83b5196e2f44060812914fe31b44e68b0106de259c7e68fee9f0f2fac68c8f8513723f347c38fee97d73ef44cb8f7b130a261c0f04ef99f7a2b5c50e8e9f1e7a378c77c4ffb9f7a2b5c74c8e3b1df31a1c7c24fe98bea3fa477c8d15136e2cec7fd8beb1c3a26dc59d8fbd173a299453189cd193a3eec0948d1f002231f46b68bc11d7538766268e1c97d740746268e1ca03b34344e68c9d09fa40747dd4ef994fe32dc6368bd1139a3fec7de8b9d1df23ea45618a311a3e24ec5fc8beb15662aaa77ccfe91df23fec4e68a7f196e31b451f89e917ae2a5c5e881291a82315c6ac8bc114f128fe4e68a7f196e31b46388bd102522f4c51f8bc114f128fe6a0824918ae376a69cca991a713be67f48ba71df13fa67fd8d451fd23fec7de8ad7143a29fc51f8ffb17a928fe6278cbb139a32dc6368cb1201a313467881c51bd23cf44cd8a3f14be3fec51f89cd14fe32dc6368c7117a221a45e28b9716020dbc7de8b9d14fa29dc5e48a311532350465c85c91d02315c6598d3b1bbe13bc64f8d51049233d45e98bb91e51297e5618a1d189a3a7c5e28b9715ae172469d8a5f067e3e2c71c4fe998ca2f547b14a3f94fe32dc6368bd1139a3ef45ce8fa915863f845eb8a311a3e2acc49d8bf91f2d3ea663886ff0d263ea2506c9e114192f566a08bf11f7a2e747838d1e9a833ef45ce81a10b923732783cfbd173a192467081571d61338653f814901022b727c1ca7918c93be66a28c651a5a38747b14ffb9ff63be41658b0106de31747de8b9d1a8a287453f8f8318ca34b468a89cd1d3e32dc5e88c6d1962030429f81c51bd231646958ce1196e2f4406085b9069e0ed47834ce195862e1c70e8f631ab6190c49a831517ce317c6708d411aae0ed442d8f2d17aa362c51f8bc108be3a540228cff1b4a1f545c58e5697ab0ed47e64e1d9f7a2b5c50e8e1ca0ef2e2c54b8f609f073be41658f831f1732dc580836f18ba3e2c62c81c515ae28748068bd1025241dc5ea8cf09f1713f465b8bd1025229e47c58a1d1d3e2b5c80680c114fe31b44e68b0106de3ef45ce83b51f9a3c1c5dc85b905e22b0c5c38bd519e207146f48d2b1aae338474a8b5d08520b1c7f44f079b2236343a484ad147d3e2e65b8c4d14622f440948fbd173a29e47c58f62947f2d6c52681e09f073be41658d0d139a32747c18fbb189a3ef456b8a1d17aa313c1048f3c9e3728fc78d4e019e0e38026ebcf071bad3bae54e8f5c9f0328fc7c04a0b947e282a621ceeb188538ee7838e3a9a5b34b46284dfb947e37ea6ffca3f1bfd37f651f8dfc9caf28fc72b4e35947e38d268ccf071a3131de51f8c769d333c1c74c4c9d993a310a631ca3f18c52c0651f8b009f073e0c27e81291d762cec6278fbd173a28c47c54f83936e2f546274a4d95ae28744c28eee96b72b5c50e89871ddd3dee4bb8f7a94f32cec4db8eba97ab3ef45ce8a311f153fee77c82cb1ff62f5453c8a3f14fe2b5c50e900d17a204a46368b0106de31744e690771ec633c462681c51bd2316479e84fd147e261c4c280c102522c041b78a7f18220ed47e681e11aae259c56186930dfe2d6c6a04967968616e476889671b21))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc2d08ea8936326c44d6899e9f1f17d40858f8e9dfb073c3418efc98f3081463c4d3b972e2f1469d4def937625cc6f74f5985d23d62799c9bb09ba3cca7ffc9711ffd41ee4bc8b0d20f53f765c18fdca00b348c8025029931e40a2773c9e71dcd2a465488a2f175d26fe4e289e5137d31b6636855297372e6c5db50778d2641da776c34f1dd92f362958bcc9a7317d469c4ce5971a3392818c50b2061404e5bc90129953106465450179462405a5f7c23f17dd3bd61a78ef4975b2eb463a4fff962a3ffa662cb791989400e5bc90029f5b0e5c7d64af996f62be27abc3d11ead2bc62ea8af093d727ac31d4ff78d263fda7ddcef90bca1bfc5538fbb152a09246ed85090fda38cc62f8cfe9f773be45c385e50dfe2a9c7dd8ddd1e3a339a67fc4f119fd377637f81cd0316377455d8cfe9f771bfc45f84f11bba30a467f4d0594a2294c6824a7f8d0e38324d5c9ab1b6d3ef651a8a371a9d2b7e4e68c771eba154c53a8ade97a312246218c8a9f972f147e54b719df22dc280ec4e116b5295e104813f1d313dde5bb8f769df33be45c48a57203a2f447de8b9d14fe3eec3a88d1f0c92312c56e85c90492014403e4fbb9f762b5a77ccfbb15ae2a6477c901d14622f445cb8b611f7a2e7450d8b830ea2347c67b893b03422fe47168e3118ae08942e48bfd1f2e08a458f8ddf15663b145ae8b05070632aa7ddcef9203a28c47de8b9d1f7606845f88f069f7717246e74cd187a2334277cc5f5203b407477c8c4d1532273464e8fbb06462f44580836f18ba3ef45ce8a7f17062f1c7df8d2b196e31b46588fb318e214fc65d81c51abe055c4f58fd118b224d41528c37193e3562695cef9189a2f445e38fbf1532273464e8fbb018234ac7de8f9d149a34347c2846b05ca3d8c6af800b062a309c6708d59178206bc7c685b91a512f1e5e88b831df231344e68c9d1f760c8c580836f18ba29fc0918bc7196e31b46588fb318e214fc65d81c514c2357c0ab89eb18b2002c49a898d186e327a5e3c12317662f445c18ef9189a273464e8fbb018234ac7de8f9d149a34347c2846b1ec629846af800b062a33844c68bc1035e3e342dc8d28993f2f040d78ac30b72327c5668bc71dea3fec57e498d984e324454c8b611bb229c411481411cf92936526898d18993fee112874b1745407680e8ffa9ed728c47b54a1d82ae28c42e4901a95af2b5c50e8fbd205638e474c8e9f04123f1a800c8b115992d6e4718fd69a5734ac7d98b5b189a3d8c5e88b0106de2d6c62689cd200232dc658853f038a37a44b48cb319c629fc6368c9d1f7a2e744f58cf30016309c7ac4969930e34646958f851f7a0b944c38d191a563e147de881f14fe2b5c5ad8c4d200232dc54c8bd119c6261c68c8d2b1f0a27346368c71193a3eec36f867112da25ac4b48e99170635dc4dd8f6319ba055c4f58bd320762f0c3788d709f7f2f445c18fbe99c7048c580836f18ba2d6c6268cb10a7e071462c8b0106de2d6c62689cd200232dc658853f038a37a41748cb315322f447de8b9d14fe31b464e8d2b1f663d8c4f58cf30016309c3218bb31f76153c67189f71fc238d45618249035e3762671cbd11f7a2e7453f8b5b189a400465b8c6d139a32746958fb31ec627ac679864318e23eec19186df12da25ac6718bd717a63fdc3788ac31ae20d3c2dc8c9f14062b32695c5f516020dbc5ad8c4d196214fc0e28c5d1a5631645e8860317a237842708cc09bc32b5c4c38bd116fa2e0c8158e989a572d6c62689cd200232dc6958bd114fe31b47de8b9d14622a646f08a9914622f445ad8c4d139a400465b8a7f18da3ef45ce8bcb14ca2d6c62689cd14fe400465b8c6d193e31c2532cac3035e35641528bed0b92373a6f0cde1158606bc7d48d59054a2fb42e48dce9a572f445ad8c4d139a2b5c658853f038a37a46958c9d1f7603044c38b0106de31747de8b9d14ca299c6aa8e9917061d44518895d15da3164324801117e62bfc5fd8daf1ac63f5c5ae82c7149629245e08d571d2a37540b08cb303f2216c0db8d829aab40ac5e88fbd173a29fc5ad8c4d200232dc63689cd193a27ac679800b1aaa309c6838b0106de3174658853f038a3e4462c8b7d1bd231c47dd83230dbe25b44b585c91f92373c6598a5d036e35646ef8cdd178206bc5e18bd3158635c41cf89ff140a2b324aecbd11f7a2e744ae4de196b631344e68c9d1f760c8c5dc9001069e2b3465b8a7f18da31c41518bd31fc2338a5e8cbd1196e378462690011a8a2f4465b89cd17fe3fa44bf8fb3189d35165e88cb7139a32745ff8de1189a3e346a28d0d133217947f48de1189a3ff45e88cb71a2a3e747c289b9142237b457e8f8117a232dc7f48de1189a2bec7ce8f851f7a2b5c5ba8b7912c13e067c08bc115f635146868fbd173a2b5c74c854d1532048c1738c4f1ab2336c75749999ffa2f4465b8d151fd23e747c289b913323ae45978fe91bc231347fe8bd1196e34547ce8f85137228446f68afd13323d1462785651f022f046a28d0d1f7a2e745328a631d5e002c63981231b593e367878cb118c63e324b0cc4f0a9a3a624cccf81178237846268a1117a2273464e8fbb0ce232dc68a8fe91f3a3e144dc8d451a1a26645328a6312c235dc5d98a9915493e066f08c4d14222f447fe8cb71a2a3fa47ce8f85137218e47674de19fd2) (q (ReplayFast.packedGroup 6 0x273c70a836f18ba318429f8cb11882319460584fd18b2326a7b5cef91596273c70a836f18ba318429f8cb1194e2f6c8258e9d18b213f46324efd85da0b9c2308a31039e1a0c77e8f6a994b0b9c6528b652025333e4d28cce9dfb3bf43248b651ea1333e59d8eba9f773be46728acb139a273c70a836f18ba318429f8cb1193a329c71b8c030bca3eec83b8cce9dff048c54c8acb139a32745d38c271ad635647bc82491dfe267a629c07f18a530665b18c1896e72a647228cda987b2a745c68c3c99b709247b48cdb1bb130663218c19146628dc5b95037824640da5cccef91ee2190c6af497d953a2b447504f939df23dc449d8f9293b30e5c6664957803e3de2735c2f91ef12afe51e8abf15a9397677c8a3d147639724fac69313e939164e68c9d01024162782cacb194e1a1c61a49bd8912273464e8ce519de0be43bf8bc11df224bc4de8acb194e273c70a836f18ba318429f8cb1189a3a7c6f189b11e0a3be470a836f18ba2b2c4e68c9d194e273c2568c591936412c5948c0f1f1e3912782c9031eae3d2c7828c59200a2d0c3a486391da239ac1b585b91b21391661d8e47934a29e24decef904ea16cc70a836f18ba2b2c65389cf136226f458d84ad18b2326c6058b29188226e45a18d671c8e30d24decef91596329c4e78e1506de3174630853f196231344d889031dba3c144de89a713722d0c7398ecc9c8f26f47394e15974e3852746cb1304123e8a73ac5b11ce938565658c431e35410e74e8c3517b638dc8218c0e9ce7200c0908d7f1a652a2674f8e3920d53d2e4c28ccc97b3273464e4a199df23dc42a4905e95df2bbc4e48a0a941f283c50c8abf17b13d5e77c89cf193640345ac4f799ef22dc24f7c9ef13f2387e6678c9c9cc3251c4a289f104e608247044f83934a1d447c14f0598ca3a7451e8a3b17b641a2666ceef1a6328f451d90689c531bdc4978d86985327bc4f48aa317ad3b76777906a9c373b7470d49a5825227346218803134a30a409489cd193a38a462189cf136234c439a8489100633347828c291c5234c439a8e611c3e2cbc5928f571df204a456589cd193a27e4667869317162a7c5d38ca71e960e642a78ff71db6142425b8ea71bb2369c5448e729e9726b409489cd193a27e46678693171634c43848d5920ee14245dc8ee117763d2c70a8f349eaf3af420b8f3512f23d5a70fcef902522e9c56589cd193a38a44fc8ccf0d262e2c7828c29153e310c78d836f18ba273c630853f1962387c6538d310e121cd4760841714123cd483d88b5180636646c38bb917663d82666ccef167e33347468ec1135a26ec20b84eb14123cd44c287091c8e391483d88b51c2a36646c38b130c4e13bc4ab89d912fa2e641fa49d993b225ac5ca86bc93b327644eb8d7c9d1b30a409489cd1c523a344038d310e6a310c7308803167e333476089ad082e281c79a8d3d116a3842570ccb1054a14246188ae1188231947bb8c1c9eaf22d47084f05985204a44e68c9d1c52310c74688071a621cd42448e6110062f04672901919de2cfc6668ec1135a105c5038f351a7a22d47084c2984e6082479a4ce596e22e9c5658c6d091a272461f4f359df204a45658c43174e3c6c1b78c5d139e318429f8cb1189a26c4401894d1c9938a609489cd1886200c6658c9d091238a409489cd1886200c4d28ef902522b2c4e68c431006332c79a8de919ca30a45dc8f05174e3c6c1b78c5d139e318429f8cb1189a329c69887091cd63d5c6ab851118b20ed42f08d8904123d32714ccef169638a2614c129174e2b2c6218f1b06de273464e8e6b0222355c5648f5699cb3be40948acb18862e9c78d836f18ba273c630853f19623be40948acb194e387c7828c03139a32746518ba719ca2a6437f81af0492376415285090fda30c462f8f671b4a2e347194ce582522b2c7828e1f194e319474e8e3716e204a456589cd193a328c5d38c6d15321bfc1248ce5139230fa672c48d19ca30a46ec4c03970e2e1471b8c651d393cd677c81291596273462188031996278c69889b11dba3c1464e8ca31c3e329c5a38a17182a273c64d900d1e4a2ca45ac8f35163625dc56a8e1b1376300c6074f059e0a04a44e68c431006332c6988bd1161a16244bc8e1497a33be40948acb18862e9c78d836f18ba329c4e78c610a7e32c46268bd1025226c46218bb7100525365658ca717a13c1677c812913622b2c6218ba71e360dbc62e8ca71d1a1f0c43d8e0b12aa3c144a64bb793263932714c9e30252273464e8e6b159217847144e1f8252387c4d8cef91596310c5d38f1b06de31746538a151a95387e0948ba71c3d41ae51e8a3b20d52e9e4e68c9d15462a9c6674e1f9df204a456589b71a623b740908b47134e387c6998979139e310c78d836f18ba318429f8cb1189a2cec0948acb139a32746538c43174e2b244d88bd19dde253270fcef9167626dc0948acb139a329c698873518863a3440189e31c3e2f446a9836f18ba273c630853f1962313413982091dde25347264f7998da3de24f2caa1194632725d7c0751f4528be4f68fe115963c6a4f3c9c1138e11ba4c7c9ed13e23e7a4b8cbb90f92288c1348c8ca0c315248304bf9952e05246ac4e2b9c562fe4548872693471f7c13289a2978b270c4e08d9a9e1f2b0c7878f1a94f72dc453d8a73187e282c5778c6c933f) (ReplayFast.packedGroup 6 0x3b2c191886915ea0dbc62e8d891b4610ec5028d57159a2f041a78d8318b1364e1918869116a3e8c6cc8b2b164a28146c94ab5939a329c5618c411f4237946f18acb1d963ebc5eb8be3141e3aa45678c7115422f4c55a8a9910d22bd41b78c5d14262bcc45a86871efe20cc7d68e391b12361c61d85b90de23f2c6f44ab5939a329c6208ac3156a27346538c7115962b0c7f08bd715422f4c6208de51bc63b2c1918869149e2a045288a5316fa3e840ab8ab1116a3a3c5078bc10d0e20cc67f8fa29d1f2a645308a53149e329c4f58eb30016309c7478e7c956b2b3c6f28de3149e2a045288a5315622ad27bfc687194e2b2c0f58b45161a3dfa7f8c2a315992f8e4e68a31194224ec2fa8de5194e2b0c56581eb14263e842e48dcf173a073c71c8b45161a3dfa7d7c58916963eba68fc60309c230945f18d1e956b3aa45074ecb939a329c5618c711d962a8441e8bd29d532d0c6538acb025226e46174ecb939a329c561891317ad35e626d8cd097a33bbc5e88f4ca0d332744bb8b1b128a234c2448bcf13c6414a64ec9cd1939387e4e68e1e982b25cc4198d84945b28b4515820c942f285c60a904b20d13f2e6598fcb18b137060318dc0993330c41ec8db29d23018c7524d35970e04446d24ad59a6a2b524fec9fd1935346e7598a451a85400674e8bdb1a6132a62d68b1497bf08645ef4efd847e350a542ca8518312fbe2268bee9f3f02040a48f9e9e1f28f451d894a9c6328b45148e3097b327245778a75139a3c3c5ec506388fa3ac2816c53f205a303a83dc77f1ab128e651c8a331b7d27b669c8c0e94172724577494392863a745ed906a9a93240c51e8a3b1a913e965778bd914ea27344c78f1b15be3e946384aef939a2bbc5058c9d1ef227b44f88aa3154e3e7a6b7c62b15de273464e8f7915462a9c4e4898f1415264e78e8cc897772b2c6538e9d17b641ac5dd8993181e35bc4e68c9d1f1e28c42fa8fa1116a2c4c69883af12ee27944e78e1506de31746308ba709122c2c74588071c2641ec5ce82091c6e418c6e7895b19e23bf4654893b159e30e45dc8ff719de20f40e190009adf28c42fa8a99174e2b2c6368ba9065e2dc45c889bd1ade3a94363830f0a121c9c7ad8a9093273e8445a8acb194e3a745ed906b1626264c4bb8943139a279464e84891e0a20cc7098d651a363a440488c9919ca33bc41e8d870de23b2c6bc4c99962625dc45a8e1319322e4c6b2809115323a4468d883312ee250c56589cd13ca2e9c6368b0b1af22ea41978ecb16e21bc47548e2917963b5a64ccd1b162625dc70a836f174e2b2c63689cf1bde2c2c006832f1932355c5b88de91a2230ea5ddcacb194e3a745ed906b12ee27344f28a99174e2eec55a8ab30a9e0b3c2d68fa116263fc45658ca71d3a2f6c8358b131a620ebc4bb8e1506de31744e68c9d139e12247c78c571596329c74e8bdb20d62c4c4bb8e1506de15243418c991c6e3a2c83d4c57980234ec0d08d7d19ca315c6778f59143620f462c8c871876355c65982090f9213bc67d4ff1981e3c147098ff1162625dc70a836f1afa32645854ff19ab214247528f7898370e646ac4e258876355a713c5e113c62d245878977163625344d88c431c4e389460d8ff11d0a30fc6cf8e110952382255dc9cf1c2a0dbc62e8c6117062df455d4f1d974e2b2c7354b1d961e25dc2568e3c92fb018c4be4e899b2a276c6c74f1993c63c62747c1411ab1360e5c98a97024616b45fc8c271dad2cb65c88c189dcf31645678c9b181526866c489a11b353c7e4e68c9d1886279478f8e42929b273c70a836f18ba318429f8cb1189a26144a64ff19fe23b9c5964ca58c92004466a8aff19493d9e5c28f66976f2e047b44ccf936e333a720c489139a327450d89e5179e2d2c4f1834f122616e41da85e11c820b843378bb71b05286e1a78a1b100e3a3c2dc83b51d122c747228f1d120612b46c64b1d974e2b2c63683b50b7227bc1a78a1b0cde2c745b888071d1e2b742568d8c95bb2e4454f8acb194e273c70a836f18ba318429f8cb1189a3a7c6f189b112063d5c7a58de9200a1d246c1885b15ba3fe46ab4e6d87323a9a744cacb076a286c7448709089e39b473289cf1c2a0dbc62e8c610a7e32c46268ca71cb608247308edc9cb72cfc41e8e5b14123b02791cf231b1d286e1a785b9107a0a8c5664ad785f2356256ecba9137a3a9a55dccf11e492c764f08b1c9e3b38541b78c5d1596329c6378d309bbb25dc2568e3c963b2d340c08b1c99ff34f44cb8a051b0d30fe4d88c4301be01d47264ef982223ec282acef920a9285677c8a149bcf3be46f34c6f9df231ba4adcef912b541c677c9070a0c73be4831504b9df2412a624cef91891375e77c8dd69ee33be47b84f6f9df23dba4a5cef91295318677c8c609bf33be46fc4ce79df2339a719cef91c6539fe77c8e7e9be33be46f84b71987e2dc25abcef916ad2bae77c8aea9c5f3be47174c9b9df2326a61dcef91875376e5ae8f7500c61f7c6de4b15953e3b8263acc0b188230d25dbc9db15992f463418c0e9afb2e9c565877f1ef125ae3e48d92946f14247ad4dc38e6a3a2408d89cd18862cfc5668dc316960a8c6654f4790363d1a77ecb791df93fb65188fec96c7119c6124f5190de3a92733ca9f0b42399a809c123153209246b549f5939a27d464e4b659df2))) (q (q (ReplayFast.packedGroup 6 0x329c57a836f18ba31c4509895b14ae360c7898bd2981b31046f28c0c953f273454f8a4f14aa2ad46628b8b171237dc58c8ca718e22a845e98ecb15962d7c65089cd194e3b2c005823315ee14fc6588acb11a629446208c0b1abe400c6788c1d1e1613ac5998ec11d6e082423589b71a32283c6328a310b92340a650cde51f42378c7d18687141e28c42e48ca1127617d46e74a9f939a329c6628ab517162a7c2d68fa91dad331676587df04ca002c1198763156a2a046fd8cc5139a329c5408dfb17ae2bd41b78af31ea62ebc4fe8c40975f27346538a811bf62f5c7a9800b175e37946bc8fa0998b33145c78dbf181a37946208af9175e4052662c9cd194e2f5c5408dfb001608cc5658af506de2be45d78cc51bd2355c7da8b53179631047d0805112f2265c54c82491a0a1e1c6688c44981b329c5658a13181a3f5471c4dbf96ba36e41638c7f1b7e116c6dd4cc5939a329c5798c9b18762b6c6058c391e1631045998cc504123e824fecc0b16a627f26bccab5194e2b2c12e8af506de31745098af31faa38e42f289790412265c61d8de918b235e46ab497992f217846538acb15ea0dbc5798fdf1c1a355c5958de91eda30ea7a9c00b175e08cc57c8ab5194e2b2c5098111202a31046f28f52a02b2bd41b78c5d14263c4c52b895a9ea738e47d08fd580ea3f525a9cecb00162bd41b78c5d194e2b2c5a98fb51eda2f2c6a1895a99a3329c565825d15ea0dbc62e8cd102463162765cecb1ea629145218ab514a2294c12490151a7d3c4e4e68ca715422f5c5658af506de317457b853f183a256c5998f0b198a3db45958fa31a313d4e4e6800b1d962ebc5ce8af70a7e329c6588acb11a62bd41b78c5d1ea637946208c6512b63c2c7894f53939a3d4c765800b175e329c5508bd716922e7457a836f18ba2b2c57b8de31a4a27346538af70a7e3c2c6628b3316762efa692c95b19e231045678d251872269c59a8e2313f625ec7d08de3173a329c565812914263edc7d18e391626073c6a48669137237b2711cb9d194e2b2c4f185e11c462cac7d18fa0975f273455a8ca71eca2eda662c9cd156a329c56588d31d7e3b044dd8ba5141e3ea41248a990bea3414622cc451bbd3b2e4e68f53173a2ad457a836f18ba329c6388acb14262f4c7658b2f17022e1c5c28d8312b631046f28e39198a2c345d74cc5939a2ad47658b8115ea0dbc62e8ca7173a3d4c6388bd3165e2e146c1895b18823e826c1cca71596234c57b853f1b6a360c5dfcc1d159d3b2e6538f53156a002c5408dfb149e2e2452a8b8b1bee29147128b191d963e845ce8fa315953b2e4e68ca718e22f4c5ce8af506de317457b853f188230744ad8b331b0538962ab8eb29b0727346538acb11a63c2c2758ec09ea708cc55a8b7b14823d4a57ccab50c362be255ac9cd156a2bd41b78c5d194e360c4ad8ac3167e38945ce8acb11a63b2c7608ba514a2294c5df8e79148608325dfc9cd156a2bdc29f8ca71d962b0c57a836f18ba360c4ad8b3f1c4a2e7456588d31d8231c47f08bd715422f4c2758c1d177e2e9452a8a5101ee08cc6628a411b8a353c5bb8fab17c5360e65389eb1c4a360c4e68ca715962b0c7f08bd7153238945ce8af3156a302c64d8de915ea0dbc62e8a13177201fc2dc87c918b2355c64b8b931d322c647d14d83821627346538c7115962b0c7f08bd715422f4c7128b9d1d96360c6c988331a32283a54bcb751fc538964e68ca7156a2bd41b78c5d1c4a256c4f58c7115962b0c7f08bd715422f4c54b8af31816326c6f48ecb06462bdc29f8ee11a862dac5c98b2f16ea355c60e88b112d52e4e5c48a4f14a62e4c2d68ed91db6397c7388c9511ce29ba4b5cb4f12d53b864e68a53194e2b2c5618fe117ae2a5c5278b89001639f4613864313d631c45508bd315e62ad46058c9b1bd23b2c1918af506de0d7c0a08ee117f22e4c5e08d570f923fc2712c9cd1c4a329c5658ac31fc22f5c509820908d604fc7d08e991a3e27346538ac315e62ad46058c9b15ee14fc6588af506de31745278a5320463e0c165834f18b1347e68c8a0e9c4b27346538acb15863f845eb8a9717122bcc55a8c0b193637a47658af70a7e32c44698af506de31745098a4f14a2294c7128bb900fe16e43e48c591aae2e4c2d68c971c7238ec6f28d1f139a284c71c8de502462a5c55a8ecb194e2b0c57b853f19622b2c4698af506de3174610895b13d631ec7548c649a3f283c5188d1f1cfa319476b8f1313d6256a610cb3f13763afa64bc9cd04d216b45c98ca718e22a845e98b89156a3b2c56588d315ea0dbc62e8af70a7e29545278c9716ba27ac610895b165e2de476084eb183938964e68ca7158638945a28acb1d9631c47f08bd715422f4c6c98d19156a234c57a836f18ba2dbc4e68ca715963b2c6388ac31fc22f5c5508bd31b2634645278a8114a2294c6c188331562283a5b7c95b1d7e26ec5b78a0e9c4b27346538acb15863b2c6388fe117ae2a845e98d931a323e844348a9717122bcc55a8c0b193637a457b853f1962313457a836f18ba293c5298e011c4a27347658ca715862b2c4698af70a7e293c5298b3f1d7e3eac4dd8a0f0ea2408a712c95b13d6356c00586431cfa28c41af8a0f1dc220cc5c98e251b11360e4e68ca713d631c45658ac31fc22f5c5508bd315e62ad46058c9b1bd2) (ReplayFast.packedGroup 6 0x278c72149a59eaa409c4818bed134a2c945898c9d20a63dac7228d5a9ed73d945d08e1506de31747b58e1506de31744dc9057199e316427e90451e6a3aea667c9cf1936302c6208fa09ed7303c6378f6b199d32767b289031626273c70a836f18ba318429f8cb1189a3d324d2cf651eaa409c4818cbd17da273c70a836f18ba318429f8cb1189a3a7c4d28e451ab638e464e8e1506de31744e78d1d1936316425684fd1bba04841708ece9a3b3c945bf8d1c934b3d9448189a512ee273c70a836f18ba318461d8cf118de316479284ad09fa38f409082e120a63b3a6adccbd0a16356a767cc0f044626e46c089df1d9d414e2fa868320a53d567aa8ba7159627447bc4f559862409c4818b0f139e38541b78c5d18c212247aa903d1eca240c4e78e1506de3174630853f196212245ed904b18de3a7462c89a518822c74632866f1e3a3ce47bb8cef203230741a78ef2a07b40f44ce8c3b12b633c462c8c41163a283c09086b116163d045948c171e722cbc677839f1b4140f67aa90271206273c70a836f18ba303c81e8c311e3a332281ed03d134a2ca464d907518b140f670a836f18ba273c61d8c5920eb0ed483a4f559eca409c4818c311c2a0dbc62e89cf1eaa2e9c5658c6d16e2240c4e78e1506de3174630853f196212246208c0b193631642568b1d02420b8481e8bc105f233946328cef16820e7c791503d920638541b78c5d139e31046058c9b18b22c741708121095a318429f8cb1207a31945b28b4111063c8a7aace9d17b632746078a0f161640f4419907518b2326c5948f551e8141d62568b1d11060b8483a8d8c96172e9c5658c6d16e22c3c4bb8e1506de31744e7848905f233944de8cef161638f45a2857502423d045948da119360e7c62c4c9d9f1e3272813cf6518622a644e78e1506de3174630853f19622e9c5658c6d1afa048c8138bdb1d3a310477f8b6318ca26944ad8e451ab214245b98f650246273c70a836f18ba318429f8cb1204e2f6c74e8d7d153231046188b6318ca26944ad8e451ab2073472c8ba713a2339c1ed890b1dd12dce5b885a11a223a946fd8b6d16e526964d28a50a0c328c4830502797da409c0918c0f14624182829ca310e1a35a2813cf65204e048c6be89031862273c70a836f18ba318429f8cb10912414c739890320ae284a739c9031372415c4bb8b1b1362361449784d71ce630bc5918b251d15414e829895b168e26744dd903516c6319474e8fbb19de4064610906913ca2eec4f750359eca240c4ce89cf1c2a0dbc62e8c610a7e32c462683971e9a30d470dcae518c9284e70a836f18ba3c146f78a129d173a2c70d4e7389ae24bc4bb8b1b1362048481a8e72a04f048c6be8903197a2a647228d59184e409c82b89b91a8626e482b8489165e2e0467781c31d763f9c5ce8c149fcf002c0948c431fce04a424481211006328c66590630b763c646774d439a862e7460a50279eca273c6188e45120632f470a836f18ba318429f8cb10912409c6328e9d1abe055c71b8eb3165e2e045dd8cef179e244c03f8b4b1c4d3d564dc8f551cea3cd268ece451a3a29147594ee9875e055c4405053959e2d8e2b88b62959325dc4a689b118862b24829887d09ae3ba45898d651c2202447318e189dd33ba472685a9082e361c81c8ebca0a72b245a38977163626c48298ebd1d7e105c5928e0b116a383c7098d7f13693ba608d80ed1c33361c5048ebc9c1725dc58d894d1362310c7268e0b1dd2386277fcd7d1dfd3f9e0058fe713f241627f3c1571d6140067b290009d6b12247208cee94a727245774f698b763da2528cb3b136e30ba53cc63909fa3b42507cf650b6230d2804cb1712de4022797ca471ab53bf65bf8efc942f3d9450b4d3f9eca3cb476e49d99eca27646104af39eca3972509c95b1881372e5148a2b1b952bd67b28a8d153639fa50ecf6517321a0c50e4ca795462a9c5e98bce95ef0b3c58a4ab598c214fa5ebcaa117ad2a7e54c85f51ab13bde62c8c9a9ecb3d9477b8a9f184e324455a8af70a7e329c6588acb0ce22bd41b78a1315e63ea469f8f2f1532329c55a8fa91eca2a7c6138acb0252283c5d98d59178229e2507cef7141e329c7b289b7159619c44b98a51172a35da528cf65167626dc6538a9f1cf22b2c4698a5114a608345d2846b1d69283e5078f65136e3f9c68c4f2f98ca3cbc6f28c9b1eb2378c6f48a0f196626ec4b98f3b01e636127b2cef71eca2a7c6138c91156a329c565867115ea0dbc62e8af715e6256c61d8cf1188237a456d8a0f12e63ea469f8f59159e32cc4dc80f31f421a1c6c24ef794622a7c6138ab5194e31c477b8bd713d22f4c5278a5b1f5217d474b4a4f94622a7c5278a53153239f27cfcf9f1939263e4c78c9c93cb27344f24fa9939a3ea280cd0191939416682c8c9c92ff27344bf4f0b939a3c2a7d3cfa71939347668e8c9c95932b2464e4a47948e32725ebc9cd17ad32be6578c9c979f2f3c64e4c71939a31c2651cca31939332e4e68cca9c8727347214f0d9e1a3272677ccef19392b0e4e68ac29def2a7c5278a531ded3d967b28a9f1cf229445298a45148608327b2c9cd156a329c7b28b811a86190c5308a9f184e293c5408a53153239f41af81411fea33f471a4fe7939a329c56588d31e1608247f34a9f956a2a7c5978b81170e2dec5c28c0d139a)) (q (ReplayFast.packedGroup 6 0x36366728d8c9b1733946c54d89936236226c3c9b11b0d36166db8d849b0333946c04a9b95362bd2814cca320512bd64e48aee965b002c57a8b2c9bff2a3c1248dfe9be7118440d8df29b83007c6e08c17055e2db47524dc188ce289a63fcc7f1b8132fe4a68b27164a32fa825c62b1879326e6788b289bcf250c5a7840b069e3652823d047204d37a66f48c3a95a72db45694e25994e38946364c3b9876379c4a48c9b204e3d947468c0b188230d25d8ce15176130ee6f38949209630ea80dc6832035412e8258de7142e2f860858a310e1a17d45f085f516d22d9c20c8a310216373c324893b034228948038bf102ae395c0a48eb097c3373c5f08bf6a0973d946f3904b181e410c5ac8949193631d2806cad71ef1410e7b28b9d1bce412c60789491936410c61d8397186a302c62050439bce252464d8a17208640347b28de72096252464d8a172086055c6db902716fe343c0058e79181e26e44b78b1b15422c8c5928b351c0630e4497827505da35dc70b8b9520992a864fa8d67181d40366248b2896b3409c4b78b131c1a1bdc70150439eca409c6f389491936302c62090429bcf379c6268b591eca3a7c8068de315b2326a722cf65170e2e146968f4c9d472b0c7518ac313ee39147d34ea3995e2a8c6364ca39eca26247774c898efe2a642d08ea50a1231741b789d1024632244d88ca315821dfc793830f15321684752850901621b1c4cf87df1d4631741b7812317962a844fb869315662f642778d6b1786322c7b2812305463d6c6b58a9115822f0c39386f1145235cc5dc87c912e2323451c894a9ae7250c4d88ca309de2b346cd89d710aa35ca645cbd31916270c4e38bc51ae62ee45d58dac99133e9455b8d6a9f8b250c2dc834f1599289e6128a271ad92eb629f8cb113e13d3e17c82a5186215c46124c2d92862b346d58bb9166230b24f8cf65186a31346328eef181e27c44e88a0a93e3301c577506f94ea294a673c94d204e26c45e58833120625bc4e78c211fb23f844af8ce720de27c477d8bc518822ee46058f9f19e23d8c4ad8aeb189a32340918f171e9e04ec4f38bad13c22bba837c94d204e3d944818bcb19ce3f847ec8c2114fe273c56f8ab3155e41bc4dc81491f8a3d8c61a8c4118ca302c4ad8ae519e232343288c8915d53f167b2906f1376240c53f81490d263d8c5ec8c4d12be3d32673d027128633a42dc8b2b164a27524afca35161e257a837cf651796240c53f81490d262f646108f63189a41bc4a68f6512062f2c53f8149186a1a4c5ec8c211882256c7ec8c8d181633c47a78ce6a0df3d3440f8db718293d3e48189cf095a0cbc5758aef0276048c3fa8bac99cf3d94813890314fe30d40a48bcb0d262f646108f63188225bc7e78c65075e11846734a7fa04e25bc45a8b1314fd339e5578ab31796339c610869317b1339e813894d1eca2b9419086511036302c5518903139e256c6788ce71b6e2b943288be712062d746048f4f15d62e748374ce7991a40247ec8aeb17b235bc7338fc519cd308670a846b18412e9e4e48fa49b832b446e04e45954e31b277bcc11204d3c7e5c6862b1e4d38966388bd797ae2f4a7b4c00b1ed2055c7128dfa93cf286c4f349438646409a4d8c869204d253612e902699471b7c8134a1b87da409a672c0c1204d38564699026a0d717dc81349f58252409a51ac1eb204d36de3389026946728cc51a8db69afb11348304cf399e62914759502789122a6481382a51afa27d4677906b1c2a339450d8d6b156e328a70acf65139e38541b78c5d18c214fc6588c4d1d3e378c4a689b1128635f44e78e1506de31746208c0b1e3e3bda4a1c943200a35f44e78e1506de31747228c9b1e3e3162722cf651d3a2f6c800906b1afa39145d38acb139e38541b78c5d1c82409c1528a9916523c7478f8d6b18b23de455b8c3b180e328c6078f0513762b22835cf65091235f44fa8cef1c8a2f2c70a836f18ba273c09185f520d63d942fa8123091235f44fa8cef1c8a2f2c4e78e1506de3174630853f1962313474f8de3193633c462c8eb5069e16e42568dc3120627646a4506ba01a302c6078c411e0a41ac58d8b471afa27d42568eb4968f316461d8b47167e26ec7a18ebe9afb35f47aa8e411c2a0dbc62e89cf1e3a33947734e41a04e0a9454c8e1506de31744e78e411afa3d546728c5919363d5c60585f51882377c5dd82491c3d3d5e7b289cf1eae326c8258c0b181e310482b4ce599ca2e9c5658c6d1d6a06044de8b709eab409c1528a99174e2b2c6ac8dd90a9e092470f8f7917223b6282bc9b91e0a415a6bed027054a2a646be81231ab1415e82b8c149c833d9424489f519de391470a836f18ba273c78f8e41091227d467781c31c8d390661d8c6f18b241ac2568e409e3f409c1528a99174e2b2c6be90131c3e3de455785a11d413d0e2248f4315923c7a7a1c449023626c47a150279eca39747b28c31139e38541b78c5d18c214fc6588c4d1d3e409c7aa89a51e4a3d944e78e1506de317463089a5204e2fb461890531886273c70a836f18ba318429f8cb11c35310e74e8bdb181e310c78e8b83182d310e5948c9b18b2310c6788e451ab53c9671b8f251c723a7464d8c6518b2264c78e8c17181e2aec621c90312ee2c6c4d88c43168e40d44dd906f0c32199c48090491afe398c5928d331aa6) (ReplayFast.packedGroup 6 0x3bec8378a2f15be3d740a88be71b7936e66dc8b9d1f4630d26edcb5d172216b47ba8ddb04ca1f7c0a58c7e9b7b2e442d680631b793be662e836f1df63d7454a8e9d17b6303c800890312ee31dc8378f1b1ace3f3c7968b431752323477c8ea29e3f40044818ef71f413be65688b871f52123477c4a19959e31741b78a1915e937363fa8e039fb2323250cca1920022e744818c351ba32c4c7d14a199d3a2f6c8008fa11432341c6e88e03181d37462a484191ba128667d08e9d17b6400450c893b1c06303c2a48419089a373250cce9d17b640045678fa11c06303c3b18549089a28640d08fa11df631741b78c772002240c74e8fd51e3e38dc75184611ac63f644a84e0394fe240a4bacb4d1a112e6e134812317353e263868f88a0ab37fc6ec4acfa0aa2b3a5a0ce671c65415680089031d3a2f6c7d08a7f1faa303c7f68e369f1315c45188f8916ce08142b88d7d16c224ec8039054940316846e04acf959e28045dc900112063e845898e9d168240044818fa112ea2c4c701832f1752383420c8a0108c2073c800868312063dec7968c3b0fea37446f4801106de2bfc5778ad3153a1dfc7534b419c6e2d0403a8da0959f2b3c4ad900112063a347d04e0d9f423a745ed9001120629fc6074a01a002240c7d08a011dee30ea500ca012002152420c89031f422c4c4ba8e9d1c061bdc7068b9d1ba2004457f8d371faa38da500d00112063e8474e8bdb14fe303a4fdc01d1c49379e8378f1a9eb32d0c59f8c9a95c72bd44e88c1b95de2a545b48b7d1342305466d8fa517223a8457b8c31197a14245388eb3003237625b4c9c915de2a5453d8b691a5a306c66b8c771206273c5718c65196214fc6308c1520de3d645ec85b9069e3f8c57e8b39079a2b346ca8de713f62c845988c8d15be38942d68a011db241ac69789631edd3f8e54a8a6116ea3f8c3218c19165a38d45438cda9eb327245c08f589837306c5928ce89eb32d5c7ac4c1b98362e045ec85b91d11306e60d89d115e9306e60d8f5917b216e47444f5995de2a5453d8c151ada2e3466d8fa515ee32d63b784b71b4a369c3808cb495ef2bdc7524c1b9836273c5718b6918ca32c429f8c61182a16e47f1800b184e3d64560841f18d1306e5ec8b5795de2e346b68c151fc632f475049df8432163c81d4e89895a0d3c6748b2b1d112da65b484fd095a33a45928ed113be0ed46c04b6996d23054530890316ae2cbc5a18b3517b22bf47f18c1b15e92d5e5b48c1509fa29e45ab800b1da20c0c57e8b751fc5306e54a8c169d432a541528c1b1d412da66268b691b9e2a245a08ad517b2240c7a58cd7142e3a7c6f18a611eba3d0454a8c1717ee28f26e7cc4d16d2240c7a58a171d3e378c60a8a611b9e2c9c5a18bd91e5e17545744f2f95de2a5460b8f2f1dfa2e7451e883312e626e46c24dcf982a313474f8de316d2240c7a584fd12063aec53c89b916ae28f40058efc96d313f42568ce9164a3b444ef83b51b01285e74f8b2f17022dfc5ec8ad5151230445734ad58d6a0e7c7688f2313be0fec6c84a3d947a28ec56a4c17971a3062571ce9d2002240c77b8ae29aaf20f45664b3795d614fa6b6c48d15e935be34986ff1f4930f62468c3d0a1235ba62dc0ff1eb6316c6b64b17962e2d3c6cb4f5195a23d424a6c77f15e9305683789eb029202044c78f1a9a130cbc684496b90363f5c4d0c2f915e9282e00f8a0a99cb2bbc8128bd89aa7354c7124a519206119c4a48aeb0a7e32c462689771a47240c40d8e03161e2c4c7a650378d7240da6b7ca99024635bc6ac4b579206014c6918b5693eb27d45284a7993ea29e24ecd009204d34fe69f90269c2b38544ec4f2393ea339479149b1936226824a1c94312d53c3e7b28f0e97a33d945e84faf9f5e409a7eacfd5204d36de6db8c149d13250c6728e8894333d9450c4b999eca2e6272ecf651cb92b867b28ae09e973d947a54c539286314a7c9cf651f2533367b28ccc986b3d9461a4edd9eca3b72601cf65180538a64d88e289d1b3a348134a899eca2a227dacfb5204d26564ca90269fb325347ec4af195e2409a684cd09204d2836506902696ab2d548134c119822409a7ffcfff204d41567b2905498d333946344fcf9f9e409a574cae9204d3d064fa8f40a0e33d948384f7b9ef6409a51aca35166d37be6db8dee9ddf3d947774ce999d2409a7cdcf9b204d3dc67b28f709b6b38546da4f6f9eca3dba7d5ce151f553db67b690269fc33f848134fa39f46409a7d6cfad204d3f7e7ef90269ee727d47b94fb79f6e409a77ac9431de9380e70190269e5b3cb48134edf9dbe409a799cf33204d383670690269bd3355c6f44f01929a27044e28bb902223c026a9ce151aa5335e7b28cd69bf33d946fc4e339eca38ca73fcf651cfd37c67b28df0936726cc8134b579eca2d5a61dcc59187538be7b28e2e9d3b3d9474e4e9f9eca3a7a690cf651e793d367b28f4c985f27d46174d6793ea359a4eac94313a934f64a18d3c9a2727d46894c8f9362323a768c9f51da13b364fa8ecc9d8338547604ebf9c2a3afa75ece151d793aee4fa8eba9d6f385475b4a1b943611ba835d06b1a4134be8358d2e959b250c5664dab928636aa6d1c9b11b45368651a8da09b3726c46cd4d99936236626cbc94d1b2d35864a68d609b2b250c6ca4d9199ca36426c7cce51b1d)))) (q (q (ReplayFast.packedGroup 6 0x34c42148c0914ad3d2e3438ccca0c326e46db4be795e2273c575894d20de379c7d48bd9145e2b7c0918be71faa3bbc6668c0f20c224ec7338af497cf2bc44e78aeb02463a7c6f1894d18c2379c8378fa917b228bc56f8c771c4a3c9c5598aaf15362f2c5f38f4b20aa28f41658be9191a10ec3e48c8f1b362e743788bcd15812fa61348c090fea2fa46d94be795e2273c5758123129a31848378de71f522f645178adf15662abc54d89031fb23234134899f0fbe302471c8c0f0a92316c6448af4933f267c57a4f5b9faa3b72793cab3155e2a6c7d48bd9182a2f2c5d984ef10663c9c2778af10a123d6c5ec892f09ae14241528c3110662ecc57889cf17ce31346588f630a7e2cfc5758e59129a399c6078aef169a3b7c14b8d2d203a3ddc52b8afd09d63b025f3d001125e135c5f38c3115e2273c5488e9f1bc620cc5d98e591e563bec6078e9f15e2302c4e789031fb232346908e8d1faa33c471c8c0915d52a466308c3b0a7e25347338cb115de2d3476f829718ca2d8c5794f5b958230ec4a68e6715e93c9e7938f5b1df640045788c0b139e2f044d0894d15d614fc6788f5919623eac6328495136e2b345038bb09e4f3bec57889cf1582318461d895b0a7e25346588c4d1d3e378c57a85a11e4e1b1c1878a910e4e28c46078d491d1a3482795cf4b147939662c78bed1cb228c404b8f2b1ad239745108a4511012bc61da8af09d232b447484af195e2306c5b48f63139e32c429f8c611d4231dc6c68fb51c4a32fc75089fb1f6a2b7c5c58d6d13c23bac2d68ed71eea2bd265fcc8d10b6136c21d8cbf1ac2323c6cd89b11302082450480d71d6e26fc4d789ad096a286c4b689909f6b2bd475089fb139e2bc4658853f18c236347da8c8d171e27dc5d38d6d1dd6279c28480631d4936367508de715e2306c5b48f0b1ec5279e4fd8d6d13c23bac1248dd893f731dc5788c1b16d23d8c5ec89fb17b2279c63b49fb82ca27ea4f3d06f145e279a4f0cc771bce41bc5e58fa917b228bc4f3ce251f8b0a8c7e24ea19d4225dc25689e713c236344d98d6f1dda2f624d9cea11f36306c4bb84ad13ce27844d98d2d1e2e2bbc4e78af1196214fc54c898918c23c046c68ea1095a3bb2780cbd9171a3c0472280631a7e32326c6cbcb1d423e6c60d8977095a279c4f089b315de273c5788cb10a7e2a644c48b691ec631847968d8d191a2ee456880631c8a103c5ec4e459ada39147d84ea195e2306c5b48f6319ae27d46964c1b95ea274460d8ea117b22bc47b1834f0b72103c6c889db15993a8648b8b8513a235bc7508a95171a29cc4e78af1196214fc6308c5d1eee3f4c7528ba918be2a544e882491e45317e6ec87ed18be369c6d2870117722b1409883b51b1536366c689d71b153c8e57b8fa49fa714247e98cb49d432e346188ea095e340045788c4d1d3e378c4818f4b130e40143a48f23177229e477d8f2319762ee45788c4d1d3e378c4818f4b130e401466b87491aae2bd45c68de715c6245c7d48ea118620ed46018d8b1512216c7ee8c8d147a37bc4ad4a7998ca13f46c84f23a0022bc46268cd71aae2bd45c68de71e46355c57a8b8d189a2bc466b8e9f1bc6240c7a58987200a379c53c8b2f1ec13c8e6328b851ec33ea47b04cbb95e231346ab81111512300e7ea8edc95e3355c5788f9b180612b457a89d1171a35bc65d8f6113ae2ee41da8d8a99772bbc6b78b8d1ec22ee41da8d8c95e33bec2568ae315e23dec5778b2513ea13f45c68cbb1da23c8c6b78303177230745bd8f60a0ab3a7c71c8d309aaf355c2568bd9069e16e41da8d8c9aaf2f641a78c4d20de335c63b85b9145e38941518d56930f261c76e4d8f8e9236466c883fb1b1d3fde3288c3117f63fdc1529054950f2a1c5424f1b92922ad474f49cb939e318429f8cb1189a3a7a5edcde317b63a7c4e5836f20de262478d8f0b041231dc6268fa31d1a2cac59289031eda3b0475f8f0f1c4a26dc19084eb1a5a2bf44d08f769397378c74f8c4d196214fc62e89cf18c138ee54e906f1e3627ac6888cdb174d2f6e5ed8f63196214fc71d89d11396318462e8af506dd38ee4e78c6118ba0dbc60d8fd515d638ec5cc8903027640c42f28dcd17b12f6e6f18c4d1d3d2ad655a8c4c9ec335b454c8f611b4a0e6425b8ea515e93a7641e8e24993332645da4efb9882400680089031df63a745ed8c0f14fe30d255acab519613bee77d8a1d1f423a747ea8e36943f28c42fa8a1e9cdb2a747364efb9d3a3bec71b8fd518693bee77d8acf18ba0dbc63b8db91d4641bc78d90011ada3ea47ae8683203d3d7677d8acf18ba0dbc63b8f5d1b723a8c6f28c5d06de35b4800890313f22e9c6ed8f2d19193796712906f1e363ea46b68b8d1bca378c74e8bdb14322b6478f8aeb2002303c77c8f3319e23a845948c3115c9407e0e78d389b732b3c62e836f1df63d748379001120628bc7ec8adf191a36e45e08dda9b732b3c800890318ba0dbc7ec8c8d16ba3bec63b906f145e3894151883d1a7a2b345dc8627158a237c6dc8acf18ba0dbc3138ac5177240044818fd9191a2d7477d8f5d20de28bc56f8b911d3a2f6c80f8b83165e2b3c62e836f1df631dc8378a2f1c4a20f450c8de51bc62b6478f8aeb1842359c64d501f981e16b4031901f0852315469b4db99b722b3c800890318ba0dbc7ec8c8d16ba) (q (ReplayFast.packedGroup 6 0x270466b907b162e14247488c8c9adb31dc4a38bd915be389468881651ec53a764a38bd912263a724a3cefb15ea2bc44e78947181635b46788aeb182a30f26b6caf5153230545c08d6d19b629cc4e88b8d1f4a2bdc3218b81152e2edc65a4947928e26846968b3b136e30ba4a3cd6d15323054578894712063eac78586551bce3eb46db8a9f1e2e1a0c0e78d389e2f142478b8b0f0e1a34ec2a48da1187603946468e9115e936de7d58f0b1bce328c32a8c0f137636da7d5c9471ada30547d68fab173a11ac104813f1dde2f444f64faba00230544d08af1139e3eac29f8aeb187a2bd27d6d001182a268457889cf16763194658853f15d630f457a4947999a40a46f38f0b18ee3a7c6f189471ada3f5410488b520aa3e8c7d68b8716562c9451e8f6d1d8217d47128adf141241dc5dc8d989e670e5c66649a1934230547998c31054a3fac77d8e3b18162bc44e78aeb19e240345cb846b1df62bc44e78aeb0a7e32c46268e3b181633c461d8f3318620a945d98c910c9e30545cb89bb18423afc5ec8b2f164a2cf46d28fa31e9a2ee40888eab1b1140367998c31054a3054837840f1e162a648068bd90a9e3fda5cbcefb172e3ccc61882a5182a2a7a5cbc53f1962313474f8de31c76302c6788c0f1a923a346904f339df638ec5d08c0b15e2273c7998b9719923f747c98aeb0a7e33c46588c4d20c237446664f339eee38ec57889cf1e6631346588f6315fa14fc5998aeb16b6295c57889cf196214fc5758c15187a2bd252bcbd9081e30846078a5715ea3afc4e889ac9e673bec7bb8e3b18162bc44e78f331d3e378c4a38e3b16c6280451e8973103e20cc4e489ad1b093cce575853f19e230745998f33120615c454a8977184a0cbc6914f339d3e378c4a38a3d205226ec2358f331aa631da7c9ccc90c063e4a5d9cc15176636726d2cda5171a2bd2672cf710c86346a71dce3b19ca2df460a8a6117be3d9c8378c911ed13d9e7b38f3915ea27445c68a9d182e2edc7918cb499cb245c57a4e3b9c76274457a4a0b97222c5271dcaef16fa2bc44e78e3b0a7e2bac505898e9c773bec5778a9d14f62f645be8c1515e241bc6588c4d1c7615c45778b7d05f229c46724e3ba052379c63882f919b63f8c71d8fa517a6307461d82a31672281441e90551286376c646498f953a305466d8d11131e38ea500cb5b16c64152544c87b19993d6e7ad8a889ba33f546e88a88952b2bbc54a8a0115de2a544d68bed05f22bba5f6c40f167e3afc5ce897d18622fb44b58a1f1842295c6074a0197b2245c79c8aef186225f254acaef05f22bbc54a8af119ca30c479c8bd914023f644814a01991a30ec0918a00935b2bbc60a8af1139e26b417c8a951db62b5c15285091cda2a5460a8ad7054a3b5c2d08dc11cb939b661d8aeb0a7e32c46268e91191a39744818f4f001a348a76dcaef05f23b6c3f68efb18162bc44e781231cda2bac5988b91171a2b446788f6d17b23d4456f4edb95de2a5417c8c151bb230545778a9505f209247d28b9107323a9c2a78eda9daf2a5417c8c9118622fec1528dd915ae37fc5c8854f1dad33964818aef152a30541528ad705f22bc44be8feb073230ec7018ce49dbb302c77d4955930a31741b78af112aa2cdc76e49859dba14fc4aa8c609dbb251c6588c4c928f251c4c28edc97b72f6c68c4945928a14fc4a98d4b18ba0dbc5788aea928b25146588c4c9a97352c7b28a14928b25144c34a71986229c2590c3cd1b562c848354c15979630547ac89c51382339c6b789d114a5339e5ec8ce71ea226244e88af493132bbc4c48c8d169e1f246cb8b2513a9262677d8a95129a26244e78c6112b614fc6108cb10246168462690291946303c2a489f1167e26dc0e18d1313ba30b27a8c9c1138a2bc44e78c3b15d6323429f87c9162e32c46268cd699cf2bc44e78ce7196214fc575894d18c22bd40918a9915a23d4451b8c8899cf3d644c48c4d19ae40a46518ce7181e27c45068aef03862b440318e471df617d454c8c1515e2302c4e7895b19e22bac4a6854918b632227accf5913422d846f3906f1f522f645178adf18ee38947938ab3155e2a6c5c48c1517962bc44e78d87189a32c47b1853f167e30846308aeb0246366c64682691b462bc44e78c4d196214fc57582091a62119c57a8f65139e2adc09185f515d640b255bcf4f05f22a745d089cf1ad6356455b8ba7175a2bac2d08e670ca20abc5134da39d8213ac5048afd1b4638a45bb8f771772308c3288c991c6229447174d879eb226845d08de720de3ea45ec8a2f15be31dc7128f27156630545e58af1139e361c6308aeb17ce339c7a58ccd1ba23f547ff8b9b151128167ea8ccc9b3710ec3e48943140a366a5cdcc8d11c62d6c5c18b9a9b0f3bec5ec8c0b0a7e33c46588b3f184241847608a091b0e22d45d68ccca0c308244f88ccc9eb3400477d906f1bce3ea45ec8a2f18ee389460a8bcb18163d648378de71f522f645178adf15662abc54d8c771c4a30545e58af1139e31845759061189a34b47b18b43136e36d45d88ba509d6281c57e8943191a09a4698899f0466268c1a98b6b1e0541868008de71f522f6460a8bcb17ce339c6108f6318ca3d2c8304f598a7e33c47ac8cb118423eac6268c65173a04fc10489b71dde3d346668bb1181e1a0c27585f520be329460e4d319cba) (ReplayFast.packedGroup 6 0x31745708651075e0c84625857120ca3a4634986ff1c692b862b8890315ca3ab477b8c3a9fd72b64632853f1962400274fc97f17b62b646328e9f1dba34d46788feb15c206bc5ed8ad918ca25fc76e8cf1161a30c41528a9e95c32b0c5518e6b15b2319429f8cb1189a2a8c5618ae118620a9454f4ae19a6a2d8456c8c650a7e3f7482a8a8914622a7c54c82a50a122b847488b671cbe30943018c0318753a465da86031ef230ec7488f9b1bd2352c5888a34984b30943568d3a9fbf3f7c6664b0d95b2319429f8cb1189a2e147ee8bb51eee41543018c1d151230ec7cd8d4b146a2c346664dcb9b963c446f84feb97b62b64632853f196231344bf8e9f1dba33c455f8d3512e6361461d8feb1cba0a926c2cccd044626ec6c24abf97b628ec55f4d85872e36124b9cbdb12ee25cc6a44e9f93923a7c5ed8ad918ca14fc7518cb1200208143868bc11a753a8e74f8bc112062f6c56c8c650a7e3a8c74f8bc1120625fc6a38f3919221d8c327904b103611845c78b871bd23bec5c08f649d473a8c6588b71189a400462e8977153a3d3c5b18c31054a3faa7a7cc3b095a3bdc6918f4f15ae3764572854f049219445058fa69d3f3a7c4e48bdb15b2319429f89d11d4632c45b88c0720013a7e4818bdb15b2319429f8e9f120625fc71c90470ae2206c57286510642324462587630c9e0ebc2309065170e41c461d8b8f1bd227646078c6f1702346274fccb120023a7c57286511be62d546848de916622d446544df38ae23a7c5728c81075e37cc5d5897f1df62f6c56c8c650a7e32c46268903154e30ec6c08c0f1d1a34824e8ca310e1a27445c285711e6e081463c832118622fec6258011148229148328d6912b222044108399151640946fc49d197b62b64632853f196240026c0c4ad0446360274fc57117b62b64632853f1962313474f8aa31586240c77b8c3b154e27447bc4ef79f363bdc5734aa79d462dc4233801f184a30c41528fea97033a34481504797b62b64632853f1962400271ccd47209715c448183af1df631748258c3b1f362b9c71c9047181d412e5c28ead0ca20c848258c4b20ca274c7194d4797b62b64632853f196240025c3cb870bca1f346a3497f92fe2e045518ac3154e27447bc4ca9995232ba5f7ca3117dd2a9e5c08ea3154e2dc452384fd18763acc688847d1f4d291e5c08ea316e22a8c5538a4714c228f47f18efd16fe002c5438c27153d3f8e4e98bdb15b2319429f90551ee60c0c7f18c1c947b274c5ed8ad918ca14fc51e89b91d762cd47f18c1c970325fc5238b8119c9300e7cd8c0298bb317478d49cb98ba272a68ccc5d1a32348456c8ab4947b261451e4f6598ba3d94813894918c214fc6588c4d1f423cf46208c0f1bae402462c4c6f98ba3d946374efb98ba256c77d4de995e237a2632cc5d18c1400663290009877317461d4d4b9a9626148024c1d983a3bea60fcc1f1df534d662e900115b2318429f8cb118c92a9e4bf900118ba2f6c56c8c610a7e32c46328a4716fa3392551caa3154e3e9a82acc5d15b2318429f905519623132523ca471a6a3122614cc71154e30a45e94d3582ae3aca5c7cb8f1a693ace62e8bc1139213f44bf8c3b1d662db45c08ea316e22a742d081231d4e1fb483d4eb398ba13f461d89d317823acc0058643151a29d454e8e6719b638d2546cc271cfe2a3c5468dd8989325fc6244a47948e25fc80d4a47948e25fc575501b98ba2f6c56c8c610a7e342c6588c4c9a173174518870d1206055c685901b0016341c6be8c3b1f3630447004aeb98ba2f6c56c8c610a7e2bac6588c4c95d731744818fcf18762bd40ab83af13a63acc0058c271cf22a4c73f8a9d024641ea57acc5d1df62f6c74f8ad918c214fc5978b7516fe359c6078e39183a0c0c7b94fcf92ee12b46088fcf139f34846074cf380162df46794a47948e3126624900118ba2f6c56c8c610a7e32c46324c4998ba15c45be890317b62b64630853f02ae3124759800b192232c47568c4d18763a7c7cd8c1115cd261662e89849a97352c62ecc5d15e30dbc8008efb15e2273c57a8aeb0a7e32c44d08c6512aa302c723900115e2273c57a8aeb0a7e31dc6588c4d205226846328ca3128e2f645a18d6717c2303a723ce4719e131de77d900115e22bd44d089cf15d614fc6588c6512aa302c63b8e4719e1255680089a115e2273c57a8aeb0a7e32c4632894703862f6263bcc7720022bd44aa8af1139e2bac29f8cb1189a3a7c6f18945182a40144d08c65128e2f645a186391da130568008efb15e2273c57a8aeb0a7e32c44d08c65128e2f645a18c1520de25d453d8aef1fc630741818ed098ef31dc74e890317c240044d08af1139e2bd4575853f196231944a38bd9168625d46b38aef18ee2a646268c3b182a303c69081571f5e2b7c7128b9105462b346d58bb9169e32342d68b1518d6190c07d8eb316d636f2685c1571a152bd657a894d02462a6460a8d590b4234b44a68123054a1fb463e8a2315e534b6800894d128e2f644d08af51a5a2cbc59f8b4318ca263c7b14d2da0022bd45dc894d02462a644a38c1517b226844e78d2d15ea16844a68123153230546ca8b311d4a14246ac4d95928e2f640e18bb91b2a27747684d2d98ca34b4658853f18c2275457a85a1129a048c54c8c1516623a942848d5893ab27544898d6d138a))) (q (q (ReplayFast.packedGroup 5 0x3a7c7f08e151fda2f6c7eb8b3f194d3f5e56c8c650a7e32c46268fd520aa1d447358fd69fab3f546664b3f9d3e2cfc5ed8ad918ca14fc5cf8bdb15b2319429f8cb1189a3a7c59f8a891b1e3b0461d84eb1eed2e7e82a87511a023f5c5cf8225178230742758b209eef13847bb8c1c9fdb38547f689031f1230ec7cd8c5d1d1a2b9a5ebc01d02ca2f5a70ace9f1c2a3a7c20789ce9c2b2afc2078e14939f240c5ed8ad918ca14fc6588c4d1d3e3a3461089ce9c2b3a7c5ed8ad918ca14fc70a8cb1189927264e48ce497af2f5c6384ce597b633948008efb19e63244570500197b62b64632853f19624002672cd3517b62b646328edd19e233947e28bdb15b2319429f8cb1189a2df45308b6116b628c43018a7316e227ac2708bb50ca2401c6364fc59f8a30ea672cbdb15b2319476e8cf116fa33927e2cbcb1d3e3f847e28f9e94e7180c2268a3114e6007c2d08f15190632641908bfb0ef6393c0088f991da52d6e55f8a9909c2048c0a48b5b18622fec1528dff1ad52d6e74f8b5b1402257c7ad4cf399e62b84190857102ae0ebc6258cc71bf52b864818c5d15c13c5600f8f149b1f3a7c1a78bdb1f360e7c6c78d4a9907168400f844d0c06320a6fdc149010237ea570cb7d15c13a7e5ed8e9f15b231944bf8edd13ea33c274fcbdb12fe3a7c7f58d3512e62b646328edd19e22f2c5618b8515b2319476e8cf1161a1944618832119aa312c51690550ea232045ce8bfb002232443b1853f196231347ef8de9022228cc7178a2b18012b0e5618f710ca12b0e5618aa31cd63f745518ac315b2319429f8cb1189a2cf45448ec11cd63ddc60e84eb199a3edc786497397b62b64632897f1fd63b746788d351d3e2f2c55f897313762b64632853f196231347998d851d7e3af461d8b2f16662e9460e82251d5a19446e583209fbb3f7482a4a2d970a2b64632853f196231345e58b3d15123b045d28a2d167a2b64632853f196231345448ec1044a20d460e8fdf09d637a46668fb7194e41c44be8e32945b28b47178fbd183a13ac6668fb7194e3a42586c08b1619372e66a8c4b1f7a28b47174c8199222fec64087630022372a7f5ce9f17b63fac832897f1df6272c4818fed1f1230ec7cd8e8d15cd41964bf90651df62f6c56c8c650a7e32c46268ac313962a8c677890312ee15c45728651064232446188cd5189639543b182a5075e3bdc5518ac312ae404c81b8b411f4d3bde61d84ad1dee348c5c184611e8e3adc173888113562e8c1ed82491da93ade60e8eb71376303c7468d209d6f2ccc5e58ebf1d6e2e745d284eb1bea2ae45e94ae592062b9477b8c3b12ae2d8a832cb851206) (ReplayFast.packedGroup 4 0x3b7467889c91d3e28c42fa81c312ee27ac5e590551ee626547968303175237a454c8c1d183e2dd454b89df207633743218e2b151e16b471a4b439d3e27245a181c30c723b4277dcefb17b62b64632853f18de32c462689eb1796342a637cc6f157e240c61483af1a312afe4dc8abe98df31bc4dc8c0e93d72f6c56c8c6513d630ec4f58be11df530ee76e8cf117b630ec6a58e9f13922d0c0e186391da130ee74f89c9168630ec4ee8e9f1392070c5ed8fe11fb23e7c6f482a318a62b3482a8bb916fe08fc1658b5d1b5e2c0c80b49dd9d3e27240e18bdb17de41547b989dd00fe2b3261dcc3b0d6a3dec76889dd1a7927ae4f58d6718523bea6b3c9c912063a7c5a18d67181e31bc1d78d1893d726e455f4c2992062f6c56c8c2918ca14fc6588c4d13d62a6474f89c913a6070c7e78af51876346c091800b184e41ec73f4d1997b6272456c8c650a7e3a7c5a18d67181e055c0e18a99196234646268b131f9e2bd461d8d0f0246002c65e8cdd1cf22a4c7bc8d111bf926e64e489b91d3e2d0c0e18ecc9a1f343c5ce8fa29393272469a8fed1fae3dc43284d3597b634d27ebce9f1fae2f5c5ed8fed1c2a2b64632853f203a2f6c7f68ad918ca14fc6588c4d1fa9407682a901d1a0230ec1128ef518393f5e74f840f1fda3f5c7b886509faf)) (q (ReplayFast.packedGroup 1 0x31bc5ed8ad918ca3bec76e8cf114c227ac5e589c917423a7c5e489d314622dfc5f78efd0016309c73d8a9f150e3542518cbdb15b2319429f8c6f1df6) (ReplayFast.packedGroup 0 0x4e489f517b631bc5a18d4a98df))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180009000000000000482000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180009000000000000482000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,34,46,58,77,97,103,106,156,159,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b48,b51,b53,b78,b79,b87,b88,b93,b102,b120,b121]) rfl
