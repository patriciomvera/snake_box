import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 451026428647)) (leaf 645)) (.fork (leaf 54663675) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4506029) (leaf 4505991)) (leaf 1049843277800734667185996464168)) (.fork (leaf 118208171548823) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4292989)) (leaf 955748349207967563039883952259)) (.fork (leaf 140204578660475) (leaf 55990941))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4260113)) (leaf 41877512257)) (.fork (leaf 123710025212113) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 57990033)) (leaf 911196408632676376074215096368)) (.fork (leaf 44535388905489) (leaf 4358465))) (.fork (.fork (.fork (leaf 4325757) (leaf 69827109511223)) (leaf 69827243728959)) (.fork (leaf 56908557) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 649)) (leaf 4342043)) (.fork (leaf 58022805) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4456849)) (leaf 136905641074869)) (.fork (leaf 4210967) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 139103322218709)) (leaf 137997233119347)) (.fork (leaf 4358513) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 4424193) (leaf 443777786579)) (leaf 4424093)) (.fork (leaf 58399683) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 16084304263614980227)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57105189) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 657)) (leaf 106115691372703)) (.fork (leaf 123709622493385) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1267728283084220674327277469824)) (leaf 4555181)) (.fork (leaf 34636696870935) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 56367819) (leaf 58384705)) (leaf 125909315919971)) (.fork (leaf 4555201) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 55040553)) (leaf 4456927)) (.fork (leaf 4374813) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 55614063) (leaf 4571563)) (.fork (leaf 1010224360840251973481320841240) (leaf 4489695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4358523)) (leaf 68725718556749)) (.fork (leaf 47834058006599) (leaf 681))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 68726792429613)) (leaf 452368769771)) (.fork (leaf 18143888236565) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 130306155323469)) (leaf 4588001)) (.fork (leaf 139103322218653) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 53332287348761)) (leaf 141304224751809)) (.fork (leaf 35737953558581) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 53286355050)) (leaf 45501833335)) (.fork (leaf 53795217) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 29139004465157)) (leaf 470758843163)) (.fork (leaf 4497955) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 34636696870927)) (leaf 127005875314855)) (.fork (leaf 641) (leaf 4505999))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 52228882915351)) (.fork (leaf 35736342732817) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66526963769429)) (leaf 98416693764227)) (.fork (leaf 4473321) (leaf 4555265))) (.fork (.fork (.fork (leaf 4563499) (leaf 66528037642313)) (leaf 727958917284696619459446849542)) (.fork (leaf 53959077) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 445120127705)) (leaf 436126442177)) (.fork (leaf 56187573) (leaf 437737251523))) (.fork (.fork (.fork (leaf 4571585) (leaf 1223157303181730225354450518126)) (leaf 15976151900248694787)) (.fork (leaf 80814775779332) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 447939044063)) (leaf 140202833862815)) (.fork (leaf 4292907) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 66528305913909)) (leaf 72018749874179)) (.fork (leaf 48934106505241) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 97318389293101)) (leaf 4571547)) (.fork (leaf 137997098901619) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 5021748)) (.fork (leaf 58186665) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 26)) (leaf 4506061)) (.fork (leaf 1252872095844639916863203786938) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 112707257475149)) (leaf 95115071070253)) (.fork (leaf 713101823203226734181224742928) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 625)) (leaf 45631544647683)) (.fork (leaf 99516339658901) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4571523) (leaf 54499815)) (leaf 4391281)) (.fork (leaf 69827243729007) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 61027123585067)) (leaf 66526426865737)) (.fork (leaf 4276505) (leaf 58384695))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4465183)) (leaf 1084509830362490931463398277174)) (.fork (leaf 48856629288) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 577)) (leaf 1188499817268446144018875940960)) (.fork (leaf 693292364427837485998026178580) (leaf 4342033))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4473257)) (leaf 38655893521)) (.fork (leaf 615) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 112705378295821)) (leaf 98)) (.fork (leaf 62125695672361) (leaf 53746059))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4268551)) (leaf 56138415)) (.fork (leaf 16079734143533146123) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 673482905652448238364382052364)) (leaf 87421443301511)) (.fork (leaf 35737416622125) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 103916265447477)) (leaf 476799378221)) (.fork (leaf 86322065793051) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 87421577420827)) (leaf 693292364427837485998026178568)) (.fork (leaf 64328477483107) (leaf 56498907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 70927023824991)) (leaf 54680061)) (.fork (leaf 101716973494325) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 1049843277800703140339202981928)) (leaf 99513654485013)) (.fork (leaf 4325697) (leaf 4334095))) (.fork (.fork (leaf 53565813) (leaf 117110136316053)) (.fork (leaf 4407759) (leaf 62129856716879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4588003)) (leaf 464718308107)) (.fork (leaf 623) (leaf 4235779))) (.fork (.fork (.fork (leaf 53598585) (leaf 106115557138605)) (leaf 91819355463811)) (.fork (leaf 35738356228129) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 851768033450251791294591041560)) (leaf 4407719)) (.fork (leaf 112713566101581) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4456903)) (leaf 812149115899509319876720771140)) (.fork (leaf 121509793341517) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 140202833862863)) (leaf 1143928535060736335292688089166)) (.fork (leaf 57662313) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 54843921)) (leaf 4227357)) (.fork (leaf 4555177) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 56875785)) (leaf 85214231765019)) (.fork (leaf 57613155) (leaf 4243757))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 55024167)) (.fork (leaf 141304358772929) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 35738356146207)) (leaf 139103322218701)) (.fork (leaf 124802288099427) (leaf 4391243))) (.fork (.fork (.fork (leaf 58384681) (leaf 140202699514015)) (leaf 74225826193411)) (.fork (leaf 583) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4342041)) (leaf 122608365592731)) (.fork (leaf 443643552467) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4506083) (leaf 4276581)) (leaf 1183547452611514839356069757022)) (.fork (leaf 732911281978543928618877485064) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 72019286745091)) (leaf 106114751766673)) (.fork (leaf 1049843277800734667185862017064) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 99517815234611)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 23641312026627)) (leaf 990414901474535384244131266576)) (.fork (leaf 1158785629363652716749034520660) (leaf 56335047))) (.fork (.fork (leaf 4374801) (leaf 18143888220177)) (.fork (leaf 127008023044231) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1049828770395719859609753681960)) (leaf 53778831)) (.fork (leaf 123709085573265) (leaf 4456919))) (.fork (.fork (.fork (leaf 4538837) (leaf 35736342732825)) (leaf 1054795642494563965795006758954)) (.fork (leaf 110511187435657) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 454113813233)) (leaf 4292939)) (.fork (leaf 70926889607261) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 1105924)) (leaf 35736342700049)) (.fork (leaf 1059748007188411278803332268172) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4489645)) (leaf 57088803)) (.fork (leaf 141304358985951) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 55450203) (leaf 53332555702301)) (leaf 455590388467)) (.fork (leaf 4424129) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 30239724216359)) (leaf 461765157637)) (.fork (leaf 53332690018391) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 841863304062557166928214392852)) (leaf 4522419)) (.fork (leaf 24740152582149) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 35736342749209)) (leaf 1247920940039705215139034103928)) (.fork (leaf 21441483431939) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140204310323383)) (leaf 70926889394241)) (.fork (leaf 70927023611969) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4424089)) (leaf 51944013910)) (.fork (leaf 66526426865689) (leaf 4424081))) (.fork (.fork (.fork (leaf 122) (leaf 53975463)) (leaf 4506063)) (.fork (leaf 69826572574767) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4243741)) (leaf 4587989)) (.fork (leaf 464852542219) (leaf 4276553))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 34637770743847)) (leaf 792339655980340863884071403552)) (.fork (leaf 4473315) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 137996964618331)) (leaf 103915996995637)) (.fork (leaf 464449839883) (leaf 53188935))) (.fork (.fork (leaf 31339772813353) (leaf 742796666782183246296282071052)) (.fork (leaf 5014110) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 124807791796355)) (leaf 52229017165851)) (.fork (leaf 42334217707533) (leaf 475322802985))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1208304440598833875863278780520)) (leaf 599)) (.fork (leaf 4538777) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 105014032031887)) (leaf 4276521)) (.fork (leaf 53008689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 70926889590881)) (leaf 4260225)) (.fork (leaf 970605443289509498214958530568) (leaf 4456895))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1084509830141125496230477217846)) (leaf 87420906365063)) (.fork (leaf 4587981) (leaf 53401953))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374849)) (leaf 67626341195803)) (.fork (leaf 58384761) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 112706183602251)) (leaf 4399639)) (.fork (leaf 439213826761) (leaf 4260217))) (.fork (.fork (leaf 35738356211743) (leaf 57731139264581)) (.fork (leaf 4309361) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 70926621089889)) (leaf 134702322458677)) (.fork (leaf 461496689413) (leaf 4440451))) (.fork (.fork (.fork (leaf 4260137) (leaf 643)) (leaf 140204444672231)) (.fork (leaf 473577759523) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 58219437)) (leaf 67627683438675)) (.fork (leaf 45636067449) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 49796268086) (leaf 47832447000599)) (leaf 4555191)) (.fork (leaf 4424161) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123709085556937)) (leaf 4342049)) (.fork (leaf 4243795) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4374809) (leaf 4489631)) (leaf 4407803)) (.fork (leaf 70926889525345) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 48934106112023)) (leaf 30238650343447)) (.fork (leaf 130303739076653) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 120407060602907) (leaf 4473223)) (.fork (leaf 141304358985975) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 841863304062557166928214507588)) (leaf 57645927)) (.fork (leaf 4243837) (leaf 460288582399))) (.fork (.fork (.fork (leaf 455724622579) (leaf 62125695688749)) (leaf 4596271)) (.fork (leaf 123709622509721) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53221707)) (leaf 46843117578)) (.fork (leaf 1079557465668652625655670014100) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4538779) (leaf 931005867666333557036501762104)) (leaf 57269049)) (.fork (leaf 455456154355) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 69827243663455)) (leaf 70926620958785)) (.fork (leaf 4522423) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 435992208065) (leaf 120406926254107)) (leaf 970605442699177659059233914888)) (.fork (leaf 55073325) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 141303956119769)) (leaf 931005867666333555936184696888)) (.fork (leaf 53823291506) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 70926889525313) (leaf 1168690358751333830316596461656)) (.fork (leaf 139103053652125) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 57072417)) (leaf 70926889607285)) (.fork (leaf 4210971) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 135804250415303)) (leaf 871577492225609516479488393296)) (.fork (leaf 655) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 2163392811492445440261135065858036871672676356)) (leaf 629)) (.fork (leaf 68727060930605) (leaf 4456873))) (.fork (.fork (.fork (leaf 4292987) (leaf 138003542139035)) (leaf 70927023808625)) (.fork (leaf 4309265) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 46574649350)) (leaf 639)) (.fork (leaf 127008828317795) (leaf 133))) (.fork (.fork (.fork (leaf 476933612333) (leaf 633)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 72018481422339)) (leaf 4596271)) (.fork (leaf 4358441) (leaf 57252663))) (.fork (.fork (leaf 123709622493337) (leaf 14844413698051)) (.fork (leaf 135805189939383) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 55237185)) (leaf 54876693)) (.fork (leaf 53205321) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 470893077275) (leaf 46173003905)) (leaf 911196409186092209084383756336)) (.fork (leaf 931005867408065628105368862776) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 136903762043093)) (leaf 130304007577645)) (.fork (leaf 112707257344069) (leaf 4456897))) (.fork (.fork (.fork (leaf 4342099) (leaf 106115288703129)) (leaf 56351433)) (.fork (leaf 1267728283084202655529647472768) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 97318390276241)) (leaf 136905775440087)) (.fork (leaf 99509896388629) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 137997098901595)) (leaf 87421577486363)) (.fork (leaf 95111849844781) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 46734412161093)) (leaf 101717107974313)) (.fork (leaf 136904298930329) (leaf 24740957921293))) (.fork (.fork (leaf 53017886822) (leaf 1247920940039705221737177612408)) (.fork (leaf 68726792233005) (leaf 70925010280481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 62127843434573)) (leaf 52822711)) (.fork (leaf 444985893593) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4489723) (leaf 53762445)) (leaf 34637770743823)) (.fork (leaf 83022322917507) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 136904835915945)) (leaf 39035280089091)) (.fork (leaf 44535523123217) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 55531042086981)) (leaf 440690401997)) (.fork (leaf 72019286728707) (leaf 4227401))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4440571)) (leaf 4456961)) (.fork (leaf 44) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 87421711769627)) (leaf 55433817)) (.fork (leaf 665) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 5021876)) (leaf 95111044505643)) (.fork (leaf 52212482138) (leaf 54319569))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 112705109794829)) (.fork (leaf 54494462076) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4473337)) (leaf 4505993)) (.fork (leaf 732911281978543932467369525284) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4424189) (leaf 53025075)) (leaf 250)) (.fork (leaf 631) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 43435608825863)) (leaf 4325661)) (.fork (leaf 95115071037453) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 140200551833759)) (leaf 435857973953)) (.fork (leaf 473846227747) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 76424849481731)) (leaf 4522397)) (.fork (leaf 58203051) (leaf 4374825))) (.fork (.fork (.fork (leaf 51809779796) (leaf 57629541)) (leaf 135805190037671)) (.fork (leaf 30238247673863) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 85221748859011)) (leaf 4473241)) (.fork (leaf 4235779) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 140204577906811)) (leaf 472369652513)) (.fork (leaf 55401045) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 52642485)) (leaf 48934106603603)) (.fork (leaf 469013799703) (leaf 43085619283))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4260135)) (leaf 53332287332425)) (.fork (leaf 53332287348809) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53332287299657)) (leaf 4358525)) (.fork (leaf 4374789) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 58384741) (leaf 33538661785629)) (leaf 54335955)) (.fork (leaf 80823433846787) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 107212249784323)) (leaf 4440573)) (.fork (leaf 4440475) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 141304224768237)) (leaf 46440415236)) (.fork (leaf 55530505150469) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4358443)) (leaf 53942691)) (.fork (leaf 120406926319643) (leaf 84122371432583))) (.fork (.fork (leaf 17043571204103) (leaf 4325717)) (.fork (leaf 139100905971885) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 688339999733990172990103502854)) (leaf 99509627953173)) (.fork (leaf 453979579121) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 42817151055) (leaf 812149115899509319876720754696)) (leaf 103915996749877)) (.fork (leaf 4260169) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 67627817787491)) (leaf 448073278175)) (.fork (leaf 4456839) (leaf 39192829977))) (.fork (.fork (.fork (leaf 48453926946) (leaf 1262776220732490710621275799678)) (leaf 35737416605713)) (.fork (leaf 123710025162959) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 55630449)) (leaf 69823350956063)) (.fork (leaf 55528894341157) (leaf 42414448713))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 47380054034)) (leaf 106114751766697)) (.fork (leaf 4424105) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 70926084202601)) (leaf 58383297)) (.fork (leaf 31339638497305) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 44964896879) (leaf 1109271653573446052925511303232)) (.fork (leaf 114912724033613) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1163730740281207899548793618518)) (leaf 55253571)) (.fork (leaf 1010214688548219814063071363096) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 54696447) (leaf 43433863536647)) (leaf 53331750412365)) (.fork (leaf 4211023) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53331750395921)) (leaf 53330676293649)) (.fork (leaf 4325729) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4391269) (leaf 56924943)) (leaf 55827081)) (.fork (leaf 792339658304644129070137081888) (leaf 713101823203226734181090525200))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4227369)) (leaf 439079592649)) (.fork (leaf 137997233119323) (leaf 54483429))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4292941)) (leaf 97318390243373)) (.fork (leaf 4432411) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 68727732084829)) (leaf 56892171)) (.fork (leaf 58384693) (leaf 120406925860891))) (.fork (.fork (leaf 130307497500845) (leaf 139103053717709)) (.fork (leaf 4301323) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407723)) (leaf 827006209981051255601953816590)) (.fork (leaf 4292909) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332287234073)) (leaf 4325755)) (.fork (leaf 68727597867061) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 92919001325703)) (leaf 4407743)) (.fork (leaf 14844279480323) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 732911281978543932467369508872)) (leaf 122606218076311)) (.fork (leaf 100615985488007) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4522453)) (leaf 123710025179351)) (.fork (leaf 4473239) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 18144022454287)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 99509359386645)) (leaf 445254361817)) (.fork (leaf 66527500738601) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 66526426882073) (leaf 99513654550581)) (.fork (leaf 767577834835439090877182820374) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4440477)) (leaf 4489643)) (.fork (leaf 123709622509781) (leaf 4424141))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4555261)) (leaf 136901614280857)) (.fork (leaf 136901614297269) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140200686117047)) (leaf 454248047345)) (.fork (leaf 4407767) (leaf 4522489))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 585)) (leaf 141304358985919)) (.fork (leaf 56531679) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 14844950634499)) (leaf 62129454227497)) (.fork (leaf 48051224604) (leaf 4227345))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 118207768879239)) (leaf 732911280207620468745741565960)) (.fork (leaf 4276533) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 58384737)) (leaf 4456921)) (.fork (leaf 448207512287) (leaf 87421577519247))) (.fork (.fork (leaf 67626206978075) (leaf 452771472107)) (.fork (leaf 53331750395977) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 85222151577731)) (leaf 46732801122309)) (.fork (leaf 92918464454791) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 4366867)) (leaf 18144022437905)) (.fork (leaf 1188499817268455153417153937504) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 62126769446957)) (leaf 58384685)) (.fork (leaf 911196409186092210184164016208) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4374827) (leaf 136904835899561)) (leaf 4506089)) (.fork (leaf 68727329169461) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 438945358537)) (leaf 70926621139049)) (.fork (leaf 575) (leaf 4243789))) (.fork (.fork (.fork (leaf 4325659) (leaf 737863646672391243276268879882)) (leaf 139104127393965)) (.fork (leaf 140204713140347) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1109271653573455062323789299776)) (leaf 55958169)) (.fork (leaf 99509359501333) (leaf 55417431))) (.fork (.fork (leaf 4440533) (leaf 4309291)) (.fork (leaf 35737416605737) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 443375084243)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 56711925))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4456841)) (leaf 4440493)) (.fork (leaf 101716972740661) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 15971647750865510403)) (leaf 469282267927)) (.fork (leaf 1143928535577249675705230868558) (leaf 4391257))) (.fork (.fork (.fork (leaf 4538769) (leaf 49259331630)) (leaf 85221614641283)) (.fork (leaf 1044890913106887354177939357734) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 103915728511021)) (leaf 53332555767885)) (.fork (leaf 58384725) (leaf 478410187567))) (.fork (.fork (.fork (leaf 43756789853) (leaf 51129505521691)) (leaf 4325655)) (.fork (leaf 871577492225609516479488393248) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4440501)) (leaf 55056939)) (.fork (leaf 70927023825015) (leaf 5014111))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4227441)) (.fork (leaf 62129453998121) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 58384753)) (leaf 29140078370853)) (.fork (leaf 58384665) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4260209)) (leaf 841863303177095435342177665044)) (.fork (leaf 437334549187) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 42334217674757)) (leaf 120407194820635)) (.fork (leaf 50601672770) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4424153) (leaf 1188490447982663666200514658400)) (leaf 121510062301261)) (.fork (leaf 4424149) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1257824460501553204927940493436)) (leaf 4309253)) (.fork (leaf 4391295) (leaf 4506023))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 99509896421429)) (leaf 25839664226311)) (.fork (leaf 4227429) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4571571)) (leaf 673482905652376172523805573128)) (.fork (leaf 4489725) (leaf 463107498759))) (.fork (.fork (.fork (leaf 57056031) (leaf 4555257)) (leaf 68725718491165)) (.fork (leaf 4522421) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 911196409186092210183895384112)) (leaf 58384717)) (.fork (leaf 141304224751841) (leaf 4424073))) (.fork (.fork (.fork (leaf 4292893) (leaf 58039191)) (leaf 85218258313243)) (.fork (leaf 85214097530891) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 461630923525)) (leaf 47833655336967)) (.fork (leaf 141304358969569) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4571561) (leaf 473711993635)) (leaf 62128917192781)) (.fork (leaf 4391241) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4211019)) (leaf 69827243532351)) (.fork (leaf 99515801968661) (leaf 4571545))) (.fork (.fork (.fork (leaf 54352341) (leaf 1158785629363652716749034913876)) (leaf 4522465)) (.fork (leaf 4506001) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 1247920940039705221737177874552)) (leaf 861672762837928402911926845468)) (.fork (leaf 29138736029701) (leaf 53328528777233))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 18144022437911)) (.fork (leaf 54303183) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 50064736314)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4571573) (leaf 4522493))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1010224360840251973481320742936)) (leaf 123709890928845)) (.fork (leaf 53331750035473) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 469148033815)) (leaf 114912724066449)) (.fork (leaf 53330676293663) (leaf 4587993))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 85218258296859)) (leaf 4243739)) (.fork (leaf 437603017411) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 66524279136309)) (leaf 443509318355)) (.fork (leaf 136905641205941) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 125909316690019)) (leaf 1267728283084220674327277207680)) (.fork (leaf 130) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4522395)) (leaf 70927023743073)) (.fork (leaf 123709890896077) (leaf 58384657))) (.fork (.fork (leaf 44535523156041) (leaf 48185458718)) (.fork (leaf 66526426767385) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 56154801)) (leaf 53332690001951)) (.fork (leaf 673482905652448238364382035976) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4358521) (leaf 66524279119897)) (leaf 473980461859)) (.fork (leaf 99517816021045) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 70927023808609)) (leaf 822024830477183337389646970892)) (.fork (leaf 113809185431687) (leaf 4391245))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4489665)) (leaf 43488321625)) (.fork (leaf 54532587) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4325753)) (leaf 4530727)) (.fork (leaf 1247920940039705221736103870584) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4276569)) (leaf 4309293)) (.fork (leaf 85214231748619) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 117110136348821)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56548065) (leaf 53002939)) (.fork (leaf 61026049777679) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 139105067032699)) (leaf 4407731)) (.fork (leaf 51407077454) (leaf 4342113))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 86322064891931)) (leaf 4571537)) (.fork (leaf 76425118900227) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53328528744465)) (leaf 4260161)) (.fork (leaf 53332689936415) (leaf 57826173))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 7129)) (leaf 39033669476355)) (.fork (leaf 635) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66528037642341)) (leaf 56171187)) (.fork (leaf 647) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 464584073995)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4563499)) (leaf 62128917192777)) (.fork (leaf 1005271995260933923337441165334) (leaf 4456929))) (.fork (.fork (leaf 136901614280873) (leaf 4538755)) (.fork (leaf 434515632827) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4243717)) (leaf 124808194449539)) (.fork (leaf 812149115309177476872504115208) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4227393) (leaf 693292363247137775041065943048)) (leaf 671)) (.fork (leaf 112711552868493) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 985462537371051437238592258062)) (leaf 4210999)) (.fork (leaf 1208302022488926717672722595944) (leaf 58384765))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 112705378295877)) (leaf 4325657)) (.fork (leaf 1104319288879598739917588643902) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4538849)) (leaf 35737953542169)) (.fork (leaf 990414902064898750246514917392) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 437468783299)) (leaf 58384669)) (.fork (leaf 91818818592899) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4342101)) (leaf 52231030431771)) (.fork (leaf 123709085556881) (leaf 26941055115281))) (.fork (.fork (leaf 107211712913411) (leaf 69825498701855)) (.fork (leaf 99517413531813) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 40266702889)) (leaf 4210987)) (.fork (leaf 53330676293661) (leaf 55777923))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 113810124972175)) (leaf 112707257376845)) (.fork (leaf 62127843385361) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4292891)) (leaf 4522491)) (.fork (leaf 4571549) (leaf 4243813))) (.fork (.fork (.fork (leaf 4424185) (leaf 871577492225609516479219892256)) (leaf 673482905652448238364382052360)) (.fork (leaf 4243763) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 67626072694811)) (leaf 58006419)) (.fork (leaf 4530727) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4456857) (leaf 836910939368709853920291733522)) (leaf 463241732871)) (.fork (leaf 4243835) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 990414902064898750246649167888)) (leaf 653)) (.fork (leaf 4432411) (leaf 41743278143))) (.fork (.fork (leaf 135805190037703) (leaf 172)) (.fork (leaf 4424169) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 140204444672215)) (leaf 35736342749201)) (.fork (leaf 4489679) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4374829) (leaf 4440525)) (leaf 4473301)) (.fork (leaf 4210975) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4571575)) (leaf 141304224555201)) (.fork (leaf 136905775308983) (leaf 4276531))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4407779)) (leaf 827006209390692394298373619726)) (.fork (leaf 940910596906454227163330347068) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4358445)) (leaf 136904298930377)) (.fork (leaf 4555179) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 53926305) (leaf 56515293)) (leaf 24740957888517)) (.fork (leaf 35738356211759) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 121510330736797)) (leaf 4456953)) (.fork (leaf 128108608643271) (leaf 4456911))) (.fork (.fork (leaf 4489697) (leaf 66526963769417)) (.fork (leaf 4456887) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1a5cdc3bf07f92e660098b9586a2130a5a8cb51169a263c01b853705820b34121816d0cf62d525c0c33115662ac45568b7f0e22254c2a789d516e219545c0848c972f214431d84f3171a15442068b97169a263c5a88b21048605b45c4867b05fa2d5420c82cd068214dc2228259023a2e525cbc2c1070629841664b95897607725c6c82d16422e325c9c24f0e1e2c4458a88329723088c0ee4b8f905a2e3644b81dc97132d344c78a851502090c0b6867b16a52e2e5b78a09140e28045c58a0714022dfc1358ad715b62e242eb4b8b92a62b6456f826b0bae1a340574b8996c21a3410e8b87927a2e162a7896e97072d2c41189851416282403183b110da12344a98749072e2e0644683ce96ff2dbc19880af0e221a342a785d712de2b8410e8b6096fb16342a8840d14c20e0c1664b7b919217241374b6192062d844e589cd10da123403f843c96c32d2c41180e10e9201fc43689d109192de65ba8b6f16f2138c49e854f0fca02bc5ac896f043a01fc5b0848d13f62b6c1354b618c52138c49e854f015e1f945b04b7996de2dd43f284e3015e27fc5028b7784d62b5c2eb4b758c522dbe0f48b738f6208744818b7116e627344e88b6e96e72dcc14a86e50f620c1c10e895300fe2abc2464b7381c210f44118b4b139621b45548aab091a254c2fb83070dc92dc64e789d316df26145a5886d16db1d244114b6b85820e0c2064b69880a0cc407d86fd131215a406088e101aa205a5b3c40515c62b744d280350b7a2d962eb89fb04d52d8e1e7848c96c3175c5ac8ae112de123410e807e96bf087c0324b5b91fa2d6a5aec5f116b71bec1f24b5996b227ec501826b15b2254a5acc5d715ae2b7c13589fd12a52d5e1fe8a7d0e112d5653f8a8316a70ff459a870896a3249c5a7c8b5169b263c1904b4b8cda158a5a4c67d0a052d1e0b88502968b16ac2814b43848a140a5a0c3f50a052cfe01d8502967b258c2814b3b8412140a59cc5030502069259bc503101e069259ac50306b60692599c55b0bbd2cc60f985de965f150c3974b2d83be1cba595c64f0e5d2ca617f872e964f1ea43974b258e7a1cba591c6a30e5d2c86397826d08512c7e397895708512c7628181c101912c6e281836d01912c66281801b01912c5e28189ad01912c56397873906ad2c4e397842f06ad2c4639780d106ad2c3e397881506ad2c3648c85de961711e42ef4b0990ba177a583c5530bbd2c161c285de9607177c01c827c9603177c17a827c95ff177c3d0827c95fb177c24e827c95f7177c09d827c95f3177c43d827c95ef177c2b9827c95eb12e40644af382a60322578c89501912bbe2c580c895db1bac0644aeb803e0322574c41701912b9e064894d10112b9606482e310112b8e064848710112b86064886910112b7e064855d10112b7606481f510112b6e06483a910112b66064805d10112b5e064897d10112b56064873f06ad2b4e064843106ad2b4606480d306ad2b3e064881b06ad2b3634585de95970cbc2ef4ac98fc6177a563c35702fa0322562c35711860322561c3570b760322560c0df06ad2afe28c8356957b0dbc1ab4abb803a0d5a55cc69906ad2ade19e8356956b1fbc1ab4ab386ae218c0004ab186ae07bc0004aaf86ae0e8c0004aad86ae015c0004aab86ae19840004aa986ae0c3c0004aa788ce0692552c10703492a8e42681a4954315040d24a9f8712069254ec96903492a6e32681a495330bec0d24a9780ee069254ac8f303492a4e14281a495231cdc0d24a8f885a0692546c1a51386140a545c1a50d52140a544c34f03492a1e0d288e50a052a160d282730a052a0e0d284210a052a060d2895d0a0529fe0d282f10a0529f60d2879d0a0529ee0d287b5085129e60d284b5085129de0d28151085129d60d28893085129ce1ee827c94e3023413e4a6f922209f2536c60904f929ae156827c94d31d7c13e4a678baa10a2532c2690851298e21485610e5d298621482390e5d297e0d2811f101129760d2885f1011296e0d28555101129660d281eb1011295e4d1827c94ab055c13e4a53913609f2528c59304f9293e114827c949b1bbc13e4a4b87b609f2524c90d04f9291e301827c948b0aa413e4a438eae09f2520c27d00ea177a51fc27d11e2177a51ec5e504f928ee13e82830bbd28e613e80cd0bbd28de13e85090bbd28d613e81a90bbd28ce13e835d0bbd28c613e84fd0bbd28be13e80c30bbd28b6203827c945713bc4044a2983162022513c8d1101128962e88808944709844044a21882a202250fc0b9101128764a58808943718dc4044a1992f6202250bc6631011285618888089427202437980c89423202404580c8941f202448780c8941b181c4044a0b90121d740644a09901203cc0644a079012149c0644a0590120ddc0644a03901200a40644a019012265c06449ff90120c9c06449fd90121f5406449fb9012136406449f99012122400049f7901204ac00049f5901221ac00049f3828e09f24f8c88704f927be2bf827c93db085413e49eb8dba09f24f4c3c504f9279e00088f91011279600085ed1011278e000828b1011278625e800093bf163c00049dd844a00024edc00110860d5a4ecc0010a720d5a4ebc1d900012756000879f06ad274e000887906ad2746000857106ad273e00083bd06ad2736000807106ad272e00088ed06ad) (ReplayFast.packedGroup 6 0x337a685cd0b00412d465a885c296eb08f45ba4d0d9a1a0992674cce90975350e166877b07061c6a695cd2b108133de4a189a7059932ce0f0857d08660d343938799076e132c6598cf705721b6c2a78545050e32a46408b809a83000c23b86aa9a7f0a1c69ec5450db534ee1a8853e9a7330a4583860b100a34de3df8d3588ee000a54ecc650d0a2a740e84d338706346a698cc6f0aad34be59b83fd059a21442d486b908be269c4a14d2d898a1d82695c7090f9e1c0a53cca7514f20012694c13106b12b5662c8ad4996732cc5ba4d1f95062cdc59c83fd0e12347c4284b5589a60fc42d487cf16a92d4e22f83f10b521f3c5a94d2784be185a629cc530d8931e663c82cc9a4b1c6c3bd4d2385721a32678ccf105993486262844e996b1dcc3674cbf96ea32fc5b98cb50e49347e63a85510b52103422f868e9a3b1ae43764d1b881a1542658ccb111c134666188846996b2d8c65a834896c730045b14d1786e60aaa68ac2b90266344e03485a29a2304cc687c06911612d766238b5c96b7253c4bf4b5d87961b845ae812316b534364d98d0b85420554674cce916a20962684c10d089e341e340870a9a0b101419882b919eb33d42d14d038d020eac680c59d089d2e3e5c787f500812d3e1c18b4f014933fe611827899fb13b43334cfb92ce305c3254cf98e4e1e6267bc93d09c6115c4588cf580d2205c099874109f61072679c41d026601a2678cb3707fa2dae4288b4d16d61542659ccb304792b5656a8b15163606aa677cb9503fd33b64708ceb8dfa03042b4898899d304744284ce786e60d12672c5d719b6205a671c5d919c325641008cdf8ce60f9c5ba4cdd930a21b266dcc7308ae1bf44c485690182238406a86db03c215142be84330e820d3427d8727083a1e6409983b700d2059c2d18921057200d43468405127a04642a78b59111a2dc44a9896f043a32a41434cd9906e1f6266bc4ed034d33563c0820e99a7324434e4cd198020682667c817036a1d044004cc39986272c436843d16f2115c37e89890ad2030447080d5102d333654583be9997209c51b829a96ff2dbc5bf868d12a62b7c2eb4cc98a022ae413c4cc793d230f418f8cc582c6287411b4cc39696208c0708b7908ae1bf44c485690182238406a8816998332044a94cbf927a138c22b8cbd8dfa205c4c480d50ad223840604cbb9552123265cc96f170e32de2a7871104d532d611e8cb3931215a406088e11963035440b4c8d991a2722657c8cf0e2932b61b0813110dd2d8e614880496e327545b18b7099572f9414b875b07652d661988655072e153c49e87110d1a2d62654caad15622d8264bcacb05de329c64b826e994f2b2c599843905de1e2a652cc970f15328e1a889c899431dcc49f4c9f838a20ac4a486cf099132763528c9b86e60fa264cc8cf06c1325e49f877313813256276850e992719e411b4c918ee6076a647c6cf10de2524467882b06c2071460685d2991b0d440094c8b86ce11dc0054c8993920d444db4b8195662ac44a989d514062dc42468b81079e2d64446868d190a1952643c96f12a52e1e4fd89fd0bae254c3468b86990b24f42a74c8396de138c22b8192990325bc10e4b75832620ec0bf8b7498ff0ff41668b4d18fb0b041c14c7b98ea1c2263cc24305820e0c206855110a131de22f85a907f931d64c7867a969b2d340b64b4f969e026a639c7e516e92dbe0578b6e96e7216c5b94c718cda22b2637c099123931b630882b498d71d942284c698a5e074a633c37d006131964d0868698c70cb43ef4c6189be05ea62fc8c10b6d3176127870e98b710040554c59926a188a62bc2d10f093156236811298a70e3c0234c5192da194a627c3030f5931362568148989722242c04c4984321b7a623c3c900f5311606d881e988714540df4c4193561a4a61fc3390fd530f646485c89877096c38f4c3983062d6a61bc5c116b530d612b8b5a98671c645ad4c3196b60f8c2ef4c2f96b602542ef4b0d961a2d6a616c52b16b530ae0e78b5a98530de45ad4c27805a2d6a612c99d16b5308e3418b5a98430cac5ad4c1f8fb62d6a60ec4dd16b5306e0bc8b5a98330a345ad4c1796b61d0c5ae4c1596b610d45ae4c1396b6035c5ae4c1196b6144c5ae4c0f96b606f45ae4c0d96b60da45ae4c0b96b600545ae4c0996b626a45ae4c0796b61a445ae4c0596b60cdc5ae4c0396b613945ae4c0196b60fbc2ef4bff91ee2d6a5fec5e916b52fee1448b5a97f319b42a64bf78cda0e525fac66d09020d5a5f9c6b516b92fc61cd8b5c97df01345ae4bed92e22d725f5c65916b92fa61858b5c97cf2d74019827c94af295c5ae4be596ba1a2413e4be3926e2d725f0c62516b92f7e1698b5c97bb1e1c5ae4bdb88de2d725ecc11516b92f5e42b8b5c97ab152c5ae4bd383ca2d725e8c39116b92f3e5ad869516b92f365ad833b16b92f2e3f68b5c97932d742748b5a978f2d740c28b5a978b2d744658b5a97872d742e58b5a97832d7412e8b5a977f2d743908b5a977b2d6c2098b5c97772d7405a8b5a97732d744a38b5a976f2d743198b5a976b2d7416d8b5a97672d744bc8b5a97632d74129827c975f2d74389827c945b28b45ae4bad96ba099c5ad4bab88362d725d4c0bd16b92e9e4a88b5c974b18f45ae4ba385ce2d725d0c79316b92e7e33681c896d32da408c4b9d8efe)) (q (ReplayFast.packedGroup 6 0xb046bc87f5008213cc4a7897f0df220dc3ec80a703c215f411a88d91ace117c5908b910d720e1c56b8ca9043a2acc5588a7d15060ff416688170b520e0c3a084d30e3613ec475877b083a04cc0c980691a0a336c2d185d7057217bc5c0896f08e6169c296802f01421c946f78523028537f63848c750f9e16a435783fd14fe2f9c16683830e361dec5358bef19992e6e58a8b0f02862ffc61b84a09bf331bc6d786db008a187c26d8529012619a456e8df105fa0b944288b4d058235e43fa804109e6253c4bf86f9106e1f64053823511b2359c22f83f1167615d416f83870a422c545878df70e1231d43e785a90d5e0ff45f38a731bf22e6a6fdc3f1162a2c3c63a87cf0b521abc1fe8be7199a37e65e78bf102862ffc2504df783c215f46b3845f10a22c845c886b9185e2b5c5078ca9043a2acc5588a7d15060ff416688170b520e0c3a084d30e3613ec475877b083a169c099819300d2341466d85a30232175c15c8dc30bde2e046fa852d005e25bc31f80a108e62b240e28bfb0e4937d63a588b3005d37ce6d786db008a187c26d8529012619a456e8df105fa0b944288b4d058235e43fa804109e6253c4bf86f9106e1f6405381e10afa08d446c8d6708be2cec2ba82df070e14846178ad7141e32a458a8b0f15662ac431787b708f60ff40a185a919f62ffc2698c7518be23ac38488170326341466d81190bae370c2f7899f0e960714564863e9be32b5c54083fd1b5e1b6c022861f09b614a40498669150a205c3848df118ea23642d4845f1acd37c656e8adb15b21e44172897f05fa1be45038193106e175c3ec80a719b537be62d8b15161e049461b87a496fb11145be88509b4f31146008c3d1b4e1ffa6f6c5eb069931e65438a85150231e26f5c9cf139a19ac161822d141931ce63786f096df2dbc1354b65988208ca643ca63175e2efc6434cbf97ca03e452281fc99672ab414385450db631040c98cb3197e222c1a44c8383262b8c56e8457190631cc5b24de9874a11026f3ca4517ca1f4c1d2874d03fa35ee6bd83d499c303546704de598da2f245de898c9bc7283c0f84cb98dee303448b4b598662101408c8b591b820a542c1814d16c22abc56d8ae11972254a6f0c6fd131215a406088e101aa15f444287410e7613ec5ec8d109bbf297c52c8a6d09ee12da6eec96f0b05321e3fd8bbd03662e7c26a82a296ff27344ea89db13fe28144c28b7716c22dfc2a7821d15b2321a5bfc9ff140a2dfc1354ddb92521b6451e4dd990e6125416183f3045a1e5c0fe8065143e285c5064dd7810637562b684949ba712542b687969ba31e444bf4dcf8df220da6e6ca2d04052d3e5a782cc9b9719b40f34db5985e2fec5668747038936765bb8d9d04d5336605386f919b12e2e31d83ab0b3a113c340870b16722764143810d032615f466186db0a8a029c3ec88370df225fc4a782fd171636d440b4dc998aa2c4458982ba9b8f11a45de861a9b4b31146d24dc593fe28145bb80fb0dfa26242b480c111c2035440b4dc3809212c40a68b71072e254a657cb050f1632bc2304b8d8b1a11141a080bb03ee0584158802b0b66214c3bf870b050e1a045c6844f09e6167431d83aa9b83038421e882310da272c5a54dbf94c231e663c8d4596d631ea5aacb551a8936f637483ac9b7715141094db993121bf26dbca63188a2ebc4c58135125220bc34f8b9f17921fea6dac741057234ce27d8cf399e6168a5bbc331127a1c443468b769af335e46998b8c9b672c3462587f898fb2c4c5878b330be61e2a5c4ca87171231f41664db183c215f26d7caad1986064a5c2cb0d1896236a5c3cae715ca2b8c56e833116b22e1c446826b16e21c445c289529b5b01ac5df87c896af2ce459b8b4d84862d3463a8b5699db03546764dab99c6205a649ca550e96324a6d4c47706cd369e64688049b4b1ebc5b14b5f94ae312c5228bdd089a2d7a6d1c425181e239a6d0cc450f5e36626cdcc4b17ca366a6cfc7770bce04226cecacd185e283c3a5851b00821c943a38bfb0389366e4128bdb0ac9366660088051b2f32345bd4ce799ce0fa26cacc5b162a2c3c67d8987196b32d40ed4d9398860eea6c8cc3d148e151c0b14d8f910a1cea6c6c2430c29362e58685d3025a1fe26c4cc3108722ccc4234d8785be26fc5914d85961a0f643e181909b07059c4904d8198962c343fc4d0386a2200a5cec2fd1a1a07dc0b082b1005616cc4298b9d0e162e5c6814b6b966a0ff45b582cc9aff27346294d7d875a35ee37482e89af329841664d77883a124a6bac45718e6175a6b9cb95136d347e42885511a3e10326b8cc571151344620e8d11069135be1b980a89a3f2ce468f8a7d14fe1c241668c7519e30e0c12182c09a3f347c6784d6d97e227125c8cb91038d35a62698d689ad7117c1f88d698b521f3c5ab4d6790a22c840e38a61059a269c0ee89431acb1ae41114d638df203d26b0c2c300122a226afc82d09e535765868c4b0ff1356e62d89c49ab3269c0584d5789da06c26aac4ab0e75354e5c684f29a13167468482869aa31f1c6a7c59d0ec2083a68dcd1b10a1353640b874109f5352e05283fd169a18526a4c45f0e12351e3e783f09a8b134c12182c107060b32697cc790b1a11141a0863b083213cc17e882d1a5e1bb253ccc5b14f1338e2888ce299c306646704cdf90e2) (ReplayFast.packedGroup 6 0x33b46414b818cd22e760498dab8a5234f626d861f1a7a0f0c6d54b8d828a37ce6f98b8d18f22e72575cc7905f937ce68f8b8c9a7b011436d838d1a79330e66186db0a8a2acc1434b7983262aac5bc4cc383262aac6614d3d9b5e0a1a5aac68f16aa117a5a5cca9050d276e4ed8d3d1695276e55882869903064c5548b799b82115c5bc4b4b83262aa46614b6d96da2d2a6e2cd691b8a153a6b4cd691902276c4e68d669ad327546f889529acf26145b04df19be2359c06488a106ad359e6b388090fae03226b3c00111760d5a6f8cdf11ace00042d883569acf202419480c89be303240ae835697a7290c6228a2d118a2f4c2b54d7998da09da5b8cca9043a2acc558865512de22345b88952969b21445a682c11af213cc6d786db008a187c26d8529012619a4654821d15ba2cec2ba82df1be20bf417288d91ace117c30a87f5129e25fc37c8235106e03d43ec80a703c215f46b48df315d6205c3a084fb083a04cc03485a303260ae45c0896f1a0a11cc0f0857d102e1d0427d841d026601a42d1819305720cc4654821d170225bc2a78711155a2b5c5588ab319b6175c5018b5916fe339445886fd1312124c2b480c110020d5410386d7070e18ac1a28521185e283c5898b0f172238047018a3f15f62bf4585863f1376043c4f687470f1636746b84e0398de280c6258207162a2c3c6fc88db181a303c6118c250c42309c62483490e4a06d405284f51c0607ec5d1877718be0a943d281429723205c0f0857d19ca32a45598ab10e822e4427d8dc3083a0464099840500d20cc42d182b903252e460f0857d0e8213ec20e862b068a30bc5898b0f0dfa26242498b91184e19746fc8a3f15f62bf4585863f137627b43a3878b18ae1f1c66a8162972314841a281e10afa1d0427d841d026601a44588e0110a22c845c886b907be0e1c1a98627014a33fc2908a0f1b6933fe3928cff162a2c3c63a8bed054a133433b80a314ee350a63ac14301ba33ec5ff84a118be2f3c38384cc99ff0d246008b0719fe2b5c5598ab118ea0a945d287770212286c2eb8cdb032531d66178a0f162a2c3c556814301ba33ec5ff83a1038a2b245fc4cff99fe2c8458f8b15161e319c48a8dff028603741d08cfa95d737cc6d786db008a187c26d8529012619a456e8df105fa0b9446c8d6708be35a4357835512c221445a682c11af213cc4a7897f0df220dc3ec80a703c222142be82350c2a2c845c886b9167615d416f83870a42229456b8aad1b822de4654821d15662ac439d8be515d636bc0f088850e76359c22f885116422e4435c8c750b520ff453f82cd07061c6c5f28b15161e1dec0e68a6b1bee37ec54a841102862e6c67d80a518be2f7449884cc95d71c2454182cd102e0e0c3a0871b09f61074099819300d2115c6828cdb0b4604642eb82b91b86114c5c0896f08e62bac6d788850e761f4c3bd4aeb95d62f346f08bdb17ba1c940528bfb05ba1dec3058a530f5e0ecc21f863e95d7114c5f28a0f0d9a20946da87249c0728b432481390fce0ee422d8b5c99cb2ab46e08b7908ae064a6ffcbed054a13326fecc67122938065078e010cba02945f18db50e4938065e68c2f141e37e4583834917be36d43924df798c203746668bf1028537ce6d786db008a187c26d8529012619a456e8df105fa0b9446c8d6708be35a4357896110a22d341608d7909e6253c4bf86f9106e1f6405381e1110a1fd45908b910d722b5c5598ab1008237cc6308df71c022b744288daf0db6011430f84db0a52024c3348df105fa0b9446c8d6708be2d341608d7909e6253c4bf86f9106e1f6405381e11ad215f46548ab3156237f46e181191a0a064a6fecc2f15ba2cec2ba82df068a21445908daf0db6011430f84db0a52024c3348df105fa0b9446c8b910d72359c22f8b4d0c2a0b046bc84f3129e25fc37c88370fb2029c3fa80411bfa37cc6fb823515ae2acc55888eb0d5e37fc1fe85a918ea1c2454182cd07061c6c3bd819319ca318405381e10afa32a410e8ab31406254c4b785ef1a0a380c239874b15d62c2c31f4e0398c2169c0174e018e762f947008daf03c2221439d885116422e4435c8ab315622a0c166881707061c6c3bd8a530326336c2eb8453195538063848c750b520ff453f82cd102e0e0c38d877b14d6294c0c98ccd19b62efc2eb829700c935a66b483f09bff318453f8be7059a0e0c38d877b14d633345f888ff028537d614b8a51076628ac6fa4aeb8bde2bac6fc8c25184e1c9405280e301120dea575c5ef1b5e029c0f088850e760a5c1bd88a3005d37e662585d29bef2d341608df69be736bc36d80450c3e136c29480930cd22b746f882fd05ca21445a682c11af21fd402088d91ace117c5908b910d7237cc6fbcdf71506135c6a14df78e1231d42d483fd14fe0dd46a14df39b5e1b6c022861f09b614a4049866915ba37c417e82e510a22d341608d790fea0104279894f12fe1be441b87d9014e08d446c8d6708be2c845c886b9167615d416f83870a4237cc6fd8df70e1137ee63a8dfb0b520ff453f8a6b1a8537f66378dfd18c237ca6fecc6f1b5e1b6c022861f09b614a4049866915ba37c417e82e510a22d3416088d91ace117c1f88b2117221ae46fe8df915d62b7459d857505be048463788611b5e1b6c022861f09b614a404986691be20bf41728851169a))) (q (q (ReplayFast.packedGroup 6 0x33c667882cc9a5b0b3419a82d8973b0bf42528b9d129e017a685c2fd0082342c20c4d0585fa11146824b5b96b60bf25c0cb8105ca0bf25bec143041e2df46964dab9b5608d40a14d2182862df46904b5796ae18341074d3d841e358c69e4dbb850e1cec6dd8ce29a0f0a1c683810c9e8700d42eb4f4187fa02942d4876e9a5734ac1fe4d47814a1c246a3876e9b1b36340524d0d9a1a157c2524f3f8d8e12926b2c8511aca07725a8c8510ef62d442a84d1d9a3a214279ec851009e021a79dc89703b933a667481dc9e730104222869a9aab010441687f49be737cc6aa4a3d8dd215dc51e4b9f8dd2111c5cf4f378dd20f5279ac6e90f352f2e2b6836b1795275e2b6809d13ad3cce2b680eb173d3cc62b689769e5f15b43324f2d8ada092259dc1310f462cea582c13108c22c12795c1310c613ca609889c69e4f04c42da4b2388ee06e45914f2588ee040458249d988ee24044ec4bf588ee1c8c5fa4f2388ee039a790c4770b353c7e23b86469e3b11dc3684f1b88ee100a78cc47708113c5e1a88365164530661a8807918313c561a885f513b13c4e1a880b717e93c461a882309e1f0d4439a4f0d86a2092a785c0bf027e28f2506c0bf0f7628326f1c0bf05c2378a784c0bf05462e7a783c0bf12a93c1605f86429e0702fc0ba4f01817e07e2544c91b10222a2277fc91b10fe28f2666c91b0946333277ec91b04413bee48d81369df3246c3204ef792360bb277ac50d042e3062779c50d0ee22c12574c50d09e22ba2778c50d03122fd2777c50d117d36d61b980251b693bb61b9857516753bae1b9848a9dd30dcc24c4de18c320cfc6f04ee78c3208b45064ee58c320cca771c61910cd3b8630c83c09dbf18643944edd8c3212ba76dc57906be2a2276cc57900322f2a76bc5790b2e283276ac579041a3332769c57910ca378a768c579105e2e7a767c5790e653b362bc82749d9715e432d4ec98e4a094416a4ec78e4a10142394ec58e4a24f45b94ddd92a618fc1cb814c9b83254c31f8ddd1b813b0e3b9887d16753b063b9801116453afe3b988fb18313af63b9853b16093aee3b9826315d13ae63b9863517e9350e1238d429d6f1e9c6664eb591023332759c14119993ac63578ccc9d5f033c5444ead835a2a22755c50b15113aa61798bca9d4f082c51e4ea5893628f2751c1271bc53a862418de29d3f1e3c6f14e9d8ab2378a74dc56f1bc53a6644f8a0c9d2f056c5064e9589822832749c753173d3a460378b9e9d1f04f459d4e8d85ee2cea745c49f16753a2640c8b229d0f0f1c60c4e85908a2c1272ec9751cb93a0e0c68ae89d03235c5744e7f8526276273ec5cf17e939ee0e388d89cf31f640534e77903a13ea73ac405023135b639382ea96eb26245ba4b6d89622db26dbc88d16db0f3c5b64c87990e36da64bcc3d192d2e466228b909b2b31946ca4d3397da34ca6cfcc411b3d37fe6368dfe998b30f46624c5b98b635b2739cc5b000939c663280669cdf319418d4c5598aa0aea736cc5508b139ae62a876a9cd331044974e67987a13e2732cc3d11bd398e61e87fe9cc3319c1574e5f98be2262623cc470221397650887b89cb730f43e04e59988e215272bcc470a91395662087769ca731b42664e5198b61282727cc2f03893936636872a9c97316c3d24e4998b60be2723cc650ce1391663287c49c8731041f04e419882024271fcc65099138f6632898698bb31740774e3b9882182a4ecc9d9087538e6636898c9c6f311c0a54e3598da1772719cc6d018938c662f85cc9c5f31944cf4e2d98820422715cc41059138a663281d09c4f31942964e2598ca0dea711cc6d0639388663686769c3f31440474e1d98a2244a70dcc51045d386662a840a9c2f31bc1ce4e1598de0142709cc6f0d79384663286849c1f31940174e0d987a08da705cc510b31382662886f49c0f298c3fd4e05987a22a26f0ca110fe12e6e61e84c69bf730f42cf4df7987a058a6a1ca8d0ee929de62a871698eb30f40cb4db5951a264a5c3cbe5170d37e65868df8997f312c65f4b8596162e126f1ca571bc537366228dcc9abb30946ae4d8b9896362a5b1cc4516c533ee62d8cfa9b4731b46d14cff988232e25cfcbaf173d33365f38ccc9b5b31b46d64dc79882371a66acc5b101a2f242834cc794aa331a6d2cb091b4934be5308d2e9be337c41d84dc398a20fac0ca89129b3b316c52c8a5d06962eac2834d71961a30946fc4e03995e30546c44e0198aa24cc44181d70b7d2e465168bdf131532be6188ab116262c3c5998ca705de2b2c21c8255195e143451785e10a09349e0a188a7106d36265458b13161e329c6c48d2708112dfe23b85a49a67316c46e8449138934565458c3103b614fc3b983510d3a0b1c6fc8afd108d2e1e6258065047615926f7cbfd1bdd2dde5b8854f16ee0ae40c94b67988e1e0a5a5cced0db6205c0f085450afa2d2c5b38741043a046427d8b87083a34540c94b67902e2d9c3a08d330ed12d661a8870c9b3720e45228d9a99b7089c1538b4c95d7129441b86c70df132ee5fa83730f19337635289c106e61dcc405853b160a2b1c517850493a32b1c2824dc18bee0a5421e8dc113a2273466e4dc1997637026c1c7270f320edc6c14b5782c22df60fb8d0d9a1a02ec1a08b7d05822d5c2228aeb0b19338e67188169a0b0d0420c4ced902e) (ReplayFast.packedGroup 6 0x381282fc3871a2e04147948d3b08ca30bc5598c2720be0afc41f8b4d0b223e2c5808fa6a0bf309c82f8d79168641de2c88b4ca0eb41bc5908f3b1aa941ce52783fb0a3941c65b88ce519e634447a38a4f07f62e44763506f9b5e37445c08dcf1ff941b67798a2f0a1a17844e8506b962a2c3c61c8e50a0d313dc7484fa79dea2ecc7d350679f2e270473150659cf62c846b25063900e39e46a7810b032a332c7c8805917de36fa830ce691e5a1e5a82fcb151622317282ec5170f8e39c282dcae115be3ae282ccc790b19415e5278a53168a34427bac1390c3a3e445df8f74a0ab18bc2928eb0a0a730ac4fc50519c9e40a2827cd1b166631fa826cadb15b22fd27dfcec71f7e2dca825ca01140e348c5b7504986fe3d825a2cdf31a992d265a48b451cdd2de65718eec990333946408b791d71411e5f68e20a08b3d146ba8ec515ae24145b74b258fa607346a24ca59852086c58482ef159632a46cc8b7b0f9a2af44e080131d82328c6528b251aed329661e8b1d162e2cc456582ef194a1ffa821c21b11163b1c6e0504193d226bc662503f96ca2e547be503d9a462dba81dcb09043630ac4cd8b7b191a35da81ccf451aea2b5c5b74d379a6e2d927f8cf471fe140de67b8d1ca06b2fc47394e258bde3892819cbdb1c5940c65ec8f62a05f06047b1502d9f4202146ed502b959a3e5a73bcc851cee33cc8148ad71a4540a67a38cb6a04f29b47525025887e0f448105023801e349a810cf43196d406e7a3901aa03f30ac664501d9aea3d144fd8b6ea0372dcc8098ec4a03339d44d28f4313f6358a80bc9cf13a640564c28d0ea02727ec6914b819ba22e046e790119cf22d2a807c84f1f2140364b08a730c5e12cc7588bbf1ed1402e2e38ccca0132fcc7c8500793e22eac74850059b6a0ed4722500386ea3ac26b5c4d31ad5400663b8a8318f531666748f389ce739cc62d842318b13ffe6588cea9ffb39e47f54ffb92c2134c7838c771b1a009c5f48eb69ff334747fbcfc3150e33da7facf47140e28047f84ff394b2296c71486b31c4d3fc67628b7315ae348a7f7ca5f14b229b425b4fed940e35d45008ad71e8a2dba7f5c1e11a7e15f47f4ccf51f8d3f9e5fd8e3a9fcb2dc47604fdd9fba31fa7edca0116de3f6c5038f43196e2dc46838d230afa33d27f1cfdb140e3d0c7628ec71a462dc47ecccf31a0e3f62568cacf15a22d927f0ca8515023f7e6c68d4b1fbb2cd463d4aaf9be635346798a07140232147e2cfc51a4537066e08aaf0c7e19540a64aaf95562abc5b04fdb9bda360a7ecc57d1a993f5e5988cdc9fab1a940098ee9172a364c3d58b649fa711542548fd19cc63f3e5cc8b649b432fec5848acd16c636843568fcd8b0e3e5a7e5cacd185e2b6c58f8b3119ba398c5bd8abd0b0e2fd47bd4fc998463d327e3ca0714022dda7e2cf4715ae32da638ca0b141237c40fd8c709f872a1454084d316a53f067e08a09140e28047a38d2315c22b7c56b8d67196e33027e0ca09140232145b78fbf95b62b646608d669f7b2b2c33a8b7a9f772c1c5858d1119022de46ee8d66993f283c6178c9e96db018c246886d12a618fc12887890d622db26facc4b18ca37d269ccc45180234e2647cc4b161a323a638c98500c631c26cccb09188a36626dbc063091a21b44a983971b6d3ee6031848d10da18fc0248b6c9b432c246148da09f6f2f94625837f0ac9381e5d886e9001a381a7daca2f0dd2176c4ad4fb3976215b44dc8e069f632ecc2b686bf0cbd34665458131125634627d7c4770e6227427d6ca2f017e066c4ad4fab945e246c471895a9f53143446380b29c9f283c286829f1c9d3e9e1b9840f01653e961b9880b13a13e8e5d9861900a6197a7d0ca2f0c32107c4ad4f9f976215e434f8e069f3b2ecc2bc839f0cbd3e6e545877308c634627ccc773019627427cbca0f0ee620ac7274f95976206cc7034f9397620d1c7034f919762068c7034f8f945e09c44ad4f8d9516040c68c4f8b95160b1c68c4f899516027c68c4f879516185c68c4f858b8a02ca7c1c42b13a13e0650785211c9d3dfe50787511c9d3df650780e91c9d3dee50784431c9d32e662086e3095232e26ffcbe31bfd377e38089f11bbd36166258d849ef32b4461f82ce9eef313c58881769eeb28b462283b89ee728b462286d29ee328b4622898a9957294c6258caa9edf318c58c80ac98a7297c6294f6d94b2318427349f5987e27d44094f6b97ca312c3664f6997ca312c0324f6797ca312c1d94f65945a31144c54f63945a31142b54f6197ca312c0fe4f5f97ca312c2b24f5d98d226c27adcc430a613d666258b0d11b53d5e62483ae9eab31243654f5398962c340c84f5198c62c642dc4f4f98762b144574f4d980231144024cd1988a33427a5cc01188a23a2664cc45180233226bbcc45180209e24fccc451802140262ccc5913f2257a687c063091a21b432a8db69aff297c6bf4b8d902e06d45c685eb0d4d338640b8ce1036937b640b8b8d1bd935b64dd83491ada343a5bac9bb069235dc5ba4d13937635b46894db9937635dc6dc4cdf9376030466f4cf9869233e41db84ca9e930d245ba80c10ad1348e0c98d230bad35d66ba81929b07360c0c94f4783260ae41984f458326115c2714ce384d61c942de847296e709ac392871116e5358e13585bd023135661668d590ef5)) (q (ReplayFast.packedGroup 6 0x43de4f682411c1942166a98d4d0afa078473c8b511882354c3809084a1af294c86b5085a10a434456b90811cea3d0c6a98d1f172e0eac68d8b5514c243dc62f875506e20f5c6938b4f17fe037482f51358b5a19fc6a251339aa6346c5aa880702161472898ca6d1aa6346c5aa8d1f172e0eac8314d518f02354286ad0d51c7544be52990e6a25b2dac895c4111d61430e5aa8c610522037463f8d2714e6430a894cd531926447c68d8b550dae420c89489ed16a229540b48e0ca25331bc6a98a611a9a15f40f08e791a3e2e5c1d58d1b16aa201c6f68cf121a226945898b0f21023b245fd8b51164a29b45a28acd0e8e3dec7cb8f190d3a35c451f8afd160e1e2c6898cf918ae1f1c6a7909387f6424a893cf191ef5420e56b8d1b16aa1b5c5b88c851e8e348c73a908116a229540b49082a23f354c6798f471cea447c840512587b212fc5a65123830207ea88fccf316e2447c8145121984637e288fccf316e2321456b8d231a362d5436b8ce513da36e488eca472237043c72d51199aae37e288bcd4d0afa078473c8dcf16b62cdc59c90a0a22b35342be81e11cf2373c5ad8b37167243aa889c4d706ea351286bcbdb21ad40467fe8d4f2021428e5008d4d0afa078473c8dcf16b62cdc8514aa792c2429c5e48bbd1ed23dac51b8aa7222341546a2510f8b8e2daa512c4cf1c5e28946e350eb89ae0dd485050fb940a280c87d8dc7174643aa886ca051406081c87890f503f5428e59c90a2a21742dc8715033940a280c87881fb174640ca715cf471d8d3ff631d83ab1b5e34f46a78ffc94572dc47a38ec717b62ddc7e38c9d14563da47b58e2f146e114c51180f70c1e1d8c6b08f2d0c5e38ac6664c9d825e3be43078e2f1c2217bc3178d6094572dc47a38b771d8e28ac5ed8f6a9cdb32747365109948a2f6c7b450e99c5e38442f790e895132e8481988b90e0a2984544510797521c7474d5105986e04147948e32a20711ec6ad50fd95ba43f2673cce71cd9440652d8a591c5142ce5b88fc720522b745ad4aaf9b5e2dc46f98d8f155e078473c8dcf16b62b7485950d3a1a643846a650ffa1a2269473a8d631e8e2b7456b8cf31e8643f650390e2a1f72f7c71650f99742429a715cbc91c5543b68768e2ca1ef2814501820721a226945598aad21e22db487acba321e727c483450f1831e371a877cb3318fd2c065808b76a1db2f8c5a750eb831e07ea874cc7b0c5e2daa873cbdd170e3da463d802716d5439657190e396b63534870cdcf0afa39e40f050df98c2145c74d8ba91b5541fe73a8d4d20fd42e64b08a5113d642e47b450dd98c2145c74d8ba91a4d417e56e8b9707562c545878dcf1a4e417c79f50db82d23492820c7d3039a4282867c9610dae29444f68e5b144e433c7af9041177a3a4286cc85916992a2677c8a0117422f6c7698f69170e2a4c54450d7964a3da286acc171c65434e63c8d1f16b543466f68d82a19f27945598aad1406078c6db50cd89ae0dd441a8fde97371b0c0724dfb9bf628d45cd50cba0de41945aa8ff71a3635346a9857d03c239e46e78b5b166e2ce46b550c993d63832863c5c72181431620890c397e23ac285fd06f20ca42fc67b50c1974227cc74d50bf9ed22e1c63d8cf118ee073469250bd97be04e45218f63030207ec5d189f106c63a4285dcba303f542e65de8e9aa16f2ce459b90b599e242b68568c7e9fd32dc48588c84a16742cc5718fe916b542ce5b88c851a9a33cc858cd2313f640a2857cd4b1b1a42b653e8c7aa15726946718ec7215327ec7a14b9194862e42853c9f3128a3a6a852ca4510723d9a851c525064a428663d8c76a13f1d6c6558a2b1c1d4276536851ca13736bc5b88fc71e8e3b1c485907519262d6c6e78e7903c2363c5ed8b51213341d468d8b5512c2294c5c38f69039a36fa84bc1391baa423c3cb8f68a12b29b4849c6c3088142464f68cc49beb28144f68a5117ca37d45028a0313da29445f28a271452078c7b381fb025e0ba477c8baf1f4228f430790909beb381433586c913023c0477c80971ed237d45dd8909205942464848e0e9b7b296c52c8e0ea11b41bc8328cf714a2283c5bb908d021e20e48478f6705d236f46fd508f89a614941928b52a11b1b5c528810f1bf5422e7cd84ff1c6542266a98525064a36fa843cadd16aa346c6a68d5319b315f45ad8cd903c141fe6798f46a10b2b5c5b88d1b1bda2d546c186d7134a421468d8b5512c2283c83f8cf3168a2f6c5a88a53170e3da40e68dbea10b3b1c7648f471e8642046798b4514a22d44841ca0514062acc5568cc71b6e078c6fd5081956632a45568fb99bba273c4e989d51f7141fe5598ca91e8e2ddc73a8a031bba27b45028a030dae2e6c0f181fb20fb2e8c834507b9e8e3534679505fa0be33ea649cb2118b136c656e8b970756340456b8b711aa641d45308db120de419467b8add172e0eac6808ad718be36bc58a8b0f19f6324c7f58fe31cf226440448dcf1fc2417c79f4c9398be2c3c58a8cfb141e2b745b88b5b1b9e39e40f0857d1a9a33cc7a38b771cea3b1c4c88089173a417c6548a0315663774837906519ee2d3c6c684d30dae41bc83289ed192634926d8d07901da3f8c7638b5b1e8e373c6798e791b62353283ccb97075636bc6d58d271ffb3ff45ad505f986e417a580ca47021e37ea7d3ca47021e) (ReplayFast.packedGroup 6 0x2d544038a6119e2169c8898a4914da039428e83a518f62dac53291498c5e3ac286ecc991efd44fe8a78d531a362d544b090891ecd44be7a18e74a1cf18bc539899521cd36be58a8b0f17fe30dc725514f9aa6346c5aa896114c233c46728c93229e44dc5a88daf228a2d3c8978b451b7145168a28cf0a1cf2fa47584daf94c2354c68d8c93229e44dc6d790e71b1e078473c8b51227e347c5cb83ab16aa2c5458789f3220e44d486e91491a4e2d3c67d82a7044e2cec082514fa27e324c6a98d1f172e0eac68d8b5519ca2d448a78f23220e3d746da8d531a362d5453086c1169e430c63f8c391b1136d66938e7903c215f46a68db89ebb354c5a8913f1a362d5436b8f5d1aa6346c5aa913f1e46441c8a78c5f1926081c68f8b97075629846f68d270d8207b45a7905f1a263d1a861ca6d0b8e2fa48614f23a29e354c5a8913f1926347c5cb83ab14c2346c6788b5516e22c4c58791071e46443c8a48b0b226a2d3c61386c105ba37e4693800b1cf23c640f08ca70afa31fc6a690c7228f33cc715513594c2354c68d8cf1226a451a8a7cce5229e324c6da82ef1aa62d4489f8a0f14c2346c6788b551b5e2dc465a8e7903c215f46a68cf31e8e3fa48878d8f1616380c63f8a7d218e31ec76384712299453e65a8e7903c215f46a68db8a21f27cc5248961164a3da47b38bbd01f23a6c8878c7a9b6b354c5a8913f1a362d5436b8cb51ebb39e40f0857d20fe43268408a5502d2432265acd531a362d5489f910713e6283c6498d1f172e0eac5598b1515622c3c65a90dd1a4e224467d8465020a324457486cf1c8e11c459d8be398723462791cd531a362d5489f91070dae347c5cb83ab1e46317c89f8c931aa6346c5aa82070dae298486889a50d8207b45a78e831d922e845f18e2c9e47349c73c81e10afa41fc741d0810482420a82fcb711d8e2e8482f514da29a35c265acd1b16aa441c4f98d1f172e0eac58a8b0f21ba32d46935145854e089c856514998be44fc6498d531a3e2e5c1d58d1b16aa081c5308daf16e22d146c78cf303c23d1c73c8d270d8207b45a78ec717c62e847164cb59c7e32d467d510793e6441a841d081148e452e8649080a27f324c5308d531bda346c5b8913f229644fc6498d531a362d544b08a6119e2420c66d9125169e2d448978b45224a36bc6a98a611a3633c45aa896119b62d3c5a8912f1b1e078473c874705de2b5c68f8b970756081c5b88c8516262c3c6798f471a46452412a8ca7169a31fc8a2912d18be349c0f6910d1d8d45166a98d1f172e0eac68d8b5514c22dac5a1912d1b2a349a841d13f15922b5c6498d5316262c3c556908316a20bbc3a39145168a2c2c647913b1cde09546538b4d169221647ac800b1b523c747a78e64a29740a4679914b226e2d148738d12a297354c5308b71205233cc6a6857d03c239e468d8b55100e347c5cb83ab1bda33c45908aad16a229b456582ef1a2629248a28b451616452c62f8e831c0631fc53e8c7b0f8611c47ac800b068a355c6d48d351e363c7c791849116f63994737891f0a2e3d746a78d271b6a20f4361912d08822d3c6338c2708fe0b7407f914f17ed3a0e5b88cb72052354c68d8b55040e37b468f90d1134a2acc5588e831e8632646b88df919c6308c87d8cf8a2972c2c1778acb14c2354c68d8cf122962c2c6a98d1f15662ac45568e811d0636a478d8c9916f631446b88df918462fda873cc6f1aa6346c5aa896114c233c452290e71ece2d3c07c82a718f5453e6c989f8a29b32b4722514b9c0631fc53e8c7b08e21f0c7228cad1eb145265648e4f175a2ffc5fd8d271d8e0a9482f514794da354c68d8b55100e29244278beb1f2214743a687f3074a3ac46df514594da354c68d8a6119e22c9452991438e0244ca896cbed14da1044861c67f1d61447e5d28c5b91ba316a5c8cc9f1c7e305c0ff8d031af1435e46e8e1ca10733946dc8c930e8e44fc1778d5314c2346c5aa896116a233c45b88cf31e8e420c76390d715ae2b246d78ce516262c3c5568b911a222c2488f81e11b1e44ec6478c2304aa39bc6fc8ca700162d346d48f1d228321647a78e649723354c68d8b55027211ac5c850839aa62d445368ac91926346c5aa880714c233945898b0f17f60bbc3a38c9f1f2e393c16e89c10d3a09545a78ca70f1631fc57e867f17d22dec6b88eb10f5e070c688905701461472842cc8f1c7d447e56b8b71190a33cc6918ac91926354c73c8d1f172e0eac68d8b55221a317c3aa8d2722532ffc06e8c9ea27f324c86889a5227e44a46a9911f1a362d5436b908513da2d4452a81691c1944a66b1908113da354c68d8b550dae2d4452a81691c1944fe86889a5227e324c88f8d531a362d544b08a6119e244a466d8b4f16a244948978b44a253354c68d8c93223e44a45aa86d721062d448a08a6d159a29846a98d1b1a3e2e5c1d58d4d0afa078473c90c315ae2d544b08cf121a2269473a8ec91e862fec7cb8f7b1c9e1a7478c8465225a354c68d8b55100e37b45898b0f1ae22bf4583878b19f2315c839512d968a294c8738f691ece2d3c5df84531bde31ec8968d26a28342044f68a5502d2383289fcd63210227b46a98d1b16aa1b5c5a88a5502d2383289bd13719e144f633f82dd169d44ee6ab8e4f181a37e289cca690216110289bc3d9097e42b282fcbe31c59)))) (q (q (q (ReplayFast.packedGroup 6 0xba479b884f0a3943a683a8d1b21a62d54679896121d2348a843ca5314da31bc403810b0a392a9e5308aa716a241d2553ce03154e29146fa4aa798de41bc8328cdb1a4a2d545a7896117ba3da28a7ca611c062b5c557914f14da294c553875b0b4e41548af82e91e6e042c28e4aa79c062abc8a78aa70e02294c536906f20ca33dc56b8b71190a421c7018b71219e258456b8e0316e232146a290751a36434c6788cf3164a43a469150cfa19e4262843c4d316aa3fdc8438d1b19e641d47a38d2320662d5468d907505de1d1c2698acd14a629b456e8e0316262c3c5fd91531ef6327c6c68f1903da2f740788ca720f23da47fd841118ed40ce7638bdb22ba04bc174879721de3cdc796851d109e40cc6c64aa79c062abc8a78a5314da283c87f8ad717ca41bc8328b71190a42044f68aa70dae19ac36489811fee421c77c8cf31a46281487790a51ed23e845dd8ddaa2bf380c83790651fee2b5c5b88c85210e33cc69190a51be93abe3d78da0a0ab169c3ad8a5314da41bc8328cf71c06258447588071ed23d9c0728bbf154a41547578cf31b7a445a757ca6d14a61d6c4b08f69177e41542d3880701ca3d9c5528bbb11d62f945b88c851f8e348c7578a05214a427c7d680851d4945762698a531ed22e1c0e68b52a13341d484c90d317b6451a867d06f20ca33dc7018df512c2294c56b8e0321a22dc48678cf321fa3d0c7638bdb22122e1c0e6911714be296c3968427040e2b747018ddf18e238047fe90d9175a2ffc716875520f1335646e8cd4a1b30bbc3a38acd16262c3c7cb8f7b0d9e3c647378ca721b143a68528df49a8b2fec0638acd15ba380c5898b0f0e8e0bbc7cb8f7b193e1b3c78c8c5f03da0c347378ca720f22d3446e88591ffa386c8038211110631c45ce50ef839a1f4c6b04aa782d227b47064b91840a3ff43619138a29f41bc832914f1a4937d66f68ad716e232146728db91a26426e87e8d22945733cc5158add213542367018a0f21fe2abc84088b313da41bc8328cf715ae2dc4642908d14a21b5c706508d9fee421c8478cf31a4642346fa512b830240c2867cb71190a3d1c6918d9b1d8d453e7018ad7155e2dc46428ce516aa2e24885896119e6348c8a790cf1fba42946dc50cf959a315c7018b8915ae2dc4642910b19e6348c7a38b55040e2c4c58790cf16a244ac83a514f9712380c8858cf316aa2abc5898b0f229e2e445648fdd14462cec5538bfb2112393c5a7825521ce43ba8a7ce0317122b5c5b88c85221633cc6918f4716aa081c5898b0f229e2b245a8907505de44aa867cad716e232145c48e03221633cc6918b55141e43fc8679080954f31945078add1c062abc84d8a2a96772d5456e83cd11fe31fc83c8a73167542265fd8b551c062b745898b0f1c9e0954232878b1bde2904599907918fe2cee5f8905494472b2456b8b71190a2e24701910b19e6348c5aa88eb15ba19d47fe828f1c1e38bc23d8c5f0bfe3d7683c8f5d169d3f7667883250a4a3f725c8cad716e232145c48e03221633cc6918b55141e43fc8679080a2571d1c8198b4f22563b1c5c88bdd159225841038add1c0629cc0138be91d623dac2088a2320f22ffc64f8c5f1b8d2e4663f8ca71b12095460b8e4ea2572e245aa82071c06442c6798f4715ae2dc46428d2315920bbc3a39033169e2b745898b0f17f6327c72781ed04aa41e4653878b17da31fc5208027225540ce3a382ef15922b747018b7122a63b1c5ed90331eba327c71f9079181a305c5d6886f172238b46c48b3b107e1f445ce503398be40ca8a9cbfb05ba327a8a6ca4b17b22e1a8a7cad716e232145c48e03221633cc6918b550dae283c87f908114a2424289fcc0d1f2d380e6a98d1b14c2380c89f90ad169e31bc8a78b55100e23ac6788b5114da169c8738b6b18f6213c5f5900f19961d3c5518e0ea15b33c43008591215941de3009076a27f453c6a9913f0b4e2d4289fd14f1aa644fc7918b50a223114c63d4e03a29e354c70185a716a1380e7018ded1a2629846a98d1b22222d3c8a9914ca22344448448b0b22a6380c6f68c271bf21a746488d13229e354c68d8b551a3e2e5c1d58b7119ca3d1c8148945220e43047638def1a4e39e40f0857d1a9a36e2844ce031bda344c8a98e03229e29846a98d1b19e22d545b88ce5205236e45a29089154d454e8a98ded1c06344a8a9d1111c062b5c8a78d531a362d544758d1f172e0eac5308cf116e232146728d2322a6453c6a98d1b16aa23ac5308cf11a8a17fc8745153969e2d4488990e922a607842be8d4d1b7143be877878aa2b70a3c707513f9aa633945a8913f168a36e2888ce031aa6346c5aa86d71bda2d448888d1321932dc47a390291cea4322888ce031aa62d446f68d1315ae354c68d8b550dae2dc46428f471a4639d48408a55212144fe5368d5314c2453c68d8cf122262d54403896114a644fc7b480e5177e2a9488851598be641aa8abcd63210145366a98d1b14c22d548a788eb19e22dc481489450bfe4532553c8eb128a2a9c7075155993235c28a9ce791592317c7ae85231a4d45465ca8fe69b6b2dc448585231b6a3b1a6a2c995116e35128a6ca9d1c2231ec4ca8b6a9c07453c6a98f2316a132d661c8c7d0be63c647c350c398663e6a6dacdef1a4d3d765ff88ff1b5e393c2324cd399a637e2791cd531a36) (ReplayFast.packedGroup 6 0x380c5718ad720fe42045b890cb19e640a44f58f4709a62c545878dbd130201845d48cdb1e5a41e482f8cfb020a32443678e3f1c8e22442388be31ad536f656b90cb19e633948468db8a12738dc667505f98be1b040f6905f1b1941567018ae315ae41fc84089ed0dae415487490931c19415656b86d719ca33cc8468db8a12737b45238d129447282c872511d9c0642a484089ed223a288a88ccc2322312a9e4f68747159a283c6798f47229e2dc45898b0f154e2bf4583878b20e209545fd90509ffb29b44f68747159a2b746798f4714aa453c7018ce50f8e3ff45538b071bea424c6884aa795ba453c5b8913b08ca2a9c7638bfb16ef43746b8514ba0de419470190a9210243445b886d722961b5c83790651c0642a48408a0f16022ddc6798f6b1a4a29544f68e0ca2973fa46798f6b1a4a29548a58cb721223d0a580ca0f1c0642a484090fd19e62c04511ce031be92a9e7018b15161e44bc83c8cfb18be08ac5538dc6a25f281450188dd174a1d5476890f103f542a68688e75215243fa841d0d113f644bc8414ba99c06318428b8ed3175241e2887c7af1b4d421e58b8b191cdd453e530914f1c062abc837906516e233dc843910f210e453c7018aaf16e225844758a2314a61d6c2d38f6920aa2ef4853902919e636f48724a23a0de41947018a231ed63492511ca231b723392887d0cb19e640a47f483eb128a41bc8328cf7219633cc7a3908f1fee134c672910f15c625144f98e0316e22c54587848f1df23c1c769860f17922eb45d48ba11c1e384483c8ec718c60b1462f8b9d06022d7c5c98c770c0a30e46488e4aa21f428c6dc50c99bc6025a851c9f3148a3da47b38bbf177a03e46f18e9d1ac22d7e5398eb694472584843906f20ca33dc8a78e03155e33946758b71148a288c50090a7220e2d7c5d68bbd17423da45c38fb7214614947ef8cf31e8e3fa47638ae3185a2d6c83c8dcf1bde049473c846503c233f42be8e430f56333a511ce0320de41948a78b71205233cc7b58d24a22327b47064a0994124392843d06f20ca421c8888b550e023492741cef91d3d44468438701222241bc8328e031d0633cc7b58d249d07380c36b914f16e23d1c8148fe91cea43a45118e82a22342248885087a0de419467b914f1c062abc5b88ce5210e4324701910f16762a248748ded1a252a268a78fe91bda344a59dd10f1b723392864d0cb19e640a46dc89f320de419467b8b531fee294c536915f219204bc174848f1e6e039428e83a51ac229942e38ed4a19327cc5a984d314a645747b38bbd01f23a7c6a485c7166a31da805c5c713e62efc5de900b1d3d457e5a98a5317ca3be477e915d1ece03945dd88491dfd443e843914f1c062abc5b8910f20de419467b915f15c6380c8648b3b1c0641bc8328cf722be43248748ded229e2b8c83f880704f625845578a5314da43444d28b71151242045c88a5d1c062b8c5298807172243a42138d4d0afa078473c8dcf16b6296c52f8a81150a2e0c6f6872d0272294c64b87af225633e264bcc97161233e45ec90ce992f2b2c5718e0316222c4c5878c9716f631dc3528c7b193611c47008ffd123e39aa5c1cddf170529766718bdb22123d7c7db8b8718de07340788c49171a445c7ef8a5d1412282c52c90bd19f230045848caf217e11c407f900518be1b0466a9078a00b391480281ff18d2340c2208c671b45443e83a8d1b21a633c4679910f2051433e2358f709513380c36b8aaf14a627b470650e995c643a2864d06f20ca33dc8af8ae30dae380c5578a53229e2dc46798fc71e8e40a486489f3220e41e486f8a2b18be07b45448ec694570bbc5718b1516262c3c67d8d95109634ec2388f19194e3a3a8afc80712c2380c5578a5314da453c5f2863b075634048688b711fb63fa4679915f214a3d9c7b480e51e862eec4248cb713e63a928afc1cd0fa6445a843d06f20ca421c8af8a2b2111421e5aa8d2499b71c745d48ed2a11337b45718e032112344c874cfc721c542266dc8ce49457457c83790651c0628ac5118f6b1a4928ae7018aaf148a453c8af8ae320fe1b5c84089ed1c192cee50090e29ed72e248854a239c062abc8a78b7119e640a45118ae31c06441c83c8a4520de419417785171a4a2b8c701910720f233cc7a3896116e233c47b58a7d218e31ec763847103da3652511cb5120e932366468f4c9ed72b8c7018cf31f8e2d6c6e78e7903c215f47a38ce519d62dc46788c7f166a31ec8a68b871a222f745e88bdb169e333c76386c10f561ebc6f78cff19fa119266cca0921c541fe86889a51ac641fc5008cd8a11b2dc47a390291cea420a8afd06f20ca453c701863b075634047ed8fe919e6442c6924f6f88963dba888d14f1bda344c7f450df962e2d6c86f4aa78fee2e725a9c4d3039a1f4c5a9514f9c062abc8a78c6f154e444453085a714a629b456b905522be0ba479b810b0a39444655383eb14c241bc8329111211a380c557914f154e41bc8328c6f15ae3dac692511196aa34927b5c9611c062dc46428b8919e22d3c88590e717ba33cc63f8f6b1a462cd4888508d9c062abc8a78aa7211a2b246328c6f141e41bc8328d251712288c59d910b211228aa846d08d154f453c7018aaf154e29843808aa718de2b5c7018b71190a43a4837906519ee294c5368c6f19b6421c269915f1b1a)) (q (ReplayFast.packedGroup 6 0x41d483882ef20bd41c6838914f1a3641d4892905f15922c2c5fd8d710d3a1d1c7cb507196aa41bc8328d25229e33dc8658cf31fd244947fb8e0315ba2d6c6e78e7903c215f45b88c851a462814501905f1592134c5858b13161e2ab48388df90016355c6d48f191e3a12447328747194e39bc5a688591e9d41c65b88cf31e8e3b1c8a78ce519d6308c6138c1b20e236346678ef707ae22e46e350b39c0641bc8328cf72166456431d83ab1a023f6c7f48cf31ed6349488b8ded1a25445e53688071492415488b862f17de400a59ec61d190d456685988eb229e417c5858e0321a22dc46428add1592456459e800b0d3a36a45bd90bb21fa3d0c691910120de41947018f6b1a4a29b46f6880711d6417c67b911d168e296c88a51019d8e380c485910116b6373c73c81e10afa353285dcaad167a002c78e905f159245648a78b0b1b5239947a78b7b16fe3c6c34e8e031bea42cc5b88c8519ca33cc7a38d231406281485d8d1118c631445fb4c639486324456e880711d6417c701906f20ca4474631908d1b9234946348a6d07f6110259ed1591c0637d46f690b3100e04e48a7905f161641bc8328cf716e2321459e8f6b21fa34946918a6d14923de482a8c6f20ee14744278a6522923f7a59ed14f20be2c2c5648b3d1c0637d45b88c8519ca33cc7a38d231d8e280c5028c47217a3442623cac9229e2c2c5868c01184642ec6c58b7b169a2ccc66e51599c0637d482f8ac92166201c8a78b0b16e232142c38675202244446798f471a464564623869d1d8e2fec7cb515995ba23ac8a78e0316e232147a38d23051e311c7638bfb184a35c47278d8b18de11948ac5111a0de41947b58d2514da2924361810b0881449e5898b0f079a2ccc3c54b3f97be293c1fd8f64967b453c59e8d70a23b2b2456e8e0317f63e5c63088ff223a38a285dd0bb16e12cf68a78b13161e2fec6128d8b169a2cf459f91270f1542ee3d790baa2b32d347179159223942ee6238ec69b8f371c5ea8343217638b2623c90b221942ce4038139229e417c585906f20ca33dc7018ab3156242cc7f48ded19e6434c7b590751a260bbc6928a6d1a8a3de434e8d570922421c75d4f79949233cc8a78df9179a308c60d8b8d19f223142358dcc9edf38fc7b78e6e9e1b293c0518f64968f1ebc8398cf89a8b2924637865d07b212fc28e884f215d42ce82f8e03216633cc8699075229e44948688e0321fa3d0c5648a0f040e2c2c5b88b13161e2ab417787471a8a421489d8c8f1cde3b1c62f82550896329c5a68b49168e3d6434e89b71f2e3c345ac8c0d175a30147bc8e2d188e2f545c650b3a0be2b24507914f1616380c5b88c8516262c3c5568f471a4642cc87e8dcf1cf207842be8df52222002c34e8d571b523c6478e849120fe32446d48e0321fa2814501905f15922b748a78b0b16e233946d78ec717f63e5c2c38b7b0f5e4234688507f9a3641d417791250e8e329c7328e6f17c62d32888d05f1592283c8a78b0b2222201c09c914f20be2c2c6728ceb20fe4392888cd1b20ea0bbc89287471eb237e46478b4922212f8e42c8f4ea223303c6c48b4ca25f1d1c8424f5d98be417c5648add1c060f5c3aa8f5ca11b290c09c8db1169e37bc83c88dd200e07ec0c0861d1ee541fe637913720ee41d45a78b5114da2924427851ca1cb37e46118c1b1a222f4c6674daf95ba380c8868c5f07ae1d545a78daf20f136c65f087071ec9417e70190a920be36c44599080a15339d487f90a91e8e28048728cf29b63380c6d88ae315ae41fc840905f20de419467b8b7119ca27b484686d70cd61b244c08b551fee432c77e8cf3205225147698bc91b7234945238a6d21f64154897508d9c0636c484690e915c62b5c6f68d131c0641fc8408a47222142366d88ad719ca33cc8468db8a25f3b546b04ee3974e13dc553cb9f1d41420e70d8211173936c670190a9210241bc8328cf716e232146d88e03215242044f6906f20ca33dc8418e0321522a9c84050839fd2420c6f68d129b63134c5aa8ff72196346c6798fe91a4634946d886c91dfa19ac5368a5520be41bc8328cf7229e3b8c8a78e0319ca2c1c6fa8d1120aa44bc8394ee39dc631bc83b851d1262363287dc4d7225f0dd46b04db194aa4242771cf01012e01847978f2d13023b2c3358ee3140a2b3456e8cf31e8e27b46328e031b620184796898115ba380c5b88bff17f641e48978ec69b6336c463083cd11fe31dc83c8a7311ba148c25b8e1b1c52046c6294db199e63d1c8a78b7119ca3e5c34e8df91ae2308c7638db121f63442808c63b07564042553c9ed0dae380c5538df49ffb1a745d68f96954f291c70650839c0642a484090d116e23fa467990cb0dae420c7d39020a0ab135c6dec3a501c944762919078a1b717fc45b8e2e99b32b7466c505f9c06417c86d8ae315ae41fc1209080a1b7380c854908120be41bc83290db1c0642a4840905f20de41940b4911d1a4a3dac679511d8dae2dc46428fe9223a348a86dcb5521b5417e82f906f20ca33dc8a78dbd20aa417a6decb551a3641d46de8b0187b2452e25f8d6aa0bf380c854908120be380c854908120de419467b914f16e232148a58b551fee432c6798fe91a4644945808d250d9226040308ef71dfa3cb47fe8aa6a0bf41d44f68d1b16aa1b5c5a88a551c192ea650090e49b7b) (ReplayFast.packedGroup 6 0x35c46fb8afd0f1635446895023996e2ba44fe89ff142a119468991351b222d3c0fd8def20463a4266dcc930e96348c5a88f231a2539b66a98ded21a226948408e751d923d1c7368d5314c2420473a8f4719e635342be81e11cf243444d28f4313f6358c5668bfb1a3e2e5c1d58d1b16aa31943a38b511efa393c69d82551456349c66d8d53210239d47a38cf31a9a15f40f08e791a3e2e5c1d590d1134a3d0c4fd8d6317f62b347ea87471efa34ec5158d2716a228745108a051406315c3e38d531a3e2e5c1d590811cea3d1c6798d4d0afa078446e8e791a9e346c5aa872d018e43444d28ab3155a401c5b688831c323824469913099b7449c63f912d169e45148a94e6d99262d447918d1299cf1b5c4f6824120fa36440fd4f799faa2dc46428f471a4639d428d90809a2b353c701c7811bed417e5f08b4ea29f23742918e1c944b1de486cca711f2128ae58a8b0f01ba07b467d4fd594c23f545158a6d21b228946f68ad7229e417c585906f20ca33dc70190d1134a2dc45888b130e02345486990cb21d22ea40858139018e201c6718d7320ea344c52491111a8a11048088f7918d2339a68aca2b0e023f545368a2515ae2dc46728cf31f8e3d1c8148ec713e62e846dc8a491a2a417c56590d9144a2b8c8a78b0b161a30046118e6d145633946dc8a4920be2b2c5b88a2515ae33cc8148fd51e8e3b1c5d089f30e0229b486c8ae3229e2c2c837906519ee380c48f8af1202236cc361800b1e32336c5158ce51b72292438088072271336e269810b0882241c66d8ed320f2171c63e8c769cdb39b47324d159a222cfc1fd8873026a3c1476985890b8e37a46b04e6d938206ec66e8c991666362c7614fd5a29e417c51290d9159628ac5368ded161641bc8328cf71c062c4458987011faa432c874810b100e344c8888a492022110448f8c691cda39927ead14f20be289486c8acb184a28ac56b8ae3161641bc8328cf71c062dc46728cf31b7240a452489f31faa344468a8807120e020c2698cdb1baa41e46d88bfd1b1a04946f7884b08ca36a467e91071cc934565158ce516e2289456b8cf320523f5468883fb229e417c86c8db914921c045368b0b1c062c44589844120e631a43618c6f2022339c6b8510795da390a673c91f19cd3f568a7905f144a43645658c2515c62c2c837906519ee2c347018c010f5e3f545bd8bfd0376337483c8c991666441c6c58d6a945741bc8328e0314563dac6924a2ba0de4194515905f159634545b88a2515ae33cc81489451e8e43648a78b0b19ca429c8608bad1d8e30947ea8d1116e2289456b8cf3205234548538ce51b722ef409c8a430c3a3dc2515cb551a493f565908aad1fa9345683790651c0634547b58d24a1bf3c947d7ca2f1f5d345683790651a2a2d546924d1596e233cc7a3906f20ca339468a8a2515c6380c5b88ad719e640a4883907913e63f1c82f8b5120ea437c0f68a2a9a2b3b1c6dc8b511a2a34927eac7af1b323f545bd4d739216370a86cce0321b2417c837906519ee432c4038a2521d2315c6f686752022444468950d999ca36e45b88a2515ae33cc81490d9128a27cc7e38d7314da315c82f8e030cea404436190ed0bf6241c77e8f3721f63b4c3078e0f17921d147598d60a1db292489c50d999ca36e46b98c5720be380c52482ef0cea41d48088d1b0d862d544039138a1131ebc6bb4d73a0de41947018d731ed634926b9cd7316e233cc7a38ec7211228946798b7115ae40a46b98f471d8e2e848379065214e2d546925089a11243645a88d15944a2b8c7018b7115ae33cc8148b55220e41e48638c7f187243046308207174227fc4fe914f19ca2c545879075217a44dc6888c231a2a33ec62f86c121d941c66ab8f889ae7380c837906519ca35cc82f8acb20e135ce6928b89221636e26aeca71201141c683790651c0641c47b58d24a0e341c45128ad720de41945b88ce519e640a44488d2516aa04e48538bad177a35746888a430c3a3dc26aed14f184a289482f8b0b161a30043d78cdd1cc62bb45788b651ae63572838d05f16a20bbc83a5089a112289286cd06f1a4a4192859cc5705de19d483a90111a362d443618b551492201c89c4a25a0de41945128fe919e6380c7b590b30e023492512d0b307d642cc51290b31c0643646798f6b20e143668598b71190a3d1c6918e0320be41bc8328b7103ae1c048088d2516a241d486c8ec71eba4432512cb5520e1438e56e8a0b21c541c683790650e02349286cd14f224a2fec86c50b3a0de419467b8b71190a42cc8658cf31fd2348c8388a2520e241bc8328cf72166432c6798b71190a348c7a38b551fee3c0c838906f20ca33dc85990cb19e63fa45b88c851a462d5483790651a4a2fec82f8ac921b61a742c38f969e073b1c837906512163c0a512cb7120de419467b90cb19e63d1c5128ec716aa3fdc4858f02944b2d5483790651a4a29b45aa906f20ca34945fd905f15922b7467b90cb09a6453c5858e0319ca436c085800b0d3a36a478c8f9716f631843d78d11149e449c47f8c7720f20dd45f8851d1e6e3aca781cd250216370c3de83a71e5e43ec78187631449436e8a78c2509a6417c585906f20ca33dc6b88d8b18de41dc6a48d8d0bde436c49885ff0c1e3bec77e8f4f9b5a2a7c6655071a0de419467b90b3219633cc7f48b551a36))) (q (q (ReplayFast.packedGroup 6 0x40ce5848c231b1542663478d1a99ab308c664500597461b5c4f68a47200942fe63c8d1f16b6373c73c8d3f196233ac7a290bf1d8940167488c8d135e35d47068ad70bf2455a85fcc791a3e2d6c6e78e7913b6330c69f8cb119d63d146428cd91ace43d48ac4e01938233746098f96a25729246b5880721d6133c89550cf8f96433c706909113d64082867c74b0dce4082895ca690a39325e0c0861d1ee5441e6178bfb159a441a5c1c439218544e65228dd11aaa298468e90b71a4a1b0c89c4a5d965a39625c8c21f052e40f2544c43f07a240f26f0c74b0dce3b5a61fcbfd021e1d9c61f8e4102b23cfc0d784371bc130fe61f896b1bc210dc79f4d3997fa31040f68d389b0737b46c14f79948e3de259dc74b0dce40f2725c0e3010240826cec7551b392e4e71688f51cd13ede59c8b371ad637446aa8d1d14c233da5fcc37f17f23eda5dbcbb70d66374e521837f17a6374c7b04d47950e351c696511d97564472872cad51c9136be62f8dcf07560c8c2918f3f1a4e25ac5fe8e40a0ff2b343a39150988f32646c5515197f645447be51498c760eac6808dc916b62b945738d6719b24234683857c99b333644ea8cc09b933f046798d4d1a0e15f2846cc8513ea28044fd8d4d16b633cc5718d229e83290c6d84d4789a62a145408d47166a3d024fac9f516b6281c6a68cf31f8927d656e8cf52051412e631904b15c22b7c4fa4c6395b62b644faccd916c13b86522866b0d923b8477c8fb713e92d1e3e58e0d1c523c0404b511d869636747848072a2032ccc7424d1598ae1f1c68a4fc59f8a321285dd0ff16b632f46414c8d948e27a4087851b1cb5446e52389e9223531d66468c74a2b32d5468d502f94862f7c817513f8e8e2dec6cc913f138144a662f8755225236aa6e3ca651ec93bee7168e6911ea27d286dcc231b4d3c0e5668bff11fe3e5a830c82509ea2f6c8308f5e9ce704e47b24e379c6e398a5dbcbd914862f4c6e98fb696bb2b2c1778b7a9c6f36a46128dd9801636ca6adcc77004e363280bcbab17b2371489890171ffe43fc5228be50696356c60f8ce106fe23145e98873026a375476e8edf1dce3b3c768879714f237648288a1b1c6e2d745db8a991ce635826adcbd917f63f9c5b28c5f187e1944670837f118a2f4c43981351dba3b3c71b8bb71ab53d7669f8e199c323b12886cab71c8543b64fd8d3f16d9430656683cd1666441e5828f7e9b972eac6e54fff9ffe455a63eccbd22ad44c66428e199ffe3d125b1c88b16c52db665e8d74943b32c47a44d5186963a427bbc92d1eed420e4c28db69b970d2c7684f798f023de2515c1731a9141465e88fb6a00f2eac8034ea99c8a0b5c7234a7594ea29ec754500786962e7c2f18bf31ab5455e7a28b6ea21f30a48874cdb9ebe2fe63598f6099b3405c6604b998dc632e45cc8e62a1a334fc6e28dc1190a32c46758f449b83405c6e050ff997a3fb26facd3f19613de615e8df69cdb2fec5668747224a2dda837d06f20ca39b47bc8cf314c237d450790ff1cda3de46798d531faa434466c8cf31aa63f5441280e3168a2fe46494cd99e8639d4840888f0b0a324c5fc8b44a1ff37b487f8f6b21c633648408d251faa27b4679906f20ca298467b90cb0dae29540b48df7018e042c83e81fb13be336c01f8e1e9beb3f548688b711bea3f5486889a513f6146c8ab4df59e8639d465b8ab18bf242025fcca611a3644dc5a88747159a1c046798a611a9a15f40f08e791a3e2e5c1d58ded20de419467b90cb018e04e46208aad18a22cfc67c8c23160e37e4005869d1a6a3c6c7cb8bf917fe35dc6938c6721af1d5486b4e6d9faa4344837906516e2321473690a9210227b45588e6d215242047ea90d120de41945b88c851bea39b4854908113da41bc8329007215242047ea843f155e27ec50389ed16e22c4c5878aad15ba43f45668747224a33cc7a38ec7184a2fec8288f9704aa119449d815f0d3a28ac6fc9079147e2bf4583878b18ae21d43e38dcb2022331446e8fe700c2317c1868f2f2105401e7f48cf314c23dac67b8d25219629540b486d7198937d67a18d231d8e33cc5308f6b1a4a37d4837906514c233dc86580c70dae3dac692816914aa27b456e90e319b22b343a38bfb1efa34ec515907911ba042c6fb90071c12277c0fd4df5996e37b44fe89ff142a336a558cab113da3f543a590751a362d5436b8b5114aa05a46624ab19e86348c7638cf314c2434c7b59075062e12cc3738aaf196e2b745668bfb1a4a29b452a8ab120463e5c47f907913da3f5418b8cf319b2438c837906514c233dc86586d71bea36440fd9133801e401a558ca551bda33cc837906514c233dc86586d7156237da811c69d19e641bc8328a6119ee432c4038d7118de042c28e4ab199e641bc8328a6119ee432c4038139160e344c67c846b1ee60fdc2204cdb99e641bc8328a6119ee432c36b816914aa27b46fb906903f6151c6894e6d9faa2dc46428d531bda39b466d8e6d13da354c68d8b550dae347c5cb83ab14c237b47ea90d116e232145598ab116a229b40b490231cda354c5a8816914aa27b468d8b550dae3312811cf431a463b1c6798d4d0afa078473c90231aa629846798d4d0afa078473c8a551a3e2e5c1d58d1b16aa1b5c6f68cf116262c3c566874717f63e5c727869d04aa44cc6378b25168a) (ReplayFast.packedGroup 6 0x42346e08d4d19e6283c80d8a470bf22a9a87bc4f721ee3ccc0304aa7974e27cc5538e0d13023b443a78ed2954f2e9c4f981c3135e2a9a8bed17d1cf2373c8a4917d1cf2373c31d83ab1a022734683857d211a37048c28fed1a9a36e431d83ab1a023f6c5038e791b9e341c2be8d4d19e6348c6598ec5139a423463190bb048227c45238dcf1ba23fe42be8d4d1fda2a045428a8722fe34447d789811c1a222c6148e7b230e30045fd8b07218234ac6968f3ca30f363c25991831aa946168be8e791b9e18ec1d58d011a0e15f45ad8add16de35346798d23230a39e46e78b5b0c760eac6808d070afa353459b8d6b190636e473c8dcf1ba239ec5308f3d139a18ec1d58d011a0e15f48468dc113e2291c8c389cd1cf2373c31d83ab1a02341c2be908d1b822d6c6a68c8313e242ec33586c91302018477c8deb1a4e45d45238b3ca2eb34448ba8dcf16b62b9c31d83ab1a02341c2be908d15ca33645b0888b1dba320c67589cd1b8227c427b8f33176a2ef48c4874b143e286c7db8d39188605ac8495189960e222c6148bfd1b9e298467b8c8319d646246e88e7b187e1f346b24c3f960e222c614863b16c634e469a8fb70f7e30fa8c4cccf0ca205ac5b18d350f7e2d928bacd8f22ea2ef41b18ed0a30f33140b48d58a30b39e46e78b5b15ba2dbc2be8d4d19e6348c641901b1b72273473c8dcf0afa42346e08ba313e232344c083631da1460e83f918198be07b453ad11d1a4d3ebe27b8a5f14b227c47658a71096d45fe5238b3c99672e8c52f8a5913e2090427b8f3312e629c425b4efba0a23bea8bed17d13b6330c7448cd91ace32cc4e68dc113b6330c7448cd91ace34fc7ff917f1f5e32c46754faf984a2d2c4ed8cc319b2359c5b08d751f5e13dc52389f114ea31e27d7ca1d1802222c5838faea2ff36ec27b9176a2fb34fc8bc517b9166381259ec4f713e229c459e500793e2148c23d9006947b04bc1748fa1147945e66588cde9bd727c40078bab1da1380e52380fd1c0545de87f917713e21b244c08ef91da22ef48ba8deaa2ef446c6ba8cb119d5446e21f911aa2eb291c41c916b887e3d7a6becbd9148e20e421f8f5f1afa446a53aca470d92260477b8ed1177a18747b24e899a7e44c2659ccb322ca34fc70c89cd1b8234fc7448cb119d53a266ba8ba313e232344c083631da1458e27b8b9e996734fc6588cdea2cb34fc898506d8d5a328c7618b331d7a42665178f82a2db1b5c4f98e9b0fe6383263cc9ed0482331285fd0bf18f2347c5ad8dcf1cf234fc6588ceb1e8a32146618cd922b233ac56b916d22ad42fe63c8d1f16b6373c73c89db198634fc6588ceb1e8a321466c8b611b8a42fc8768b6f185e2fec5669099143a3004614888b20da31e468f8b5b1b9e39e469f8cb119be31e468f8b5b1b9e39e469f9099143a32c46758d7522b21b5c4ed8cc31e8a321466c8d6713e245945838dbb087e3e9c0b48b50a2cb291c85f8c791a3e2d6c6e78e7913b6330c8b28d3f196233ac7a28c8519b22d8484c8a1d111630a460090ed16de2b345fd8c2f1aea45644b08cb30096437c3df800b16ca45bc3288dbb22c63382836cdc11612368465987cd1f96012c8368e88a2c710fc828509998f2347c5ad8dcf1cf2459469f8cb119d63d148768b6f217e276c6618c8519b22d846e29099196245648b18cdea1333704371917319be373c73c8d3f13b6330c6588ceb1e8a321466c8d6716c2456409c90ed16de1b8c8b88dbb1b9e39e44ed8cc3196233ac7a28c8519b2359c5d7915914862f946ba8bd912c220e47b09099166a29d48b58b50a2e72fec5858f7f22dd45c65fd8bab1b562f4c7818ce102be3fee60f8ffaa2df30946c54f7f959a002c34e8da91f2e40062c38b7aa2cb31e468f8b5b1b9e39e469f8cb122ca337a8b3ce5b144e3d7a8b2cc791a3e2d6c6e78e79198634fc6588ceb1e8a321466c916522b22b5c8ab916d98f2347c5ad8dcf1cf2276c6b38ba713e241a28b2cc791a3e2d6c6e78e7913b6330c69f8cb119d63d146428cd916c2371485f90ed16de45946e086e322da42fc63c8d1f16b6373c73c8d3f196233ac7a290ed16de32146e291651b8242645fd8d7522b22584521916715fa2c2c6dd883917b23d847bf9000a2cf290c85f8c791a3e2d6c6e78e791a7e32c46758f4521da2dbc6428dc522ca370484c8bfb1aea45644b0916718f2347c5ad8dcf1cf2276c6618cb119d63d146428cd916c21b8c5fd8d6722b204e4612913317a636ac6708f030ca2057c5b251679b7620e45ec8f6118de30548b38a4318f2347c5ad8dcf1cf2276c6618cb119d63d146428cd916c21b8c5668d6722b204e46d89133215e45846d5516d943a30046148b091f5d4006800916b16a1400653f9000a2d707345928c76a2d31b8c5fd8f7b1f2e36a40af8e671a332aec5b24f7f98de2b3454583cd16a23dfc07887d31a3230cc7ef5167985a42bc0b98027214130565668b33079a43047bf8c151a31459663c8d1f16b6373c73c8d3f22c645627d7cacd17f630bc8608cb3009641b47464cb397f63dfc7cb8d2902be32cc55f8b64a20f2b345fd858711223dec7d79106a1832b3461783cd21823ebc7bd5163996233ac6ba86d718f2347c5ad8dcf1cf2276c6618f45190a33646b38a4713e20904662516191fe04948a84ffb8ca22d9264fc43f1f4d)) (q (ReplayFast.packedGroup 6 0x34044f88add16b63f8c5d183631d21310e5b78d4d19e6406c6468d22a0cf373c73c8d3f22f2419c6e78e7918863d744ed8cc321da459466c8b611a7e3edc6598fff0dc604e48b88fb0996728745848cb29f6327c41b18e9096db20e45b650679b9e39e469f91791b9e39e48b289cd1b8234fc7db86d7148e31e46ba8cb119d5310e87a8fb79f6e18ec1d58d01139a341c2be8c4320ce29847d88c4313f635d431d83ab1a02341c2be8d4d1b71419e8768e791b9e42348ba4fb7a292373c73c89db19863a248beccd91acd3ec67d88aab188627ec6ba8a010c760eac6808d070afa45f48768d4d1cf2373c8468b5b19b23edc6528d1114862cf27dbd17d13e218ec1d58d011a0e310c5d38fb113f635d46758cb121da39e46e78a0116b62e0473d8f3d1a5a2cdc2be8d4d19e6283c7db894520ce1b8c69c8d1114862cf269ccb0b161a34e250dca491679419e6c78b9120ce3b4c24790a29f63310c31d83ab1a02341c2be8a0f13f635d48be8fb11a9a33cc80d8db914022d6c5c08e7b1e7a34b459b8d6b0c760eac6808d070afa353485d8ba713e22ebc4e78a1b1d462e9c4f88081128a2e7c7504ea39f6e3a8c1778acb163a2c5c4f88b0b1c5a270453b8ca11a22290c8038d590f1629b46268bb69d47363c4828ea3173e0ba27d8cc431b9e39e48764c8b991636ca751ca4517b6295c5c3910920a234ac2e38a8f1d463ec45e54c438c760eac6808d070afa29846218bd51fda35346dc4bd597aa39e46e78a61188618ec1d58d011a0e15f45ad8c831a9a36e28bfca6d0e0241ca77cca6d149e0fec8398dd71ec9310e8be8bd51cf2373c31d83ab1a02341c2be8c431ba239ec77c8a81150a3fb47e18fdb1a9a3cf45fd8d2d1a563564860917f1a213be66218bd51cf2373c31d83ab1a02341c2be908d139a45d45558cd922fa2d6c6418d4d1df232946888a4316793be65ea8e791b9e2d6c56e8b6f0c760eac6808d070afa35346798d231ba239ec79e8d2d166e35ac641917d139a42348ba8c430dc642ec7db8ef917aa39e46e78b5b0c760eac6808d070afa3534641917d139a42348ba8c430dc62c345858ee514862cf2772cd391a213be66c78a451722419c852812f05d23be47728f370c1e2b2c7b7915b1cce004c5ca83eb167a32746888c291b5d43066008b09218145fe5248b3c9a732b2c69c4c43939a2f5473c8dcf0c760eac6808d070afa42348ba90bb22fa310c4e68bd51cf2373c31d83ab1a02341c2be908d22ea42ec6e88e7b22fa2a045428a871fda3f0c7ed8fe31a9a3cf46968d2b22fe39e46e790bb0c760eac6808d07223a363c8b1890b07d60acc7f9517fa2fe0a44700829115922c2c25f913b182a2ccc8c44e019b1e291450d8b3305de38045848b3d1a21310e5ad8add16de35346798d232036310c5858b0d0c760eac6808e791b9e2d6c6418d070afa353450d8acb1dba34e46884c439b1e366c5cf82e89a733fe453b8abd1cc538065648c2f1c0238b250dc21b1dba34428c4cc171f11447652c8a5b1cf227c4585916312160fac1598e27223a31bc6938bff18293b765218b3ca2eb18ec1d58d0118c63f6c5ad8ae515ce461e66c8b609f9b18bc5af5163974627c48b14f6f98ae19d46a78d5914da2e6a5cfcba313e20d8c5cf4a7798462c3460086a500263f5c6518d870f9a3d328adcc3b056e353c299828f22b623543178a77025234aa803c9f1148235641b18bb788d6321a6bdcc511c612f565ea8d3f22f1374e5ed8a4b1ec545fe81b8d5497ab45f44ed8cc31d1233645b08bd50dc62d2c69f90ff16b62e047ff8ac9196628fc5848b0b143a36ec5ec917f1ba62f645fd8ac90dc60bbc33a85871a7a3e5c0af8ffb19c22edc6bd4dd39cce0adc69e8dd30e8e23fc6d590071af5374e5ec8bfb159245a47cb8c1f09c21b3c6708dd3176e31bc7b78d7aa0cf0c942928d2a9ef329b42d380e4a2b714cc8ad4cb39a7e3ffc56486e3169643fc5ad8cb31b763de45fd8ac90dc6419c7e68c0b220d419e2c390669ef338b480bcfff17f627047cb8c6100262e5461788ff009636ac80b8a1d18023372659cbfb0dc630946598c2517f62b243718fcd0b0e419a659ce2d0d4a004c0dd8eeb172a32647fd8f571b653f365fd8ac90dc62aec5b28fcd02bd35ee5aa8d5514c2347467b8d251a9229b45a9883d0d8632fc6bd80e4a2ff2fec35289c100263e5c5ca8ffb19c22f4c09a8deb1b5601f47764f838d5a328c7c18ebc97ab3d745ea8d3f13b6330c7448cd916c245f48bf8fff159230bc5858cb314862cf2659ca1d0436308c6598ff8a2ff36ec4129045196233aa716cacb16f532ce0b58abd1966398a5eacba3169634fc87f8b5b13b6330c7448cd916c227c48be8fff185e2b2427b8ed1091e1c1465e8dbb16162f545218b3c97ab287410d8ff902d62af46708e6317aa27047168f030eaa36aa7fccc2318022c2c7e48d991946224484c8e84997b366c65e8d7499671a940dd8eeb19323d5c6d9517da2fa32cc8be8a010c760eac6808d071ff239e46e78b5b166e35ac8bf89ff1cf2373c31d83ab1a02341c2be908d1b82291c5008b811cf6298479e8ba713e6090427b8ed11e6626044b984851ef238346bf8a19096e29b46ac517f8afa35344fd8db91ae93fe6876917c996743b473c91491b9d46164ff8dcf0c760eac6808d070afa) (ReplayFast.packedGroup 6 0x330c8b28cd916c234fc87691771ffe2fec5668c2f211a3ffc52384f7168e30944f886c913023bdc6f58ed117a636ac8b88ce11e062ae455b88ab07fe1a7472b8b411ea52d1e63c8d75196233aa846d175143945de8bb8dbaa29334946aa517598022c1c8b7800b0d3a437c0258f96991b3a246e784f71cf234fc4f88ba322c63b444c091791d1243b469f90ff139e27346468e969aff35fc8ba8e792292373a8bad17515be2b846bf8d6719b234fc8984d7f8c760eac8ba8d011a0e35fc73c8dcf15c62d6c5708adf0afa423466c8b61139a2d1c6e08d2d159635347f68db919e628044f88a1120d241f45d68ff10dc634ac6888b0918523f4a695ca43167934b65438a85150239e46e78dd11cf63cf46968d2b1cf2373c6e88e7b1e7a3f0c56584550afa35347f68db919e628045088f5f09ee2a1c4f88ba31e6625cc6ef8d589ebf3fc43718f5f14862cf27afcd1118022c2466e8e62968f45d431d83ab1a02341c2be8ae31afe39e46e78b5b1a9a3fb46dc8cf314022b8456f908d19b22d8452f8a59217627c4508824109ee2d1c31d83ab1a0235fc27b824122ea341c2be8ae31cf2373c5ad8d4d1fda36e45238cf315c22b7c8468cd916c2297c52c8a0113e228445868f5f09ee09045238fed150e2a145408a5f14b2373c6e88e7b13e22e8c76e907d22c643dc7998fef1a223fdc2f1888f12e62c1c6118f3d1b3a355425b8d2d1a4e32845208d2b0be630e48388df89ebf3fc42548c251ebe1b5c21390691c0637dc25b8bad1a9e30ec5208ee115813d7e612917515c22b7c31d83ab1a02341c2be8d7f1cf2373c8468cd916c212a45718b5b1a9a3fb45438a851502374473d89f11fee3cf46968d2b167a3444583888b1ebe35546d787bf1a6a3d343e68d64968f363c7968ff1168e109c53884b6968f12a41208a471fda2a1c5428a8114b2296c6e78dd11cf627c41d58ff71f863cf46968d2b16662d1c5238b3c968f34444458c29168e291c4f8843923022a1c7658ddf1ab146064c08e031a2a353c08b918119dd2d1e6aa84b317262d1c6d78f010a4617fc0af80971a4e351c70785f318de430a677ccff19de38f2770ca47167936be1d58b651b5e2ff453a4f5f9666309425f84391ae21a744db8f9b172a305e60b8b649e5b2f9452389f1175e272c5d18bdb0b0a3cb472d8e0d135e147c79987971d4e14f47af4fef93e23c2435b8fee972722cc2598e0c9e5b2f6c0308f2d17263b847344d7f9a7e45e48ba8d3f196235fc5708adf22ca33645b08ca5148a290c6dd90db1e9132966bf8acb22ea34fc6528cb119d63d145d38ae115be459466c8b6108aa42ec50890bf167a3d246008b090436314486d8dbb1d5a398c0098ca31e223bec8878c2917323f4c84487cd05ba30447eb8dfc9d5b086c5848acb196233ac7a28ba708aa43fc5c089f114223ab48878c291fa62ff40b587cd1b56338438e8b8f17a20dfc10f8e829d5b13dc5d389f11d8a41145ed91631dc63ccc17485c714c22e1c7564efb93963b148228bdb1df5436e10d8b0918022b2c22a90db15ea398c3e68b311e2e004a741ce831ebd33766188b3319b9304e6058c131fa5322e2d08c8a9df7458c2bd85af05d23bea6aacd1d1aa932968ba8d3f15ae455c6588cea95eb2b2c5868cdd1cc535fe69f8d7f22f12b066888c0111162c1c5b287bf062a34d45bf90df19323f240a782991b662b0457a8e6a9f6f2e8c7484d7f9afe4342750ca191d4141b64f884f71da143de4f890f69aff45d469f8d7f15ae455c6588cea9aff291c4f88ba7154e286412084f71e123ccc35b863900c2380c6bf8a71096d328673d8f3d097e35ac5308d589d4309044f884f71e121adc31c8f3300c2380c6bf8a71096d310e7a291570bf23b128bad1751d1345246e78e7913b6330c6b38e8919b1419e5388ea4a0a329148284dcd92ca3732645cb0b1836322c5bd5175a2ea419c31d83ab1a02341c2be8c4316b6320c6a68db8988715f47f68d4d1b7145d631d83ab1a02341c2be9067211a27348ba8aab19b242ec69f8c431d4232848368c8319d62c6c58b8c29161230043718e79217615f47db880712c22b2c6528d391b1e29145fc8c29161230040b58da50d5a0d4c66b8ca31a6a35bc77586970f7e42625fccccf17a22fe489c8013194636943e68abf1e2e3f5c6088b9516c944e631d83ab1c5a3ef462b91391a9d41b66148b0918021b8c31d83ab1a022d6c7ed8c2f15922fec8369107157e3f3c716506d980241b45b14f55933622f47605099992219443718acb21323d545b38e57180e300c6028ebd1c822cc432b8ec11ca21db41f68d7a9943310c4e690670c760eac6808d070afa42348ba8ea1217634fc7db8ca11fb62d6c6418d4d1a22290c59e4ca18dc639e42be89f1027218ec1d58add17f62d6c7f68d4d19d634448348bab17a6349c6678ffb1e06057a53bca4317b220e47af4ea1a0ce273431d83ab1a02341c2be908d13e23edc36b8dc1148e090427b8c791d222e9c7508b9f96de33d46914ea193e213dc2138add16b6296452f8a71096d3a8e553903c9f6333f47204cb3999e33aa621d0670c760eac6808fb718863edc31d83ab1a02341c2be8add1a9a33cc87a901a98872d6c87a8fe2973729b45248b9aa30b42ec69f8e790c760eac6808d070afa42344e686d71b824614621863b0756))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c24664512ba0ca37b44c28a6119ee2ce459b8ae315ba44ac87a8e7aa257406c085912b1a252ad67328ab516f535666bc8b271c652cbe58c8b1705de38f2839cded1cf6201c5718add099e41cc67c8e55a1ea406a684ca691cf61a840858d0917923e42684ca691cf604e4641810b1f222efc59f8d111a1237b473d820719062b8c56e8d1119f239545c64d099a9a3434684857c967f293c7b24e55a03626d41b88e549f87360c8328ded1a3e35fc6af8f3b14c233dc85b8e7b02722ce459b8b1b162e2b9c5728ae315ba3ae45b08bf50d5a13fc66c884b1e7a33ec6268fc3215e30dc7248c0d17fa42ac6928b3f19f22c2445e89f9165e39327e1ce7b17d61de486c507d97fa1b8c71d4a87832a436279ecc8515c62b748584e7ba0ca2ce459b8d6b14c233da807ca6917d6403a5cdc83d17353fd6613865d1bf127563558e329b8335a46e04d0f990a42ec6758f449fff341468d858ca1db43b469f8ffea1ff276c6618b6119b234fc8984feba0ea1c045a84c8b96f6322c3528ee91b2534765838c231f2e1a746c550659ba241946bf8d1d1abd40665718d8315ba40625c0cd83134937466e88dcf1cf22e047f590fe93a7274c4e7898513aa343a6c0c9db198645f286ed0dd1b0140de53090369a5727fc5028fd99fb23f1285dccb11a0e363a54ecf390b1a11ac5a850c993e62e9c8344c1198222d92810c297043e4082862ca73218928ae5398a8f1f3d356e2698d5b1b1a2cd45154ba1974227cc1f5890b128a432454e49f595960bbc7324b8594da294c380915d16a60ba479b851c9de72f6c4b08a451b363d0c65b8905218e2e1c850513f95922c2489f4b058e022d4c77c4b8b95962c2c5868ae317163c945828ef3001606ec7328af1170a0f6425f8e8c97172ccc0258d6b0f860f642388b8b170941265e89048973f2f745c38f69004e35828b6ca5113e22e9c1e8916c971732b4737516794a210fc8b3516da2da3a426bfc63b075634046bf8b3917162d6c7f68d070afa35346dc863b075634046bf8b3917162d6c6e48d070afa35346798b9f140227d4505904b217637047f68d2b1a223f4c7fa8ba313e2374473d8f3d150e13dc83e8f331f8625cc6ef8d589a5735fc59c8b8b16b618ec1d58d011a5637228a4cacb092e399a85dcd7f16722e2c5ad863b07563404683857d1a9a3fb46dc8b9f0c760eac6808d7f16722e2c5ad8dc91a0e15f46a68cf3141628044fa904b217634fc73c89f11fda297c52c8a07229234446a38d8f1e5a3fd412084f71aaa109c53884b69aab090444584a9148e27c46e88e7b1e7a2a1c1d58ff71f8635542388cef1f8613dc6e88e7b1e7a2a1c5d58fef1ab133be693851703da33bc68a89811ab23b2c6ef4d55948e27c46aa84b314b5351e5cf8d7f16722e2c5ad8a0b0c760eac6808dc91402341c2be89f51a9a33cc82590bb1a7e39e44f88dd11cf63cf46118b071b160904005869d136e34d45ca8cc918ce3d546a38ff50952222c5b28cff17fa317c53a4d4789ee27c45d1907d1da2351c18983d71c3945265238b3c94b72e245438a5914b6452470686d71e023fdc7e180971aaa35643ad8e0e973f2e2c31d83ab1a0235fc59c8b5b1a0e15f46a68fed1b722e2c31d83ab1a0235fc59c8b5b1b92341c2be8a0714022e7c8c28ac9141627d46a68cf320962aac85d8fed1fc635fc59c8b8b16b618ec1d58d011b9227c46e88e7b1e7a2a1c5d184f720fa3ccc7e189731bbe35627f1cfe30dc62fec8b98d8f1b42291459e4da19a2230045848da1220e2dec3e68fcb1b0e1a928c2cb8b0c760eac6808d7f16722d6c683857d1a9a3fb46dc8b8b0c760eac6808d7f16722d6c6e48d070afa281c5008b9f230a3f8c4fa8a0b1b823534679904b217634fc73c89f117123fb46e88a4722ea09048c18faf1301460e5c99183148e2cf28c1cd11111630a48c18d551fee109c6ef8d24a2eb2fec6178b3916b615f46a68fed2176363c5669175148e2cf28bad1751a2146166bf8b3917162d6c31d83ab1a02341c2be8d4d1fda36e431d83ab1a0235fc59c8b8b16b637246208a011a0e15f44fa8a0b1b8246147e18d7f16722e2c5ad863b075634046e48dd1174639ec79e8a871ab205a41b18fee9d13437c0054b8b9afe2e2c6e78e7913b6330c7448a111b8a373c73c8d3f1bea45e26e2cd6719b234fc4c28dc51cee27f45b48db69beb373c73c89db198635fc8b28cd916c23a244e68df51b8234fc86d8efb1b9e39e44ed8cc322ca33645b086e308aa2c2c3e18e3716062bfc57a4efb9b7629147e98b3d22c5436e6e78e791d1234fc5088e191746436c6dd8a45196233ac7a28efa9fa71b8c22a8c01161230a45658da71cc63f4c3e689c118223f5c7f250db9b9e39e48b289cd1bea37044ed8cc319b22d8469f8e8921b6290c59e50dba1b6458a553cb951cb937d67448dcf1cf2291c6fa8ba71d422a9a8b1ccb11e9137d656b91571bea33aa7aecb951ff5323620890349d13373c73c8d3f22f23a246bf8dcf1cf243b469f8fff22ca27346468dc11592276c6618cd916c23d746e78e791a7e276c661916519b22d848b182e9143a290c59e4a1d943a086c69c8cbd1b753d767ae86e322e636ec80b8a451679405e50e8c011612441c80b8e2ca29322cc0b49148991b373c73c8d3f22f2373c73c8d7f191a3d7474484f713b6) (ReplayFast.packedGroup 6 0x37b45738a3719f23cf44e98ae5198213dc6b34a37a0ca403c5308cf716722cdc51b8c4f06c6388a627cc4f1b062b945738d6719b23cf46798d1f130a3ae4367900f220629346bf8e7b02721b5c2c68b19162e2b8c56e861d219e3d9479c8bd9168a19747234a37a15e28dc8818a4d20e528de73d9073146e2fac16583631f21388e73d81391c46419453090b708d63492711ce23177e2a4409c8e9117922ef47c88a371ec92a4651a8f649c47436473d4e2193e241a45e48a8694cf39ec61b8d21175606dc7484e559cf6201c33c909c989f41945308cf716722cdc62790af1caa299c6c18bbd201e35fc73d86d71a3e16345718add17be38846798d4d0afa341c71190ab05ba049479c8d211522440c52690ce9c47403c73d8ae715ca274c6608dc11ace27a43508e909c43403c73d8ae715ca3cf44e98cc11b82359c4f486a11d21299e8328ded16722cdc5308cf7189e42bc6418d1119f235342be8ae71e7a274c5728cc11ace39ec5718add14ce43d480d4a6795ce3cf44e98ae51982359c6838e7b024a44cc6904a91a26639ea72ad06516722cdc5308cf7189e42bc72a8a911b06403c53391031c423cf46798d4d0afa341c73d8ae315ba44cc690812521ea42aa548cded1caa347c6bf8c5f201e39ec063858d19062b9c5728d1119f2353479e857d13a633046e08d6715223ce44598e2294cf39ec09c8a4d1ec9388673d81391b8229347b24e2389ee387272acded0c3a33e472a5103a0322b9c572898515333ee46b34e55a0ca2b9c79e89d315ca33046b38b39166e298467b8c4f215e39ec6418ae315ba18746888d4d0afa341c8998d21024a3952627cded201e40645738ae5189e37b48078e7b15322ef45f08cf91e7a37044f49068953337b462f8a991a9a15f4881906518be29847118cf6a20733e45f59065201e3cf46e089e91a3e341c6808c5f1afe298467b8e7b06aa09ec2c68b39166e2b8c56e8a911e722fb487391031a4231dc7298e2118f6299c3168fb71a1a056480d4c4f930a359c66c8fb91e7a33e4526907397c239ec09c82cb1ec92d2e52389e91cf61b5c7064a919a0e39ec5718add21ea44cc80d81ed1a412a668328a6119ee320c7118d10a01f419453090b7201e3492711cbe11cf60d5459c8b3717d60b2c7298e23153231ec63b8a9106c63e427a7cba31d21403e8078ae71e9e33cc79e89d315ca33046b38e7b100e29b45a58a491f861c042204b4b9e9e36e46414fc3a0ca29b45308cf71cf62ce459b83a518f60d8c63b8bef1f21403e7a78d1f1afe1634807906516722cdc5308cf7109e42bc7a78cf31f860b745a5500f9e7241945308cf71cf6201c6418b39166e36e453685a71492415463d8a6518ee18bc8014f4fa0ca35342be8d071e9e403c6908a61216e349473d8b1d97e629a43fe8c4d82163e427a7d0651a3e35fc53090b71a4a35342be8d0719ee39ec403858d16722cdc62b867505de2d5c79c90eb0216332c02c8a8718f62fbc63b500fa0ca347c6bf8a61216e34947e18cf70b1a2ce459b900f20ca298485b8d251f86317c67b8e7b06aa201c59c8b3721d63d3c8328a61216e349459b8b3919ee43ac6268d4d0afa341c6808fc318be2c6c58b8125113a30dc68684cf163a34ec7288c0d20ca2b945738f13130a328c59b8b3914c233dc8758a6314d23c5c8398b09117a332258ece7b100e031c58e8b19047e06540858ccb1c1631a4627821118aa2d5a7a7d0af0b4e439c63b884f1e9e31ea807cf390d8242bc73d8195201d393633f8e4c989b419468f8d7f14c242dc6928d4d0afa341c7e18c5f19ee39ec40380c70b1a2ce459b8b1d16322b9c5728c4d14d2403c08590af1f221b040928bef1e7231dc87584cf18f6332c7058c6900b2313c5ab912b18aa3c4c11f4b7d8026328c8444b4b95ce3cf44e98ae51982359c73d8ae315ba43d480d4d17985235da5f6cbab001e2fb2881ce7b16722cdc45b90e721412fb65f6883122053f0e8328d1f1afe298485b8d251f86163468b8c5705de19d479c9065166e2ce467b90eb1cf6201c5a58e790216332c5438bf317de2df463b805918f5345e8328d1f1afe357c79d8a61216e34945348acb1a2e39ec09c8c8315ce2b9462e906514c242dc6928a691f8639ec690900920ca298485b810b1a4940264de900898bb341c2be810b1a9a33cc79e89d319822d846b386a11f222efc59f8d1118561f3410d8d98a0832ce459b90409a2f419459c8b3714c233dc85790b71a4a3f0c73d8ae715ca345c8328b39166e298467b90af216e34944c28e7b06c6403a68bcb6119b23cf46798d4d0afa341c69089bd201d34262d683a50e99393663b85ad18f53f0e8328a6119ee42dc73d8b39166e3f0c4c28e4d215e34941b1900e9c9b419461b8fc3130a347c6bf8d5f1e76298485b8b1b16322c5c6928e4d181a30ac6108c2d1c9234241c3845d07f2345c62e4e4d9c9a324458d8c37162e39245d68cfb189a3f0c4c28e7b13e23a42726cd1f1afe30dc6af8f3b16722cdc36784ff08fa39345858d59165e384a726d06509fe1b3c68f8d7f14c242dc6928a69186e3f0c4c28d5f1e76163458c8b171c9a2c9c45e8d7918de38f40af907c9c7b41cc79c82ef1c79393683284ff0d5a057c68f8d7f14c242dc6928c371f8626146af8f3b1992393422e876d20fa3422796cd111a8f)) (q (ReplayFast.packedGroup 6 0x344467c8f471d8e323c5a24c1ba0ca298467b90cb02722abc8698bd92109451e5278bdf228e04e42358f64a28f41948ac8a611aa633dc55790cb19e6323a715d0e91c553d668328cf716e2417c68d90851eb22f7c8a3505fa0be367a7acd0b71aa642145f08fe116b6373c73c81e10afa35327fecded20ca2dc45e68c271ffa419485b8c27179a303c6728f5920ca37b460d8c27179a303c7ea8b7114c233dc8658139210a346c6a68b4f0afa078473c8acb1e1a33e45c68f4722162dac33f8a6b17d22d2485b8a6b0cfe2fa47588c61181e30345cb83ab162a2c3c89d84651ca244b4693510ba16e41945308cf721960d545cb83ab1faa2e248858cf1169e353463d85ad0afa29f44a081e118fe39e45658d891666324c65a80a1208e349a7acccf31a223f1c8748a4f1b3e346c5308d53210a11ac83a8cf716b604e409a8dd51e6a134c04188771b1a3d6433f8a6b17d237fc729851d0e9a3b5483c8c5f03961fa46308d95173a0e4c69e4f59a0ca33dc6c48c769ffb3b1c7a38cf319f229846cf8cf71a36432c09c90849b3f1a3c5aa81391e1a2d3c53f8a831fbd2d267588a19196d42166a9909b08d62cfa874cfd516e202040718fc49a3f347c5a88d52991f3f545b88905104a3f1268fd09b16a241947ea8b71190a2c4c5878d1f1e8e3b1c5ef8acb191e2dc468f8f471d8e339456b90e9205227f44ff8db9217a41945aa8d24991f3fa46918a0f01c6209483a8aaf0e8e4494585913b191e421412a8c5f1a4a329c5aa8b4d040e2d246cf8ffd1eb1426e6f68b71190a33946888cf921d2426c7f44d1fa0ca29846798f6b1a4940968558ba919c542de8328a61216e3494380906514c242dc8128d249abb26f46ae5025a0ca37b46e890251642347c59c8b8f15c62b747f4902119f233cc5308cf71aa639ec4038a13149e29b423591150a392ce68328ded15c62b748128fe9204233e468f8a6119ee354c8378e7b100e2ce459b8b19162e445c8328a61216e34948328ded15c62b748128fe9204233e45258a6119ee39ec4038a6d08d6410428e5117955e2c2c88b8a4f14da11ac177851d18de39347378cad215d445e8328a61216e3492810d0651a3e409453090b715c641bc692902120ca37b468f902514c242dc6928ae315ba3fa46798cf71aa639ec50991171a25408683a82ef20ca37b45368ae3204a41bc5848d1f14c233dc56e8fe91aa639ec4038b19162e344c8108aaf1a8a44647375021a0ca37b46c190251a3e2dc47ea8add15c6408483a8c4b20de2c245308cf71fd2354c73d8b39166e2c6458b8d13159642cc77990ab18521ebc5bd8013037636a46518f2b0ace42245978e6f0c8a34c2812cadd204a15f46a68cf315c639ec8078f3d1b822b9c4e98ae51982359c6768c831b1e2a2452889e90dae38347518bbd135e3a42751d00f204a15f46a68cf31e7a37046768c831b1e29445718add15122b9c4e98ae51982359c4f48e7b12c21b5c8b38ea2946f29444f486d71f6e26bc7064c83a0ca320c62b8a37160e2b9c812857d1a9a33cc79e89d315ca33045b0900f1b82347c6bf8a61216e16345718add210e313c59d901b1e72222c692910300161a7469a909d1a2d421e8328c8315ce40942be8d4d19e63cf44e98ae51982359c8078dc118ae27a453090b71cf61b5c7068a551a49320e80790250afa35346798f3d1b822b9c4e98ae51982359c4f48e7b15c62b74641901b06c63eda641d065146e2b9c812857d1a9a33cc79e89d315ca33045b0888b160e403c6e08d1f1afe298485b858d19064194812857d1a9a33cc79e900f1b82298485b81691a49320e6418b3b1e72349452a91030016326469a886f1a2e421c6338c6f219d320e57390250afa35346798f3d13a62b946608d67201e37046418b4b1b71440e832900f204a15f46a68cf31e7a370452a8a37160e298467b8b39166e3fd489090af18de213c867509da0ca403c812857d1a9a33cc79e8dc1146e298467b90b71cf6201c59c8b3718ce3d548578d251c9a295484e5025a0ca403c812910313e2298467b8e7b16722cdc80c90af09ee41a45e48a24a033341c73d900f204a440c8998d2113e22b9c80c8ae5139e37745b08dc1146e299c6c18c2b13e2300473d8b1b162e2b945718add21ea41a48558bad176a222c0928e491096119469a8cfd1c822afc3288b631f522be477a49d59a6a2752812d0651a3e35fc5308cf70b1a2ce459b90251e72388c72390eb02163952723d06514c242dc6924e239bda388c5238d12a04b419453090b7204a29546924fc393d20c7c7065025a0ca298485b8d25204a39ec36b831f13da3832726cb39166e3932812cd8320ca388c6798a3714c233dc85b8b39166e2b9c5728ae315ba40948328a61216e3f0c6925025930a359c75c8cd90d3a40945a28b071fea44848578c6f1a4a29544278169219f39ec4038a6d0a393f0e52a89e91cf61b5c663831f02162ebc4e789cd1cf6201c5098a6d20d243242208bc11d2e3f0c7da8ea4a23344642484e23a0ca298485b8e231a492cee5718add1675388e5738f3d13a62b946608d6715ba2b8c73d86d7198e348c8648b6e989f2b8c56e851b0bf240f2656ccad1fe928de6f6906514c242dc6928ae7146e33e479e89d315ca33046b3900f1b8227a473d86d715c62b746278cc71d22348c5d38b6e989f) (ReplayFast.packedGroup 6 0x315c7ea8d890c3a3be45fb866f22a93ff67308db105de324a60dccf31bda292c5ec8e72991f2dc47a38c8f1d8d39ce5308cf70c3a39cc8654b05a0ea456409c861d1ec9347e68f8d891a3e2c1484d8a4b17b23f5460d8fc71ffa37548aa80830cde45fa7fecb05213611ac68f8b052136292c5ec8f64a2ab21cc6ea879714c243bc7b04db19f8e2d246e78e7903c215f46a64c1b9a3e2c1484d8c4b183633ca7facf43196d2c166a98a611a3e2d4468d8cf1164a294c6a9914316a142f64f389e31d49347e68f8ce516e242f46728b051a222d14585909b1aa6346c6728a611a3e35b456591351e462dec5a78c93037632647fa50bd9a4a2d445aa8a611aa604e484d8aaf1ed62c2c6798f47204a367c6dc8acb148642f45bd8db11d8e06ec6eb9154960b042c5828a4f22b204e47b28bbf150d2c166a98aaf18822c2c68f8ff71e362c147fe8df9001636a45658b7a960b2d546a98a4f160a3c32620ca4f02723d945df8a869a3f30f47ea8d1f1882451c51f8b0b171a275c6c4810b0e0244145ec8bf71df204e45a98a6119ed275e55789d71aa611d48ac8b511dee042c8828f65177e2a1a882d14716162e34672909b1ada29846a99105226a2d3c68d4d899a4a2d445aa8d530272426c30e8bf6971b3f545c683eb0c3a36245ec86b317ee3be409c8b551a4936266728aaf1be6354c6a68b511e4636e25c6cce51a2237b47308b44a28f451c68f8b97075633945c68d111bda426c5308f471aa6456468d8d4d018e15f40f08e791b9e36246da8d5322b2031c2ff87791b8536d65a78c2d1cc22d146b8869d136e0d146488d031b6a37bc69383eb11ba44cc5ad8e1b216e319c2538f3f00aa368c719883f1ee936265c68a612136354c68d91591b122e3484d8f211aa6042c5a84f21972e0eac6728d112136354c6a6857d03c239e468f91471bda324c7908d271aba45626c4cb4f0ef22fac5434f7598663bb25adc3eb229d39867ea905f16e13c8616e8c2d17fa37bc2328c9119fa1b3c7218e451c7e2bbc06e8fe8a20b426c6498d1f05ba2e5c1d5830519ca34446a98d4d0afa078473c9159228e2c8458f8b51163a349c6f7910510963c847305105985a44146f74b8da28e2e346a99159018e346c530861d16b63884543819514e242dc5e78bef1eea31fc4f08d891c120fac6494b5b9a26354c8ac8139148618747b28bbf150d42de8128d9f03f52e3668f9147171a42dc6728b5517122d6c6e78e7903c215f46a68f5920ee290c6dc4f59a16e2e245ad8dcf1cf207842be8d4d16aa04e47ac910b148618748918f72a21736e46724b8d9a362e348858f0d160a34924ebc30913f61eca582ca6119ee2c145308cf7219633cc2698d7100161a746d48f1914da1c046cf90250c3a3f545b88acb1cca275c536870114c233dc5908e6c93af3fa4814891f142a40443618441120e020c8368dd5192e275a582cb05155d3c365308cf72216432c7864e6d97f63c0c73691271f2e41e45c78c7718c2453c1ba8bf11daa0c4a582cbd916093ffe85b8a61216a3ffa6c1d0b71ffd392e6c18e4a971f2e3c6e84d05a16e3414530858d1482346c5aa8195209e2fbc7c8810b16a141e685b9078a157360c8554d0ba16e18ec68590591e71349669290649fef3fdc8324b8197023b22574d0b715d13a0685b8e809e87360c7a14ded9bda33e2745d0b71d153a3e85b8e8e9d1b42dc7464eeda16e3bb2761d0b71d85358e5c08d629d7742dc75d512da16e3412671cb8119c535b66f68d6c9a2737b46894cf799ee41925a4d0b716b52e5e85b8b96a2172e3430e81391eca2efc5434b8da0ca293c6924d9f96e227f45018fc4a04b2dc44ff8a051f8941de85b8cf3018e04e45b8861d1eca3dcc5ec8aaf1ae21a74891902907d6453c7819078a0d327c48344f5999e604e45b890291eb204e45a88a4f07f63d945df8a869eb3187483a8e6d155e2fde5ec8a4b1ec93c366dc8ce4a24727fc4fe8ce51b7243248915147a28e2d448a38f0d18de339482b8bf722b2201c637917e97ef450c84d505f843e0a5c7e2514394da450a8a3d0651e1a29846a98cf721362abc5ec8a4b0c3a3d9409c8b55160a3492786cf0d228e456468d80c716a2417c84d8a61226e42b46498b4f099e24c42ff81951c39451e6a9909b20ca29847e38f1b1bae451c30e8beb150d451e5aa8d249baf419469290ad169d3c6e6378f1b14fa29ac6eb880722fd375e8328dd1149e18745308cf718de2c842698d4907b218045c78d8d099e36c46eb851c9e3741945278a6119ee31bc78d8a8d228e41945308cf718de16446b5880722fd451e8bf88070106134c6ea8db11b193c6e83290b719ee35844398db11fbe18042c88164a0bf346c53090ad20bd3c366f68cf914c23c3468d90ad20be2d42786d06519e629846a98f6b1a4a37b48328cf314c233dc865880719f231bc8bf4d1fa0ca360c5c08b711a3e3c345858f1b228e426c5fb8cf314c233dc86990cb02723d64842907717be40925fbd065228e426c7868b711e8e3b1c5ef90e917ee367c53090ac97ef346c530908520ea33dc09c8b009e37347c5568ffd1bf2002c78d8c5117ed451e6f68f0d16e229846a991591a3604e489b90ad19263d6467c8e2a9e1b37b46728b711e1a41945b88a4f228e3b1c7a38cf314c233dc8658139168a2f642358f649e1b))) (q (q (ReplayFast.packedGroup 6 0x44dc890800b0d3a32646ab8da91e323c744378b251596399465390df1d86012c7378af317c52c967a3915904f6346c5cb83ab1faa2dc48378ab115ae391465b81ed05ba285450c8d271a662d3a871cce514a6438c68d8cf1164a294c5369159100e3be468d8cf1164a294c5f28a6d22b2201c4b083a518f62dac7588d1b19e22c948ac88071736306c6338cd314a62d6c8694cd399e6398487d8c8f161230a43d790891946004c5ae8fbd19264042758c51d1052070c7588bbf178e3d844248ea49df31c0407250e39a2636e45ad8db0a0bb216482e4d97983643ec6478b09159642243d78d96a04b40946798b7121c6354c4ff8ef915ae358c669908116a205a44ff8ef915ae358c669908116e2409467990e31aa62d4452a8a6119ee432c36b89e513c637da833cbb120cd334e5b8902519e6438c6698d5305de324c5a886751445334e60d8b091df230045888b1319a6247c5658e650d4a270464d8e6b127233747614cd3a04a33cc5b890e31aa6334c5a88b71204a33cc8718d531a3629844ef8b81169d334e60d8b091df22b5c8128cf314c22dc46a6857d03c239e46e78cf72196031c4ff8b9707562c445898cd319c630a43d78acb16f61a940098c9b172a328c71d8cff1a2e2ff41808aef15da319c6938f3f1cd605bc6a7821111ba075c7054cd396e2409467990e31aa62d445308d1b19a631bc6f990ad226e2d3c64983d71b7d37ce637902519e62dc48718d4d1be6294c8a14cd3a04a33cc5308b7121c6354c6a68b5118362c2468d8cf119a62b2c60d8b091df22dc48128cf321c6002c6ab8da91c8a3994649891f1445334e8908df3164a294c8a14ef996e2409467990e31aa62d448128cf316e2438c77c8cd313ba41bc4ff8b71140a3d0c65b8ac918362c248128cf314c2438c6a98d1b19e231bc8898b25192644bc5a24ef9a28629246894cd3a0de40946798b7121c6354c177867516a2288c64949dd96e2409467990e31aa6298468d89dd169e1de467b8cd321952e068128cf314c233dc865877919a72fac5434dbf96e2409467990e31aa6298467b90cb06aa201c3bc84cf1b5a332c54f90e71b7d27768128cf316e2438c6a98b511a2640946798a6116e2438c6a6857d03c239e467b90cb172e0eac7918c930d822c7469349df972e0eac8128cf314c22dc48718d4d0afa078473c8cf72196288c64986c1163a349a511ca6d172e0eac8128cf314c22dc48718d531a9a15f40f08e791a9e075c68d8cf119ee432c8899062a1c728144ff90e314463fd2870cfe11a9a2d248704c979aba41e2739d06f15ae3f545598ca9155a39ca85bc47b1c4d426e0b4851c9c8b12447228e3f08e210e47464e738102223c7394d6da0de2b5c7ea8ab319522ab4259821f1ce7358c7dc4c1b983639cc6798d6d213642a48408a4d216e35b484d8c1b215242048378ad716e239cc67990290c3a295c8128a4d048227b45168c9710e604d46ea8f0500c20e9c6fb8d9113be3e84704829d1bb5325e6728c971b7142de59e90b69ce735b484d8c1b21524204526824113da41bc5308e731446282467b8bbd2196187483486d702723dcc0fd89dd1bed35b66b68c1b1aa645646698ab11bda187460d8ab11bda04e48378ad7156632a45568d131702306c5588d131df237b409c86d720de2b5c5b889ed048236448428f6517be338a5c0cfb91ac62e0481790849adb354c8ac81390dae306c8378ad71faa33945b88cf31a223d1c814861d1cea285c8429081048229346fb89dd1ee52ac68378ad71faa2dc47a390291cea2ac47634cd39aa6456436b8c1b20de2b5c7ea8ce516e23be4669861d1bda3c6c6b64cd399a62d146a98b511b0a29846a98d1b19e245644038c1b20de450c3808a6d18de444c2208d7119262a6c64c8c7b10de2dac238913d1d513be660d8ce51df23d1c73a9081148e29346b64ef99bda290c6894d85984a29846a98d1b19e245644038c1b20de28fc5a8810b22861c045368c6f222611046498a9b18f62dac2388d850cfe32645a7886f05ba3aa2669cd5322b204e460d90fb1bda18745fb50fba0de2b5c7ea8b711e8e40a473a83d121012d6e5308d531a3633c459291429e373d1c8148e75142e42048a7c2411b22432485b50859faa2854834908498830b747548aef19fd42164fe89ff03f5347e8378ad71faa2dc47a390291cea347a7fed06f15ae3f545b88ce31702347e37390809837306c5308d531a3633c468f8b5105de324c889810b0cea45644038c57172e0eac6728a6d0a3a293c6888d4d0afa418c0f04c1b9836347c84d8ffd177e2f345f08bdf210a45645a8810b150d421630e8a61155e2c2c62b8b71164242145578c41229e298467b8b0b16e2134c7fb90cb1b1a33cc7a38ec71e3635c434e8c911bde41e453688910b0e2d6c23d90c30f7a016c63b90fb1999453e1779074a10b34946eb8b551ed62d3c6fc80c719e61a747a38c911d8e37bc83c82ef0cea2e3c80885231c3e3874441834b216d3ff684d8a611ffa33cc7398f6b149e34927fed09b1a3e306c30e8ffd155e3f1c8428f4714c22c2c62b8b7116422c5458780c71882161c1778b8f21d2370c8a78ec718be17fc83c8c251bae334c67d508596aa34948428873149e298462b8ef905de43ec5824ffda2b22d4409c8b3e9837347c60d8ce51ffa34445258bd91f8e) (ReplayFast.packedGroup 6 0x2b2c1778caf16f211c43808b8b100e31045368a53191e110468990e315e241d46a98c690d863ac48084c41955e2c346209121001632645be8f2497170bbc60d8c0121962e2c6798d1e9f4b28bc7d24ee9a152306c7ea8b7116122c1c8408aaf0b0a0f446714b11993629b48718af120ea354c8548cf718362c445898ee9147e2c245839081155e05a487d8cf31a26432c403810b088231a43618c5520213ba664d8ee921c6354c58a8d9f15e241d48548cf71b2642040b48d6d21523ba46c99081142240944f690a91faa33945598aad100e17ec48385891fee432c7738f011b7228546c8906d1b6d35b60858ffda1c6354c854908102d229545368af120ea33dc5888b13088214746348a9b1ffa31bc8718af120ea354c67b8c1b224226dc6ab8b951c8a317c0f682dd20f2237470e80c70f7a134c7fb8d6d1ac13ff655790fb16a6344c36b8e0318ab1f1c08b8c54988312fc1ec8b789b27306c6148b21155a2c7c56582ef0f5e31445ae8d99002636a46c98b9519463c442b387ab1a2e310467f88cd1bf939ce1538b789adb19fc6c64a0999ee432c403810b0881367e5b889fd1406367c65b8f43141233ca68fcc8f155d2bc667b8af11a3e33cc86588071836438c6a98d6d155e2c1c7ea90a921020c5c52a8e731ffa29b48118c910216325a578caf121562bc458a90e31aa633dc0858fbd0b4e29b45298e610eb61474679880721953ef65578ff91a263fa2855cd131c552bc658a90e31aa62bc458a90e31aa633dc5b890cb018e42ac67b90cb18362c248718d530f5e31447de90e31aa6133c67b90cb100e44427ded0110cea3ef46b98d5318361ebc5658b0916422c7c5bd89c1002632447888dfd1bde2c7483c4d738026328c68b50aba1562ea4671810b1ae52bc66798fe91c5639845578ff9961a306c3d78c29161230045658ff911222bc457a4ff9961a306c7fc8b0916422ab46454af1a1be2bc46ec4c978a3a43346f78c96962b438c5908b15171e169c08590e31aa62c8458a8b8f15ae41bc67b8c1b224e438c6a98b21162a2e3c56b906f1836201c8c483cd169a33ec0638d7299f733ec3d7917314da2abc529875b0a39462640380c721c6354c5908b15171e2b5c5b891891fd62fec7158cf321fa3d0c6b98ec6a3132abc529875b14da1472893d0cb19e638ac7308bfb0f5e2abc7f583cd22e62d3267dcad716e238ac7638cf321fa3d0a89dd13b1f113fae60d8ad720de3fac68e90c116992c5656b906f1fd6438c6a98cf718362c54587874705de2bbc0858cfb21c6354c577874719ee2ffc83c912704aa462460d8ad720de2c247f59125227546265578c8f19e62c748655127a1c6354c5ff9079175a2b5c837810b15de0bbc7f58cf716e2449c38088dd169a2a348c48cf31e8e3f1c76390d70f7a0c4c76f8d611d9e323267dcf7b1c9e3c64232912714da1c045a68d1d155e294c6478cf32196462440390790a3a33ec07886c121c1462656b8b71219643f40638f4321ae3b1a577c74718362b5c8378b091fd62fec7cb87af13822d72722c491183630a47548e4508e22bbc1c088911d1a46247214c4198362c8458f8d17188237f2855cfd516e2392c855506b9fd6306c47f8bff1c9e3474232906b169938ae7158b70a1a72f747b04feb95ae2b2483750e39a36306c60090e31fd633cc68990d3168a44d47918b0d160e44dc8908b4f00161a741a28c9910de36f460d90e31fd633cc5a28b071a26434c7918d1b226e448464c886f1a9a15f40f08e791aae29245cb83ab11222ccc0258e6f1d1a21646a7883d228536f686f8acb0732053c83790c31cde11c45bc4feba1c6346c60d8c0119ca3fac0a788911b7a3a247a38e751fd636f417790810f8e418c62b91590dae450c7014e899b722d145868b07226e3a24890514396d6450a701c9ed1c0640426ded0631fd622440a78c5721c629b468d8cf122b2201c60d8c0119ca36f48318d1b19e236c46499113228536f66dc8f23155e2c345838c2321be002c6c5912118f631bc6de50639fd6315c7a38e7514da346c6789159172e0eac6728ab319522ab452a8a491f7236e417786751b623534649857d2226418c0f04feb9e8e39d48718b71183630046728ab319522ab47f58a3f14aa29247dc8db9159636c46a68b450afa308c0f08b25192643a476387af16f61a940dd8cdd188e3bb27f5c7011fd6450c6728be316d636e25bec86f16ff012c7374eb196222c4c7584b6b94da346c6789159100e042c6f48a8718f62a3c5b54feb9fd633945f18db91e8e438c5368d1b19e245644038c1b16222c4c5578b07226e44840058b7f0e022df46698c1b21c62abc5838d1b226e44844db8d0300163c7c69a869d18462c845568c67126227e45a78d931df2456413d8b7116d603fc5498e351b4630dc62f82dd20f2447c7634cd3888237a463486c318f64044758c85918a93be67618b3317052df65368b1116262e6c072901118d20e9462a885918f53fae6728be31b723d1c8718a6d1a3633c48ac880718362dc47918aaf160e308c7f58d1f21d2444c2d38acb1d8e14743d78c6716fa2dea7f5cce517c636e45368d1b19e245644038feb021614746f48c7b16d62a3c5434f239e46324a5f1d0e31a3633c46d88d4d168a15f40f08b251926444c8a14b259cf2306c5838b0d1a3630045898b0f155a)) (q (ReplayFast.packedGroup 6 0x341c2be8d4d20be27c46dc9152a0bf04e45aa905f1a492a865df8eb6a0bf04e45308ff710e635845398dd521ca3e3c09a8be514a62ec46ed5153930a45f4631901c94df30b46158ec51a223d1284bcfd902722d546ea879717b6298467b915d1a493f66840813921ca2d547fb8d830756340479a8825120a3a5c7ec89d2a1df280c8774fe182722d545308cf71baa1e5c5ec8fe122ba34927f0c13916aa298467b8fe102722d545309097143233dc2698f35166a31dc5378bef1d662d4c6924fe19a92349409c8a6117b2292c67b8dd501061e5c5a98a6908d63d84552874ca12f425c09c90e516aa29847fb89d317b2292c67b8dd50f2e21cc7738a1f1ec22d4c6925097a10235fc09c8b5514c23fdc6c183ab1a02341c2be8d4d19e62f645258b4919ee425c8408c8502722d545308d1b1fee360c1d58d011a0e15f46a68cf31e8e3f844c28bd9149633dc79a88771baa1e5c269915313f6348c82d84ff20be2a345c38d6b120a3b1c65d8d5b1b1a3d845f582cb154238e282fd08102722d547f08985190a29847fb8d8307563404683857d1a9a33cc8a989fb1a46416c3678f4719ee3cd44398d491ac211c45378bef20be28644828eb31d8e31bc7548d5aa0bf04e45aa8bd914c233dc6ea879722ba349284bcf3920be425a65dc227186630b416e8d589d530b747545153a10204e45aa8c851e8a3fdc6c183ab1a0237543cb8f4720523f14683857d1a9a454c8408adb1fc2261456c8cbb1ace280c73a8825087e3efc6ee8bfb15921d1c7c0515394ee36e2872d08116aa3fdc6c183ab1a0234ac6b4517d95c22b7c8be50ef9f8a274a7f0ca611fc204e45aa90ef1a493f864e68a4b145a37545f28f8f13e229c475350ef827243bc52f84d319ee31dc5a98bef14de273c4e68bd9149637543cb81391fee3cd47b08eb51072171c74b4a5f966a352467b50ef97b237543cb81391fee2d544398a83197e43bc6924a5994b2297c25b50a19ffe2a065408a85214140de52682cb17c23d926afcd5f206e29845a78fe11b0530366d18e3308ba30348724ff59402281c7fa4dc7977e371a632cc6522a5379e6258de694ff29fc5408c8c94f329e454090349bd329246f44af78dc62bdc6094b9394a227b45c9500d94a214948064a2597d60654512508998522c248444df19be2420a505ca0b20952ece5d98fa89f0b2ecc7c24f99945e3e627ceca7b1f3927de4fb8fa29e77357c5a88f3a9a37357c68d8f3a9c572d442c64b499a36163284fc297213d369e5848da6a27f0bbc89f5169959245a25ccc455173138de5858e36a0c307548304ee393e23b8a82aca4920a92e5e5858df8967f0fec59f4fc394aa3f0a51bc585146d402e539900aa1730f4485c500394d6400a824ca452091388630e8e20a2432c1c8904fb793d23eda7dfcb971f7d40c652590309f932c1c7e44b97972e274a80acd692029318e6b48c629e8739d47a18d62955f1b9c74d50b1a1623212815cbfb079a40aa58fd12d0b1a31fc68d4d2f89a63fdc6974d539ed6455c6a68d109ed727ec6a68d111ae9357e6af8d7fa10235fa60dcbdd02e632fa5cbcec713fa280c6718f4395ae3d0a840d081172e306c5a88f6b1aa633cc58f8aaf169238ac3d78ff91fd22fec8b990c116992d265cb8b511aa62c7c5578f6b19e63d1c6928b5504f62e245a48a6120ea42045658c1b16122dc45908b13161e2e3c89b912100161a746d48f1916f6329c3d78c7f1d8e41ac84090751596306c5848b9716a2354c58f8aaf1a4a298489b9121001636a47328c9910de2c346008af316fe437a835cfe90e8e41ac8948f9720f22eb462dc41118b52c7e7b58cf3172e2d4483a908118362c245908b1f191e398461487af171e365c5ae8aef18a21a940098fe91e2237f40098b95192a0b7472282271ce541d68408b9705de2d447b58d5320ea33cc7308e2b155e3fe47f48bfb0b0e3faa840cf6b19e63d1c73a90811faa41bc56b8b712052285c6728db9172e34945aa86d7229d3dae5308b9716a234946a98f6a972f29845cb83ab1a02438c6a98b151b623fa47ed8cf31692373c73c81e10afa35326d8d0e31aa636c45248a6d15e241d467b8c1b18022c44352834521522c2456582ef195e042c4fa8b7b123e1ebc808883d0d8628242208cf3100e323c6b59033155d42a68718d531b6229b457890752152420452a81690216367c3e390111c061b0c55886c89b3f438c6a98b151b3e4094854908115e241d4588816913da18ac67b8c1b15662c4c5878aad1dd22bec57e8b070f162abc28b90fb20f233cc68990cb0dae36448998db69dd3306c7748c2921c6354c854908116220d145088b151b3e2bc483a8cf7204a3f547fe88071e6e3fdc74b83d122962aba7fed0e31dd22c440858d53215242040b48a55076a0d145368af120ea3ff428e86ff18de438416e8ea91c7e11c421c8ec2a1c3438c6a98cf7183631bc8908aaf21f603c48708cf295633bf42204db199ca344c6d88db8a29744846c5914a9dd3438c6a990a9210205a4588834514da2bc483a8b1519ee306c7ea8b711dd22ac46798d1321962ea44038ce30b0a2abc6a291209623042c7d290e31aa62c545888ee919362bc483a90a919ee306c6008ab319522ab45c58b1121c6354c58a8d9f19ee40945b88c3d156233cc68990cb1752339c6714b8b9f72) (ReplayFast.packedGroup 6 0x2c0467b4f058c3a3c12635d0811d3e0eac6808d070afa35346888c6b1e093cb677e805aa2bb03e48ae4cb3a1023a7c1d58d011a0e15f45ed8bd119663b12635d0811d3e0eac6808d070afa353430e8d109a872fac7294f059e6a2f647b24fd99d3a40725d8ca6119ee18042c88d6a9d7f2d5445e8d1a959f2b3c5698ebe93d742047788a451d3e0eac6808d070afa35346798f011e0e381485289eb142d3aa68408e9f07563404683857d1a9a33cc7a3901b1d8e3a728aeca691bcd3f867a2901d190a318a778d0811d3e0eac6808d070afa3534679843f07a2285a7d6d0811f5a3a7c1d58d011a0e15f46a68cf31b8242c45468adb1de13a5629a8d6a9f57420474f83ab1a02341c2be8d4d19e63d1c73a8dc121622a3485ecae11f722d8251dc2972149279e84089db198645948c34ea794d214727d6d08115c22b7c7784bf79e6a2fda853cba7043e429a74fcb551fee360a8bec00b1b522ad2809cfa11bb53dae6888f45190a3dac63191569f7f3d1c7638ec51f7e45f48094a8596e63bfe7638c629da727f45018a1698b331646bf4a3da102341a858d0b11b8134be6748b89225945366928e2b171244b2546cadf15b233d667a90b09b03420469f91311b012a0e5418a8d1ad633da552cf6721022a942298a7d17ca45344b082e9091e2d548728d2f1e6e34941d58a6d01ca34040e188291a0e28f42be8baf178a35347698cf3207945366bf8aa508a62a0c53e8be5229a2e1c5df8bbb177a2f6c5ee8eff150a27fc85389f31d3e3a6c692874f12123a947158fad1e723a9c2be8d4d1f2a319c63f8a6f169d2a164038a8513ce28ec4f8882901ca40f46798d4d1d4e15f24f3c9e714da3a9485e8fab1d2a273c689903c93cf2a14753857d1a9a33cc833903d13ce3eac4e78e949dff42045dd8a7d150a2d548728d2f1a4a0eac5368d011a0e15f46a68cf31d3e43bc5068e971d2a16247da80e510523bfa7b5cd111ed63d145708adf190a461a50bcfc518c62dbc6918e9d95c22b7c8c34ea7a1022a14715912d07563404683503d930a3f148be8c6320793a7e5368bbd13e63a7c7d085fb1d4e3a7274fc9f314da2ef45dd8eff1e163a7c2c48ea7838603927c7cf8f1d4d3cd65f28139026a37545aa879714c233dc8728f35142e3e3c7f08d2514a62d4c536915d1ece2eec2298ddb13e63aa27f0c13916aa3f846338d251baa04e48728a171f1e298467b8083026a2f945298b5314da14744148bb09fc33f844f9813916aa34946ea813921ca285c7c7813517ca294c5368bb19762376a7f0cd7f210204e42698b5514c233dc7f08ff71b060eac6808d070afa353479a8a8d1ad6285c7ec8b491e0a3ce45378d8d17ba356c6ea87971d52287c7b08a531a493c1614b821f1d5129be5378c331666089c21c90c309fe38cc16e8ec51b723d1250bc13916aa298467b8a1716a6349250bc13909a62d545308cf71e6a37543cb8c1b1b1a03e45228083197e41247b38bcd17b6285c8408d7f148a3cd407c8dd50f2e3d9c65f8bdb179a04e45aa8a6119ee2a346b584d3183636346198ff71b060eac6808d070afa35347f08b4901063c144fd8a11052e288421f8f39044e34941d28d4318d63cb46338a690e99285e50b8c671a4a0e94536874c942f42046bf813916aa298467b8f35151a35ac5a48ea9043e3ce411383d1142e27f46198ff71b060eac6808d070afa35346798f471fc227545708adf21a23b1c8228dc119b233ac6888b0916c2333c8218cc908aa05ac3568d351946369c3558013160638cc71686131f3543468408adf15c204e45aa8ff71b060eac09a82dd1c661aac0038bf519fa26142548cb91c8643445fe8e791b96349a4eaca0f1ed642c480d8dc105ba27548444f2d99e63d1c71a86ab000e34d467e8f2d05ba443465b8d5321123702886d08117f641348868fe69e5b33cc7a38ec71d8a2dcc6e08f451e5a318a79ac13916aa349409c8a611fee21cc6b08f3514d642046bf905f1baa1e5c09c8b5514c23fdc4398d611e6a2a4c8248a97152a3f8484b8d8307563404683857d1a9a2e7c5378a4519ee35246798f471692020c78289fb10724294655843f1e722d7c84082a718c2341c2be82dd1542319c28e87f31f292d7e7638ec516e637047a28c6319d63444667821b02d644fa535c5c71d512a865508dc114d6455c6318ac90dc64542535cd4d19d63444667908901fe34d43558da2954342046a68cf3190a40a47a28ceb1a22333c07f8da30d56001c8268cfd11163f9a79ad05f148a04e45aa8a611fee21cc6b08cf71baa1e5c79a8aa11d5220e475b8d2516a629ac7594a39990a3702550c13916aa29847fb88731ac22a8409c8b5514c233dc51c8b5f16a63492550cd250272298467b8dd50f2e3c145a98a6b15424572659ccb31e892d7e6ea8797027229847fb88731ac2417c5228eb71e0a2d7a75bcbbf151e3d8251cc13914c228547fb905f10e635845f2866f06320dfc4fb8bef1e0a28e409a4b9fa0be291409c8a611fee21cc6b08cf71baa1e5c2698f05026a2f946ad8d8d20922f745f48b9f13ee3d8450f8ea9142a286451cced914723ada754d08102722d547fb8d8307563404683857d1a9a33cc872887321de3b9a82fd08102722d547fb8d8307563404683857d1a9a417c6428db91e89417e840813916aa3fdc6c183ab1a02)))) (q (q (q (ReplayFast.packedGroup 6 0x3afc74a8a4514c23a7c1d58d011a0e15f46a68cf319ee134c6d1810b1bce3a7c1d58d0117c229b46d1810b185631145f585891e0e41247668ecf148a2984683857d1a9a33cc67b8a8b1ad63adc5308cf7151635ac4f38e791d3e0eac6808d070afa35346798ed31d7e30ac6228e9520922f847a390e51fee31842e384111dae349c6cd86c115422a1275bced5177e2f2475b8b85189220e481e8a0f120a285471c901c9bcf31dc6f38bdb1f5a3efa777c53d1ecd3bfe74f83ab1a02341c2be8d4d19e63d1c77f4ea99d7e3a547d6ccbb0d56001c69a90891f59411679a915f97b211ac7b84da3a1ca298474f83ab1a02341c2be8d4d19e63d1c73a89851da637c45228cf713da05a477885471b4629b48af4da38d92381274aca6119ee0a9c1138d6a99772d5465d8d1a98d70b746354d5b94c233dc2698d8d1ab6434a65dc2dd14c233dc65d8e951b452f864838be0942b11c450a8a1907a224144fd8e9f07563404683857d208a33ac6588ccf1a7e3aa46108ebf1cf203fc1538a731d3e0eac6808d070afa35346798eef1c6a368c5e78c3705ba33346938fbf033a23bc7b650459e8a411464282dd1b823a742548aa69d5311c41e889fb1d3e0eac6808d070afa35347548f051a213aa67a29045190a0b743d58dc11d3a2a9e22a8aa719712f865aa8beb1a4938e61538e9f07563404683857d1a9a33cc6758d111962333c75f8d3f01fe38e43558d351dde42c4844901a9c7339e474f83ab1a02341c2be8d4d19e638d46d18c3705ba349c7b68fbe9ddf260c56f8ae10d56001c5fa8eef02d638e27b6c34b14fd38e61c58e569bcb3ca44374f9589a6298467b8bdd1b1a2f347a29045190a0b746e08e9d1c6632e467e8006a01729145308cf709a63da47b3900b01f2297c63b50a394c23fdc4a2821f21452fae5228a6119ee1c040858b531d4d2cf65218b3c953f13dc2698a6119ee350c52f8c7717d229cc3bc8e069b5b134c5308cf71a86297c63b8be914e61de44ca862f1c0e3aca6a1cb551a4a29f63bc8a7d1a861de465b86d49a87350c5df8a7d0e0216b453687791b5a2a7c0ca8f9f120e332a53ec7010b5a29b45418b3314fa1de45aa8b4921ca317c2ff83d70892008c79c8beb032a3e7c7d98f950daa241c4b98017090a45fc28e8ccb146a294c02c8a9f18a6379471c84b7179a3db45078be118023aa478489849d53279c7f08ea91cf22c045754be19d3e0eac6808f4917c212fc85d4bd79d3e0eac6808d071b1e45e2684c77916aa34945368d09196e241a684ca491a112f8674f83ab1a02341c2be8d4d17c22f5c6888f491e8a32c46678ec51a7e3a4c73c4cb794e232da7f0ce9f0756340485d8d0f1fc134ce5d58d3295d730c474f83ab1a4e2bac61c88211f362ff47c48f8b02be30645698bb30086390a749cc1f0756349c5758f9b17fa010c0af8e4298d73a7c1d58d011a0e3b1470c8f4518d6363a7cdcc3910423e6a6e5ca6114be33dc2698a6d074a379c6c685ad0e9a241c65bcbeb202b06547cf4d438b5a350a4e9c70113a63c044f68d91202a13dc8404de796aa298452f8a6d1bce0e9474f83ab1a02341c5a48cb71b9631bc5d882270e9a42ec6c78d0f1e72020c6758e190b4e3cbc74991529b97372c5308a5f14da379c5f98cb718663a7c1d58d011a0e15f46a68cf31e8e39d48728efd1d7e32047198e3518be1d6462189851b023b4c73c8df115d61c042538de91e5a387a6bfd0e51fee038c6bf4e9389ee242c70e4c4398663afc6408e3318be298452f8a6d0e0213dc6f480831e5e3872640cc8109ee1aac5368a6114be27c4621904d1d521c045d18e929903001c6ab84ff1d3e0eac6808985190233ac89090ba98871aac69a84ff1d7e30cc74f83ab1a02332457e8b0716123e6c85d8d0f1b820f346308ceb18863b8c8ab4efd94da3a7c1d58d011a0e15f46a68f6b1a2226147a289f11d8a2e8c38084f71d2737a477e8e9297e73a7c1d58d01184e30ac85d8f489aff02047734cb794c2297c5368de71b963a7c1d58d01196e06546bf8ebf1e9235c485d4d7f9b9632dc0ca8c2d1866298452f8a6d1afe29b45aa8a6114be3a7c1d58b49196234fc73c87011bd2241c79b82b317e6317c16e8055024a3ce45758d2709ae036485b4d7f99d63d247a28c8513a6454c3808de90bf6020c2c48f2f210237048448d350d5635fc7194d719d3e0eac6808d070afa35346888f45190a3dac4c289cf185a29b43808de90bf6020c2c48f2f210237045858d71001626dc5ca8d530e0235fa6a9ccb9221a354a6bfcc5f1c39420678089f121ca3fdc63c8fc31dce28547844bf3832a30b46198e9f075638cc27f8da70be6349c5f98f9e9bcf03e46f34d2ba10234aa876d08121d943fe84090fe953b2a746bf4d0fa102343a85dd08121753d568408f54a2cb42048b24dc9a102372282dd08120b54136840904c9e2742047894f399e7235fa683d0811a0d361e8408d869d8342047604b23a1022c8a78bd0811e2d39f68408e7c97eb42045fa4eb9a1023ae269fd0811a7d36ee8408dba996f42045308a5f074a29b474f83ab1a0231bc5d8874d010616247838cbf2176343c675915313e20d8c7d98bc91e11372e6e580831baa3d926e5ca6114be0e94536870108813f866758e9d1fc13bfe77f8ea89b4f2ccc7cd50d1996233ac81c4b0194c2) (ReplayFast.packedGroup 6 0x32248904b7b85de2dea661c8ff1ef5276e4ed8cc322ca461a629c8b31bf53b7e482903c9c0f222c3e68f4a943f287c7b44f93985a04947194a1f943e3d827d9cddd16c1424652688b321212fc67a28c851fb3318c7ec4a938be6369a6c8c9ed048236428bdc9ed0e9645ea69bc651111605ac69b8fc89a331b8c5fd8ac9161637e400589b71b522e5468c8e629b3735ac4b08d9a9d3735ac4b08a4517b6241474d8a931ed1308661080ff1c692fd65708adf17e92b1e5638ac31d793a065548aab1d0134be6978d1a9a833a7c5128d5ea2a7272c7a28c8522a52a664c28ae115be2a62665c4cf09ae332a828cd6b12c241428b5cbd103aa45aa515cc6f1b4d35ae5aa8d6b1a493b465d189f109ee3b426b5ca611ad6297c515890714da042c3808de89ad72d545308b4919ee134c63b8d6b0cfe213c6a04d6b9b1a35ac79c8375021635026b5c4d314c233dc63b8d6b17e210445158907026a292453690e50e02042c46e84410d863ecc7c98e0712e6121476f85e318a629e425b8bbd17562e944f689851ee23aa26b5c4d316aa298467b8c771ad628ac4838135149229b474f83ab1692439475a8c6f06ea2a3c549867f1e723634085870108821b0c68d81951f66381c4b984850bc6314c25b89f11b02356c6d18e791a4e353c61b851710b21f1c6ac8de51ce13ad62698a6119ee31dc0858d419456241c5248a6d0a3a2fbc6a08eb5135e3eca515c10b145629b45248ff716aa29846848edb074a1d340418f2f1baa134c67b8c771b9636345a48a211e722f8458090ef1d3e0eac6808d070afa35346798f471cea439457e8cbb1dfa2cf48474d0997de28ac5368ed50e9e3e7a6e5ca2b149229b45308cf709a6372c5308ff71a122fa4536874f1f3d34266848eda9b97286c63b8dcb14c23fdc5df8ed51a123b6a50dcbe91da935065248a6d03861472766c16b1e952f862698a6119ee2f846c6884f196d2f865f08dbb1cf23f844c28e9f075634045aa8a6121762d245108f3919ee3a547668d411ad6286c5158be102161aac69a8fe1130a3a7c1d58d011a1e42ec52487011d4e17ec2c489d31b822cf45f98f491d7e351a50dcb3d17e63d2475f8e350a6a346a6a0cb5514c2297c1d28b4914423ce474a8a2b149229b4085874d0bf635042c44a2b8216134c5aa8a6119ee28ac2d68d8d15362a0c6378b4914423ce45248a6d21de3a7c1d58d011a0e15f46a68cf31e8e39d48728701088217ec04185891baa3cbc6a08afd19763bf450d908fa11e06046f84efd94923bf40ca8d7099771c045248dcb179a30cc5f08e9f07563404683857d1a9a33cc75f8cbb1c66310c3608d811f7e39e486b8d2695fb2a0c5248dcb179a2bf26a0ca491b962f345f08e9f075634047f090bb1a1e26144e98a1b1b823d246218ebf2112350465d4afd800e355c27f8df915fa2e0a515ca611fee3b6c0858195145528865308ff71442135c1ba8eda944329245368a6119ee134c510862f18ee042c6e58bbf2029423e0858a491ee528865368a611442134c67b8c771492042c6e58bbf032a3e7a510ca6d17de3b527d5ce9f07563404683857d1a9a33cc4c28fbf1fc23dac7d58bb11d7e448464490889c2338445108e2697d72c2c6fc4be196aa298467b8ff7148a2f845f5908f1dae0ba47838f371a4a29b42d390550a3a3b6c5328fcc9daf298467b8beb211e2f8487790e51fee28ec8518ed697d72d545a48f391a4a298467b8b5317d53b367668ecf1d3e0eac5308cf709a630dc6198d2718ee003c5d58a7e9d533a7c1d58d011a0e15f46a68f6b1d523bfa6d1cd811cf23a7c1d58d011a0e15f46a68cf318be0b743608fbf1a4e2e9462d4d5ba1ca43bc74f83ab1a02341c2be8d4d19e63d1c73a8df1130a30b46158fbf205e3daa877ce9f07563404683857d1a9a33cc4fe90ee97d72f845228a611d3e0eac6808d070afa35346798cf721ca3fdc2698a6d17d6162479b8f071ab6291479a8e9f07563404683857d1a9a368c8af8da317d61624783904914da2f845228be518963a7c1d58d011a0e15f46a68baf13e23c046ed8eb3148a3cd45ec846b1b9a3d82759cf6b1a223d247598f45199e27ec6cd8c8516de3b146108c6b1b821b8c83f4eb397d616245f090e5139e3fdc76b8ba713e20654784515f930a457c7b54d5b9b1a356c60d88391db62fa475985c721de3b5a6d1cbeb0b123c1c5f090e51fee368c4c289cf20162fac2c48da3130a3c045d789cf1d7e30ac6228f07209229b45f090e51fee27dc5558aa91d7e30ac74a8a45142220e46cd8f6120360b7465d86ab000e33f48868ae8a0373a7c1d58d011a0e15f46a68cf31e8e26144e7904320363b1c6598dc102d644fa4fbced7174e27dc5308e9f07563404683857d1a9a33cc7a38985139e43947fb8ed7120a410c50c8ebf1856311474a8cf709a62efc76a8c77186627547ca8ceb199e05ac7a58eef0d5927de4828e950bf629842c48f07209227dc5f08a4517ca3a7c1d58d011a0e15f46a68cf319ee3fdc7b08cbf1db231246a48edb179e28544ea500ba14a402c76b4eef8872369a780ca4517c22ebc5368be513e2376c4e790e51fee05a478083d1087e3b5a780cf071e0229147778e049b472fac2c48f0714da2f845228be51b462ebc4f88ddb1bce05a47788eef13d5379e4f884f71d523bfc5d18f089b47)) (q (ReplayFast.packedGroup 6 0x1b5c5aacb551a4a134c6258e9f1b1a16b433f8a5e9d3f3a7c1d58d011a0e15f46a68d6b1b722d4c6138c6d189631dc5aa8d250e02042c5368e9f07563404683857d1a9a33cc7a38e751ad643bc8728ff722a637c45d789f109ee36b452a8f2e9b5b3d146428bf116a62d545a48c4b18ee3ce46d68dc115962c2c177917d172d3cbe79780611f1e331c52b8e989e5f3cbc7988f331c3a38245d58ba30efa397a5a9cb55189634945a98e9f075634046b590bb19bd31de5aa8d2509a6135c1ba8a5f94be31da625ce9f075634046b58c4b203e2d546928fa1149e134c5418d431b1a35ac51f8dad1d3e0eac6808d070afa35345e68ebf1b722fc280fd0bb19bd3afe75f901f1a6a002c8904bcd9ad63a7c1d58d011a0e15f46a68b7495072d546928fa1149e312c0858e9f07563404683857d1a9a134c52f8c7715062f345f98d8d17d22f5c6128c231ed634444c28f45153e3b1443b8e5297af312c6b58bd69507312c74f83ab1a0235ac5418b551a4a3e845278e9f07563404683857d1a9a35ac5ba8fa11a9235840058da916aa349452a8a3f1d3e0eac6808d070afa35346b58a39160622446dc8dd4947330045868fa100162d546928a55147e3a7c1d58d011a0e15f46a68d6b1b72437c7a28acb14712a0e85d8cde9bab3d145f88c85156a37026b0ca3f1b153e865aa8d250e02042c5368e9f07563404683857d1a9a35ac8728ff70a3a17ec4838fa11ac22d546928a6d02161c0428e8dd5120e312c6d68e9f07563404683857d1a9a2d242698a831a862ccc6c68a6f1da235fc4c28f391ed63f8421c90c30d3a2c048904a6f89a6350c6c68b551a4a29b408587010a3a37546b58a831d3e0eac6808d070afa35345a48a6f09a6350c6c68b551a4a29b408587010a3a427c61390e51ad617ec7d08589120e36b474f83ab1a02341c2be8d4d21de3cdc75f8f6b1a2226147a284f7210241146428ec514ae370468c91569e6f134c6a18d8d16aa3494536810b0e02147484f8c271ad62a0c5998f37056643942fd8fa10b1236b48778ff71c1e134c6a18d8d16aa3494536810b0e02147484f8a831ad643942fd8fa1120e312c6d690ef1fee37847d584f7208a2f0c7cf4fab98663a7c1d58d011a0e15f46a68cf31e8e39d48778fab1f7644ea707ce0f1dce295c4f989451bc62f147854a6f9e7229bc75f8b749ac335845f39045130a36e45f84dd581063cbc6ea90e51ad617ec7d0890716aa3494380810b14da3a7c1d58d011a0e15f46a68cf31e8e39d48778a2d1e1237c47b88bb91ee6376c4f085fd1c1135fe79b82b30bf643bc8728ff7121635fc0408ba09aff35fc7128e969c1f30cc2f78e251c1e317c630908aa08b2d546928a6d175e27c46ed4c4b96aa3494380810b14da3a7c1d58d011a0e15f46a68b491ad63fdc2698c4b17ca294c28e85fb120e162479b90451e0e404c7558b551a4a29b4085870114a6147465b89069d57363475f8eab1e0e43946b58fa116aa34945298be514da43bc7fb902d16aa349453689f30b8e3c2c5e38ed4a05b3a5c50f8bbf177640b2755cc771d562a9474a8e9f07563404683857d1a9a33cc76888251dbd3a5684f8a6f1e7140b68168ed49b5b2d546928701021629b45a490ef21ca3fdc2698c6f1b5a3ce474a8d8d14fa297c63b8bb114a62f7428e89070b123cdc50d8f070b8e287c74b4bb19d3e0eac5aa8b491b5a3ce45808d01217635ac66f4dad98de2d546928701021629b474f83ab1a02134c6d68a831a8630c45998d8d1762427c8bf851d213628c45198a3f14a6404c6878fe118023afc6e0901f15963e0a6d6cc6f09a6297c63b8dad176218bc5aa8d2514da33fc4838bef1da933fe5aa8d250e02042c5368e9f075634046838d6b0a3a294c6c79178a13f3a7c1d58d011ad643bc8728ff70bf61624783909f128a3b9c67f8b551a4a35ac5298297154933fe85d8cdea13f2d546928e9f075634046b5909f14a642ec66f509f9e6e0acc2c48f0716aa34943808e9f07563404683857d1a9a33cc6b5909f21ca35ac2fd8fa1120e2d546928a6d1d3e0eac6808baf13e2376c5f290bb19bd427e4c28fe1154a427c10f8a16a08b2d546928a4f1e1226148228fe09e13020c6ea858916aa34944f884f7167e2ef4784501396aa3494380810b14da3a7c1d58d011a0e15f46a68d6b21ca3dac7a4898521762ebc4f88a530a3a17ec80989069b5b06546d6513b96662b341e6913a9fcf309c2c88df89b5b134c6d68d8ca2d729448b54d51975627a46a85091a12237027eccf45190a3f646128fe719fe12a480e4beb984a2faa84dca5514da426a562cacd1ef92b0e5618ac51cc5306e6b5896119e22d3c60d8c7a94c3341c2be4cf7966a31fa84acd6b100e4252540ca8119ed42868508cf694bf298452f4dd794c2375a7eeca611fb942be8578cf696a72d4c67b514594c24512866d0cd19ed42b653090aca26f298489b4c7f94c231fa6a5cd4b19ed31de63b8cf699e329846784d499a9233da755ca611d5535865308d609db7298476d4fdf9fbe33da6c6cd8d19ed2d3e5308b4ea1f3020487c4e258bde38943db8e2e9ca70f5c7294c5b8a46316a79ac1ed20fd3a166008b071d092c7e5308b1e939735ac4f883631e9d33de5308cf697bf2f7c5d18baf139e272c5f28f351b36292c6e98f5b12463e746e38ed8a30f) (ReplayFast.packedGroup 6 0x2fbc543500195964002877cbf1130a331c6e190389fcf15f46a68cf2a00718bc8014eed9b163f9c77650d986c64362872c74b1f4d459e6e08d9b1f89410e4c28f471116273c7488bbd17462e9c82191671fe1312e6ab9120a30f2c1c4c289f11d222f2486c8c67230e33526a8c1cd0fa633da8b5ccc31a41297e52f916a96ab35445aa50919896424284dd0e5213538968778e249c2343bc7084d3398ee34ca50fca5f143d327e6258c9ea1a7297c8694c5b98ee316a6c8cc4b1b2136366c68f64a1f343e45aa4ccba1ca332a629cc4b18a5412652f90489477297c51d50a7a14e2d52833d06716a943168628b5497db31dc5f64e219c422d5286cd0d916a935766ae8b54944b28945aa4f79a1ca3de258ecb1d16a943268648b54967f363459f4a87950e2d528b3ca5f1896459a7e1cc4b1f8528de51b8b54973743945cd4f419b1a3d02834d06916a92e4e6258b92a237312c88d4c79989631e253bca5f14ed40be6c6902ea1e743cc5aa50f5a1ea2d5282ad0e520a9429652f90a49f4f312c7d350e7a1ce2d5285cd0b916a93a7e74f90f0a213297c88450c7a18e2d52517ca2f026209fc4e850319b1a40c2748ce9116a944ce8998b549f233e445aa500da01a2d52801d00316a9349e6938e78997f297c65f4b8794be2e1a6a7cd4f1cf13a967528b54998b312c6624de9a1ca37a26efcb531bbd3dce6c68f729ee336347b84f6994be3da27b3ca5f1ecd38766c68f649ec3297c7b04e2fa1de38ba714d0ef1c51389e8778e269ad735ac70e4a0ba1ca1472704cd6b1c1138166258e049bf7312c6fd4cc79896331a7c2cf851415276e8728a49074a1f4c3a64c0996aa3ce45128fb699c72e8c5d38ce29537439428e8a9b088145b68b68b54a2f7312c8bd4e799cf230244ed91651a7e40146e08acb21fe1b8c7bf8dbb22c6297c7bf8dbb1a7e30245218bd917a62db47b08cdb153a302469f8bd321fe43b48b290051b82276c177874722d2307c7fb8ce0953b3ce47158a9d22ba45ca8b1ca4522c62c2455d86a500263e945ca8ca31b4a1f340b58abf19c230445e88b7b21a145ce0e68cf697a736346048d3f17a6298c8b94bd397a633827eecfdd0eb634928b9ca5f21fe307c4ed84a922ca40146e084551812290c7bf8dbb17b21b8c5658d3f22e6399c2c382ef21a201b460287bf02be0c545ca89d91e4e2cb45b38e57180e31244c18f6114563a3a602c9db22ca40146e090ff0dc611542548c1f1ff6301460b8b591e2e01b452e8f14982f2ff460b8cb9159645cc7338675229239fc52f87e122ca40146e089db21fe1b8c56584551cce0bbc33a9149183e12a47bf8dbb17b230245218b67049a35bc4ec8187033e2ca459683f91c6238d46378f61189239745a18f509cff3b041ff89991cfe3ddc72c50d194be346c62c8fdd21a23da25b3ca5f21fe307c6048a431efe36ec5ec9165200a370472c8b67124a1db46248c1b1ec22d246b35173983e1a940098d6f1b0e2e540368ffb1e2a301452e4abb93b645948028dc121fe1b8c5658ab51cc6161c4488455157643b46178bfb1f2e3dec0af90df18162d927bfc9db22ca40146e090ff0dc62b2c5858c2515ee43b45fd91731efd2bde58586e31596115457b8e371cc61f0c3528cdd16f143fe5aa90ff1a7e27c470c83631e9d40168028d3f187a458c6008c7d159a30bc4ed8bfb206e297c4ed8d3f187a458c4458c7d17f62b3450788b302d2303c6148bfb1a6e3f245838c2917f62b3456b87471a3a3e5c86e87951ead3f267158f38981f36ec6588ceb207245ac6708ffb02be3e5c3a38c0ea06f40dc6dd8b071f923e647cb804b1d793f26614888b1f9140de6258ad7181243fc69f89f1193e35d46588cea9f93057c3568b65157e3f2261ecb551b1a312c63e8acd141e30245238c3d21fe34fc4f88baf206e29c41b18c8722623a442358bc1177a3a947b1803d196237dc72d8ceb18ae0c5c81c8d7d1b76375c6928a9d169e1d1c6324c7da1fe34fc5aa89f106c63a445d38c7ca00b2d5460490ff1a7e38648028cb119d52dee37182ef18022c246148b7b1b321a944e087cd1d7a2cc46c34c099a7e45e2813cb5517ca294c8134c0f9c563ce2868ca4519b6087c8684c17981e305a608cc09182133de67b8b489fef36345e94cdb94be336a71bc6e31c6d434641c90d0a1ff261487f4fb7969e2d226b3c2ef1e7243346924f859402281c7e24aaf96aa27a44a28ba7155d3a1e614888b18022fec56c8c2f0f7e3a1c72086511f09336660090de95ab2fc46128bfb159a2b5c371917316163dfe7bf8db31dd638b4731903f8b0e2aec81f4eeb8d4a004c7758b951ff63d5a728ccc3209a26147a28c85184a3c0c0af910d024a39445a78ad5179e29a46924e51944a2d5256acc63184a23fc5ff8acd1efa34ec7878cc31e06057c886815915aa39441e991691b822b6c56c8cd91ace283c81c8b5518963094781869d144a331c63c8dd7147e37e2626cc4b14aa05a46624cc3959a2ffc6614dc3a1922d5267bccf118f733dc63d4a3596aa43946b5810b150e2f3c2d38a71146a14746378d5918be370a75ccadb15b23ae252ccb5314b129a65aa8a690d423132898cb55226238647db8dc0a1cb201c5aa50ef91d62d5263bc27b16a92d4e2138b549ad7031c5aa4a5f92c22d526c6c13916a93a7e1038b549897))) (q (q (ReplayFast.packedGroup 6 0x35d44f48af71b822abc81c909117462c1c715912d21ca0eac5ba8d0114c12e8e7208ba317e226144f48f45190a2bdc6e08aaf20721d2c8158fd920562e8c7208c2517e226144f48f45190a2bdc6e08aaf22ae2fec81c874b156e390c62f88b318a628a47174fd99fb2317c4598e2f145237ea530ca611a9938be7208ba317e226144f48f45190a2bdc6e08aaf22ae2b345fd90390e9638bc7148c6f18c22dda815ce41174630945f8898513d23d146428af71b822abc8ab8d751fda057c18a8c991bf245bc6eb902b1e063ffc1d58bed1a4d2bde7208ba317e22bdc6d98bf117461b8c7208b0b184a2fec5648e63207e2ad257bcaf7203936ce5f88ba30dc639045858c25037632648b78db3226e40745fd8eeaa26f39045d18af717e127a66ba89e9226e38ac79c513797e22e8c7208c25226e346457b901c93d335d44f4914d075527a65d18f45190a37044f4901d1c822fc44c28b551ca2349a4f4cbf1130a27a456b915706c62e9a89bcd75226e39025d1cf4517463b1289bd1371a492e8e5f88985174627c41b18e909aeb2fc44c28f45190a35d46e08d05141e40e44f48c4c9a0b3d146428d751b822fc44c289e922ae0d8c5d34ad59f6e352c25f8f389aeb39045f889851e8a35d48ab90f515aa3b126bace4117e226147a289fb1aea2bdc87a8ec49c832fc44c283631c822fc44c28f451d8a2e8c4f88e90a0ab29b42d39054974f2e9c7484e419c823d146428d051b822fc43718fed1a020eac8968a711a8230b47158701163a042c6908c77024a2b2c67b8a9b147e2e648b0901c9a0b3fb47208d01075634145f8898513e2370c5aa82412072455c6908cc5185e28fc5288a4d148e2d145668d4116ea30dc0928cd91d0d2b163a38ac49c833d145f889851c8243d47624e419c8241847a28c8517e23f4c8308bf1111630a47f68e41225a0eac7a28c85130a2d746e08b551b86349c79a91569fa73ce47e98d75203a3abc6e090e50e96337c85d8a5122f6289c7ee8f669c8341847a28e4121de2fc487a8984a1df3b147a28c8516ba37048778e2a96bb2fc44458c2905de2c245658b5d1b321a940098abf1f4a2e546088b7aa1cb2fc44c289f1155e22cc87290389c8339048308fd3203a35d45f8898513e2341c2be8f45190a3e9c8308fd3203a3d145f889851d5e43d47624fa79b821d2c4598fa719be42ec51b900d1d8a2fec52f8cf718be0c947124eaf9612086c5668c2917f63abc55f8abd1fa13f4e5f889851e8a321456b9157155e43e46e08fd31d8939068308e4118b22fc44c28f45190a37044f48d75189a38aa62cd01d17e23d1462c8ec517e243d44c24e4197e2261456b8dc322ad297e5f8888b1852297c667865102d639043df8d351e96319c7158d512135316675787cd18b141865f8898520c22b5c8ab8ba713de0d8c74850619e8a32148308dc11e9231e46ba4f4994a229347a4506197e240748308c51185a2b245fd89851a820eac5ef902b1a663e5a5efcbdf20c231446168bf1203a302c6a083ab0dc62b245fd89c11c5a28fc7338d4f212a34945128b4e9ccf19d415b8e66a12b075c08590949c5b2b246178e2d2002224486f8f7a98a32f7c830901d18a240748308ac917e21b8c8b08bdf1fda2eac8968e2b14da1c040858c7097570eac6938bf1130a2eac8344c5198a235041d54c5198a22fc44c28c570dc62b245fd8b33079a40ac8b491511c9e057c275847d05de2d9470b896b1f1230e47184c579a66315c8b482ef0216439a62bcbf1130a34cc8b48c5705de19d48738d4f18b7292484a4d3398c21d1c47f8d271a662eac7db8d4b18b63ce25efcbf11a0e15f46a689851c422dd27a4d0bb1e9145e67ee89cb9e72354471550e79c56349479c8b4f21ce31fa830cd751e8a341c2be8d4d1d8a41847a490bb1b362dd2830cd0717e226147a28ec51aea41846c789cb22f141865d18a4b20c22f7a70bce17166a38525facbf5184e35025facbf5139e2734503912d229a042c536870121ea13dc6c18a55198e370c84d8b551f862a6c5068e091ad633dc35d87dd0efa19fc72f4d83a29a281c8968dc91e8e2fd487a8d830e0229b47b2810b1b8232147638b1f229a281c8968dc917ea2b5c8649028963f42c46918b1f1bf228fc54d8c7719ed2c7e5fd8acd00161a744db902b1f2e2e5458f8c610e8e44346858c5f06ea38427facff515c22b7c7d94bf59eca26145fa8f471da639d454c914d140e1c04536912d0216295454d8c7719ed2a6654c8ff5a1622b6c56c8fb297eb281c896914d1b93042c6898a6d0e0231c66f48c7719ed281e7b2914d1402281c7a18ddf130a31c47e08dc91a2636446e08a99163a2fd48b58ff49ee33f047b88dec97eb41345fa8ff49ecb45347b290f11abe2a048788dc91616309c6ab8d0b1bf21c0453689b71a0634bc0ca8a3514b1356661b86c11ab1433626790cd14152a0630085911501357e5128d5e9aaf309c0858b97136e355c6818e8d0d3a2ccc7cd8c329d1b3a346978a871aba14d45e78d210d8235e2619cd5d1a4143c66828d8321e2309c619810b18ed30ce58f8c3320e243c458f8c33225a33dc6138d831a0a1c04585810b09ae332c5518ce91bf21a744db90c31a06389a838cd0b087241c45cb4e2798c2356462f8e26a1e328946af4d839b0642b46a04f65a29a43cc5e48a6898ef) (ReplayFast.packedGroup 6 0x15f46a68cf31612273c5428c290f5e422469a8ca31a521efc0098ac2939f294c5ed89cf170e40a47b449cf904a273a561cac315a239f27c2d0bd1f09416e0e68c7aa0a3414445e8d1aa0a32fd48288cf31a0e15f46a650519a0e309c6588d8f20a230ac85e8a850f5e42243568d3520b61efc3558b9121aa2d22828cd251a0e15f48288ccf18562c2460090530d5a34d43558c351d821db471a8c37163a4532829cd070afa41446678b0920a6134468d4f7994a63de27c2cf85148a2f6c6cd9109170e285c86390f918e63b6c2ca50d585ba435285ecd9b139d38165498e0517e933d66b18d070afa370467a8a8d217938166138d631a0e32c46c7857d1a9a33cc501516d93da291464f8a1722da0f447028df09407280c1208d9113da327c6f8916d142d30d682d8c35166230845638c311d852a4e683857d15263d1c4c28c271a0e15f46688acb130a338c6158b090436298c6758aab1cc633246bb8c671646357486c8c77229a2f3c63f8b331e852aae5228c2b155622f468d4aab96122aac5548cc90d5a328c75d801308aa27d46928b4902161d6c8794ce39a0e15f46a68fec99a32d3c6a68fed19d629145388d1b0f9a334463390d919c63492668ca7104362c245558aa919a21ab46518ebb002611544fa8d251812042c8664a939a9a36e2731caab15521ab46518ebb002611547314e0784362c245658aab15521ab46518ebb002611547314f47930a309c683857d1e8e341c2be8e0714c6309c549898519d6340463388bd1aba436463b914d179e346c63f8b330be6361c7c64d01930a27c46808dc306c6341c2be8d4d19e6410c6158e8109522ff4899914c9c0f35346dc4f47969e35347f68db919d63d1c5388e0718ce31dc69289db1fbd381e5a78d1b1852261470386ad1a96042c6924d4b9aba436463b8d4b22993d1e6808c2719d63d1c6e08a3722da2dca5fecf93024a2ff47d880069d03341c2be8d4d19e63a048588a891a6a41447668cce990b3494536870114a62a6c5059029839a3f7a671c9db17de3f7a6e1d0f51b862dca7a3ca451a0e15f46a68cf31e8e338c7639029190a27bc74d8fde9527341c2be8d4d1fd9352e5e78a931a95309e6138bf50c3a358c5218e1d1ee62efc86c8df097eb341c2be8d4d1b713dce5218f72a0d3290c8348f731be1309e683857d184e35346dc8bf51bae3edc82a90031fbd2fd66138b4f17ea042c6924bf59ac6341c2be8c271a9a33cc5fa8ad5160e30045868a871ac6341c2be8d4d148d2a1e5018acb1aba2a1c63b914d179e352c59985f321be3e1a613cbf515aa341c2be8c271bae353432e90ad1b72042c5244c27984e2c1c683857d1bf233d478e8c67140237046448a8502162e5c7698d4d19e52e5e5838c271bf22b2c6008e2b1e722e5c56782ef1666002c34e8c99009636a278ecf1d1ad622f469791209ad72c1c613819518ee35748a68c37180235ac3808d2518fe2ccc5674d6b984e35aa78ecd631a0e15f46138b071bf233d46e08d4d148d29265248c6f21e62d226d4cda91e3a21bc73791411d8528066b18d070afa35345234c89a11232245f54ed3a1ea242c7694d019a0228025f8cd0117e129866808a612051280e5018ff4947b340451e4d0f9a02343a675cd01217633aa7dacd691f6945368a68d269bbb280c6ee4d079a02341a7f6cd111fd9353e8a68d4e9be335a45018df0999f333c6754db99b723fb274bcd6914063a5a523cfed140635a46798db9148e36446f88dc318f2285a56acd011fda341c2be8d4d1a213ede7db8ad51e722a2c1ec90ae96932d2479c4d2f94c634ba6b5cd6b18be38cc62580069a5f2c8c0054a859a02341c2be8a851a9a33ca5facbf51c422612695c46b1bad3e4e61b8f9297eb2fd46338d2b160e308c6648d351a5e042c6eb4bf59a023fb4683857d17ea321c8c35069a0d22ef46c64bf59a9a36e2643ca43130a27c41b18a71190d461e7f68d011a0e15f4695918718de375c6a68a6d1b7229243808a0aa30f26141b191869a5f002c8904d2b9a023fb4683857d1a9a3442501cd01140535a66b48d019a0245368a683aa9e8717cc7c34ab595960bbc55a503d9b36273c88449fd887e0f4450b4acf961a2b2c5cb90df001537e682d869d1bf1400e5f79002958f3ae45638acf1d75273e4828a169c0b151c7024f798eb63de2862c1cd218932c66588cea9407280c683857c9407280c6a68cf29407280c4e789fd20793d167a28f429ac73d146b14d699a5635a2879ca6d0b4e282a8a6d14d1fda43cc6978bf5168a042c536870120ae2a6c50581cd19ee44b46ef8f711f822f646f64d2fa1e635342be8d071a5e2fd46a08a71032a2d14615914d02161c0458e8a5315363e4463b8d2114162f3c67b8c6f0eb644b46858ddf1f82356436085171a2613fc7948da718b621bc850905d16ad43ce7f68a7119e643cc7e0912d229a042c3808c7719ee37a46dc4ed39e8e39d44c28ed313fe37c487c903d01c63a7a879d14d14d22f248794a859e8e2a147638ec513f63a7469149ff93fe281481e4f7383023dca595c7d3197d35de6bb8b2b1e9928065308f469e8b3d1468083ab140239d48a68f471b9244b2642cbdb120a2e1a7a2ce751e8a33cc7a34f459a9a341c2be4bf19a0e15f46a68cf31e8d29865308cf299d733ac7f6cfed17e23d144c28c851c82)) (q (ReplayFast.packedGroup 5 0x29146798c29111634948138b49185e358c8bc80f1039a1f4c83f82dd1fbd2d268248ccf1eba2d247638f791f8a21246e084b31ecd3d766b18bfb1eba2b127f3ca0f1a0e3f9c50b4b6195b630bc5b08a3d048227b464f8f451406341c7f34a3d95b228f46ee857d20f639d2562cd6317f62b128bcd179185d336e6b18c2f107229145fd8d070afa336c5e88ffb199d336e6178a1f19b6272a763cc2f169234943ad8a3a946f283c6178d070afa41ec51b8ec71fe2446c6e04a37985e283c51b916697cb2f94617cd63185e38848268c630016375c5fd8acd1ef60f345fa8fb916162fac8b78c6d1e8242ba7dccfb917e239d27dccadb15b238845b08fb91be2358c710904d198644cc8a64df19b2237c26ebcdd717e239d26ebcdd717ea38846178df1205e2a126ebcd631c4241348998cc3229938866178e21130931b66368dd718da293c63790ad0cba34ac8798b48985f358c6178ad915b639f4683857d18462c1c6758f3b14e22614536870119aa2894534810b17de37a47ef4a7199aa34945128b4e9e77261479d8a710e0229a40858bef1bd231ec68d4b079a9a36e2611cd070afa35347f64e7da09a39f4789800b15aa318c6118b07145e2b347428b331b163a2a631cd631a1e318a66acc23160e22f466a83531a6a002c7764a0f941e358a56ccad91ac530be6178d6295b72b6c6b14cf1804e05cc63d4d63944a358a63dcc7b19e13b0676089c09ac72fd46b18c270c3a41a2613cc271526381456a8cf51a0e32c46c78c6f1a52341c2be8d4d19e632c46c78bf518562c246378a45207a2a143d78ca31a2e35dc4e78f3a9a532d3c6948bf499eb358c6838c271c0a32c46c78a9318de33d4683857d1a9a33cc5fa89fd214a45b450b81c3217134a6683857d1a9a33cc5849049207a333c5428c1d0f5e328c6bb8d1a994734d46518d290f7e004c5614e0595263814613914519d6341c2be8d4d169e31bc6dc8a0b1a4945166378d070afa30ac6758d4d228a2c2410d8db92092333c0b58e071e994516675898518de341c2be8d4d1b72282c69291451c563ce48538a6117263702505ca6d148a1c040858a0a939f29b4633870114153816683857d1a9a3fb2549cc271a0e2a4c6588ad51b1e38144e78d07184e32c46c790511f0a319c45e8f3b19e2294c536870114162a6c82d4f8597ea341c2be90511a9a33cc6158b09184e32c46c78f851a0e15f46a68cf316123004565908919e22f6c85e91091656416a844ca8521121ab469a8ca31f321aac7c9914d218a31fc61891009f0b3e1454287af211234d46518d290f7e004c56149cf969e273c6338c84939f2d3c56a8d251a0e) (q (ReplayFast.packedGroup 4 0x2f645258be5145a30bc683898519e23d846928cbf18f627c45398ea512ca40c27dacfb513e2419a678cc2f1a4a33c45a7917918de26146838c2f1ac61d1c5668bf72266319c8a68bff19863c0c3608c371efa298c59184ff1e1e34ec6064d259a0e2f6459f8d249497341c5258c2e97b3341c5ec8c2e945b28b4683cc2f1ac6341c75c89c117ea2b548268acd1fce366c5428bfb16c22c243d790011ef52d866838b6117e9341e683857d1fda358c6178a0f146e086c75789851a0e15f46a68cf31b722e6c71590491ac628dc10d8b0922f244fc55a8a631d8141268248ccf02d644fc79c90f514763fc27f6cd4d1fd92e6e6b18c2f1a0e15f46a68db9146e086c5848acd173630bc6b1821b16122b340789179039a1f4c177913f156a3f7c81d8ec0973741245cd8ccf1a9e30740b582b70cea31d2760c7cd1d8128de4c28d070afa35346798db9146e30bc5078baf1a0e15f46a68db919e630a44458f5d185e358c6789179169e0b7483f4f5da092333c0b58f5d1f8a30bc683857d2092333c0b5888b1852291441c8cdb21a61efc0af8b4f1a6a3d547a54fc59f8a37047fd87bf1a6a3d2c633909b18363d540af4c1b985e306c59a90e69ff7358c5fd8ffa975f2614683857d1a9a33cc6dc8a37141e30bc4c289f1175e341c2be8d4d1b72) (ReplayFast.packedGroup 2 0x2fd47f38bd91b36341c5428adb158a3ce46178e2a9fcf283c7f34a85941e2a12562cad9158930be6a88c2e97b330bc5ec8a4b143d341e6838a77185d366e6cd8c2e95b71acc6174ad9941e2b6456d8f12941f2f646178a0f17ca292c4c28d25171233c450f8e971f6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040040050000000000000460000022040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040040050000000000000460000022040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  exact peel_all [8,34,58,66,73,77,101,102,106,160,162,174,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b38,b50,b51,b53,b80,b81,b87,b93,b102,b117,b120,b121]) rfl
