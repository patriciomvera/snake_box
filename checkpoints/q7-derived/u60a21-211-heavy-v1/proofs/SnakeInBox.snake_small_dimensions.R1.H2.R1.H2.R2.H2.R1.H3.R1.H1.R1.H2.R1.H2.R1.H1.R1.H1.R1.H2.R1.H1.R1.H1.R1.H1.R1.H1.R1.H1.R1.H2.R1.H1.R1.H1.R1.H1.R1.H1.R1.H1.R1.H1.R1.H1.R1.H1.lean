import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4456929)) (leaf 48856629288)) (.fork (.fork (leaf 47832447049751) (leaf 43435608825863)) (leaf 250))) (.fork (.fork (.fork (leaf 4391291) (leaf 54712833)) (leaf 4440531)) (.fork (.fork (leaf 4530727) (leaf 4489631)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 47782756376)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 54663675) (leaf 130306155323589)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4358523)) (leaf 4260177)) (.fork (leaf 4374813) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4456937)) (leaf 101716973658265)) (.fork (.fork (leaf 96210421899303) (leaf 4571575)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 891386950410734484999266664520)) (leaf 69827243532351)) (.fork (.fork (leaf 128107132035271) (leaf 657)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 34638307647519)) (leaf 53331750395977)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 57629541)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4374809) (leaf 4522453)) (leaf 445254361817)) (.fork (leaf 18143888236565) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 767577834835439091427274178582)) (leaf 55204413)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 16084304263614980227)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 648721082183211673325238550535)) (leaf 66526426865737)) (.fork (.fork (leaf 70926889607261) (leaf 4407695)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 134702322327605)) (leaf 35736342732817)) (.fork (.fork (leaf 42334217707533) (leaf 124806046703747)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4325659) (leaf 131403384938543)) (leaf 53330676293649)) (.fork (leaf 52212482138) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4538761)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 990414902064898750246649167888)) (leaf 4227357))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 51132727140421)) (leaf 53332555767885)) (.fork (.fork (leaf 66527500738601) (leaf 47832447000599)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1005271996146404661023355322390)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4276505) (leaf 836910939368709853920291733522)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 119311307448473)) (leaf 134705544077493)) (.fork (leaf 136901614297269) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 51272843340)) (leaf 4555177)) (.fork (.fork (leaf 134702591025205) (leaf 53221707)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 135805324288227)) (leaf 40669405231)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 1129071441495734758279226654792)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4473299)) (leaf 4309317)) (.fork (.fork (leaf 134704738771141) (leaf 1010224360840251973481320742936)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 435992208065) (leaf 40266702889)) (leaf 131407277777123)) (.fork (leaf 123709085556881) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 141304358985967)) (leaf 52883652708)) (.fork (.fork (leaf 53332690051161) (leaf 99509359386645)) (leaf 4260129))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1238016210762704572061983604852)) (leaf 35737953542169)) (.fork (.fork (leaf 124805644050563) (leaf 103916265447477)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4465183)) (leaf 4407703)) (.fork (.fork (leaf 444985893593) (leaf 464584073995)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4407775) (leaf 140202833862863)) (leaf 66526426882133)) (.fork (leaf 100617059360903) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 57252663)) (leaf 37934560485379)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 58219437)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 54139323) (leaf 123709085573325)) (leaf 443509318355)) (.fork (.fork (leaf 57105189) (leaf 11545744547843)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 131404458745903)) (leaf 68726792233005)) (.fork (.fork (leaf 469013799703) (leaf 118211393151111)) (leaf 56351433))) (.fork (.fork (.fork (leaf 54352341) (leaf 123710025179345)) (leaf 4342043)) (.fork (leaf 68727597867061) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4440499)) (leaf 80823433846787)) (.fork (.fork (leaf 130307497500845) (leaf 48934106112023)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4563499) (leaf 51133264076869)) (leaf 45631544647683)) (.fork (.fork (leaf 439213826761) (leaf 4555257)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 123709622395033)) (leaf 46732801122309)) (.fork (.fork (leaf 4587981) (leaf 455321920243)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4227369)) (leaf 30238650343447)) (.fork (leaf 583) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 95119232573485)) (leaf 4497955)) (.fork (.fork (leaf 55531042021381) (leaf 625)) (leaf 4596271))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 72019286777859)) (leaf 134705812644067)) (.fork (.fork (leaf 99515801968661) (leaf 99517815234611)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 58384719)) (leaf 52232775721031)) (.fork (.fork (leaf 58384665) (leaf 128107668906183)) (leaf 4506085))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4588003)) (leaf 1158785629363639204299945443412)) (.fork (leaf 29138736029701) (leaf 470356140827))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54319569)) (leaf 4391247)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 131405666967751)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 455724622579) (leaf 101717107974297)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 69823216672815) (leaf 53975463)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70926621139033)) (leaf 141304358985975)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4465183)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 55941783) (leaf 118209782145159)) (leaf 127005875314855)) (.fork (leaf 105015642808479) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 130306960662733)) (leaf 138003407855771)) (.fork (.fork (leaf 57729796874309) (leaf 673482905652448238364382052364)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4522393)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 931005867666333557036501762104)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53328528793617)) (leaf 141304358772929)) (.fork (.fork (leaf 53205321) (leaf 4555261)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4456857) (leaf 57730333745221)) (leaf 39035280089091)) (.fork (leaf 631) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 66528440148023)) (leaf 4374791)) (.fork (.fork (leaf 107211712913411) (leaf 58384737)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 56679153) (leaf 881482221023039860632889884708)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 641) (leaf 4456849)) (leaf 4342097)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 42951385169)) (leaf 4497955)) (.fork (.fork (leaf 4522423) (leaf 1158785629363652716749034913876)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 87421577420827)) (leaf 4596271)) (.fork (leaf 4211023) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 55417431)) (leaf 4555201)) (.fork (.fork (leaf 138003407790235) (leaf 105014032031887)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 4440541)) (leaf 35736342749201)) (.fork (.fork (leaf 58384725) (leaf 140200551833759)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 50467438656)) (leaf 615)) (.fork (.fork (leaf 47834058006599) (leaf 46173003905)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 57285435) (leaf 52642485)) (leaf 629)) (.fork (leaf 4588027) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 54628696190)) (leaf 635)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 56875785)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4276597) (leaf 4473305)) (leaf 4342049)) (.fork (.fork (leaf 4489725) (leaf 138003542139035)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 693292364427837482149534138376)) (leaf 4505993)) (.fork (.fork (leaf 58203051) (leaf 4374849)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 4243829)) (leaf 101717107974313)) (.fork (leaf 85214097530891) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 950815326183454880137596502112)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 44535523156041) (leaf 96211495673871)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 475054334761) (leaf 478275953455)) (leaf 4555181)) (.fork (.fork (leaf 141304358969569) (leaf 136904835899561)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 85218258280459)) (leaf 5014110)) (.fork (.fork (leaf 123709622509781) (leaf 140202699514015)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 476933612333) (leaf 57990033)) (leaf 673482905652376172523805573128)) (.fork (leaf 4506031) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4505987)) (leaf 80814775779332)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 5021876)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 4227409) (leaf 841863304062557166928214507588)) (leaf 4588001)) (.fork (leaf 4522497) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 29139004497941)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4473267) (leaf 437468783299)) (leaf 55024167))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4440571)) (leaf 990414901474535384244131266576)) (.fork (leaf 59928820162629) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1044890913106860332580175134758)) (leaf 55073325)) (.fork (.fork (leaf 4391269) (leaf 454113813233)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 137997233135739)) (leaf 124808194449539)) (.fork (.fork (leaf 4440475) (leaf 4309255)) (leaf 68727732084845)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4211027)) (leaf 58384647)) (.fork (.fork (leaf 123709085573265) (leaf 53332287234073)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4588005) (leaf 124807791796355)) (leaf 58384685)) (.fork (leaf 120406926319643) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 56335047)) (leaf 665)) (.fork (.fork (leaf 69827243728991) (leaf 85221748859011)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 84122774184073)) (leaf 127008023060679)) (.fork (.fork (leaf 56187573) (leaf 4587999)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 54155709)) (leaf 99517413531813)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4588033)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 127007486189767)) (leaf 931005867666333555936184696888)) (.fork (leaf 4538777) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 20 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53188935)) (leaf 4325725)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4424089)) (leaf 56138415))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4391297)) (leaf 70926620958785)) (.fork (.fork (leaf 50601672770) (leaf 732911281978543932467369508872)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4407687)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 4268551)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4522495)) (leaf 122608365592731)) (.fork (leaf 118208171548823) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 29140078338053)) (leaf 4538783)) (.fork (.fork (leaf 4325683) (leaf 1247920940039705221737177874552)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4292893) (leaf 466060649233)) (leaf 99509896388659)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 55531042086981)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 43433863553039)) (leaf 68725718556749)) (.fork (.fork (leaf 4473239) (leaf 65427317907527)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4243741)) (leaf 103915996995637)) (.fork (leaf 112711552868493) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440549)) (leaf 4587985)) (.fork (.fork (leaf 40132468775) (leaf 130306155323469)) (leaf 4358453))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4211039)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 56515293)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 688339999733882083300511727622)) (leaf 24740152582149)) (.fork (.fork (leaf 4276503) (leaf 106115557138605)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 139103322218709)) (leaf 454248047345)) (.fork (leaf 58384693) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4260121)) (leaf 100615985488007)) (.fork (.fork (leaf 31339772813353) (leaf 4407755)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 4325665) (leaf 39058595863)) (leaf 114912455172233)) (.fork (.fork (leaf 4235779) (leaf 585)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 122610110881991)) (leaf 4456887)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4309347)) (leaf 4555191))) (.fork (.fork (.fork (leaf 53926305) (leaf 438945358537)) (leaf 48933703852103)) (.fork (leaf 96218744217647) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 26941055115281)) (leaf 48934106505241)) (.fork (.fork (leaf 35738356211743) (leaf 53332287348821)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4456951)) (leaf 136905775440087)) (.fork (.fork (leaf 131403384741935) (leaf 70926889590881)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 26941189365801)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 643)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1143928535577249675704961974350)) (leaf 4473241)) (.fork (leaf 4407711) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 38521659407)) (leaf 56531679)) (.fork (.fork (leaf 4374801) (leaf 4243781)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4260137) (leaf 1049828770395719859609753681960)) (leaf 46843117578)) (.fork (leaf 57613155) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4342045)) (leaf 54876693)) (.fork (.fork (leaf 136905641205941) (leaf 4358455)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 122) (leaf 141303956299993)) (leaf 64328209031237)) (.fork (leaf 83022322917507) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4260119)) (leaf 58384761)) (.fork (.fork (leaf 4538769) (leaf 1178586625400023222798062420060)) (leaf 4571537))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1158785629216065251710269030484)) (leaf 55253571)) (.fork (.fork (leaf 48051224604) (leaf 89619258433539)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4243797)) (leaf 4210967)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 812149115899509319876720754696)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 55237185)) (leaf 51944013910)) (.fork (leaf 4325697) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 125906229502117)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 118208171532423) (leaf 139104664461493)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 42817151055) (leaf 441898509007)) (leaf 53332690018385)) (.fork (.fork (leaf 44535523123217) (leaf 926053502972490749277473914966)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 475188568873)) (leaf 127008023044231)) (.fork (.fork (leaf 70927023349823) (leaf 4506057)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1084509830141125496230477217846)) (leaf 4399639)) (.fork (leaf 931005867408065628105368862776) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 822053845287203942044074016780)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 56122029) (leaf 53331750395921)) (leaf 4505997))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 140200686117023)) (leaf 45501833335)) (.fork (.fork (leaf 53008689) (leaf 127005338427527)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 467671458581)) (leaf 4538839)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4260223)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 56154801)) (leaf 141304224555201)) (.fork (leaf 437334549187) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 139104933028021)) (leaf 4243763)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4587987)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 451026428647)) (leaf 120407194820635)) (.fork (.fork (leaf 122609976598687) (leaf 140204577906811)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1138976170883411369896697168012)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 53795217) (leaf 135805726941411)) (leaf 56859399))) (.fork (.fork (.fork (leaf 450892194535) (leaf 46574649350)) (leaf 4571547)) (.fork (leaf 99517816021045) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 69825364353055)) (leaf 4473315)) (.fork (.fork (leaf 4407791) (leaf 4292891)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 467537224469) (leaf 53385567)) (leaf 4309253)) (.fork (.fork (leaf 140204578660475) (leaf 70922862534689)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 116008879808643)) (leaf 4571527)) (.fork (.fork (leaf 4473237) (leaf 53331750412305)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4407727) (leaf 57072417)) (leaf 110512261111943)) (.fork (leaf 1158785629363652716749034520660) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4473271)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 4227361) (leaf 64328745918563)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 708149458509379421723259224078)) (leaf 4325749)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4292895)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 66527500738633)) (leaf 29140078370853)) (.fork (.fork (leaf 141304358985951) (leaf 54843921)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 1267728283084220674327277469824)) (leaf 111610833232003)) (.fork (leaf 119307280507029) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 901291679798411096616602468428)) (leaf 4506055)) (.fork (.fork (leaf 4424109) (leaf 15971647750865510403)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 140204578824415)) (leaf 4440573)) (.fork (.fork (leaf 4407767) (leaf 106115288703129)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 460154348287)) (leaf 54303183)) (.fork (.fork (leaf 4210971) (leaf 53762445)) (leaf 54335955))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4489645)) (leaf 1188499817268446144018875940960)) (.fork (leaf 123709622509721) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4407707)) (leaf 4424161)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53025075)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 58384681) (leaf 95110776004621)) (leaf 4276521)) (.fork (leaf 136904298930329) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4292929)) (leaf 98)) (.fork (.fork (leaf 99509896388629) (leaf 66528305913909)) (leaf 58384727))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4342039)) (leaf 4456953)) (.fork (leaf 30238247673863) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 732911281978507899821858521096)) (leaf 46734143692805)) (.fork (.fork (leaf 4571585) (leaf 4555237)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4309289)) (leaf 70926889607285)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 57432909)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 54893079)) (leaf 114912858284177)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 57219891)) (leaf 4268551))) (.fork (.fork (.fork (leaf 51809779796) (leaf 688339999733990172990103502854)) (leaf 4407719)) (.fork (leaf 4456905) (leaf 713101823203226734181224775696))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1010224359954776731096469012504)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4440533) (leaf 649)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 16084238292916330507)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 33538661785629)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 96216999387271)) (leaf 135805189939383)) (.fork (.fork (leaf 4473321) (leaf 53332555702301)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 69827243663455)) (leaf 114912858317001)) (.fork (leaf 4260169) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 84122371432583)) (leaf 101716973494325)) (.fork (.fork (leaf 66526426882073) (leaf 4555241)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4309295) (leaf 4489647)) (leaf 4588031)) (.fork (.fork (leaf 117111747322053) (leaf 54499815)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 69825498701903)) (leaf 114912724033613)) (.fork (.fork (leaf 623) (leaf 58039191)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4309357) (leaf 66526963769429)) (leaf 822024830477183337389646970892)) (.fork (leaf 128108608643271) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 440556167885)) (leaf 68727329169461)) (.fork (.fork (leaf 67626206978075) (leaf 55040553)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 140203773255855)) (leaf 4456961)) (.fork (.fork (leaf 53823291506) (leaf 4489665)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 455858856691)) (leaf 57645927)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 58384705)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 107212249784323)) (leaf 473443525411)) (.fork (leaf 655) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4342085)) (leaf 140204713140347)) (.fork (.fork (leaf 4342109) (leaf 53328528744465)) (leaf 599))) (.fork (.fork (.fork (leaf 52828443) (leaf 100615985504407)) (leaf 139103322218701)) (.fork (.fork (leaf 137997233119323) (leaf 4309321)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 70926889607277)) (leaf 55401045)) (.fork (.fork (leaf 4243837) (leaf 56302275)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4374837)) (leaf 87421443301511)) (.fork (leaf 4309329) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 96210421866511)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 42682916941) (leaf 4563499)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 53598585) (leaf 99517816152117)) (leaf 140202833862815)) (.fork (.fork (leaf 58022805) (leaf 4243805)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 96210421899279)) (leaf 457066963705)) (.fork (.fork (leaf 44535388905489) (leaf 29139004465157)) (leaf 55827081))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 970595771292620742025836265480)) (leaf 85214231765019)) (.fork (leaf 58399683) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 12645390409731)) (leaf 105015105871919)) (.fork (.fork (leaf 44964896879) (leaf 105015105904783)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 53331750363153)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4374789) (leaf 1262776220732490710621275799678)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 48933972287513)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 21441483431939) (leaf 43433863536647)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4587983) (leaf 443375084243)) (leaf 4358509)) (.fork (leaf 4227405) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 51132995575837)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 56548065) (leaf 125908377215173)) (leaf 54680061))) (.fork (.fork (.fork (leaf 54696447) (leaf 4473337)) (leaf 4407743)) (.fork (.fork (leaf 123709890896077) (leaf 4473257)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4407683)) (leaf 4391267)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 633)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 58384741) (leaf 123709085556937)) (leaf 1109271653573455062324326301760)) (.fork (leaf 101716972740661) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4243757)) (leaf 4424105)) (.fork (.fork (leaf 4506083) (leaf 767577834835439091427274276902)) (leaf 4555235))) (.fork (.fork (.fork (leaf 452503003883) (leaf 95118829920301)) (leaf 98416693764227)) (.fork (.fork (leaf 64328477483107) (leaf 119311441666201)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 226)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 130303739125805) (leaf 68726792429613)) (leaf 55433817))) (.fork (.fork (.fork (leaf 42145980485) (leaf 85222151577731)) (leaf 4358525)) (.fork (leaf 4243811) (leaf 4555183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1242968575345848894931856703606)) (leaf 473846227747)) (.fork (.fork (leaf 135805190037703) (leaf 69826975031351)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43891023967)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 443643552467) (leaf 30239724199943)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136905775440055)) (leaf 4227353)) (.fork (.fork (leaf 106115691372719) (leaf 18144022454287)) (leaf 4325657))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 55630449)) (leaf 58383297)) (.fork (leaf 1188499817268455153417153937504) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4334095)) (leaf 4342047)) (.fork (.fork (leaf 119307280507017) (leaf 445120127705)) (leaf 671))) (.fork (.fork (.fork (leaf 460020114175) (leaf 673482904471784551806394269704)) (leaf 56171187)) (.fork (.fork (leaf 4456839) (leaf 4555255)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 112706183602245)) (leaf 35737416605737)) (.fork (.fork (leaf 53330676293661) (leaf 135804250415303)) (leaf 4243821))) (.fork (.fork (.fork (leaf 56367819) (leaf 136904835670185)) (leaf 851768033450251791294591041608)) (.fork (leaf 110511187435657) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 827006209981051255601953849358)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 72018481422339)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 990405230067978467210733617168)) (leaf 4325661)) (.fork (.fork (leaf 31339638497305) (leaf 4506065)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 66524816023605)) (leaf 4587977)) (.fork (.fork (leaf 647) (leaf 70927023824991)) (leaf 4538755))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 14844950634499)) (leaf 131407143362735)) (.fork (leaf 473577759523) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 24740957921293)) (leaf 55530505150469)) (.fork (.fork (leaf 112706183635021) (leaf 469148033815)) (leaf 4227333))) (.fork (.fork (.fork (leaf 4506095) (leaf 92919001391241)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 1105924)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 128108474425541)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4473317) (leaf 443777786579)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 35736342749209)) (leaf 4210999)) (.fork (leaf 96210556149775) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 55810695)) (leaf 35737953558581)) (.fork (.fork (leaf 53565813) (leaf 1109271653573455062323789299776)) (leaf 4358451))) (.fork (.fork (.fork (leaf 470893077275) (leaf 78624276406403)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 96214716899371) (leaf 109410601984131)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 118210990497927)) (leaf 53778831)) (.fork (.fork (leaf 4334095) (leaf 125909316690019)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 67626072694811)) (leaf 653)) (.fork (leaf 16079734143533146123) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 120406925860891)) (leaf 85214231748619)) (.fork (.fork (leaf 4588021) (leaf 4342041)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4506029) (leaf 48934106603545)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 35737416622125) (leaf 458677773053)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 119311039013063)) (leaf 96217938911367)) (.fork (.fork (leaf 4227457) (leaf 4456841)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 76424849481731)) (leaf 140200686117039)) (.fork (leaf 4227417) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1134023806189564056888371396682)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4505991)) (leaf 58384669))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 139105067032699)) (leaf 114908697059469)) (.fork (leaf 99509359501333) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4211043)) (leaf 58384717)) (.fork (.fork (leaf 575) (leaf 713101823203226734181224775704)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4358445)) (leaf 55056939)) (.fork (leaf 56908557) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 58384657)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 49796268086) (leaf 42334217674757)) (leaf 4325755))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 141303956283609)) (leaf 44535388905541)) (.fork (.fork (leaf 464852542219) (leaf 4276569)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 1247918824308831417896466317432)) (leaf 72019286728707)) (.fork (.fork (leaf 4276601) (leaf 4473303)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 55450203) (leaf 50064736314)) (leaf 4522491)) (.fork (leaf 464449839883) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 5014111)) (leaf 35738356211759)) (.fork (.fork (leaf 53017886822) (leaf 30239724216359)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55974555)) (leaf 4407783)) (.fork (.fork (leaf 45636067449) (leaf 980510172086854270676569718796)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1143923699357457876775989264462)) (leaf 58186665)) (.fork (.fork (leaf 461496689413) (leaf 99509896421429)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 53286355050)) (leaf 4407799)) (.fork (leaf 56482521) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 53328528777233)) (leaf 4276533)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 461630923525)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 128107668971721)) (leaf 128106595147973)) (.fork (.fork (leaf 134706081079523) (leaf 123709085573321)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 432904823479)) (leaf 66526426767385)) (.fork (.fork (leaf 92918464454791) (leaf 4211031)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4588009) (leaf 1163730740281207899548793618518)) (leaf 469282267927)) (.fork (leaf 95117218521101) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4538829)) (leaf 57449295)) (.fork (.fork (leaf 123709622493337) (leaf 1049843277800703140339202981928)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1109252612881106658073752371264)) (leaf 136904298930377)) (.fork (.fork (leaf 55761537) (leaf 4407779)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1084492905179650891422031331382)) (leaf 99509627953173)) (.fork (.fork (leaf 457201197817) (leaf 141304224768237)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4211019)) (leaf 99513654485013)) (.fork (leaf 53959077) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4440469)) (leaf 4243835)) (.fork (.fork (leaf 4325685) (leaf 822053844696854088489839919116)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 42280214599)) (leaf 52822711)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4260113)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 124808731320451)) (leaf 4522421)) (.fork (.fork (leaf 51407077454) (leaf 4366867)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 109411541508227)) (leaf 866625127531766708720460546126)) (.fork (leaf 130303739076653) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 66527500509225)) (leaf 455456154355)) (.fork (.fork (leaf 140202833862871) (leaf 4522395)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 762606125262424593148619816980)) (leaf 439079592649)) (.fork (.fork (leaf 53332690018391) (leaf 4227381)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 945862961526514563876414799934)) (leaf 645)) (.fork (.fork (leaf 100617059377319) (leaf 47380054034)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1138976170440675999679115264076)) (leaf 55958169)) (.fork (leaf 70927023611969) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4587991)) (leaf 4432411)) (.fork (.fork (leaf 141302345490653) (leaf 140204578889967)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 127004935774343)) (leaf 58006419)) (.fork (.fork (leaf 66526426865689) (leaf 85218258296859)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 136905775325399)) (leaf 139100905971885)) (.fork (.fork (leaf 141304224751841) (leaf 66524279119897)) (leaf 5218911))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 140204444672215)) (leaf 461765157637)) (.fork (leaf 4210951) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 99513654517813)) (leaf 4309265)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4440501)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4358521) (leaf 26)) (leaf 4260161)) (.fork (leaf 53332555767837) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 56695539)) (leaf 48934106603603)) (.fork (.fork (leaf 57662313) (leaf 110512261243017)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4571561) (leaf 72019286745091)) (leaf 42336097181701)) (.fork (leaf 4210975) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1119166712108022117865006071876)) (leaf 130)) (.fork (.fork (leaf 55220799) (leaf 92919001325703)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 601) (leaf 4391293)) (leaf 134702322458677)) (.fork (.fork (leaf 127008828317795) (leaf 51129505521691)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 95115071168557)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4292909) (leaf 1208304440598833875863278780520)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 53332690001999)) (leaf 47833655336967)) (.fork (leaf 4358441) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 476665144109)) (leaf 4424149)) (.fork (.fork (leaf 55614063) (leaf 577)) (leaf 53582199))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 30239321546759)) (leaf 639)) (.fork (.fork (leaf 136905775308983) (leaf 473711993635)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 846815668756404478836625522758)) (leaf 54494462076)) (.fork (.fork (leaf 113811198697607) (leaf 120406926254107)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 43756789853) (leaf 66524279136309)) (leaf 105015105904687)) (.fork (leaf 4473335) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 87421577519247)) (leaf 57039645)) (.fork (.fork (leaf 136901614280873) (leaf 127005338443943)) (leaf 54122937))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 1188499817268455151218130681952)) (leaf 87420906365063)) (.fork (.fork (leaf 53330676293663) (leaf 7129)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4342021)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 105014032031895) (leaf 693292363247137775041065943048)) (leaf 4506089))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 35738356146207)) (leaf 123709622509769)) (.fork (leaf 121509793800269) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 472235418401)) (leaf 123709622493385)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 68727732084829)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4227393) (leaf 1148880900271092483464258715728)) (leaf 464315605771)) (.fork (.fork (leaf 128106594902153) (leaf 841863304062557166928214392852)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 57596769)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 118207768879239)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4424185) (leaf 4538849)) (leaf 56892171)) (.fork (leaf 861672762837928402911926845516) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 41743278143)) (leaf 4506001)) (.fork (.fork (leaf 57056031) (leaf 4292973)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4276485) (leaf 1025081454921766890906921844766)) (leaf 105015105675311)) (.fork (.fork (leaf 95115071037453) (leaf 1188490447982663666200514658400)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 452637237995)) (leaf 434515632827)) (.fork (.fork (leaf 453979579121) (leaf 140204310323383)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4243717)) (leaf 436126442177)) (.fork (leaf 70927023825015) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 43354087511)) (leaf 437603017411)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 46734412161093)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4506059)) (leaf 4530727)) (.fork (.fork (leaf 127007083520135) (leaf 56924943)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 53689057392)) (leaf 4506061)) (.fork (.fork (leaf 96214716899367) (leaf 137997098901595)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4538779) (leaf 4374835)) (leaf 53942691)) (.fork (leaf 458543538941) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 812149115899473287231209766920)) (leaf 48933703852101)) (.fork (.fork (leaf 139105067245789) (leaf 136904835915945)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4538837) (leaf 85214097530899)) (leaf 4587989)) (.fork (.fork (leaf 950815326183445870738781503552) (leaf 871577492225609516479219892256)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 679)) (leaf 4407759)) (.fork (.fork (leaf 4227437) (leaf 4440525)) (leaf 4506063))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1257824460501553204927940493436)) (leaf 985462536780692576485103419406)) (.fork (leaf 76425118900227) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 59930430972003)) (leaf 54532587)) (.fork (.fork (leaf 4489697) (leaf 35736342732825)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4489723) (leaf 119311441764563)) (leaf 114912724066449)) (.fork (leaf 4432411) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 127008962797667)) (leaf 95111849811981)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4292941)) (leaf 172))) (.fork (.fork (.fork (leaf 4292987) (leaf 114912724066501)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4424129) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33d26aaccf7158e33d26a9ccf70ea233d26a8ccf706f633d26a7ccf70aca33d26a6ccf7161233d26a5ccf705de0c6a6a4ccf710ca0c6a5e5cbcb19ed351e67b830919e935162788cf69a87039c67b4d4195a633da69fc75f19ed34f61c48cf69a7723e467b4d398f3e088269bc7410bae189442282c7135a060c4a389e109a6021269acd0502a534ce47183249a63004468dc4090b6933b6676863706c534661f38c3d187230cc68c886315ae193c5bf8d0d0f02346c2ba4d2d9a22342c2ef894d157a034c3278af919e534be4e3875d0bde349432b84e31a5e33b46538d23074213bc1b183fb0c6e146c17b815b1a5934be1a9844b06c534b62d382469a4b26746538d249a570bac42f8c93192e269a694cca91a4f2674692ca1b048d348e6748b2f181e303416c81b90f5633ba690cd0b176a2ecc5d68d2117662eb468c830c9a432b5c62f830d0de61efc0694d1f957a34763278af89a37284424f4d199a160f9c06988630f7e193c3798af918c2345e1548cfa9a2b293c373831099f729f467d8b7516ee27b42ba80970a2d33ee67389990226229c04b89ed16f615d2689cd0b1a26177c0698cfb174e0c3267dc7490bbe2af432780d3129a33ea689cd0b0bbe034c5d5830c9a231d24685c25b1a1f24741548a7d1a1a343c5bb8b7b1a15343e687832d104a24741d682a915ae025c61a85749a1f044c28b899919ce2dd44f68c2d185e15d456b8717075a2092686cb7916fa342e58d8ce713da342645389989a0f0d4c22584e29a0b136c1f3813110922c8c33980f114c6042c4c34d0389b6318c6814cfd933a1a7450d88ad19f9340e5a480330dba34063798ba7061933fe24f857499fb1144650824699f71bcc6798c6115f215d4154809699f30aac0354cf594f233d267bc70f19eb211c25c4cf399e62e9c1864cf38de6317c1868ba915ad33c62678c0b10b133be2678cc910b133b65518ceb946233a659783d299cf1e7c3364ce5927a1802671c1bd0c01338651b860099bf1b243004cdd85ba180266dc8510c013366264860099af08fc3004cd580761802669cae70c0133463b88600999f0a343004ccd8c020c740fa4ccb8c0225ec0fa4cc98c02104c0fa4cc78cce1bfa662c2710dfd330e3fc86fe9983092c4454cbf8082222a65ecaed111532ee3bb888a99730e8c4454cb79222222a65ac591111532ce193888a9963226c4454caf8a12222a656c107111532ae3ea888a9953222c37a84fc994f222c18784fc994b222c07684fc9947222c56d84fc9943222c47f84fc993f180410c80fa993b180421480fa9937180400b80fa993318045ac80fa992f222c44b840e992b222c282840e9927222c081840e9923222c4c2840e991f2a5437f4c8d889a1bfa645c6ff00720c6a644c6ff0ede0c6a643c6ff072e0c6a642c6ff12160c6a641c6ff05160c6a640c6ff10120c6a63fc6ff00ee0c6a63ec40f016a222a63dc40f1542222a63cc40f0e66222a63bc40f06a2222a63ac5a501f531ce0cb80fa98e3286407d4c6f8d3603ea636c2af01f531ae41780fa98d313b407d4c6781f62b3c4bb4c6581f60e144bb4c6381f615b44bb4c6181f627a44bb4c5f81f619a44bb4c5d81f622742074c5b81f6142c2074c5981f604242074c5781f6262c2074c5587ca1bfa629c40f0bba03ea628c40f03a603ea627c40f148a03ea626c40f0db603ea625c111081d31264cb840e988f2d6c2074c458f96103a621c3f5081d31064ad840e987f103c0b18000987b103c4f180009877103c32f80009873103c1348000986f103c3f98000986b103c23880009867103c02e80009863103c5868000985f103c3c88000985b103c1df8000985715040fa4c29938607d2613c24503e9309657581f498470e7c0fa4c2180fe07d260fca6f03e9307638281f498370c840fa4c19912607d260bc50303e930560fa8b6d0c01304e0fa87dd0c01304620381f4981f07d41898600981b07d456f8600981707d44828600981312c418d4c07814a0c6a602ca8b0635300e2fa84fc9803079427e4bff94ba13f25fec6f109f92fee18584fc97f321fc27e4bf789fa19ac4454bf584f213f25f9c1f502ba25da5f8c1f513b625da5f7c1f50cb225da5f6c1f504c625da5f5cb4306352fa6351831a97cf20d418d4be589560c6a5f1c72106352f8619d831a97bf22d418d4bdd863601ec37f4bdb8e060c6a5ecc31b063e1bfa5ebc31b111e1bfa5eac31b09fe1bfa5e9c31b12fa1bfa5e8c31b03f61bfa5e7c31b0fb61bfa5e6c31b01e61bfa5e5c4dd06352f260708976978f2b2c4bb4bc58eae25da5e1cb0f12ed2f063c98976977f0f044bb4bbd92ee20ec07d4bbb92ee028c07d4bb98e4a25da5dbc977117203ea5dac977024e03ea5d9c9770c4603ea5d8c977087603ea5d7c977004603ea5d6c977166e03ea5d5c97707b203ea5d4c977127e03ea5d3c9770ba603ea5d2c9770ae200025d1c97702d600025d0c97713d600025cfc31b074e1bfa5cec18906352e6e503831a97331a3418d4b9785420c6a5cac81b06352e4e24a831a972316a40004b8f833600025c6c2b300012e2e4198000971310c40004b87803600025c2cb3100012e0e00089bb081d2e060008639081d2dfe0008909081d2df600089f7081d2dee000867d081d2de60008487081d2dde0008075081d2dd60008a6b081d) (ReplayFast.packedGroup 6 0x322c0ab4e838c1e3a0a740c1ed1d013ad675a801899db33b43714e2985a238a275bceb7060d3ace759871a9d173a2c2d34d198eb2102413f4cef8b9633ba76fcedf13713a7e5608b4f06c5396e127868b0a1a1014441890108fe170472d8e9f069620643278643064a39446888d189de70c94778c64310313bbe204863e9ddb372439489751dd724a4774c55f00053b9e0638947135a211458a88f714b2087c04e8ccb1dc6133c1b189c710621b1402a899d06ea17bc4b283eb0eba00fc466847501861ac42b3852b1d51309670687b9184a08c2772c363138e112c75f4ee39996133c1b189c70d8a1fb429b8b4f15813b864a384d29dbf216476ec939109d3b6e0718ed982e2104276bce0118b9396e72d8e289dab144435b82529da710243ac4ed18a6e33be26386c5127233ba767cb030562091a73bcd9f1ced3b366fd87f69d9710245434d97989a365a70fce1f06c53b2643788de9d8f0d2c3df4e979d2e0d8a762c5b70a55397646888009d531ed47544e659c5239946878e5d11013b0e1808acc9d831fb44184ebf89c6195a72cce2905a22c8c3398e5901e1395e72b8a629d7b373c4df4e5d99fe39742004cff9b3a33fa75dc43706793ae61a5817300da1af267ac17300da28aa67bcdef19ed30ae5688b14984f309c6158cf78936208467b815f19e93ade5af8eb586623ace0cc8e8b9d1633b417b4ea7818e251c75389ac9d631ed442d4e9d9d3a1af2757c7b508ea3ab6358852a9d57349c4b2803e9d530b9c0424ceb889633ac0614ea78d62289c29581830f6a3a8c173832301093a962f487969d472ba46db87729d43220c4804e9f957a177c2988a2b1d3b01b44c38173113e17ec27a4e9b89ea05cc0364e99886e067274bcccb099e341e4e38ce91a0e195a72dce5b05a1317662e8c97193a07f274ac11d14b13a4e68d827e9d23298c747c84901e219cc5914e8d915a17ba745c15b138d3a2621b83fe9d0f08f46464e7781122c4473b88149d0b02342108e838df23a0656e82810f4612f47144e7f963627b273ec183010a289c2698e7b935a251a73cc5e903ed39de46883829ceb36740f84e73859639c64c38207113e25b2734ce6916ea27b428b8d130a622124591867301e2298c08589869cdf304c2454e6d9b3e329465183ff0f9e0dfc56488f30c76363c6268c51191939ae2ff8c45062d2f1e0d68bc7059139a667389990226344c2988849164619cc0788a630216261a733cd1115ad399655e85df0a62398e42489871646042c3398a6301e1398661685749cbf193c431830c9cbb0b4472dcb230ce603c472cca631caf042c4c34e339c662dca727c4111c9e07aa72ac41902e227ba67fcdc912e934365bf8cff1a1933ce1f3878108be193c55e88630f7e33ca721cdf31c85394e36189749ca330cc61c8cfa9c9f294c1064e4d98aa0e447258e3d14c1392e62a8cc70a260e444764e4988122dca723cc55192a32445308e3d13ad39164688abe9c8706bc4b34e41886e12fa71fca53083138f655f88d116d138ee2f4860c9c730e0c71bc8d1048538d63ac8e3388120042718c41f0abe002a717cb7308122d8a68ccc3d18722b5c5bf8baf1a1a15d468c849f19e628443df8e2d0f01347e5d38ba90de62b5c3df8d1e9c5b2af43274e2b82620f9c68588630bbe1efc32785310de6079c5d78c3115ae33ec688caf9055138a63178e29136607546884e299a5a079c1548e27986230dc67d4e25899e0d8c6748e2386a6112a710ce1b10b1387e16c83530896138c32b89c69c3b14dc36284ce9c372cbc3d54ce999d206e2675cceb016d38664a68d109a17034c6854d0f93aa343a70bc0af1531385639683469c2722fc2964e118c5608ca707c445005938365a087ba9c170f8c4a54e098bb6073a703ca430dad3816175885e9c07135c0674e01956a1d0a6ffc36911d137f62a7814c9bf711640244df995e61dea6fbc3a9122d37d62cc818a9be728243474df18546207a6f7c499012537b608789909bd7184c10a4de996aa1f1a6f3c3f112a9379652786e69bc70bec43a4de18bc233d26efc1db19e937765268cf49bb71b8467a4dd985ea33d26ebc86d19e937563cf86869ba71e7c4074dd18f3e123a6e7ccf5096e1bfa647cc8f19e937363138cf49b9708bc67a4dc9888233d26e3c02919e9371659e8cf49b871edc67a4dc187c233d26dfc94919e936f62ec8cf49b77072c67a4db9865233d26dbccf5114233da6daccf50a1e33da6d9ccf5021a33da6d8ccf50c2233da6d7ccf5042233da6d6ccf5084633da6d5ccf5002633da6d4ccf516a233da6d3ccf50f8a33da6d2ccf507da33da6d1ccf512a633da6d0ccf50bca33da6cfccf5109a1bfa6ceccf5098a1bfa6cdc79f011536663858cf49b2f1e7c5a34d958f3e274a6c9c79f0c9936463cf845c9b1f1e7c2b4840e9b1b1f9c67b4d8b88c633da6c4c05119ed361e57e8cf69b0b1e1467b4d83876233da6c0ccf7005e0c6a5f5cbeb19ed35fe67b87bd063535f655b8cf69af71d1467b4d7986d633da6bbc8eb19ed35d62a88cf69ae7053c67b4d71939e33da6b7c64919ed35b612a8cf69ad7116c67b4d6999ea1f2467b4d6799ea0fcc67b4d6592ae33da6b1ccf70bce33d26b0ccf714a233d26afccf70dd233d26aeccf705fa33d26adccf710ee33d26acccf509ce33da6abccf701ba)) (q (ReplayFast.packedGroup 6 0x39862c689ad0ff6211273fc7d71b1e10dc4794b7b9bfa04ca7bec717065a145c7be8b7b16ee39fa7bece611ef93d16441890108fe3d1275bc2731d6e03941fd8ee506a633a428d8d210d393a0e74189869f830fec2774e91930e3a4468b4ef19de21e244e34ef195063bc27dfc7991f7b02ac742c6251a67175c7b7c7411a27344c2498f6e9a4b061c696cd2d1a4a387c6994d219c3e0e82696ce971a493bc621786ed1de205a43cc80ab0c4a175c3a08d2d1862344c249820f14c603c43398b23109204c46904ef182d21e6405586250bae1d046898493041e298c07886731646212468b83a102d21e6405586250bae1d0402288191de23a141b381c9045a2a4c2b783c69d0b2bc47424d2d83ce344c249820f14c603c43398b23109214c469682a91a22261c74184570925344e022881908ae3bc2734ce691032190c61e83249f773eec6178d129cd33eec6178e689f7730ec0f34ef19a3a0c92688ce5106492e0e5c18ef11a212e0e61c832499cf339c6168d139efa14c46894d1199ce30b47344ce7986e079a684cd0919cd3e067dc8f810c9d3ee67dc8d1117062ddc7db4fb996fe3ecc56b4fb7963633ea7dacc3f0649347661f8d1c9f673ecc7da80fb1442103a7dacfb512ee250c07d4fb5800228f42074fb39f663ed400086cf081d3ed64bb83db01f53ece07d81a5081d3ec636582db12063ebe5ef8ded1796291c6b686749f5b385418a4d0d9ca20aa461e8c390f022be45088d0d15ad3eae6198f7d1a2630fc29881e69f53383c5474fa79be61bba7d2cc9519263e8e6fe86309f43380c64b8c9102c2376c4864e5991861b0c7b3cded1b3a37947b3896a9a0b30c461b8cfb055230ec56b8af918f2341472c8557080233fc4404d298e1a101270fcc0f181a387a7bfcdef1415340670b88389a17342c1864e19989e314434f4e2b9bd20b127cdcbf71a92356c7cd4e659afe04b45f0827c9cb730cc1928643103237a461881e71cb6399450784009a2f04c41f384db02a6319c68b8c3103ce319c6328c630a6238ac70c8d009a2f33cc68b4f11987e0c947888149181a303c42d8f7f1c3e34a27bfcf7f0f693a060858e8098bb38044bf8c5c9f3f210c6d68a909f3b2be434b4f9b92d235641028d390b9a0cca7cccaa510162f6a7cbc6770af93e562be867711f93e4e6f786909f232f6c0ba868310153e3e48984b49f1b23dc58a4f8b9a42261c74881309f1321144d64f8797960a0a675cceb06c53e163cf82589cf7031c4228e7a9eef1d7423a86b10a561ed442d8ccd17020c940a481e70d1639a440c8643018e251c4d68845162a2b441d08d211eee261a7c1c5431ab21cea7b2cded1ec9386e1b18c0b10b2386c16c8353089621bc46f4f8197563dc40988849164619cc0788a630216261a692c69d0a360fec072827303560d1401386d31396238c42d83250f6a34947bfc52b0bde1ac43ae84749efb044c28b899913da2dd46734e1f9c3e349e6838e209e2330fc6548f11064a0fec0a4885b0f6a14ac35884750eba13bc2f783a11d2e349a7bdc82b08ed3de6321829e99df2fdc6f68d49164a05d4552899f0fa234e46b189689a4714dc5f68bf1181a303c6918cef0e6a0c640618d8703f13dde44f834b1eeb17ec74dce9b0d793dce6fc8b11188e198a7b8c3e710c60c32678cc8f1be6259a711cd231c460d8a68ecc331cd2079a68fcc8f1be6296a679cc6718ca318c1f38cf31a3e28441868d0d10c6347456b4ce9999a332c16c8ce91c3633c2748c10b1d213dbe74189869edb157c20f4f6b972a1c644954f699bca31e463b86f71ecf38cc4ba4f65923633fa7b1c06712c61a7a67ccbeb1be62f846bb852519f13d8627c8daf14c93d7e5e58b910ce93d6e6f98d7f1eb53d7646c870702813d6e4cd8d750cdd3d666ce89751eaf38cc68a4e899d1212fa72ece03192e32447518b1f1cba090a7aacde517c619140d64f53940a22627a8c2d90e693d3e0e3893714cd3d3664786ef02da259a7a5cc91192609b27a4c37f16ce32aa7a3cde711c13d160d88a9a9e8737cc64789669d5f10244b94d3387423adc13981ab068a009c36989cb1a66216c6978eae9a0f33242678d0706c53d065bb8ecc9e7f11dc415838c9e7b10dc1da4f3b835e3c5279cc5311c321bca79bc2c51e6b346c5b14f019be6323c2d685131e013cce62f8c61035e3c541ff8b6306fe13a44798b731b1e1b0c67f4e97938e195c74b84e299eb13d467a84009e2f37bc78b4f31944a3cbe21b80ca9d2f333474b4f2d9b3227843944e979d2e302c42c83631c363cae22582d906a53ca66c58b6e9e4f14dc26386c5127233c2792cdfb04dd3c8e4788a909e43338434f4f1f8fda0ac278ec845025533f667e85ee9e370d540048c109e3326742f74f15991e3c5278bc91311cd3c566f989669e273bdc2718657138d39de3848e769e2332a428d8e8b048d3c3e7018b6e9e1b2d3c06b4f0b8bd2080a784c59511313c1e69285ee9e0b384c4254f038d6222f414b4ebf9d7e271a780c5bd1caa1bba77fc987113e17ea77ec0c3099e33a439a4e779bb21ecc73b4efb8d6214ac3da82e7010a031c59d8811128e26b45138ea7030618fc19184e901aa3bd277cc939098d3bde2e582d906a6112c1b14ee58a363b9434e4ee39c3e1a7428d83fb0eba13bc2f783a1133a3b8c4184ef58ab6) (ReplayFast.packedGroup 6 0x10f28c7c55f007946362af83b8a317157c26c51898abe137a8c3c409083a32aa6dcc409011e36e28c2c4090e2a2e028c1c409079d460620482c2a2ff10244ac517d881222428bdc40905c945e620480d0a2ef03ac4c98d64a2eb03ac2348ff49faf03ac1c08fd6a2e703ac1998d38a2e303ac56c516f81d61d9a8b6c0eb038145ae075827498232a5c4c08c10a2d32a5c0748bf4a2cf2a5c30a8d64a2cb2a5c4fd8bda9b032a5c2c58d80a2c72a5c57a5161952e05da8afca970ec9457654b838ea0d718243f5906a98d318242f68c68a2b7182424e8b80a2b318245204fdb886e007c7ed4ccf886e19fc6675157886e151c0a35155886e0ed48355153886e21f46345151886e22945c0514f886e171a8a6c4370439452e21b81d0a29310dc07f5147886e29528a2c4370f5d450e21b8572a28310dc2c1513f886e134289ec437164144ee39c88fb17e93fce39c83f71fe52ee639c82bd177144e639c83b71fe944de39c8036a26b1ce448a51338e722a9a898c73907d144be39c89e6a25b1ce439f512b8e721232894c7391109449e39c859aa24b1a0c20b8c10a2471a0c1c58bf4a2431a0c00a8d64a23f1a0c3548bb8a23b1a0c1498d80a2371a0c4f28fd6a2331a0c4cf8d38a22f1a0c5a951158d062232889c6830f0d44463418a74a21f22041768370a21b220426d8556a217220455e8d0e9f3b2b5c3b1845f03213df656b87631f3a3df2884c8d113f2333a883c8d1001e32aa882c8d114ee36e2881c8d10c763232880c8d1060a31a287fc8d10eaa363a87ec8d1123143ee4688500a1f323443ba4feb955a3faa87bc90f1b0143d63f18d80a1e7040460850f183fe3042877c607182143b62798bf4a1d7085c6b250e996ae3592873c3951ac943961478bdaa1c716145ed50e196ba3fca86fc42b1fe543760b28fd6a1b715ac7eb50d991ea3f5a86bc6611fad435633d8fd6a1a728745dc50d183422ee2867c5b11771433602b8ff4a19712147fa50c9915e34e2863c61b1a7143160398d38a187148c7ed50c1934a3f6a85fc17f199d42f61cc8ccea177161c66750b9931232aa85bc4971b7142d64de8c8ca167119483550b1960241aa857c05320d542b60ef8c68a157295c63450a9812a2e02853c32b170142963758d8ea1472c0c41850a1843e296284fc947018d42764c685faa13704c41f3509989b6054a714cb231c5134262cf8d089e772844684c49f1a113e6e6f2875909d200442fc4cef9f3633ba780ce0d1e013b9e7738e909c9b37947264fcb9bda3f2a72ece0d1cb93c8e6f48f229c8f37947234f759b0e3dd279bcde91b6e36bc79b8f3a9cef37e45fb8cc51ced3d766f48f5c9ed737947b54bc79bca2f1a701ce0d163d3cb66f48f2c9e53380c79450979c0a14ea84ace05119d424e702863ca123380c002508f9c0e037a846ce0d0795422e6fe8532a11337f446350879bfa26d2842cde9155d420e70382fea103383c294507f9bca17e283ecde514c141ee6f286f6a0f337944b550779c1e1c9a83acdff0cf141ce6ff806ea0e3383c1a1506f9c0e16aa836ce07056941ae5dd891ea0d3379449550679bde2732832cdef0c8d418e6f488d8a0c338542e2505f9c06162282ece15110d416e701890ca0b3380c0c050579c060e7282ace0d0f41414e706892ea0a337a425a504f9bd202a2826ce0d0b79412e7068b1ea09338144d350479c0a10e2822ce050249410e7028226a08337e4239503f9bf22c4281ecdf904d940ee6fc805ea07337a439450379bf2198a5c0cb810a2940d670a8b28a06731f406c50319bde0632817ce17095d40b67078940a057385437d50299c2a03da813ce0d167d40966f48140a04737a41ae50219c1a08c280fce0d0c5140767068442a037380c0fc50199c2a0f3280bce150f4d40566fc80a6a02737e425950119bf22a32807cdf9058140366b48950a01737f427050099c2e11aa803ce1700b1401670b89dca00738343dc50019c1a00aa7ffcde505913ff66fc86ac9ff737e441f4ff997ee25a27fbcde514513fd65c089209fe72eec4ae4ff19bca16e27f7cde50d653fb66f281ac9fd7305446b4fe99bfe25ba7f3cdfd0dbd3f966fe82f29fc737f44354fe19b3e02227efcdf90fe93f766f281ea9fb730545994cf39afe33ca7eccc991c12283279ecbbb0b26371425d81af1e76247c79e83fe9f4f323c7d34e659be639927afcded1ebd3f5e5f5826a9a47380c6914f879bda3e1a78acdc51e293d2e6fc8f4a9e9b37cc7a64c279bde309a67fcded19fd3a8e7018ea29ec338547b04e6f9bd23e7a6cdcc571b3534e66a48d389b0336047374f839bd23e0a7eace0312f2358c3014e43991e390a7e9cdc51e753ece7d984789fa337e426081e915193f3e7018bed17e2100c6a286029f9b323c6e28fa69f972f2c6bc8b249f93379464a8c910e6239327e3c183144e26b27e2c55f0d7d3f0e6f486f70022107c204855f0b6a19c45488c6f125d3dd67018a5f0a422dba75ccdcf048623443e78fa699e737cc03582cd0cdd38f671e8ef49f4336647d04f719a1a193c61f8f710696079a681cca71e0934466f788e69f6b37bc2a54e919d2220644c3824f0c861a2c7da8d111a06227c15481530bf633cc27a8eb903cd394e6ce8ded054e394a681c9871a06227c7ba88c49a432d8c674c40910b93b964d78be11eb5))) (q (q (ReplayFast.packedGroup 6 0x2de45be92bb963647da95ccba71d8d3efe7c68fbf1f124ade84f8e909b031b946c052b59cae38a2959cd8d1ff14ac65cd8d4521894abe7c48f1d1ede08e477052ada38a3a52955c0b120f94aa663e8c79026e3ed2793c5cb1e4d4a9e8e28e94a54b3a2c8e152a39cae3a3a61acc311f7230d45bc8b7d23ed4a867848ca923894a7e6838ebf004233aa94ed0a119523c7a7c5cc311f1a3efc7c48f8b2537427c948529991b6412294bcec1252b498474f5279a4f22d245da8bad252a475461a5295a3b62eb468752719bc2020c30b9058a4d72fcc5f6926b23914a4e5da8bb324de4a4c5d68d0b18be2ed48ec926f24e14a4e61a8f38a523093c779868b251f3a747b8528d9a1a30d4883528b9d923cac93ed27d1c494a265d68d0b24f22ed45d991d11cbe343461a8eb11d8e1a2c74e52879d363ac493a5285a4f22ecc5d68bbd0fc239247748011125241ec627873123a24404687928398ae31647155281981e303493fcf511dfa49f66648e20a4f714946758ec8986b30ec9384f7d9efa30d43b18781032130d66178c3519f549e669488c51e8a3a6c93bcf1124eb1a2c77f52738a5e164c83c8d311c5549c67338e26a4df2eb484d8e5ea4db370c900526b832a2f6450b52699342422a933cdc305ae0b2c932d2011c5e33c27b8cbad1ee1498e8ed8e5ea4c3303c60685cb1da1497e92f8bb517662eb48ed8ec718c2317c7db8e5f1ccd497e5d68d0a9f8738347e14eed9bda36747764f5b8d3237945f48f5b1e7e24aa7b4cded1ed13d666f68f589e6737b46e18f329e7701a42ba89ed15ae117c79d4d0980d215d44f68763009a34227c7cde91b7e3e3a92ecd7f1be6111c337525b9a9a19dc3f7878e9d7b304c0b88aa91d7949666a680eb13be1e3a92bcd4d152e196c3c752559a9a1ce402d878ea4a73534341846d0f1d494660988d10a7a3af2806c8d10f824032927c8d110e240ca7fccd4b03e63fe2926cd4d04ca1e3a925cc1306b23af2924cc1301723af2923cc130e6e3af2922c23b20193e7e6f488230b263e7a727cded1b9631546ce8de50efe15fc4d58e4f062d3d3e6ce8ded0b3a3d3a921cc591bce0d927a3cc591e8d490670986c0a47f384c16a523d9c2606d291dcdf719260b8a91ccdf71926070a91bcbcb1bda120291acbcb1bda200a919cdf7028948c66fa81049d9b2fcc7664f2597e63c92917cbed1c120fba916ce13169948ae6fb8248a45337dc22952279c162fbc2cb52259c1232643494ba19bce2e844c152239bce2e8444a52219afe37cc035521f9afe37cc23d521d979637b4592521b979637b433a52199afe37cc13e52179afe37cc337521598b2379c2a4521398f237ac4024e019c0232743025211992637dc366520f9be6323c2f9520d9be6323c52d520b9be209da904cdf3191e078a903ce11085948167058c9b0db1480e6f18c4f0b7d48066ce8ded12e939d66f68e749cd737b46ce8e6aa3ff37b46ce8316a3fb37b46ce85fea3f7382464c82a49bf732546fd8c9f10f547e664a8dfb193e0c0a5d2ce01174a2b826cbcb9f0abe18b46cb4d9b9a8e102414e8d9aa3ef01a42ba89ed0f023cea8facd4711a2205c6cd4dd39bea32446e94dd59bea32446ea4dd19bea32446e84f4197e63d028f9cbdd1056068c41e51f197ba2a5c2d9883ca3df2f7434186ab107947b65ee8a1f107947ae5ee82bf107947a66b4867702b209828f3cd690d06276413051e59ad215741304fe197ee05c45018fe0a3c72fdc2af86891fc147865fb840905363f828efcbf711a220547f051dd97ee06147f04d25930e081c692870d0fb13a064c38e81040d34a64c38d251a513a862008ea108fe1702714c4011c5203c43394ec783ce3b1c3794f399e72079a7a2cf4503cd476e0f3834b07cd47660f385310bbd475e103898d12d9475618688810dba155a687c30d1102218c6874ef1861a1b740a94edd86c6133c06188591dba3bc409c85e29de323bc7784f0d86c63c3446f4f2b9e560d8a7bcc36307d60dd27e0c451007e22b44b24eb388a20e847598fc09a67114401f8eb30f993a3674684509d2b3a542284fbd874216347de8ad100c53ad61d0803f1d6a13ba762c3a10a363f02615cc2b07413efe7df838707413a1674282c703053ade0c18eb71d893c7614b8f1d1a653a0e19288991ef23a0a758c3251d6205228e9c6f302621efa8e8c0330de5473e26780c30d8a233276fcedf099d3be606188591df223327a8cf51018547363fd858ca39720440428d131676134a8e4c8111676031a7b7cf6f07be2042770c0851dc2344a78fc9c71e3e091a676c9c711be33b432b4ec19d82271a8e3c9c700aa02728e2ca1b048d3a2e7458246a38700fc28d87cc9e1300fc4ce89649a5b34b47844bf590562b545fa4bdb90561a045ed4ff590562c147fa4d399056147469c51c190560e4a8dfc82b092146f64158b12a37720ac48151b98cee1d845fa4d658cee109c6b251b78cee047c69c51b58cee0a1a8d9c677160d46c633b8794a35f19dc04351ad8cee0b828d5c677052932ae0b8860b195532360b88539191946a60b8874ea34f05c45b851a582e22caa8d1c171144546860b886d4a33f05c43c5519d8abe082c655519b8abe04ec6464b818abe29ec5c04d8f8abe21e46c751998abe046a8cbc55f0d5d46562af8b6aa327157c4af51918abe) (ReplayFast.packedGroup 6 0x34747549291174949f679583d70c4249f29fccbe51ae633ca9fbce8b0e7a3f029fac2cb19e14d6e795871f0d424d6a9f9c96321154fc67b690789f4b258c7d253ef9bae49429f6d15507fd4fae7d08fc6a7d323947fb53e7a3a2426287ac74d18122cd487a53dfa7be3caa87acd8321e94f96398855320fa414c9f1ce3b0af14f8699d82d327ad341e5f08d06a7bf0ce415b935aa7bb3e8467553db9bbe49229ecd3bb1ce14e965ce93a4a7af4cec5f1936e9ac32e745f08beb15c61b9460490d51ac23564871813d242d4dbe9b7933aa7ab38c490653d39ae64f4696b80bb242d4f3e7188fa6a7974f2c7954c698a2642f274bcf071d2e30f461c8f0b18d24f360d7920ca79712a42d6935aa793485c51c9068a78f2e5c1698ffea78b4ddc81c53c39d8640f29e0c6bb02a24222865ca0121954efe6768f06a77b370c7d353bb9f5e33d29dccbe3276f052c83453b59dfe1a2c127909f1f1230ac6658ccd26854ece6ff8ef4a76334ec9a58ef71d914ebe2bf8fdca56f4a6c78192b6a68b2eb477f868b049e427c7c48c2b19964d12945d32b264e0f5c310928aa68b33349a253ada6be4e229d5d1db22194a6e3ae84751a3a3c74781929aa75306fc6eb8ceaa74f2f846ba9220a74b350c43990d4a74719147b553a19bb604fc9acd1a7205134b668e8d2d1ea6093c84f93591f114e1e9ba93871dfd4e7e7f88b491de14e766bc9024a73734ec9a55399a41e38bc9904d219a4241929c8d39120494e5e69e939597364ca29c9c1e11f054e466be8ceaa71f3324912538d9a7e4b7a683cd7719e6488471080211a0d4e2e631938998563bfc9c3cf89270b4e143455381a13e3e249c08c2aa70b427c12753839c12185c86a8d431d094cf661f90991dfe4cf29becfab1926324481e903715ee383c9be536195c62fa45ca93612441349e704861721aa350c7e34e519d7e3bdc5718f2b1752343461e8e51213244347ce8d3b1aea2fa45ca90d5244233cc60d8d26a7034cac993935f1d914dfe64a8c911dea3dba9beccf51ae648729bdd15f175a34ec6ba911b244233cc60d8c10a6f3413c9bbcdb720514dd670f8e9718553fc661f8d291e892f466158f889db7324c6488edb20813fbe7f78bd11fe14dce99593271dee4a5475f8eff1e0e1a2c127909f1f1230ac9b8cccb199a3c9a9b7cb951ffd4db6096921ea6d71b949b44d8b9b1643d29b4cd3b173a43529b3cc0921e936d664b8c9100161f3c8cd8e371b6636d482d53659af205f49958ca719462f7c90d81d7238a09ec74a8d3d1736106c86253639a7a09ea9b0cd5921a94d7e6668ccb26bb3cac9add3531c494a3e6868e2d187e4d5a9acd35918c64a3c61553599a1a38b461f8eff1d364d5e7638ba725a14d5677e8f5126a7302c710535196924754886934f974e47429a6cbdf1f954d2e5ce8ac321a94d2606d90d517b243d29a3cbe1135e487a9a2c62107ae4d0e7108e1ca683052c7f74edb9db647fa99fced910cd3b462e5862107ae3b4273dc68b185639ec127533d9d36476a99dcc3d1ca230cc684cf9d16f22df45bf8d08a67334f49945337a3b63bfc74d53359d163a32999cca725494cc669784751a3a3a147e3929ba53630aa997cbe302963fda996d32b194e4714784532b9a3a3e347df8f8925354ca62fb90c4a64f42846538f1ea64b4214991d1ad11f94c8616b91fca63f331404191e2a63b318462f90fea637328474653199a7e418a98bce1f0d394c566e591fca627201c5f190e311a63fb2988cb4b20614c3e3989078a61b16ec907530b945e47f2984cbad17663b1c6855307888e4862982cd2d1dfd3eee6318ccea067353420482f92065339e7d58ce71f7643fa73fce8f1c523eac6738fbb1b92246c72c8f591a2a31e473f5303991a0832980d09b260230d48868a7f1cbd4c068ec910b14fe342a894c2a7141e44347be4ba59dc23e243ae8c2b08ea3a447568ea8a0db3c3c848906d09ee0eec8948ba4a0db3c3c84884f720d94bfe7638d0aa5fb185c4f98323207a3a8c46d8ed69cfb47646854d139a2600342fb8e7c9a6f34dc68952fb996e05ec555923ca5ef1de40db8a0f1b924bcc1e492f6a5bb2e0c7798f811d064b7495e8e691cce3edc61a92fb1cae3a3a97dd1d91a164a4c5c98d491afe12846a092fb0ffa2c5c8af911b243e04b409e91651842304297dcd4109422e4c6a48d7f20d228e4469921f02de0e3469c8bdb180244ea97cc3c91a214bde67f8da508164bd67978d10a5e71b0c6e48a0f24023bac71552f1a3b6343a977cd7324354bb69698cfea5d73a7c76052e99f123c740a18ee0a5cf3dec90d885320d14b967bd9068a5c723c41338fc71dc14b866fd8ef4a5bf35d4812526f9cb6164c969d15108154b7696e8ae325a54b7696e8e571d1e4b3c9108d571ab23a3c967926f2136397c5ca8d7f027a04b451c90690ffa2c5c8b2911b1842449296ed21f259e395c74752db8c8a3cea96cd06910a64b5e6b9921aa5a7395c7478e2d23b249bc9698fbea5ab075c90d52d3a53a3bdc764509da13a3a6c968d1db1cbd4b3e84d84a11cbd4b36756909f23924b249588fc6a5972b8c0be8d73243202ec90d52c99d5a427c8e4800d1f8d4b1e8e88e5ea573476c95c52c59b9639aa961cf3923b22e9c68552b99a1e4ae488552c19b96394a95fd099169247445d38ef0a57b)) (q (ReplayFast.packedGroup 6 0x3a6c9b9880727ae4cbc9635349a6924efc68c8c63267a4cec9a28bd126564c9c9ff8bd126564c9c9b78e1aa7ff06bc9ff93bf1a3a37fc64a8c91001646249c18ef4a7ff48349e58ec8a69333b49964d19a77e4cac993928f1d36500c764536fa7963b229a2d345100e3bdc94d5345a68a4efc631933d2676500474d8e5d1ac62f8c9b7529ba6563b249935383a77e4cac9938ec91dee388c9d68e9b277e343461f8f7125a22e549c153f39926325435d93f29c37386c6ff8c63277e2e5c169813527f64a6c68c932b264e4d240a88c63277e4cac99393ff1d36500c76453499dee3b2268ccced265933e65d6938aa7ff4efc6868c3f1ee24b449c193a527fe4cc270dcdff18c62f449df8c93192a34740d78135241a4a6c00586bb1f8a42240a88ced26594dbe7ff8b9304f619147f7517198da3c8a6b1cbb727154a2e5939088a68b4cac99393bf251e3a6ca018ec8a69f3fc484c934f273d4db6761800aa7cf2fb45f982ac9aaf355c6aa90e2a7af3fc45d393e727ad2f465e88ae31dee4cac764932697a34efc5e88d1d26da31549a28e9b251e1cc49458d63175a318c6158f89213e093c3458c3f23b634b45f08fab1d1e34349d39221221a359c6b58d731ce245c467a536da6564c9c9b6936f1bfe30fc9a28e9b23b6426499d928b251e318c70d8d6326564c9c74f93bf17a234746968be11a1a32546488ae326c24e9c90f8cf91c12036c1bb910d025a49fc77a93311a3203529b6cef71d9134667778fa0a6df358c61f93451d36476c84c933b172a4a2c70d8bad277e34b45f0936f1a321e6c3fe80db22be4db478d528b9c364efc9458d2ca68b386c6b18bad26564c9c74f93bf1a5a2f849b9934515c6488490f8d5b1ab204b49a493b49c37386c69593bf21ee318c99e932b264e2f4468e8c95192250146ff8d8b1a56358c995932726fa3bdc7644d8ba6761cc462a8e471c9a41f45ee8b691c8a3bd470486172662362c7644e1b99da4cb29becb95277e34b45f0880715c6487c51c9068a80b34ac87b8c63277e2f4468e932b264e325464894050e6231541c88e471c9a41f45ee8b691c8a3bd470486172662362c76454059a564efc87b8c63267a358c5d68d2d17c235fc99d936f172a1e6c3fe8b17280a457c910937d243d362e77b8d8b1c494df66ab812d027a3e646108f1a9a574cac9938ec91a564df46ff8d63277e43dc631933d26762e5470d8f2b1dee385c6b18bad277e2f4468e8d2d192a32449c18ef50e96219c7228801211a154c7dd8e21198e4ea475e4e1b99da4cb27e4cd43266134ae99593271d9243dc6958ef705124efc5e88d1d18aa1cc470b8c3f1ac62eb49c58e9b23b634b499593271a1a0e447e4907d1c4a1f5c0108e1b19d6154c0338e3927c934ae676932c9c734554703837d1bce3e0c886537da77e43dc631933d1ac64cac9938d2d26de201c77b8ec8a1ef4efc9959327251e3a6ca018ec89ac74efc6868c3f25a23a6ca01932b1d924c9a8b8c2d71faf246c7b350019932326c8464d1d8eba11d475691c91d223472728c55322a92f469df8d2d26564c9c6868c3f1d3e2f4472885cb252a4dcc7688e9b25a24a3c5618c63200237fc26093fb173a30fc74d91db26564c9c74f93bf1a1a325c6488be11fae0e342bb91712376446c6b18d471a8634ec87b9331221a38746ef89e126fa38e482d5001958630fc99593271d3e4dcc74d91db1da24a542e58fd718c62b0c5ce93bf1a1a325c648857722be45c488d872b1ac6351c6a18d3b2002400c998910d1c160d5c7038fbd074a43dc6958e1d0e46377c71b905a9a334dbc99d8be928093f5e5ce8be12442487c6ad8d59025a3f5c86b8f1b21ef302487b54058ffa2c5c8af94052235341e7038ea29ca32b8c5e8932b264e3a7c9df8d2d1f563a3c6868c3f17c239445d6934b274a33e46a38d591a764884679925d268a188493f8e9b23b64a3c8868c631b9a30ac9988f891f42058484f853f049e3a943459051122639c2728d3bf26564c9c6868c3f25a23a6ca018ec89cbb2ed49c54bd1a6564c9c5e88ef71d914f868af90d8a80b35649104bd1a6564c9c9df8bd11d36500c7644bd1a77e34b45f08ae302fa201c5e88dff1a1a30fc7b891db25a24a3c84c93a518c64e249988c2b280a4cec9f0813527f64a6c72e932d1d7e39447958d371a0e4df467583831c6e3e8272ecc63277e4e94998817d1a1a11bc0a88e5d1c124d849b48e17221a414c68c937c9b03360486c540b9aea485a9c4cc6327112f46995932717a23bdc764540990e6350c88d53899ee24e225e8cbd126564c9c9df9409280a500c7645409a77e34b45f08bd118c64cf4403933b172e3ffaa03c9291cdd4ff66498c9127f9500e71193aca80b4efc6968d0d187e3a6c968940518c64efc9d2933117c22b8c99593271ac2500c764540599da4cb2719ce332401500e63193bf1d363dc46158f89213e093c3458c3f23b63eac7478d0d1e5638946648e2127f233cc67a8d771ad635d46758e71221a1fc4489891b1f4239bc73dcea50a7d4cf67f88b491de24cf45d68e7aa803343461f91db25a242649eb4bd1a6564c9c9df875d08ea3ab4944928f1d364eb4764536fa6762fa49b75383993230ac9c14d1d8eba11d47568d1d23923dbc9488bd0a7ff11bc72e53fd91e240f2775ceeb19fd4fee3ae84751d5a) (q (ReplayFast.packedGroup 6 0x31a482653a99b1a44ea9bed1d5186a4bc26c5cd0b2136476472f8c349faf37247eb5405a42e43de3f292189a57208c6e48e58a76b48749c1c73d2275386e78691c6984b359c6b98e5319e94dfe95e8e66990b208c7cf8d3120f136d67798d34990f39a45c18ef31f023df46438e2d1752395c7ce8e8f19f630c48ec4c879de63e047be8e5f2136325c7474f7da57a3df263fce6325253dbe3ae84751d5a3dbc8e48f891d2230ac9498e8f1de6395a64bcef31cad4e760258db71b323f64924532ba6564c9c9ce8ced1e0d4e769478e9b28063b2275cc34d1fd94f7638c933aa563003495853ff9e06484e4728feca66b1cf499a4e3d94be187c808514191ba391e6038ff8a7d74fac675534994be2f4660484e5094950061bb90d4a7232f2c0be90e30482486a819c7311fa638c483e53bfa77e40cc9c8932b264e500c7645033a06650046318bd126924efc6538c331a3a06bc3988c551c8e41f46418cc70fae2da41068f6d2212450474c8e3f1c7a347c6e18dbb19b6484c34f5391a6564c9c9c88ef71d914e469c88d0d280230fc74d92d11586476c8198c6326922f449df8fab274a4da4998910d27fe4d8c9ee93faa7234cac99393bf2722500c7645391a6564c9c9c8940118c64efc6868c3f1d364b4475c93a526624e749fd91db17a24d249b18c9722194e4677b8ec8a6c70eac68c4eb9a06650045e89349277e4cac9938d1d035e1cc462a8ec919da41f4996820d279638fc90653819b4a34429cecd0d187e3a6c8ed939d280240cc5e893491f564ffc9ee539da21a325e995932719da325c76453ff8e623f4c0058f6d20f6246c5ef8cf4a7bb50046868c3f1d364b448198bd126924cac9938fab0e623f4c00587cf1eda38dc83d891b19ea4f747644d199b8a3f4c79a8f2ca75b246c8ff50339bfe50046318bd12692323c9df932b264e343461f90332802318c9a48bd1277e4cac9938fab1d1e343461f93ad26564c9c9df8d1928063b2268ccd191a1a30fc74d91db221a4ffc74d8d0d187e4b4468c91db221a34ec995932726963bdc76453ffa7fe33b464b53ad9a3a06bc3988c5507221e947648ced1dee388c9d6932d051230ac74d8f8923b64b4484f8ba91756093c345939d2802318c9df8e2318563e2484f824f0d163bdc0be93ad26921cc45e881af1f563a3c6e28fd300162d8c1ff8f6d1dd233a48a5938119ea2f7c9b78faf1fe248d47388ceb1bd6244c75c539da21a34ec5429025273a3e0c9b18d671afa33d46f38e711c8633ac16b9390a0674fec2bf855501ea34747648ced0e623bdc71193ad265a30ac74d91db25a24e94561933126d244347e990331a6e31fc6438c851b694e465b183ff19d2452c75cd06522aa0d3c09b9204992f500463193bf1a1a30fc74d92d11dee4e94998936b1c4a4da470482891a762eac5d48bd11f56325c648932d26ca4f2c67a8dc31d723a8c70387f1272134669959327277e3464a018ec89a334d2468c80ef0af632149bf8dff28024cac9938e9b20663bdc7644fa5980e4aca819cd0d187e4b445618f7117a23f4c5b18d1b00163f1478587cf1b8a318c64793bf187a29a49d2934b2662351c715903918de244c1d28e0720663ef48109105131e377c95b8fa5217934669959327277e3464a018ec89a3333b49bf8dff1daa3434a008c3f1d364b445ce8ac317562ea47b88c6317a24d249df8fab1fa6002c7b68ee9270233d45ef8d1904f6075c612817d2696356490d4c258b964dbc91a89f102ea457488d94090e56351c6129330a6df4cac6538ca31f931cf4953537f97a23714a008c6326924efc6868c3f27fe3bdc71193ad26fe3a6c07792d1274a3f4c9988b631b32346c81c826719da4cb29bfd40118c64efc6868c3f1d364b449a493ff1dee4e949988d9917562ea45e88dc51f5633b49bf932d00161f3c5b182671eda3ba471b8d1b20724e047e48cf4a7ff4cac7649326a7bb500463193bf1dee05f49d28ff127ba4cc2a00d32b264e4efc9478e9b28063b2271ec00b277e347462a8bd1192a32447a68cf10a3e42ec83e8c991c794cf68dd86ca99df1cf467753f59b764fd27e4d349277e4cac99383ab27f63f2476453639f0635bc1fe936320494e2e6bc921a9f932f7c0be932b194e328c7f88ceb1f424cc452f92b104f6075c91a873d19da4a9a9bfcbd11f9a4f2c676932ca69f032440e816720154e0648d8f650c3a41e27f8cd7b10ae48729a4d3bf273e4cac9938d0d187e4d247f8933b27023b2471193ad1d36476c968934f1ded4e069df875d08ea3ab4944928f27023a6c127868b1dfd4d3e5ca8c63277e4cac9938dff145a347454e92b71d92388c6158f89269e002c1ff91891f8a4dfc9f98e091f763f2486a534f85122e545e881af1a1a3f4c678910d1ace34ec81280cd21a94e7e61f9099273e4d3c8ed8bad27163a6a7f8d32b264e3fc44038ef71d913fc69df8ff118c64cf499d8be328023ffc9df8e9b1cba358c5c9827b0c8a3fba7e4c7131f914d1604f902499af2a148124c259c1a4cac9938e9f17a2325c6488fd30f9e38dc87e8fa11ea230947038ea320b6335c8fd4c25984a400c59a8f1a9a3335042fb93d79a72436a7f8d32b264e3a7c7f88d0d269e4cec5f1928f27ae3a6c5ca93731cbe201c9a091d0a6db4db481b52b78eba11d495b53d7a69e4cec7f88d0d251e) (ReplayFast.packedGroup 6 0x63c79e8f331a9235047918f371cde38ac68c8e0b1c52381c69b8b0b0ea636cc6d2929f1d023ebc0be817522ba3bdc88c87fd0e5637d4104938f0d8e26845968c4b1d7e50fc70b901d284150fe6478ebf0d3a50fc6ff8ec91fbe3b04a1b8f09153a3c72a1fcb9517d62f8c7f68fff11ca234c4138f1d1f323f042e1943717ba47829c7d0a9028622ec6fd9205271e3bd2a1ccd8f18f24a7496d8e81287238a47d7817d1dee3b22a1ecd8b192e3a3aa1dc5530952339aa1ccaf724d940764138377203950de55c908b20ee33147dd9103022e4922a1acb1b1e7550ce6cc8267207150c676b905ea23b24cc88e8f08a85f1c4c924542d88064462a15d23502ea446475f87d3284150a64998f09223b3b24760540da84e3c741a68a011eaa1e6c032912f226246c479290151cfe381c673542782a21aec673822b21653ae64728eb89d7b3bcc5ca8ba917c63a4463f8c2b1ede3a0c96e84a11d7a3a0c2508b9517522f8c7798f811cd2509c5f192dd1d063bcc72b8e8f1f0239a4a06937f1c5a476463f8fbf253a30c42508f81223a3bdc764540d9cae38a42508be317063edc67d941b28324bdc7404ebd974a2f8c7798f811cd2509c70b8e5717c631fc7df8e291b922bdc75e8d05081639e47748f2f0af224a496d8e8128322b8c76888f1281a3c8a75ece571c522bdc7478be31f0239a45c191d91c5a4dfc67d859309761b0c937835f25d23af44728e8120d23cfca0c5427a5b22c6c79d864503ae41a4a1392d6a5b32f8c96c8a39017641a497794279f2e019296dc3c91e2d44765ca8ba917c6201c88e92db20d13b4694e8ef71d7e4a847688e9ea83335ac92e541b9a822e545f1838d0aee3dec69c911722363ffc2018c1b126648ba88ecd411a922e545f58be3100e435486290691ffe306c20187d311a624cc91790e323e6109294fc3d11a213c5e63e8c791e2d46d63c68fa8a81f2f8c7488c2b17063edc67d8b931e7a054478e88e5069a3fb43cd912f22623c9473f53f7a43a507e39e913b23d53cce6188a0f1e6541c60be90c5243a37d4707903ea5b32e4c6b98be3242e0e348dd8f7b25b150366378ce6a44b278445d81291bf6275c77a8cc724493af657b8cff1dd224a42058f2f0fc237241e48d111b4e36948279107151204a466291de9dd7283c7754e399a8e366486284031d093bae2c986c31dd639ba9d4cd452751339e829837320a939fe6158e0b02a2192c78e8fbd11ca504e1a682991fcd50966da8ef3190e509472b8e8f2136508c7798e571d1e3dbc62a87311d2231fc6158fbf1f0239a45c194131de6395c7478beb1ede31543988e9118fe30ac1c8907d206639fc5b480111d062f2c5ef8d731a36339c3988c55072241f471d85790022346c3eb8f2f1d322da472b8e7f1d2231fc6158f8118f631e46348e391ae62f7c75e8fbf253a30c46b98bdf17523a44734921724322efc5e08bc31c2e4f9470382671d0a4ea479d81d7243605f477b8ec89c732e941d588f11cde4f946378c6d20961a7c2898e3899cf339c58d8f9f1a822e644788267174a3a142018d39223246dc1c6817525ae487412080bb0e7a4394a069218a827504c7b78c550e623bcc7488ca518f631e46548c7718fa3f5c838873118aa31e47eb92b518fe3efc94e8c2b1ae6507c3988c5518f23f5c95a8d7317be31fc7df93f705563af4a07541f974a15fc1d5907d0fae00447978d1b18d2507c571816f071a15dc47e85cb1dee46d475f92a11d3e3b4494f912718fe379c48983a51d023ef4523903119ee354c5258f1b17ea036c602911ca53f39bc7038d370ea63d446c3906106c22fd2a0fc73118aa15fc83e87d71e5e31a40088eaf1a360eac63c8fd7256a35cc5ef8c7f1f7e503c90c82ab1c2e4a8475f941f0ea64a7aa0fcef70eda05f45ef8c7f1cde379c48983a51d023ef45238cf71f0e384c4348e0f1ec233aa838ce83191e37147e981af2066002c3e78b6307fe1e942bf8f6d231a465c8cc919b21f638dc757907120f21a7c5408829198e481c6728cdb19c245541d2822b128a3b5c7518f612821504e8ec8e2d26fe3edc67d8d411732164c4118c851a5641e471487d7041a38fc7e98e832826507ca098731104641e40088d1b1cae34ac7148c850b262e646a08c7f1856506c1c691bb1a723ebc2018e811d0a36fc6cc9272a83735cc5ef8b991a82485c5e18e0718fe30ac9d48e851b3238ac6df8e811f5e05d488c87d32245507e5d28d37283e2b8c8af941b05560ddc86c541b9dee3154398907928361f5aa0fcd7317be485c1558fbf1e12507c0be8ef71d7e50648a88b2d238950966c58c971d1d508e885910d186a4762a10cf090d3a47146508fc0a83f3c246769416a83b3bdc18c8f0f1b0e33aaa0dcf091d7e50648a88b2d23895066784835f2389505e5ef92d71bd64714a0ac35f22a1504e398882320f21f5c79785931be2111c7408dbf07a24e049395411a01a441294fcebf1e5633ac94f81bf1c41503e3988c5518f23f5c95a8d7317be32a463d921724ba37c46348e8105d233a44898f6d231a4664858907d0d3e07646729206a7ef32a465292a11d7e3bdc0be93f72439503660c91ec9c73336c8844ebd82de0e348dd938324394ea62018d39218e1c049d48f0e98d331f463c8df1088e3a044898dbf1a214f963988c55072241f471d857927ca))))) (q (q (q (ReplayFast.packedGroup 6 0x215481254999de651645c18cfb09763edc5cc8d491cae3a445d68c2b1a762fac7b7871917c6525471486c32932359c6ba8d6f1afa3a0c74084552852201c86a90c520d23ffc47288d325d2438c49984030fa6525aa14c455035e1b0c5f1871909762e645d68c2b1f7e3bdca148455035e12ec5d68c2b17561e6c89791311e4a3c4c7a192671cfe0ffa789cd3b17322c5c88c871922362f8c5f58d4917561e6c8978f250ffa1b0c5d68f1301b63f8c47288d325d245943e991ee9fc701943cd8fe30fa646e27f1d1310d864ba454e8fe29e2744646fa8ef70b963efc7848f130d861674936840b22a20d7c75f8eaa9e272e94a1687d31d0a3c4c34e8fc1198a37847608e9f206a3d42a14d0691ffe239478e92e927ea0ffc8aa8151285152667798e5717063edca4a8e2917c61c645cc8d4916ea33eca2c8e91175a30ac69d8beb29321b0c25d81af1b8645846219264a9333a0c83790691472234ca05838d0aee2f6c69c911b180230848f75497984247cc212922ea9273bdc75f4fe39e36228c7f15035967239ac66bce7923b941be3fe949122be50628b0c6c317c61c645cc8d491a762fac5d6916111ca234c974906f173234ec58b806519ae5102837cfff288624cc42a9025087e22cc8648d3922ca1094a1b90daa2c345843618be30e322e6469d8bab17d62eb4834879b0ffa2c5c032912f2262446c88c91ad1e4a42148128a712366036c0668a8504a23c6c7f192e8a2c31b0c5f1871917322dd469d8ba7175a524483488e525d2510c42a880d28e9335e8d68cd69fc7059c7f151b39a9225c48d99117222245849178c1f18363594388906f0fa646e2837d23120de2ff481a549597c61c645cc8d491a762fac6bc94951f5e05d48ae9111223644643fe8a3b20d2510c81288d312e2524c7cc54959af22f8c38c8b9916ea34ec5d3949120d2214c90d89f122ba44ac51d9474a927300491854919a762e9c3cd8065225646b4a3a548f9de64a8aa46cbdf1af24b52988cd6f07fa4c42a44d48924d94be663e8c7925f1522e900948986de47f2a43c57f1b861dfc7ac52439f6a34440629242a90b418c80994839bce37dc8a852fd88de4bf2a40ccf528ff0a9c6e18e58a8fb0e4430b864b1fba51ee9f1904aa8f31b0c62a857f0d2a3f74008820d1c9251cc73a5477a43a2fec8915475a04a42145388ba0a8e7071c0128caaa8e3370c7b34e7f8b3a455473f8ba4a5d32e94974859d25a649b2a37cb9317c635240ba921d17fa46e489d91eb21c951b66bc921d17f244ea972cbe31f5e486c5d0885325ca1a12a35cd79243a26a47ae54699ade17c484254679d8641027adc14b135e3d6aa32cd791f5e17c48ae8a3b2109518ea2f8fbca8c3266c2f89324a8bf15fc46d8fdd230a0042991cd751dca4c8c7ae53259aea4c9490b545d82fa4872a12d42528ba3bcca2c545d9de64a8aa29d45320f1516e6b98bdf1f5e3e5492e5459974e50fc72b8c351d1e474c716545798aa0e4468a545598aa513ca29cf6d1b8a002c67854519c3a00847a8544f8afe34529f8d3f1001551366fd8652a897512c7374fe1998a1c247f0544b989240eaa24d1151e1e3afc6c6869d1f8146be6008c2106ee48c48d791eca88f312481e54458ef20f44a1791a12151510e5ca8be320d23ffc4698933288335046a48beb222e446ca168f99286f3084917501d9d321a7aa1fcba71de63af2a06c933268136e66dc9199231a1a7c5c0835f240d36e60a182cf170150be3bc929ea8573514a16511d9b8a0b2c3bc8cf119bb3cd4715524f9a9a493a71cc143059e45428dad21d17f25082951d2a31b15503e7318d8aa71f38b495191d89a0b283c3618cfea873283c67f4ebd9cc63ce2a11c403218950f66c69168a84b36d47799425287a395c747909b28463bcc75e94391d7a3f4c5b18ce9001637147798c7f1f7e39a45c18f6f1a0a4e3c7e98b631a36371472b8e8f172a3a4463f8c2b1f0239a46188b1b0b2647646a08e2d281e2c6c1e88c451d0238ac7d78d9902ea50b4742540fa6fe503c0d78fd318fe30ac5ca8dc507fe1f3c87d8e3716c6346c6748f3d163635048da8593163605f471c90c51f5e38ac8288df508063a046228e85253e41940cf8da719c63b5c7dd871320bd46d677b85931e163efc8da8cdd223a50ac3fe8b1722ba44647d78df508063a04742929f1b32369c8288fbb033e1c4ca18542b9a822e545f18fbf1fda3ffc429882728561cf4a108ec908cd46d658d8d410b262e5463f8c2b236a1ff458b915d22323ebc2018e811d0a4a7c8328da719c63eec663942ea36b35045ca8be31f7e50a47f68fff10a6209ca15873d28423b24233538f9b1e4a7496d8e811f5e05f477b8ec89a0b37e475e8fd31e1615e400591971dd238fc0d78dc51de6395c5ca8ba91d2231fc6158fbf1f0239a45c18f6f1c5236747998d8f194a31e46548d0523fa383c9c78fbf253a31f46548ca51fa6002c8cb8b63172a30ac6a091b51bf237146478e39218a36e42018e851bb63ea28dacef71d914e3e79d938f236a50329c7d29d271e24cc67692a0a71f3d544038ef71d9150e663f8ba51fa62d8c674800b1dd2371472b8fbf1cd22e0ca1c8c7f174a3f4c78583ff22962d8c6748d1b0f9e43f400591971f8a464c76191891c7e06bc6e28e57172a3a446158fbf17063dbc58d85930976) (ReplayFast.packedGroup 6 0x2ddc84f8f8908ea3ab46318c6518ce326c64e8d171a163a3c77f8e9b19ea3b1c9688bdf1af24dfc7be8cfb291e2e4c30c87fd162e0194a32915d223246b47388e7328d63d748428dbb1d52381c5388de7293247347659298a88331fc6158e631a2d47be1538c551cb152665b18cf0a91f2f8c5c9814b0c3241a29dbcbe317264edaa12d425291e526463c8c311de634d472b9459175a34ec5d58ba917d63a447348f6f23de3a0c6ba8a7f17c25104a4791ef1d062f84a128a7f293231e47798d351cae51647488bad185634ec7b78b9917a62e645f08a7f1aea34eca2d8c1f233e521c8ba92de97a738a45e98e8314fe2f846ba8b7520de2e645d68fbf25ba41a47ff8a3911ca502c571838d28363b448e08e0d20e92f4e64387311e4a4b7c7038bd328320e342bb8d39223637d470489711d0a3f948b08ba497a72eb47408e7f1b7a38cc5d254419e7651045f08a7f1aea2eb47df8d3b1d225234a31817d22ba3e5c6438a3b11fa4b7c9108e071c2e4f9476854419c5251045f08a7f0c8a2e547b587fd26f62c5aa20cc870e623154a208be107fa111c99254419d0236f4719944114762154792915f17a633cc9108c1124a6305c8905441879235d463b8c7918f64b7c8428e0714e2379c7de92f905d213548ac918d232220dc34f9441195230c4672896319c248448235441a212373c663919a9fcb31542bf877f1c663f746d68daf16d238dc82c4f25a90e215273fcb7514fe35d469d8ba725be421453888b3150a2e8488b880c9c6731542bf877f1c663f72a43ca7f26f628ea8baca7f17322dd45f08ba714e22e849bd89fca33f2f846ba9325210a02ec51d915d243547bea12948f293231dc6548c7918f630c46528ef31a6a395ca2c8e91175a30ac5d58ba91cd23dbc0d791ef291e3bcca2c81af284a526463b8ca918f231ec6188ca5175a3efc7488f6f233e370c8ba873118aa521c7218e7f00162d8c71f907d1dd246348cb919919d20e443d291fd0d3e481c7d48ce5255242cc7408de71ade3c9404c8ced25413c965d68fbf253a34ec84282891dee3b228bacf6f284a523ca4c8c3118f631e463b919f1de651648ba8dc3035e31e4a448e4916c633c28bacdc3035e37a485d800b19e147be79d91ef291e2eb47df942529324a74a46817d1dee3b228f7ce291b8647bc3988c55290e390c73f8ba500162d8c71f907d1dd246348cb919919d237fc3d291fd0d3e3ea478e92071c222acc5008ce5255242cc7408de7169645d4224875b1e4a3f928f7cdc31de651640d78c791bd247bca4490bb001633c28f7c1af1c922d8c678549b9ade0ff48425463a91a45743fe8bdf274536864038289218a51c67ff843f204942ee63c8c311dd2462c6c9cd9324d952266e19488a33f3bcca2c81af191e34d46f48e91256a5254643873118aa39fc83c907d0afe364455d88612316440c8cf90ba9cff323c3eb8b69041a3db474c9103217738fc34f8cc7241a336c85d54999ede3bcc72b8e8f23b238b45d58e6926fe52647be8c5528b22e0c67d84bb1f6e2e646a48d3b17d62eb47488e7f0d860a9ca388e831aea29fc5f08da117c20a9c3618c550afe3f740088e491ca636f47408447264a379c5b094629b432e946d08a8525be28ec365885522be34e488d92170fa6036c8f7949a9b432f8453f8d7522c23a0422a82a70d86367462a84bb17322dd469d8ba717523a041e48dbd1ca61f842058e491e5e45148a88011253e41946608fdd1b421e949469239198a38148818bcd288221544068ba1210939fe7798e571d1e47647168bab1cd24dfca4c8f7d28b22e0c67d84bb1f6e2e6469d8bad1ede38a45ef8d791cfe3bcc72b8e291af23a3c8ec8e2d175639a49bf94991efa2e0c7db8b9919f651647488bad18563efc69d8ba71ede4f4404c94291f5e05f40ba915d1dee446451d8df5293a06bc62a84bb0afe1a5483e87d716d200441068ed31c7e483475f949f1bce3124a4b9062a93f39148a384bb17064554a0a8eab02a208dc970549d974a50b43e98e85293a379c1268f1320c5527677b81af18aa12eca4e8c550976002c7b6907d07223afca10549d9c8648346d68daf293a0e4430b907d0fae2da48aa8e37025e4162a4ecef71d7e5082a14c1af1cae38a46bc8f6f18aa12ec5ba8c2b1d0211541e88dbb27ea002c3e78b6307fe3db48cb8ce92296455483c907d253e419434a83910f4a369c6718ba5240a442470284c3069e331c883908123be4c7c6fa8e85223222cc42a880d1742418a9e8ce571c5235e425d8b991a762eb47b793d1035e3dbc62a84bb185611541e88dbb27ea002c3e78b6307fe3db48cb8ce92296455483c907d253e419434a83910f4a369c6718ba5240a4424261834f198e441c84091df263e37d47429119116650a29e8ce811f5e27c40ba915d223228ec6fa9085204a2d847038fbd25d22e943e9913a9cff3a0c53f945b1d0211541e88e7f174a307ca169117150a4b7c51d915d22be4f42a4dc13d1f31458669d8be114fe2e64a0c838d0aee34e43e99122983f2f7c0ba857727a1445e5cc8d4917522fac88b911b245e307c7f1d253224139fe62a857f0d2a3f743eb8b69228e505471c8e451bf64f5c6629106a7af2e644eb86531bea38249eb4f13886a3ef2a4bce07207950565969414a5d331542bf869511b641f471a903ca853)) (q (ReplayFast.packedGroup 6 0x4449d8ebb1c8a3b4c8e6865311b63314822903b196e4a32a50c75d08ea3ab4758868b1a7a2ddc5ba9425213e3e24a208f6f29422eb45d38b991dfe30ac74d8c6318ca319c64c8c9b193a327c7638e2d1efa4dfc38c8be319f652743ae84751d5a3ac434594a11dfe509484f8f89175a30ac68b8b77174e3a6c6318ec71c5a3df4a4a8cf518ce31949bf8cfb0d861c647478ccd1996327c64e8c9b19322e6469e8b751ede370c6588dc30d8634f4a4487e1081639247228ebb293239cc6b793b30d9640948428e071bce29c494c91cc99632e946588dc30d862f8c38c8b991a7a427c7c48e07086a473476594991ce635bc6d0909f1f123e3485091c71e4e3c32658d46b204a3e0c6b78de71ce239cca4c8e4919d23bbc8c18e6b253e41946d38da5196e461c6588b3920be48f47e38e05285a3f92a4ecf531aea41bca4e9069204a421451c88e51c0e379c538940b1e0647341c68ab120924ecc8c480a09fcb20345d0546b8d9621547bd94429d973924765926d188e310c82453b397c63dec69c8fff1bea4ecaa50c75d08ea3ab4758868b1a7a35245bb8b75284a427c7c4944129421d7423a8ead1d621a2c69e8b77284a427c7c48f8d21423dbca358dc31fca3bfc74d92631efa2e4c8ba8a1317a62ddc756942925112f4e754930918c2317c0d7937f19e233ec00583ff1e1612ec36191891dd2464c9368c43238e45545e98807218a37d43e984031f8e4b8470f8f8928423e325e9cc0f181a34f47c48f8d08ea4a5c7848bd31ef2154c9088edf1f8e331c2d6851327b545d65c98be308ea3ab4758868b1dfe3a6c6068d3d1a922ddc84f930918c2317c9bf8cfb27a23aa48ba88071b4243148348d550fa6234c87191b923d945d636184bb035e2e4c6078c0d17da2fbc6e18d3d1f123e348508475252e2f4c90890211f8e3c247a1861700160ffc7858ee924da310c8e391551ef2154c76f8cc70b5a4f6aa35c75d08ea3ab4758868b1a7a2ddca12909f1f123e347b7946b1856303460792931dfe3a3c74d8cf517be35e48ba8dad1b8e36ec7388faf148e05f44f8817522ba4a5c89391370ffa28ec9318f7d17264464a438a131e1238049848c6118be06bc9bf8cfb09763044a1687d31f8e3a5430b91c11c0e10d493891cd25ca113a8e0d06316c2473415c864b25ca11f4701548796ee498c7be8d3d213e3e2423a9085204a379c5b091cd290e47040d78e072222303c69e8d4916ee427c7c48f8d1d5a3aa48e08c6118be4b449bf8f7d19f62e4c7ff84bb223241a46ff8a3911ca234c781836d20d648b28bac4751d5a3ac43458eff252633d4a359175035e4a228bac4751d5a3ac43458eff1d3645d46bc8bdf1a7a2ddc84f8cf10f9e3d6ca0d931d25a23df45c98a132266201c0be90c52436487442982291fd944ce25d8cf107fe35e49498e8f17da2fc45f78d3d1f123e3423a92971e124b948e6843527523f1c30b913319e22d8c6748f0b07fe1f3c6f38b611ce24a7c9738da7198e3b42899d063099628ec365913322ba34e484b81c524393d6e23a8ead1d621a2c77f8e9b22ea33c40058ec30f9e35e45ef8e1f181a2fb45f88d3d16ee427c7c48f8d1d523d6c98e92d11efa2e4c509946f25ba132c51d86cb22ba34e490e8bfd22753d6e23a8ead251152867a98d7f1aea2f84a508b7718c6342c77f8e9b25a23b1c7be8b931eb552866158bb31dfe3a6c9318f7d0d322e4ca4e9025210a29c4a4b90691472234ca05816f071a34e45ed8c012275525e5f0879b0ffa44ac8af925d1741527e5f093c9900e2b8c9e4549d97c228ec365915f1ef64f22970cc6117c60544700861725c150a66e18c6118be06bc9bf8cf119f6002c3618ee929112f4e7c68435150a4734784824d17a54f4636181af1b8652247248b6319e140864998fff204245ac056521188063f3c823d17300f13f966e18d3d16ee3e243ae84751856318c6328c671932327468b8d0b1d1e3bfc74d92d11d8e3df49bf948f1726186467d8b1700ca446436191ad1bea51a47388e73293239246748eef24da52246218ba5253e50b46d38da520be3f1a608d09f1f1211d47568ea9182211d47568ea9213e3e247038fe5239a3a9c11187cf241a12a42d68edc9823418c5b091cd0b5e3f96126864b20d538066ff893127fd41ae62f92e520d611f4536883720964a6430b8e00a3833ab49444ed18b5a4922a0dcead251151be5c98bdf02fa4314a37921d17fa48c48b48812a5bb12ec6788b6319d20ffc3e792931d1e427c7c48f8d252e3c2497291cd1d4e418c6f38b611ce24b9c94f8cc70b5a144c6d39250a5cb093432591549d4f381c71b90fb213e3e2423a91cd1dae24ec7e386171d4d4b9e25d845522aa154c884546f97262f7c0be8319218a486c90e8df5041209047079123284251bc4f98d5f1ee6381c80d5175a13e11d47569175035e4a228bacd7917be2ecc5bb917518c2317c968937f1efa33ec5c984bb25ce2e4c6bc8bdf1a7a2dd47c48475210a40946f38a71239a4b948ae87fd20d22394781836d27d945d623a8ead2511521e5c98fff087e44625e9c64b27d9353e6bc8bdf1a7a35245bc8b75051205f48429025243a3ebc5388ba113fa20348b4925728ee2ff48908bd521894fb69f68f42a5cf28ec365915d25cd48b6784809f024248c4600922d1f32353c7bf546b9a7a) (ReplayFast.packedGroup 6 0x230c23a8ead1d621a2c77f8e9b2526315484f8f891f1a381ca0b8435094e22cc8e68fc725d22f846ba8d7f1186315469e8d4916f247942238faf02fa3e5c94b88fd1e1248641c886171c2e519483e51e591863bfc74d92931d1e303462a8e7123ca05f494b8f09072241f43eb930907924b92974ccf50d860a9c72c90791b5a372c3eb8b69250238dc984824d22a2133474f91071d8249c478454179c0e2f846ba88c3252611d47568eb10d163bfc5f68bf118aa34f484f8f891f1a3aa42bf869528f241f467a87d716d20044769941711b64ba481d8df50e120c8c7078fc7243a05f40ba9297222a3a546c69090a82f11d47568ea91c0e387c84f8f891f1a4734753893b1e123f1c94b832302fa40f46249416a89b51346ba88c3252611d47568eb10d163bfc62a8d3d1f1215fc34a947920fa33d43eb8b690022083476992e7118631542bf907d00223b4c5b48e370fae452434a92931d1e2fb45f88f891f1a473c7388faf02fa05d494b91151e124bf42d78fc725d237d47ea52e7a39a4b9c7d78b6122ba28ec83152e79c6e39148a48eff1d364a4c7478e1f1f123e3473883d125ce451c6ba8d7f185a2fb45f88d3d1a922de4a42817d13e205d48ae91bb252e495488a8a3b21d63f548318d8d1bea379c74a8e39198a37ec4eb548597c235d470f8bed17e24874a428d7517c2487470782890632418c7ea901b1bce300c6b494171fc23a52a42d0a1238e3de470790a1252a4a5c78f8f0919420d7c74a903b06c2159c77c52e79f8e4bf49848f0908aa4a5c0be9416a89b3aa4a268be11aea230c77f8e9b25263a3c62a8d3d1f123e3423a817d02ea45747cb9297222a28ec47e8f091f9e418c1c88fc71bce41f430b8e3b0af24c249738e71088e2d8490c91cd1c2e192c846544da89a30346a48b791f5e3fc490e91e50e7a3f3c5fa8700a89b33d436182a71cb241e46de87d716d2004473891471c8a392473a8e0f289a34f42018fcf0e0201e48de916d290951367e3944d1bfe0e447849297051203e4831948320295136a26828901f2418c6f38b6122a247346fb8cb91562404c6fd8df51dea185c755544da142471c9308f0ca2eb3dbca50875d08ea3ab4758868b1a7a509484f8f8928823e3485091751ea651349918be11aea35fc69e8d4916f22ddc6318c6518ce345c685937f1d1e3bfc67d8e9b1d8e3b944d7838d0aee23f4a3091bb24b639c4890947723dd4c8e615932316ee3bfc74d93b311864a4c7478bb317c231547c48f8d08ea381c21a88b3150a47347e3947d17c235d46bf8d3d1a922de45ba945b183e467c9298ba122423f944fe547d99ea0a9c984947d054e36f472c547d9ce25064571929728fa3c22991d2df0512498478691c6a89b1d7423a8ead1d62509484f8f89288245d47a98be11aea35fca50868b1a7a35245bc8b771ede3aa4a268c6318ca319c64c8c9b193a327c685937f1dfe33ec74d8efb26463b1aa26cc2b25263bfc7478e9b276651e467a945b183e513434a88c318aa516c8cf8e711bce29c41e8945f2399513692992df22423f9451d52e7918631541c8907d16d239143eb9147185a0f249739155198e0544a2651cf91860f448e75465a7c641328f2d21d0e7a2fd489d91e5249a43a28e7c69518aa2724a2f4ef98b96303c6068ef91992473a9c1c25d27061562658d103198a441aa40c4751d5a3ac43458eff1a2e3154a3f8cf5118633346658c9b19323e247c68e07086a22cc70191cd1f8e3c248248faf02fa3c9c9754e0398aa0e4470193e320f94cf699e8f5ca2cf3bfc74d9262a3df33d46de91ee9fcb4574a3b5479918651e28bacf6f294231543ae84751d5a3ac43458b77284a427c8ba92931dfe3a6c9d98fe50afe11d47568eb10d163bfc9498c551a7a35245bc88c30d2a3f740088e49293a33d45ef8d7922ce3e2423a8ead1d621a2c77f92930afe230c62a86951fba0044724949d19ea35e41068e3f1da62da43eb8e8f1a7a381ca408dbb1ce23ebc8ae8a3b210a379c5389415239a441c46d8cb0a9033ab47219288a2cf40942658a3b0d9621548ae921d1f5e51dc89d925517fa459c5ea8d389fcb3aa47f288c31d364a4c5d98c551f123e3421a8a85239a4c240d78ecb1e124a5c6a794809fcb3f9467a8dc3054e39628bacf6f294231543ae84751d5a3ac43458d3d16f22ddca12909f1f1230ac6318c6518ce326464d8c9f1a2e342c9bf8eff19f63a6c763917518ce2ddc632937f19f611d47568eb10d163bfc68b8c9f193a326c64c8c551a7a2de484f8f891c0e3bec21a88b3239a3f1c824946519ea370c1538e58a2eb45d44618eff1d1e31547c484750d2a15fc7ee87d716d200447208e451c92194c662928d165a0d7ca0a926d2112379c67a8f031f062f7c6bc9465019228ec8d68e7122ba272490d91cd017643828bacba522ea34f45ef8d791eba132c51d915d243a1cf489d517599ea370c1538e589fcb34f45ef8d79204a132c51d9383a2ba4e0c90e4ecb98aa0e4497287d720f94ece9848c6118be4dfc67d4cb18e1240f2a4ec6c329113b3e85090a31d9e328474a50e181224382824cd171d1e327464d8e711ce60f446dd9049208a1f3c7a15045993a326471b910701063a8a824c9c9099a130c8249065234212b277dce071186315484f8f8908ea3ab475486950afe3f7477d87d716d2))) (q (q (ReplayFast.packedGroup 6 0x15fc7ee87d716d2004472290fd1a3639246588e0711e227847e38d451f9e42047a98c251f2a48927e7ce1f17da2fc478492970632406c6c69420983f41e46958ea90fae004467a8f2f1a3639245ef8cb11c0e307c62a9079041a38fc7568fd32511307e7a98c252706307c0278f951ce236fc3bc8e2b1b4a50bc1e49308983f4a4c7478c1f28b644547388fcf1b7e1de48c250f7888e43dc92e51859f8e36647155225a44a39c27cad45b0fca3e52912c8f1228e30b43bc83d11c7248948c24f9597be111c7d78f952431420641188c318aa15fc7ee820d1c7e3f4c9444cb188ea3ab47cf92889b573be47bc545f9fe2215c4f8915d00c240443e9913aa12b35149084ecf9dd224a48275117a22e35fc5c98be308ea3ab4a1593f71f8e4a5c6cc94131cde164c944511799ea3bac94450499dae415aa09c1a91d4a38dc2bc930917c62fcc5f78f891f1a11d4784861724e23a5439e921d13e245747cb91310ffa23f4700904d2096385c0a8864b24323c0c8e68a3928254fde606817d27ee4e428b6ceeb261141166cc904ea76b3bfc74d929317da2fc48478a0f188633d49da8dc51b3241441e28e3f1fa64c229dacfc708063514a158d391ab61c04848542b880650ac6a290c702ea4ed2a16cd871db952069498eff1c0735cc67a8eeb251151be6bf818f17262f8c74d92931c3e30345f68bf11f123e340be93090b263bac7378cf5125206a49c88ec321f638dc8da92fd28de35147e34fb18ba24732847cead1e6a4a229d4ccf528ff1b0c90053d79fa64a2279ac5931fa63cd47374efb97c63ac43458eff2526201c0be949f20d23d4c429921b19ea45d679992889ccf1d7423a8ead24be30ac6328c671f6e4dfc99e8eb10d154dfe9bf8b7f1ccd497e92f8e9b1dfe3ac434554a18eba11d47568eb10d1634f45bc8b771bd2509484f8f8928823e347b794a118aa45d45d68ba717323bfc6158e9b18c631946338c991936327464f8ccb199a345c7638e8f1c5a4dfc67d88c31df64f5c5e18a7f01323d4ca3f8cf51af24ea44618c551a7a15fc34a8fdd16d208347228e3f1dea4fd46fa8e71223205d47d753a9974a4ea47e3908f1f5e3ec40be90631e4e2d8474f91cd1d823c2415c8e02a11f230c62a8e711ce60f446dd93f500161f3c5b18f6d1c6e33a48bf907d20f20e446218d1120ca369c6d2905720be020c94684c31196423a9ebc75d1ede509484f8f89288252848ba8bad18563bec6338c6516ee2e9c23a8ead1d621a2c77f8e9b18c63b1c716937f19f6230c68b8e8f199a332c64f8c9918aa4f5c5d294811c1a50b46b38d751af235bc7a98cf51ce239cc36182a71ca6102c73c8e49158a00445b18fdd241e37fc3d28e17200a3c0c8228de713923e0c8e6916d131e02b4813542d9a2e327c64e8c991732315469e8f891f1a40941448a3b0d9621548ae8d39285a37d43e98fc720923a546628de104be0bc406a8e791dde478482f8e0f1b5a394ca268cf4a9032e647568eb11a7a52045d38ead1d621a2c77f8e9b18c63b1c7168c6718ca2ddc9bf8cfb1a2e315488b8d7928fe33d288bcb991a7a409451d885522ba50b488b8faf28fe33d2a40cf5317c24b7c51d937b10a951e634592931dfe3a6c67a947927654cf67169167175a2e9c77f8c2b1d36318c76350459e5e41941a79160a89b2f7c90e5049999633347938e9f1d8145868a28f2f22a241946609238a7af230c5cc8c551a7a2de42bf86951fba1f5c5b48e4527ae3bd46628df5251a4464a0a88551bce3e0a77dcc6718ca2ddc5d384751d5a3ac43458eff1d36318c7638e2d26fe33ec4618d17199a332c64f8c9d1936326462a8b79213e3e247c68e071df610d44598a85239a3f1c8b08a7f1ea64124a3f8e0319ea3c247d7817d1e4e4baa8b0c68b1a7a45846338c6516ee2e9c77f8e9b18c63b1c716937f19f6230c68b8ccd1996326c64c8b99209235bca2688c3193a326469e8dc30d860a9c72987e11db238dc8228ea3099a37d485491191bce2154842544d99ea51347d78ec102fa3c9c74f544d9c063c228b0cf531aea458473f911710a945d67b794a118aa1d7423a8ead1d621a2c69e8b77284a427c7c494411f1a459c8ba944d18aa11d47568eb10d1634f45bb909f1f123e346318c6518ce326464d8c9d193e332c6668d171a164dfc77f8cfb1d363b1c4cd81151ea64cf4a3f8cf517be35e4a408f5d051228ec793915d243a1cf47868ecea67b230c77f8e8f18aa34f45bc84751d5a3aa477d857f20fa00441068e491c7e52749fa8cf51ce235e499e8faea89b30ac70f92931dfe3a3c74d93b3185a230ca2684751d5a3ac43458eff25262ecc62a8de5213e3e246f9947f19ea2f7c6bc909508ea3ab4758868b1dfe4a4c62a947f19ea35e46f98c8f11863a3c5d98de51a7a15fc34a907d0fae2da41068e3f27ea39c47d7915d147615643c180bf20c6379c5b09415239a517c363843319e236ac65850959d524e0c3c180bf212a3ebc0be9261213e3e247c690a11e1a471a84ac4751d5a3ac4345929318aa51fc4618e8f17e22fbc7c48f8d214239c473983d11b764fd40058b631eda33a483c907d18861e948e3929f20ca3c0c6d38e13212a3e247c690a1238e465c69e834f098642048ce931f1f8e348c7865095a39a0a6484a86fd24c23c32a26cf531afe35d45f08193289a) (ReplayFast.packedGroup 6 0x387e60f8c6718ca509484f8f8918c61d7423a8ead1d621a2c99e937f19f63bfc74d8e6716ee345c64f8c9927ee51047b78f7d1726387ca12909f1f121d7423a8ead183e399c6318eb10d164cf45bb8f7d1726319c632937f19f63bfc74d8bbd193e326c64c93f71ede528450786c319fe1f842058e491dd239147208b6312524ed44038cf10a3e22c45bd880717262f8c3ae84751bfe4ffc5e38fed174a3b1c4728d0b1e0635047d190c51892100c8c24b7b9dea2dec6fa8f03218a3ae46a28f931d514ed684f8f891f1a42848e38ccb199a3c9c78654a1991e307c68b8e8f177a33346658c9f1936319c6329425213e3e249fb8f6f0eba11d47568e6716ee3ac4345933d1dfe4dfc7be8cf519f62f8c5c994a11e4e201c0be8faf1ce239cc3bc83d122da4fd49da818f188e31040058b63174a3f146748eb91fe250bc8328f0326aa368c6d388cb28263e8c0bd919d0f5a33148b791e0a9435284a124e1f9ea6387c96c917519ea488c50786c3267e33fa8bacf891f1a42848e38ccb199a3c9c786502185560cbc97f4e1f8a32128497f4f939e5a3f1a911c80717262f8c9db8fff1d8e37fc6858ef51a8237d4862516f8136466aa09c2cf1a2e3a3c64f8c9b1ce245b49fa8c4700163f148444eb997c63ae29ffcbe31bfe170c9ff516d9a2e3a3c7388e7327ea44745b18da519d250baa50d4a1213d378e64f8c9b1bc62394781814322b606cc8444d5d8ffa457458b8d4924364874120916917f22ff48b28d5d223152867c48f8d21423c348e34c1fa84a427c7c4875d08ea3ab46158c1f24bd4fdea1293f7284a427c7c48e670eba11d475694a1183e3ac4631916ca48739c4739913f1e5e490a9fbd3f726be427c7c48f8d1d924a729fbd09f1f1230ac84f8f891f1a388c764929ca85731dc63d8dcf1e43331c881531991664c6297ccc7d18f231ec74c8f2f25f23ed46358f20a17731e477494892175445e8128a71210952066bc921d238a2ff474a516d8d163a7495c53b59b8a39c473993f527af2d8c68d8ce920a23694a1754799f1a3c2474f8ec0983f509484f8f890eba11d47568eb10d164cf4a5094411ede30ac5bb84751d5a3ac43458eff1d364ecc93c92931d1e2ecc5d6909f183e2ddc23a8ead1d621a2c77f8e9b276649e49498c0d17da2fbc84f8f891f1a42845f18b9328f24f5c5c98be308ea3ab4758868b1dfe3a6c93c92931c0e4ed47a9916d0b42520488b84751d5a3bfc74d92791c0e52046bf8b9317c64a4c7478c0f181a2ecc5ba8f891f1a283c6218cf528563f1c6cc93f7252e3c2430b941320a236bc6df8e71088e3ebc4f8817522ba45bc7cb912722561ff449288fd1c02486470b904d100243ec71b905720b23b5c6fa8e05223234049118d5111923e4a8b6c4751d5a3ac43458be31726381c9da8f531dfe3a6c94992d922da33d29ebd3d7212a3f1c0b08e1f126640842d08f5322ea33d48e3945f1b56201c0be8fed10a6234c90d9235283e355a70fcead1d621a2c77f8e9b24f22e4c84a8fc704ce387c7c48f8d1e124a5c9388d59218a1f4ca1052719d5a3ac43458eff1d3649e46cc929324e22e4c5f18ead1d621a2c77f8e9b24f22ecc5d68f891f1a4e0ca158fc704ce3c2494b8efb27ee35fc57d527199ea4bcc2c99288a7af2e4c5f18bed17de11d47568eb10d164ed47a993d71afe2e4c5f18eff1d364a4c7478b751f123e3423a8a0f188633d46b992d928564fdc2d08fc7252e366478494130c2e41446d78dbf1ce2111c7d789f122ba3e5c89687fd00c223f470092191c2e413440090fb1c6e49c482b90591d2a3b5c6fa873d1c0a4044809834d24514f5e9eb92931d1e3bfc6b38d591ae635ac9088cf51ce23f1c36192010ef2366476753d7a7ae168481053d788ea3ab4758868b17c62e4c9da8f531dfe3a6c88b9292a8f32ddc23a8ead1d621a2c77f8e9b276649e484f8f891f1a3aa4a3c93d7031e4a4c23a8ead1d621a2c77f8e07211e3d4c2d08e031c0e063c5f184751d5a3ac43458eff1d364a4c7478c0f181a3e247c6946f1b9237346df8cf51ce2111c7d7817d1f2e4a5c47e8f09243227cc70b93090b2639bc49481a91d4a3b0c87d8e370af24bf482690531f8e144c32585531f623b72a37ce071d3611d4a378f891f1a42848e38e07031e11d494b8f091ef227cc98484bb0b263c8c49481a9144a3b0c87d8e37282a4bf48ce8fc70e1239dc81e8ef911b63ec29ebd3d71dfe3a6c93c818f211e27843a98fc71f123e3485091c71a8a348c78653d79ea616849eb88f113c21d4c7848fc71a8a348c97553d7831e2f8c7568eb10d163bfc74d92931d1e303c6068bed17e23e247c6948127ae37246e68dbf19ea39c42238faf02fa05d47cb9297222a23f4784921913e6385c98485931cde24a40d48ea51d8643ec71b857925fa41348298fc70a26154c6a2942d20354f5e0c78e9b1f123e34850946f252e3c2498484bb0b263c8c5129415252a3c7aa3cd4791c0e27843a98fc71f123e3485091c71a8a348c786547996ee3ab4758868b1dfe3a6c9d9818f17262f8c9499479100e3bec7ff90691ace35646ff88e5218a3c0c6fa8143207a13ac73c8f0b27ae3d4c6b993a8a8f33e247c6926121423c348e34c1f9efa315441188c3183e11d47568eb10d163bfc74d8b772766230c4118c5525263a3c7c48f8d28f2)) (q (ReplayFast.packedGroup 6 0x345c9c194251736510477993a9193232747478e9b25724e5c7548ed527e233d436188c30d2a52746e187e1081638dc8534d619ea635d45f08ee524ba33cc7638e711c42342c7a78d612696392470e80111b7251e27a3d289185544fe6ce8695185e323ca4e8dc324ce1f842058e791c923ba49278e37227e13ac0038ac500222d8c9848fa701ea40144d58f4721f247d485b89071bb237447a4835f208136e607a93089e8f368c32e8ddb1e8e3a8c82e8a730a6a3d226d1ce370d86230c34a9151282a441c6f0802514e6477c7518c8b11763f7282bc65d1bb6415a853d14f1e5e34f41448475218a4b346fa8ea3214e381c352865d1ade3e0c7388e731bce50546d153f191861a5469e868b1dfe3a6c571817d051211d45ef8d791f5e4e2c86292cd1ce237ac6fa90a724aa230c34a8e7327ea4fc400587cf190238dc7518e071b72379c83152559ea629fc77292fea14f421481291171bce381c8e68ea311b638dc85353a9a8823bcc84f875d08ea3ab4758868b267a2ddc4038f7d2752342c77f8e9b2572523c76352239a7a43146fa8be302fa201c6bc8faf2716353c90e8e7110a6284c70793f51fda50840058dff08de488aa42cf89213e3bcca1f92a2a23f447c32851cf97364314973c41b28413af64d78ebca8cb0b4c7ff51e5831e38e42059438a7d32f8c09a93e8a5d34dfc7db4edd973617dc69151ab9f2e46b48d58b751af23b72932c2a70d86370c93253e3904623c49f14c9fa1f2332c64f8c9b1fd240147d18c4901824bcc737928d1b6e36643b594179baa477a691cd231f5d4c7e7c48f8d21423c348e353e381ea412c9f19308a87b0034a1e5225854e1a5467a8ea9184b17dc69e8b9b17be380c8634c67a4d645cc3f44c658eba11d47569289185631946339081a6fe33eaa37c0111c76392473a81c728dd49c669e8b9b24e13f8e1c691bb1f5e3f8a7e7cd3d1736132c3658ef91a7132c66ba8be52435378e9758f089a0f3bdc7848ec91d81461e6e19186a85b230c7ee5309918641ea7a7c1b71b7a522a7f1cd3d1a922de41c68577237651dc7f153f191864fc49fa5383a7062eb47a7909f1f1230ac6658f27213e4c247c44f4fa87e4e0a837c1432111423e6a08b9d175a2c5c84786e522354ea65d58f890eba11d47568eb10d164cf47be8be31dfe3a6c6a09425173a2eb495c8719275250945d58ba71f121d7423a8ead1d621a2c99e8f7d1dfe3a6c95c8be30e322eb46158c6718ca4dfc67d8f39222a33d43618c9f193a326c64c94411d1e35045ba8b9d0b3a41bc361875d08ea3ab4758868b1dfe3a6c95c94251b865244a4e8f4f1ce6147c458840b138235bc720942d162e01949089119235a3f1c6fa8d07204950b6909942d1e0541be7a98d7520de3ffc8348dff1472378c6f39324a7532e949e3c5f7278e46dc032542d82863e8a80dc18f11e239baa48cdc329123924a4c54459b7e511288acbe31a8235245ce8beb0e3235e488a8d7916ea1ff4a48915d1f5d4456834885311a6486ca2fd45f1a4744640ba5383a706348c84f8f891f1a498470d4d23a706427c7c48c2b19963c9c84f8f891f1a428478691c6a12b42547e34e1b9c364282848cb9b236e432457f882d180e45a2a1ecb9b1a8a432469c8701287a424277cc41b227551d6a0c94749dbb3ebca3a4fb187ae188478d53099f1a428478691c6a8df009485c4f4f9dd23d3c73580252339380e677913aa30f33c40058b631dd23d3c7358025230d423e3cd87fd22be33cc78d4cef8bee2e6c6038ceea4232e6c0068d45223148a60c78e39144a38aa909cbe3026a484a79fc519242d4ede6b98be3135e146490b8f3f276d3bee779938ea707362c7478ef31cad49c62fb8d38a83f392485f545f97c63ffc83483f910a643947cb921aa67f3bcc9c752239d863dca8bac59300ce12ec6e48d2b0d86394c640840b1d324554672869ea83b35047038d370ea621cc006941ca2df208c2c994251b8a3f4c5b18d1b1c5636649588e84a3c32e94585848324093e4e4038b9d1f25504e9cb817d09763bcc72b8e8f1b1635045ce8bbb17be35e47d790c5243648747408d4f083637ac22a83c914fe44ec74187b127ea36ec816800b16c60ffc70a8b8119d2460ca0a88db1b4748f48324c47900e35045ce871917c643147c9d0d512c23ffa8c2cb9705a62f1a62ecdbf18b92dee6e28f4c9b67381c3a98f0f1b0e4d5262ec7791c554cbe28c932ea0bf2da471b87d72292417c62e90589edf34f45cd8719218a22ac86a4c1f9b863d329ddc7c31d7d4fde6e18e6aa84b509484f8f891f1a4fdc94e93bb26be3b229fbd42527ee1d7423a8ead183e345c7478eb10d163bfc7b78dc91b7e33d47388db302fa3eba6d9cccd1996427c7c48f8d21423c9c78691c6a54f0d849534e1f9ada387a9ddd09f1f123e3494e8c2b1c463b229dac1d71f9248d27b1c6bb1ec552866bf8b9317c605f46b99391243a47145fc8e949c3f291c7c34f6f983e319c6329425213e3e243ae84751d5a3ac4345933d26fe33ec77f8d171d1e4fdca208f6f1c3e3154a50817d276a208c77f8d171cb24eec8b653b59ea64ed45f088c3104631547d792d71ce237ac3bc90790fae2da40088f2f22a2346c7158db31b623694a1790670b9e33048818cc5230d4ed66958cf4a9433e247c68ccb199a3c9c8508f0d238d) (q (ReplayFast.packedGroup 6 0x2c5c7d792131d023c741e8942f1b4a44749148f471dc22f0c7a054299736484488c8e850bee366469b9050a22b3bcc72b8e8f23b238b46a08beb17c631fca128b9b1a922ddc77d910b222a38a49e38ba528523a0c6ba908f20d228e4469940b071a15dc5ed8d390232446a9e3cb9b278d3d061698b9b0bee45cc3f4875b236e01949098f410b46301c8764efba3b2362c38c910aa90b52147338f89213e2e0c7348fb71df64dfa8c2ce0f23bd51965cd94649e8f063c7ff82d31dc1368e87d8c4911b63b5c6d15383980e438a632cbe1283152163ae84751d5a3ac43459485267a319461794411de6427c9c180f915c63d1c8c2882327a636746e493e31932326c6658d171d1e495446186c31ca634ac3f0840b1cf239247748ed91902322c64490f91d323cbc8a1914d229e15e400889292612327ca1980f5050a3f1c9648dd51d523c0c8338e71249e482c4118dc911861b0c72987e11db234ac645840b1e5e453c774892920ce392400893091bfe2d8c6f492651f9a22c435c878d1dda39bc6db8aef1892473492081bb05323ff470791df1e91482e7a9920b17c2111c6b5869f2432481c70b8ca1197e41548a8837d2821327e8c293d3290a1d7423a8ead1d621a2c99e8c651e8e3724a2092551ca63ba4494840b229e3cbc3f090f91a56322c76c86c311864f8c77f8e9b1a2e3a3c411938315c6327c7a98be11ba24bec81094191ce231748338d991ba94beea4293e31f1a3c249af8ec91d8150461ee9410a0cf1de462e8e6f215236dc6d2906725f633048ef91069ba31d7423a8ead1d621a2c99e8c65104637247298ee9125251047798f2d2599327e4118dc91ca6392400893091dd224a45b18e79158a10542058e411a56322c3f088c319961d7423a8ead1d621a2c99e8b7924ca3f344588c9f1b92394c7248b631f9a208c9338ee9125239e4562800709d6102c8a787e121f23cb480289ab0ea639bc81c8aef189236dc820905d1ba232847824f49a2ae3d2292aced528494f8e3ae84751d5a4a246154c9d967228fc88353d39e8e52143ae84751d5a3ac4345933d18ca461441194411de6427c7c6942517364e0c07c8ae302fa33b49e98f47290a1d7423a8ead1d621a2c99e8c65230a5104779909f1f1a4a246158c99193632746658d1727c63bfc74d8cf524aa400492a94850eba11d475692891856345c74791851d621a2c99e8c651e8e326464d93e319965104779909f284a4e0c676800d235235140068c2b1a2e3a3c64c8c9b27c6332c4618ed5104651047c6868b178a2f248b68d45001a30ac6fc8b9b06321db43ae8d6d148e40c467b8d532896381c5858f0f239a15842728a4b10d23884773544b82fa2f7c70f8e0f1046512c7098c2b19963274411888909f61d7423a8dff09062f44781931f1c3a3884525934f239a37dc5779043227e39ba8b6ce710ef245b45e48bdf10460c645718d73065e48646f18f091b66230c5129415238936ce73787531b664d5427281bf268545b66df916d1ea546a667f8beb178646a418c8d4508ea3ab4758868b1dfe3a6c94488c31bf2208c7c68d732042378c7848db320da230c41187791cde2894a0a91c4a0db39c4523844720da39bc5129415238946a67a98dc5284a003418c8d4517be30ac64c8c9b27c6332c64e8df910465104779909f0eba11d47568eb10d161db40be916d1bde35b45238e1f1c1e46a46a48b9b17be30ac665813d0692438c7108c091c3a4c7a8d4d06d2352381c5858f0f239a354c7bf8081206146a646188231cde0f145128e3f234a469c8d48ebb282a3f3494c8f491e0a4fc2800cfc7200236644119056a0033d4c8108f0926be3b2476053d39d5217dc9448c2b1932326c68b8e8f1dfe33d45ef93291a8e35646a08d451f5e486c6778cff1f8e39c46f5877918ba24a40d483c5144a3a947b68e371c7e46a42bc93d317be332c64e8c992002208c7e6930928ae401425181611d4540067a98d61135e0cbc90c94211c2e0e4480053d391864f4c88e930922a23d4c6ff8df725960cbc8078e172842381c82a506d863237a43b68de715de40c467b91cd1aa621a48368a351e1d44fe7528836a4ab52143ae84751d5a4a246158d171d1e4614758868b267a31947a394251daa208ca208ef327a64e0a82bcdc51e5a06a41e28e371c7e46a482b90051f9935865ef8d73135e485aa25d07b0022346c769944aa7e340146ec905ca7a72f7c3458ae302fa4b347d78d991ce244749e98f5299ff342c74e8ec6a7533a9482751858eba11d47568eb10d16521499e8b771efa2f8ca208ef3284a2e6c9c18807230a509476a875d08ea3ab4758868b290a4cf45bb8f7d1e8e3194a208ef32706063c9d48dc90d8633fc77489291e5a4b329d4ced5213e2e6c0be88070eba11d475692891856345c7478eff19ea3ebc90992cd1ce23c0c6cc93a8a30b3aa42fb9185218a35046858eff1d363b1a9d4cdbf0ef20f449144f47a90a1d7423a8ead1e8e1d7423a8ead290a5104779942527063ac43458eff1d364ae49cb8ea91a2e3a3c6658c9d19324ea499e8c6517362b8c76a93f119ea358489f92549ac31d7423a8ead1d621a2c77f8d17270650945cd948528823bcc99e8c652752326464e8e8f1d364ae49cb8ea91daa4fc467a86951a7a332c5718d61290a1d7423a8ead1d621a2c99e8c651dfe) (ReplayFast.packedGroup 6 0x421490b8ba1017634dc4fe51bba3760552851cbe3290a4bbc84f8f890eba11d47568eb10d1633b46948f4516924cf485150479fa62d8c68d8dc50b262e6c0c78d191e6a38ac7e38e071a8e003482352e797363d1c94a92e72189428e6308c5f26fe33ec3ae84751d5a3ac43458c63213e3e246158eff1d362eb49499441284a428ca128ed50eba11d47568eb10d16318c84f8f8918563bfc74d8c6118be4dfc67d9293175a2e6ca368ed51d5a4f4476a8eff1d362eb45f68bf1213e2e6c7ea81af1daa12ec9498e8f181e303484f8f891f1a42845dd8c611ef234f476a909f1f123e345cd8bbb218a4b3420d92229ef34a5c8e38f791dbe46f478485ad241a002c8c98fc523f2444c781814302a24a2a7ead37d031e3cd468c8fd4a7a33aa416985f719de49ac89d83b2a8db33d4799937d1a7a51b46308c5f26fe4f4467d50a39ea6428c76a8bad17763ab48d5937d1cb6164c84f8bf117da50f47e38d731afe3b5425d8f891f1a2e6c756818f24de2e248b591b5203624a4512941526aa05f49c894a1243a2f746f08a7327854d5685092951e3d428e67a90a3213e3e247c690a1173635d434c93c924c23c348e350a3a6fa50e625d85930d86283ca1c840b22a237dc76a8bf317de427c5cd8ead1fce3c0c0a18ea905a617dc9358aff236e351c9794fe7826a23949098fe722621e6aa4bcd7500ca46b488b94972109396e75482d30bee49ac701ce0307654f0e70791e2a2d728b42d0926b1ffe45ac3f451b59ae635fc7a3929502fa46d49c8526f97e22fb4a1e8fc713c2063c6bf8ed517e63e247c68b9b212237d420d926f2426517c78185a1028639bca0e8929164e4f0a937d13b0f3550767a391cf252946ae6bf8d3d0d32517c8d58064a8db3aa416985f718cd3f567038fc725923514823d0471fa9444e5cd813524261e6c3fe8b1722ba444ca3693e6a37b34f45cd8a13145a46ac0328ffea4e32dd488593011aea49c29f0d3e1242d34de8ae8cb0a5df52147798e5725de318462f933f26fe33ec69b8be117be3a0c9328e289a6f4bbca128ed5290a3bcc69b8e571d1e47646a08c6118be4cfc9bf8cfb0a5e51047c48c7f1f7e2e6c676869d237a2b8c07c8319283a37b436182a724ca3a0c6d18ee10bee4e5c88585931fae4bcc97b8eeb24de396c6458db71b323a047038df70fc239247748e851ad6111c87b90f9002221cc90c8dd526123c3c7ba8e171bfe36347fe8e0f23be3f0474a872f06fa428c92393551e1950768de92ef290a3bcc69b8e571d1e47646a08c6118be4cfc9bf8cfb18fe3efca20942517362eec7149329174a1a54a0e86951de65104a12916f2826442aa0ece831ae6437486c910b0b26452c6a08d7317364ca45718f471d92164c34a852f18c650747958f9f1c4224a40d483c5144a399488491a7282a385c0df919d19d637746e68d069b470a9c3618ded15c614bc63f8fbf1b46442c97b8eeb24de3a04478835f1ad643dc7554da3854e1b0c571852f1aea29fc86a93a524ba38247428e8108aa3d3c3f0840b1c9245440088da2a29703d480d8d312611341e3d99028a37b4bbca128ed5290a3bcc69b8e571d1e47646a08c6118be4cfc9bf8cfb0a5e51047c48c7f1f7e318c6768ef7237a3bdc2978ef318fe3efc5dd94251a0e350463f81af1d9e442c2c988231b8a3f4c79e8f3500162d8c1ff8f6d1a3633a48a593091c5626c46d2942f1d023b748f04d079d0635cc86e910b0b26208c86c90d7174a341c98487d70022505468d901b238a3c228dece290d860a9c9328e83237a35047c48c7f17362dd45dd8d7514fe4364a2482a70d8614bc63f8fbf1a0e4c243eb80111c7639242bc8e531cea3d3c6d68daf038e3a04755925d0aee502488d8e851c12417c2378527209631bc8a85449a4e23b828ded10b0b263f5c97992f71dd649bc72d8c8b1b6e36647408e071bee1f842058e791c923a146b5844721f20044006887321b24c246ff8d071dc237548de86b90e5e49247dd51bda1fa3f6485f92511c2e48641c68577237a51248c28ffca4e349c434286cb071a51d2932c1af24c9435e6a08b9b0bee380c8634d0781ea341a86ccd4117360aac56190d921ae457c7d89220a1bb35cc6a08beb173629fc7f191ab27f2485c86e80bb0dca4e2c78d89f09d9f06bc76a8d410a5e51047c48c7f17363b3c6918f891a8206bc767852f18fe3efc5cd8bbb22c235045cd80f524523b247a08f46a2c33b842fb8cef1dba46dc7408f4108aa0f446dd93f507fe508414292e522c1348e98487d716d208348a48e3721fa38fc9fa8cf11a3e3a046d68daf1dba348c5d28df5001a3a1482f8cd523f611bc9728ed720b53d0604c8ac321b93d1e7608f08a45335045cd91ab236e02649734ecf8d2a30947704d379de6362c72b8e8e9f87379407a88f11f85484673191d8990f34f486252ef9de6521462f8c6125de52146da8c8717c63bcca208c7f284a2e6c9088beb1a82395c88a8593223a3a0c250908f2426519478e8ba528be479471452119de6362c72b8e8ea5df33ec9bf8e2d1cc647628f2c6c323c9517e5cd8be320d2234c4298d491ae6517c977508f9a822e6c58b908f242244646b38d731d0a17dc7148d99174a34dc50786c31d9e522a88ec5931cae35045f194411f1250945cd8dc51e663f4c0d78e2916c6346c674942902ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f1c03384bb17c62e6c756818f24de27845c48e6f22d6289472891b4a87333d4a1c92791a7a4f1c34c94971d523ffc8349213267a37fc51c8f03264a2ae44b190871bce3f148574dab9daa50927a6ccff25de33347338c2b176e1d7423a8ead24be2eb4758868b22ce3bfc74d93b328823bcc84f942517363e3485091c7125a461c6e18ea91e9a0b4c00587cf16c63ba468d8e6b1c1e32746d592790b26283c7158e6f1b32381c84a4dab8bee2e6c69e9339223236ac1e184a72021495e6b590f699ff399c3ae84751d5a4bbc6668c2b1d621a2c5d98bad19fd44ae54292dea8b735d45f08d7f1a7a35247e7945b210a445c5d089fd101a44ac8ae925728ee43a2744c4a913a2258c16785bb241a3a248434e67a5de3ddc7c4909f170639a47338fb726fe3bcc58d8f81213a2ea469a8f3a9ccf3e2484f8b831cd24bbc99f937f19f6399c5bb91151efa3bcc63f9425199233b488e92711f12427c5c18e69267e4dfc67d88230b263bcc4968dc516f62d8c68d8ce91c5649946a38da5250a50a4a1781751f5e3a02938ce8317c245d49428cd724e235046b98be11afe208c2c98fbf1736352486c914b239e378c2e58e1d1812521405d813d1f224b5aa42d48502de0e345cd8ef91a7152168e78d7317c25212938d0d71dc144767c4909f170639a4977933f26fe33ec7338b77222a3df42978ef318fe3efca128b9b1776332467692111a7a44747418be11aea395c74791d91b164c049388ba50d2a437494290d90d86368ca3793e099af398c6c553e18b964f8470e8de317b703d483d53e197c235fc5cd8d4918121b949f090db027a2f6a86ecbe121b944767c4909f267e2ddc88a8f7d170639a49bf8cfb1de650945cd8e6719da447466b942525de3e24733909f267e2ddc88a8f7d223a2fac4968b831cd24dfc67d8ef3173633246769187250a2f7c6bc8ecf1dee4e446048e2499af3b8499c8ef719ae2f7c767511da13e362c64b8e8e99af4994942511597c63e2484f8b831cd24cfc9bf8cfb1de631fca128b9b1cce44542c98cd71d0635fc88e8d410942395c84793e928be519478e928523ca2e9288ecf89213e362c64b8e8e99af399c7c4909f170639a499f937f19f64454779911d19ad44567c4909f1cce44546c58c971d1d4a1672b8e2899af362c64b8e8ea42348448854e679f12427c779943f254534869fa8dbb1a41521690b92190fca3bdc7648f46a78f34f434c93c6a5df4bbca42909f1cce3e22a42d48518be31849778fb726fe3bcc9c750a39b6e38aa99ecdf702863f9c78152efa90a1d7423a8ead1d621a2c977909f1f124cf45bb90a31efa318c6158eff18c2317c9bf8cfb2526510466b8be117be3d4c9328cf499af509476a94850eba11d47568eb10d164bbc84f8f89267a2ddc8518f7d18c630ac77f8e9b18c2317c9bf8cfb25262eb4a208f8d1a523d145a48b9b19da335ca128ed5290a1d7423a8ead25de427c7c48c6318562fcc5f68b9b1a7a4a143ae84751d5a5094977948518c2317c758868b213e3e2499e937f19f6318c6158eff25262ddc8518f7d244a34f476a8c0f1c425104676946d19ea1b0c7e0875d08ea3ab4758948525de427c7c4944118c2317c345933d26fe33ec5bb90a31efa318c61592931dfe5094676946d19ea49947a98d751a7a3b545cd819322e61d7423a8ead1d625214977909f1f1251046308c5f0d164cf49bf8cfb16ee428c7be8c6318564a4c77f942519da51b467a92651ea6064c6ba8d7f1a7a30347c68d4916f22dd45dd800d083651cc1448ae3222e409484290f71742027c4fe880d23ce495c8735473a142498478691c6a2e745cc8db8d390fd223f4365926b274e07348124fc19f8203d49848011041a3924a398e74a50b3aa42fb91730fd220b460390ec99af4df42c9882319ae208c2c98ed509761a2c77f929317da2fc484f8f891f1a428475690471ea64a1467a943d283a3f1c5c489e11f3e24a45128f6d282a4c246ff926b09f64a5478f541d9046164c76a84bb25263a3c5f98bed213e3e247c68d7321224b244f08f9f190a24a45128c811eda46348cc9415261203d4241941d240e3e5473883c907a21a7a66bcea90bee335c6a38d4525e63f1c67a8cdd1ea6380c9358dff09824c248da801104ce346c7cf4cd7a13e3e247c690a117364ca49308f0d238d33760d78f151b8a3372942c8230b2612ec3618dc91eca3bac2059285117645427e0cc0d213e3e247c68b9b0d3a3d1c6f192951c3a43149668ddf1bea106c7e080251986335c73a546d88ea3ab43458eff2526489469e8ed517e62fb484f8f891f1a2eec6bc8fcf28da35fc8488fe31bea4b2469b941d01ea11bc98487d716d200448a48e371da640f446d8ed71d4626547dd546d9f9e35e423a8ead0d163bfc94992251a7a12ec7478bad213e3e247c68bbb1ea606bca368fcf1af234f476a84bb213e318470d80bf20c6379c6338dff0c664c2478187d70286451c7208e39134247e48454c679a7a2e6c7568c671af234f46078c0d17da2fbc84f8f891f1a2e6c6a48b7908364a5c0be84fb14d23ebc90e93e7203e44ec8768bd70576496481780b321cd4a5e8509295252e3a546508f1e9c373e247c68bbb1a9e498470d546da5ce03d498487d7041a4b9471f91cd27ea445c738878323763eba69bcd791a7a2dd40c98f95222e) (ReplayFast.packedGroup 6 0x379c97a53719f7e4a7477b8ec89a2f370ca448e2f1c85520672b8e811d1e4c04a4d544f98aa513a788d2ef1f7e4a747888ef3213e3e24615935f1d913c4697791d31cae3a3a9bad37525de3c446318c2b1f12427c77992b5186a426c7df94251d223e04676817d195232945ef948d29021ffa9bad2ef1f7e3bdc764929c9ccf1cc40d78c8f18c641f43eb8b69041a3a648818e3f0d3e347c66d8cd32211474e61a91d31c59516677994589e233c4474d88c525de3efc61a94251cce427c7c493751856345c9b89351199633d2733cef328b1332e0be8ca9194a2f7ca468ccb29032e6c69e948121894c1e6b59306a3a7474c5d38d8aa6f74bbc9bd92ef186e30c467d8c3b284a399c72f8c6318563e2484f8ef31b6a3e046848e910ffe42ec5c58e6725de397c6318c2b1f12427c7798f811d221ffc61b8c3119f630ec6da8d09259e4bbc7df929d100e3bdc76452cfa5de318c6158f89213e3bcca128b971f7e31e47aa8a2d05a62e94967817d1e2a3a047d792b522e233b495052cfa53a3bdc76450bb9d062fa45cb8c350c8a42ec83492cf1cae3a3a9bdcbbd1f164a747118ec8a1773efc94e88071dee3b2278acdc50d6a3c5c79783ff1e2933366b68ccca2e33714a458af71c923ba45b1892922e23c525c5ce6725de397c6318c2b1f12427c7798f811d221ffca128c37186233ec61d8db51a122e5c5dd8c3521362e2ca1292ef1f7e399c72f8c6318563e2484f8ef3186e30c467d8c3b1b6a342485d8c3521363e0474887ff17c619147b58d8b192e3a3a5c5ce8317d21a645c58f810f361ff458b937b17712e2e8348b8b24be362c64b8e8ea4bf35d469d8f2521093a465d4940ea3a33a3c6c550bb986a426c5cb8f81253a201c3fe80651ef6172ca49915d235a395c74f8e8f1b162ea438c8d3b0ffe526c86d8e8115861b946dd86b5254238742d69209001642eca468e289cbf4bbc72f8ef3213e3e24615935f23a1397ea208f89213e51628e8cfbf1d924a72665cc351996474472f8ba917561ffa665cbaf17621ffa788d2ef1e221a2c77f53b98c324ee29b8d2ef1f7e4a7474f937118563e2484f8ef328b35164a074ccd929e486a733d2ef1cce427c7c48c2b1f7e4d7c6664e67a5de30d47338ef31996426c61b8c3119f630ec6da8d091d2250945f1925f18562e6c63e8c7718f231ec6478dc51fa6002c3e7918d1f26201c95892131d0a3c746cc8f631cc644127c9cfbf253a3bdc764525f9d06497c7c98e571d1d3e4e5cd8d8b259e35047c9525f9f7e4a7477b8ec8a58f2fa45cd8d4109423e4a666cec92539395672a908c9cc7377c884509ba21a398c84d4ccb9de65164a074f939f264312733d2ef1f7e4a74788868b186e30c467d8c3518765094733909f1f1230ac6318ccb199a3a7c7938eff100e3a6c46292bf258e3422733d42525de3efc94e8c37186233ec61d8ef31b6a342472b8e8f1b16311c77b8ec8a58f311ca4792c6a5df1d7423a8ead25de33347338c2b24be3ac43458eff1d3633fc5d69167176e4ecc6d58f7d25263ddc67a917524f234f4a208ef3284a2e6c5f98bed17e246dc9778ccd1cce30ac949875d08ea3ab492f8eb10d163bfc7bb8cf5176e2eb48b38e9b27661b0ca1c8cff1b563df48ba92791aea34f4153852f1d1e3e3485091c71c4651bc83d80f51e1a0a247648f47032642146f392d29e1b498478651b79d5217dc8db90c715fe20b4603913a97e33b54a1252d39aea2f841448ae3222e50648e68e7111b64b4c7a74f77a84a4bbc7bb8ccd1cce30ac3ae84751d5a497c758868b1dfe3a6c67f8bad22ce2edc6d58f7d28722f849d9852f28823bcc84f8f8d17da2fc46648ced287a3f1c8fd852f25262fcc5f68bb5176634f4912945b184a064c75492e70aa603d4237947b2122019c6fa907b0fae00448aa8ed3288d47ee93c8593104647ec75485f719de380c76a926b00ce37fc260907b284239443eb51fb9b32208c2c9852f13c23e7c49481a9078a28947b68e3721fa41fca0a914b195647ec5398de120b141fe62a857f20fd51ee62a861728f641faa1cce6725de1d7423a8ead199a30ac5d68eb10d16459c5db8dab1efa33fc77f8e9b27664a4ca208f532872399c977875d08ea3ab46668c2b24be2eb4758868b22ce2edc6d58f7d28823d4c67f892d1dfe3a6c9d98ef3213e50945cd8bed17e2411c73392ef0eba11d47568ccd1856497c5d68eb10d16459c5db8dab28823d4c67f8eff1d364ecc9498e8f17663e34a128fcf212a35e469e8de708aa42148318e71017e3ebc8dd8782a12b24b49498e8f2142471c711909517be05f47d7938b1ce237ac6908ec9153e3c7a84ad2611e19411e93c85931046371478a8b631a363e7c71590471c0e366484a8ea8a873499467a4dab97c633fc9778ccd1cce30ac5db875d08ea3ab492f8bad1d621a2c8b38eff1d364ecca208ef3213e50945cd929317e62ecc5f78f8d1eee33b46d584bb00ce50e43ae8475284a33b49778e671f1a51046668c2b1d5a497c7588ef30d163bfc5db8bad22ce3a6c9d98cff1b56427c5cd929317e62fb45f88bef1e9a33d47f38be3213e2e6c5f98bb317de3ab469e91bd184a444c9738ea91e064cf45938e889fcf49e479e90470e8e2ae475491cd1e060a647f354399ea650e45f18bb31d5a46ac93c8e5b0b26427c5f68bf1287a)) (q (ReplayFast.packedGroup 6 0x435c6768cc907561cc4571929d2136516470b8ec91e5649f471092a1037e3f0a86bcced2136516470b8ec91c4a49f40108fc32541335e5d292d703ae1ffc86b8cd69ed34ad46e48f6512363f5c7b4840b1dd22e7c6ff8e991e5e453449492db1d0235ac87b941927da372448d8f1119da4a829f6cba519da4a84764828528663a1472b93491d1e38946c58cc9177e2f0c9038f750d3e33ac63693ec977b2ef47c5929d1c463b229f6c37d1cdd3f0e7e18dcd19d531a65ce8d41265151665f28d73243248846349458a137362c72b8e8ea16b154c6734f179b7e2c6478b5303998e373c62a9303289d345e9778fbf253a3bdc7644c6ba56a37247b2891b1fae3d643f08ee918d6285488189291b6336c4715545985564a82634cc69088e3cbc7408a25122636fc7915441a5de3efc94e94411de6427c7c48c2b26be3b22a20d4411f12427ca2c4fc9a1c609047c34ca5995232946b98be51f924872788c0f51ed14dd69778fbf253a50949ba8f1118c630ac7c4909f1de6345c5d290b51b8636f46e58e8317c23a7c84d8ae327da4c0464b8e8ea13730d484d85cb1ea2395c2538e8f1b164c045ce8d3b1e4a4b7a85acd17174a4bbc7888c6318563e2484f8ef31d2230d484d8f8126f64dd47df9425216a03e49cb87ff19da497463e917b25de32a463c8ca5284a064c9568e831c1e3d8c721517ba54245ec7419301192e3a3a63ed25d26ea3c449778c3518c630ac7c4909f1de6426c68b90b519da3a447c09425174a4e5c3ff80f915c60a249bd87311f7e31f463c8f1325de3bcc6318c79284a2a145c78e0f23fa1f842058e4922122d8c03392f9183e475c7414f13a54245ec7418be12832502c6f88e811e26344426a8ce928a244229f6cbe128323a027b1ce2f23f945ee3988c63195231e463d8c31194a06bc721800b0f9e2d8c1ff8ee9231a465c884917b1d5e47f47b192f90aa6383c78e93ed248e3ea490a8e07116631c4742525da5de3efc9ba8f11186a318c6158f89213e3bcc84d8d1724ba42d46768e911f0250945d293970ffe222407c937b1fa248ec6e7873118ee32a461b8c7918f632940d78e4300161f3c7858ee9231a46448c98fc5233215e490091fd0d3e47e47078e11255a399a91dce832602325c7474fd199924bbc7df8ced18c630ac7c4909f1de63a447c09425174a4e5c3ff888901f22b8c144929d26f63f446e7873118ee32a461b8c7918f606bc721800b0f9e3c2c774918d2322464c7e291990af248048fe869f23f2383c7088b8f1ccd3f467418d7517c233cc7108f2b1d914ab65428fd12559399e95085ad1cce440c077923b1e3a4abc5008ab3248e402c7038e0b20a551462a990b09e27318c6f386411e263e0a85ad2ef1f7e4a7477b8ec8a47732a4618815121124fb482980bd2475399e6648c8b1cce0a14903525d9a2e2e949778f1118c630ac7c4909f1de63a4461a909b1f024dec9ba8fbf253a509492e8e83216a51446de8dcb1d3e38749cb87ff27764c0464b8e8ea7770a248eb84a71dfa4daca075451a16a3c446318c2b1f12427c977942526f64dd47798c352136345c92e8e83174a3efca288c352136318c63c93bb29264da4a408e570512383c74791fd1b164c043f0840b1a764dac8848f2f25be305458c92a9094e49faa28d45120064c0464b8e8ea0070a246318c2b1f12427c977942526f63bcc92e8e831f7e32a463c8ca52006318c6158f89213e4bbc7df929d284a4ec46c58c971d1d400e9508391200647f493d8579034e42f47d485530672423482986171c0e4e347425451a53a3bdc7644e1da136172c70e94511ea2395c6048d831d1e362c9808b9d1a761b946c052478472280480a527b9c7649ea801ce49002249ee398931998aa0e4483e50b59e22318c6158f89213e4bbca12937b26ea3bcc61a909b1a2e49747418ba51f7e42d46d78dbd1b96520498c8a6924f64bbc7888c6318563e2484f8ef3284a345c5d28c3521364dec7df937524ba3a0c62a942b216a36f4a408b6903264a841c8873120f949ee62a942b0ac62da463d8c771b9e331c8cd927b07221cc483e527b99924a74950900909822a1493d90031c12491a8ebcf8325be0ff469d91d723a152067488c3521363e04a498e5705124e5c74787ff1b1634eca4050b598aa50ac42087e118ee31ec6e78cc7216a466c61a909b195231e465291fd1c1e4da498c82891f52331c6e78c7d18ee375c85b8d471b361c4c92382b72542064c8954b8f89822a147c18b8f20294c6694e8ef71d914da661a909b1aea3a447c094931cae0a2407c93971d1e1ffc6c593011a764da4842821b11562e3c7fd525d98aa49746e18ca918f2329435a8cf100161f3c5b183ff1dd2465ca158ce923fa3eec9548fa8a4bb3a447c08ba524ba4e5c3ff82891b86318c6158c77195231e463d8ca51cae3a3c6c58d3b1d0235bc1fe931920c63a1470384351f7a4dc47438c1f00162d8c77491971d5e47f47d48c718e3e376c4db8fac9d0f323c62a8c6322123eec5b487cf1d0e33c450a8c7120f949767df929d1dee3b229b8cdc3195231e4652942b0fc21f3c42091fd1f4e1a847d44d17a5de30d47888c6318563e2484f8ef321364dd463c94251a2e3a0c9b88ae324ba4c0464b8e8ea4bb2f846ba8c7d18f24974a058df11cae3a047478dbd1b16522c5ce925f0816) (ReplayFast.packedGroup 6 0x487491a8d5b1aaa09047fc8b8721c5505e87c9416a19337248ff4eefa72e3aa28bed07d188234528bccfad196e40a2a4cc7d302fa2f7c39e921d1ab6356488bcff917b2431286fc1e91c8d51a6411907a96ff064c9d351f790464c2263fcdc70f1a3e9a7becfb91ef93efe7628ebf0d393b0662a91c9254750fc77992a29d2b3e3478c92ef19463a52993cf8d264e4bbc7608f189e8b2d2493bc8c51d3649dc6948f449f1b3e347c4909f1f7e4a469488c7ea73f4e7c9774b7d96fa2de458d8b7f23ed458e6ae8ead1f723df48b1946921be51a48b18d5d1d5a3ce47478bb91d5a3ee47be91171d5a3ac43458f391d1e2e4c69e92ef1e32395c77f8e711ce63bcc74d8cf51b760b5ca4c909f1d523b1c8bc8e4919d245f47778d0b24da4c846218d1120ca369c6d28cb721921c64a358b9316ea2f8c78c8df50fa6100c7e38cfd28863ffc4068933087e3e0c5d091c526f63814a498d272861432686294932389437e58d92bb21be3ce47588e8f0d162ee479c8e8f1dfe45e467a5119970639a497451179ade3ac43458f391d1e2e4c69e8d4917c6395c77f8ef31d363aa47638d0b17d61c64a359025150a22cc88b9119219234e458b842521b641a491788d31842459288bcd3d1ade1c64a359025150a445c8428beb17262f8ca3887fd162e01948d9911aa24f30848f84cfd900e524c67e5471972634f4a385469a2c63ee47be8be31aba3ab45d38619029651a48b18fb91efa34f4a478b93162e4464756880729262e9c97792a31de63aa43e98cfca8d32c6c95d81e12546362c7588f531de63a3c3458ea91dfe33d48bc88c1169651a426586cb224e44d489c8ff31ef628042c78c27281a489aa34d4691f063544988877d1ef63fd42ea9340a2f3370c7388e7305ae52648bc8e491b25458e7dc8f7d1aba3ab48b1949b22c635747568f391d1e2ee47568eb10d163ce47dc8f7d172634f46fc8be325de52446b793b9287e1c6477f909f19ea2f3c6e184eb1da639e48964bcf979e1c645f58d6f172634f46a48df917c64394403828921aa41a47ff9025019a234c4b890e31842300491950e58e322fac6b78b931a7a35245f18f1929264394a4985cb1bea3e245f58d6f1a7a35245ba8df90f361ff458b80652222446c8d69085222e40948d98e0701fa036c12892311dc630048e691c51f3215140e388d306b644c481b50e5a7fe41a447288d31e0633f46fa8c01238a43940e389c5235a40dc7039024979f446469c8b1710aa160486d90691ffe409406688e520e94ee6758868b1a163b1c77f8e9aa9374aec79c8eb11d1e1a2c86f94911771437e758868b0c8a2f8c86f8d0b0e3234ec7b5949b235a019286fcec71dfe3a6a919d22f237f48c48df8424a25b52642199488a9233ce47478eff292233d28b1cdf91f723df45f18d5d1d5a2e9c30c814b22c62e9c6ae8ead1d6244b47dc8f7d1a7a1864a478065235a51a47568eb10d163bfc5d38d8b1d1e524467a512d9ea64a8a8b1d2bb03c24a8c6c58eb11ea63a3c3458eff19ea52446b788c11696458c26586cb224e44b489c8ff31ef633dc57293410caa48ca8b1cf8328d23544818877d22c6437c4158122a1bf3dec7fa804721be4ee49a08489179e19542a682251852489aa48ce711ce60b5ca484d5d9d5a35747568c79257a31ea63cd10b1d621a2c63c8ead1d621a2ca314d5d9aba3ab48ae8ead1c5a49d45d38eb10d163bfc74d92d09abb442c758868b266e35745d38d0e9abb3b1c77f8e9aa2bb3ee47be949522ba342c758868b18f145767dc94951af245745c98d5d291d45760a586191f722f7c95d948d03ae078495189f122ba3bcc89c87fd14763aa49a085d51f0543366cf8cc52335518e5d38eff1d36476c6874d5d97be3572943cbab250e498a5dcce571d623d4a95ece2d1d5a49d47568ba71d621a2c77f8e9b25a1410682089ff207531e67638eff1d3549d67638e9b1d6249d2915d1c319da1a72898cdf9225a44c49158dff0b86402c7814c7b9d5a31ec7478c79213e35e46f68fb91efa4af4a4a8bb91f723df4a4a8ead18f63a3c95e92ef1d621a2ca3190cd1f723df4a4a8d7917be37b47d7921d1a7e383c69e8b931bf2523c30c8e71162e01949fa9111223246b40058df517fa40948c58ec32462381c090937b13e6509269fceff1d363b1c68550cd9ea6395a5dccb1b257652340eb92a31d6227c48ae8f530d16449c5dc8a3b0ffa191430c81e11fde42147c190cd1bfe354469f8e071bee3f1c19190311ce639c46dd949922f23b4c6ca903ca0632304818546393e245743fe948f17715256a4a9463257550967b98d95207d31ee79c8ba71b1531e6a1f8ef325454dee69991c3177b328474552efa5de2ef49bd92ef195231e463d94251f7e4a749ba944118c630ac7c4909f1de6345c0be8ae309f60c647b48d1725de51046318c2b1f12427c779937526f631dc63c8c7b284a31546358dc5191e315463b8c7b1d0e50ac3e78fd29d0f3a1c5bd800b233628548194c6b9d0631ac0be8fbf194a3c5c1d58c7718f64c0a78bc3ab18c6513c3eb8e3b1e5e333c2bc8f171d022f946b98ae319da111c87b92192542385c47890b4994b2e946768ca49ed31cc47b48c791b8a3f4c0058b631dd233a47b292db256a3ebc7404f699d062f847b48be102fa3a447c08fbf19ae1cc4571929d0756))) (q (q (ReplayFast.packedGroup 6 0x387c5c88d25260a0f246df8cf100162d8c8c58d1b1f0a50cc7e38e8b1f4a3a329f5cd2927d538f69df8d0d187e476c968909909424cea9f5d1db25a242645e0933b05a648de7aa8c691fe53bc6783949301f205f475f8e9723024cac6978475254e1304694933517224c140d78dc519e21f3c71b8ef1266a1304783949301f205f475f8d2f08ea48dc71e93ea9de34fcc778933b17ce38f47f893eaa7e74efc5df932927e5339e1be8ce718de39ba74bcd0d187e46049958d2f08ea3ab49df8fab1926325474b91811ef633b47834e9799ea34a49c491db25a24a9c78390991dfe2f0499994931d7e4cec345880717c61c64250824f221a4c1484f91c927963a5c0d98f011d52380475c93c11e053c062bc8dc513e623c478090b4a7e72ea45d5827a9ef73dec99593bf1a1a30fc9cf93fb26764fcc7bd913527f54fce67693f31d3e4e7c5ef8c3d194e30cc65193731ac639740be93b5238a3ceca4c8e94a7e73a6c96893f3094234b29f9d39f2676347499593bf1a1a30fc8ed8f7125a24a9c5e08719265a44349f98931256e3ae44038ef725354fce7e98e3f13de002c7e291891e16347464a8c911dea144c85e84a90aa64fcc67392b71c0e0ef41a68eb91f7a019414c91b120293dee99593bf1a1a30fc6498c911ef633b47838e9f273e4cec9178ced1e0e4a9c74d94031d9148be99689f3245e383c9b693bf1a1a30fc25092d11d36500c764536d9a5a4db478394031d914db674d91db25a21c6488688f126d948be9df8d0d187e48bc4f993bf1a1a30fc7a5817d26e63a6c8ed92d10e3244344788dc51fa63c0471f8f2713de50ea7a5c1af17be3eac7478d0d187e387c7a581af1a1a33e46928fcb1b764fd48ea8b6311e24d7a7a5ce9b23b63dc46138fcb1f12443484f8dc51fa6093c5b1868b19d2346c7a5522f9a5a12849688e9b26e605f45c8536da6da3f4aa33cb6326bf33a468d935ea54f4efc6868c3f23b64b4484c92a6a6bf244c9af52a7904e4cea85ad0b521794d7e9af90509ef734746768f069e9723c45ef8e1f1ce2244c7c7935f9b4a4d7c6885181a30233b47835181a3023d2c9c48f7b1ace35646bd8d6d1af233b46968ca7254e4dbc9fd80f50aaa519c75552a79a5a37fc7d58e8f1a1a30fc6538ec928e23bdc711940319d63e9c07c8c271d361f3c5b18f8923b638dc68d909f221a3e8412793310d1639c495393fb245e0e443d28eab256e187c80a90111402100c7f9522fa45e3472953c5550ea639bc489928e9ef73d2c8c093891a5a3dec9c49135254e05f45ef921ca54f3bdc7644f7ba7f603d42bf8d1d19da2f7c6868c3f194e328c7558f7b1c1e3b2477b940302fa3a6c90d92a723b642140eb947119d644347f9875325624e8499854679a1a30fc6498ca71922328c7078ec928063a6c95391db210a51c46758dc7221a3e9c3a9946700153dee5ef921d02fa3bdc764522f97be329c651817d26524ed47f95181a302446c9178f4b01ea3dea917cced2659460674d918119da3c1a8c0d4031d914d966868c3f23b64d94886545da7f64e1c74f936f28ba4dca7a5cf4b230248bc6868c3f1d9233b4a018e9b23b6446c9b2910d265a3dec9fe84eb1c7630aa7a5cced1e0d2e866038ba0987330f461c820d20f61cc485651819d9233b477b8e231e0e34b4a018e9b187e476c9c4817d245e3434615820d23023d2c5d2910d226a4d327a5ce3f1b8a390c9474c2b985641ea8c0d22f192630f46538c391922328c3eb8011041a454c76991811c7e06bc7ef8f4b1a3e1dac83b4c2b8e624a3a7bdcec919da3bdc783817d27124fec9b78b90a45f48bc9c48ced1e0d446e9df8d0d187e446a9d0cdcd27423e82917d22f19da3c1a99acca719464cd27f9cff31ef609ea9afcdeb246948be9178ec926be388c6158f89213e093c3458eff1d363bdc0be83ab27f634347168c3f23662ea45d38bab1d8e2f7c89a921d246a35cc0eb8d2d227240ca9aed35f26ba3efa7c6d35f1f7d4a9e9538f8ca76b4ed47c6541fa6be507a93bd277257d3d167a2937c9d573aac7c653e5a6be4f92998d35f26613ad69af875d1d6a4c5c8e14eb3a6be3aca764cec9264d443e7a2910ea1574d7c8555153a6be454a694cd291d4142fe9af90bea17b4d7c85e4ccfa6be333a884d35f221142b69af90ac9de33d147784fbda6be3ef2880d35f22013b169af8ec4a3ab3d148ea4e9f9d3e4c9a613d35f185534be9af8d2e9ef7343461f8ba924c53fce6868c3f1756498a994cb9b265144e613d8c5518d2347289acced26dd46ce74d8d0d187e498a5c8cd7317ca487291bcd7b0e3a48dc5c89014a2370aac9315471a64e3b249ad8ceaa7574eac842d3bf1a1a30fc04c9262a45f48bc6768f06a6cb4efc6868c3f14fe498a917d38919da48bc94793651a1a30fc91791db221a4efc968809914fe4cb48b28d2ca71334a47d58cf51d424e249475165a64e315439881af20fa3b2410693cb1c7e347a9b2d3271a1a30fc91791db221a34749688ba917564d9477b8ec8a45f4c9c74d94031d914d7e993935f1d913e965b28fa4a1b7471474a4d39972635d4a4f54318e12477a81acdcb1bb240d2693cd751a1d4d166be8a1326893816165920e974336141b0841b1ff151ae5fe8c0128d5510e5ef8e1e99fb232c3688f60a8d72f7c6aa4b879a7a43126aacd4902fa) (ReplayFast.packedGroup 6 0x39ba9a4ce21199238949a480211d0a33ac7d08e7b28652efe9df94031d3630fc68692d117862f045df8e3d19263b247118ced1e0e309c9ee939f2712246c9fe92af27f6372477b831909f634746538f651fae102c7748c811d324534494943326624d247ba8e2519d633241be9207232e39ba996d38927ba4e7c48d8c931b923b247118ced1e0e309c7c4909f049e1a2c77b840d28063a6c71e8fab1d1e4cb488d8d2d251e499c71a8e7100162d8c71f8ee9232a346c61c93ad1fd2383c76d9363124e33ac9988e6f1ae2361c4d183a5203221a47de519798da1a7a651d3bf28063a6c61f8d0d25a22f0471e8c931d92388c6768f07184e4f749cf938912364ff495793fb1b923bdc27d8d1d194e328c0058b6307fe3ba48cb8d1b23063abc7b293ad28660b5c2198fa9266245549ef837d26920e9481c8e251b6e33246818faca73f324c7648ef7100e33b4783939f1a3a4e0c99d4c9399da3c1c9cf94031d363b2477b8d0d187e324c6538c9526564e249ee8dc928063a6c6768ec91e0e38f46498ca7192a328c48d80b118560a14241932d223634b49478e35035e002c3e794531dd23f148cb8e3721fa322c7b293ad13423ea47d1935b1f422ae46378fd922123cdc9284c2b81624e249ee891b28063a6c6498c95187230ac76c87d71eca3904934532ba656436c953933b0d76002c75592d11f8a05448448dff164e48dc9fd53dda8063a6c6768f071d924e246498ca7192a4f749d593651d5634b49e593bd00163f1495b94031d363b2477b8d0d187e476c8868d1d19da3c1c9c493651a5a370c65393ab1d564f2c9de800b1dd23fcc6538ced28063a6c9d58eab1a1a30fc8ed910d27ba3b247118f07184e3e2484f824f0d163bdc68e93891f563a3c6f582d71ce2422c78e933901ea4fec9cb90caa6733b247118ced1e0e309c8458f1d1f12427c127868b1f563a3c9c482d71ce218746f58ca728063a6c9d58eab26ca34b49e593bd00163db471f8d0d187e476c88693dd1dee347461c907d0efe2e7c9fd933921953fcea4593fb272e3fcc8fe8e0f01f208e45008ffb03d2471474a52b7a56e0a14058908902a24a3a865cff307fa432a845c61d13424e247648ced194e500c74d93ab1d563c1c9b28d2d27964ef40058fc527ba324c64a82852115432e7648ef71566432a91bd3bf1782201c91b8d1c9ccb35dc0df8e64a18726dc3a390c2a64336f49904d1d9c7a34746768f069c7b3b247118ced1e0e309c7c4909f049e343461f938f28063a6c71e8ccd18aa4e246538c951922328c7ab94031d3633b471e8ccd194e4594a018e9b199a4eac74b928ea2cb3aac8b2928e9eaf3d4c9b2911b1b92246c7558f5728ae3d6461c93fd16d200447b6861d1db2468c9478d1b0ce239349d04e3d999a0e4467694031e0e4cb474d911b275634b474b928e999b333474d940399da3b247839402999b329c9538ccd1c7a48249ee932b1fa6002c5b183ff1c7e3c2c77491971a36339c4f78f012192509c6768f06a84f4f749958fd31c7e0ffc67381af13de509c61f8f0b1e02476c84c933b27f64adc9bb93bf187e34349688bc1100e3ae29bbcef71d9148266968ced1e0d33366768eaaa74343247d483392211339e2d684a91f7538d69c48dc3035e33c29fec0f527fa38d46154e979d2e4e22864d389194e328c8648ce71f513a5e48d9332a61f31549875333835e31543989452a757343461f93aaa30335dc90c4edba712372c4d5877f1db647fc3a98ee926ca002c696935b2779436e9958e3d27ba3f4c696545d95ee43229c1cb9724264ada7abd3891c7a4d9462a93ad12363d5a6a5cd4b27054e267648ced1e0e4e24653945d21b651747078ced1e0e388c6138f89213e093c345918128063a6c71e8d2d254e4cb49e593dd26664fec4788dc527124e7c99d932b1dee05f45f38e971f563a3c9d0933125623fcc6668e7112261ad49bb9208a1b733ac1b090daa8bb33b47838e23184e3e2484f824f0d164604a018e9b1c7a34b49c4939f26764cac9ee8ef702fa2f9c99993fb1f563a3c90e8d7b1ada39c435a8dc519d64d6c3a9935f16c648229afcdbf26bd4dde5b18d1b1d5e4ddc82853339d2e46046868c3f26664e7c99d8b9705a6517474d92d119de524c4038f5527e533be9df9181187e3434a2e8e9b25a22efc9999389273e4cec5f38e97172e33bc74b9333271246049cf933b265630fc686945d1d364b449b78ef10b964a9c9968f71184e3e2484f824f0d1638f469693dd17ce0b4c5cb8f511f2e01947aa4f519d3e4dbc6e28fab1d1e3fc46668f511ce239cc7e9837d28cd33be7f98cef0bee44ec8634ef197ce0b4c5cb880702fa3bc49f9545da6664e248c0939f26762f9c74b82d3172e37e4995945d1ac6397474f93871ab24dcc9b79329100e05f491a827b171a3fb2999d3331dfe4e14783949302fa201c74b91811a1a4fac9ee8d29266a34bc8c08f0729264fac9ee8d29266a05f49a6910e9a5f4cec5cb82d317ce3fb490e92351af22e349f991d4a6673c1ca49817d100e3a5c8c093bf1f56343461f8e9b19ea476c968933521322f049f9933b05a62f9c778cfed171a48d29eed3bf1a1a30fc8ed92d121324f7488653eb9e0e524c4038e9723024efc6868c3f27d63bc49998f07292605f46fc8e9723024cac6978475194e30cc6518bdf266a)) (q (ReplayFast.packedGroup 6 0x339446a92049db73a04779909f1f8e11d475a837d1e3130e600893bf1a36392471593ad1b3238a475b8e7122373ac43454e9f9b1632a48ec8e2d181e2e6c77b8ba72696350479c90d51c123a7a8cbccc91c493a7e6548e2d25d214bc5f08ef715c63b247958e2519924a3c71091c3025a399490f940b19d6385c8858dd706fa164c4118f9f035228947529251197632b485c4c0d981a3a7a9aed35d1d3d3bf677e8e9ea4ff49fc74f5281a5023a7a901d2030d3d41ce1558f44a73702649cd512f8d42483a72acdbb1c094d9e6bb8be92441360e3728d8326cd31ce63985531ca9523e78e8dc716c63abc82e4c319dee201c58d8c3123b23ce4716948f22153d662bf8f589d9b3bdc27d8b9b16ee129441686651d9a44bc0bc90729eeb301c712931aa6633bdc5cd8b87256251ac7e38bbd08e94b565f192d4a1032e0c734933f21013f5e6828ee921552f265e49220a86737340b0902897932f2490c4f9d9f3a33eaa47d48f1ef939ee32e90289e0f47647168f06a7330b2c9cc4cbb997632e48a84fa1995a39b2742cb9705a63d529ebc77905964f5c9fa4cf79dee2b8c77253499dee05f45ef921aa7b33a3c77b817d27b13eae75891d90d163a3c9ecceff27b13e2677b817d17be35ec90d4d2d9dee2b8c5f08d7514fe435460d92209c6b34f406d80991732435274acdc1026e40aa881cc6118be363a628cc51189a440a805c5bb24193ef66e19489194710cc90750ab985a30bc8554bbf9b32343a6eecddd0a2649425bacb7523b238b460753b38da24ecc75f4bc19dfe3bdc0be8e8f19ea510c7384c659dee2b8c6324f3f9ad608d479f4ef79dee3b228eec08323b938be6e1930d1c5e4c2a653c00b1f4d41768148cd920b930fe28993fa9a1b3a9400353bf8fae00447978d1b268534766e5930a9e3b371c9865049a1f638dc82452efa0c2308c80c4ddf9bbe26549284ec19dd249b2a01d4031d8151bea01946ea2c7500c8b15287a8064a1a951d40325454dee9bd92eea45748ac9774bb9a8062ee26aed4031ab93276a018c9ca67f500c99f5187a806461a799d4031e6550fea01943e992f500c64b531da8064c72699cd3325dd470e8e192ee9d63500c75850b9a80642e2883d403220d4676a01919c9957500c65550a5a8064292746ce8d25dd363ea018d8ea1ff500c87f4ef3a8063bca741d4031d054fee6639250a10f3cf44d88f34a49f395c7478e7ca20b493c88252ed941e4bb297acdbf25e9312662a8d2aa633315425d839126321f5c5b4820d1cb2451c7208e451b52275c6468dfb0b9e1eb40a891551892421a957c695289d420e66191dea187430c7b08fdb2056154c6db8ddb1c56420a97ac3d10792164c62a882325ea4c3a9fecc5519094d0e1e48c5d1b4a50ba9c4d34327114bd693987d71b4a4bd29c4cd7324394f7615b93eea037164c80d4c27a5de128415593011efa470c2c9914a9e0f4ba48e94e6d9b3e39b2a18ccc51bb250c2736c7cf1cda316e62b8c5b2209324e1488dd299db500c98e87cf1fa547766628de123b947e625092eaa4b72f849a192d49a1331846848cfa97234d0c5c853d58b26337263ac8d3235e438a9a5cd4105564d2a5dece2317794c6e98d92ee9c474bbc711931a98e724b4906505397522ebc9754e279c4e414c6398c7527aa41ea713c67110023db493b4c3ba8062ee293bd403263a1a5498452a5a54a4bba9abcf7d26ae49dc6188c3b1a12389a9d9ce8b1c463b1261acec9251e388c7624f8d98be3a7674e9356a5d7498c6858ec725d3318462f9080a5ff498c97492fe995332a48e2534382fa3bdc7644c179ab6305c90c4c0fa3a64ba66308c5f25d14c6e961931b1d7d4d769ae8c0d981a303c9a14bed97ce0d846bd921ca85b1a54a164bef97de2fb480f4f199e324bac67592811f19350e4398d431e1d3ece7d78e709b432e4c6d04ecb8a5e3b2a939c82324e534861658d20a297208c8a551af926625848d74e59854e396296ccb9325b145066c281e92281495e5f09256a75b37249d654359f6650d25dbcbb7186a4eca5d1cba324b5493e62d924e98a7314c8fc4dfb98a637ea8e2cf1919da471275fcf191d7e4712947cced0d394b0e75f869c9c032f8c70053c997c24f229c8cbdf272150be6df942e990b14bc64254959756525269cc6991a7150066a19400a8ab0eaca2a5213972e484a9b0c4a126c14c1e5f09306990f2e4c64352d797ca4b5a8e9d1d325854aee7dc92ba9c7b209c86a5381a702413a9abd3571c593ace62c8c5b1a212ef67628bbd1d654cb6762869d1c4a3afa9cfd39f1b163bfc67a539f974e3bfc67a8f389e333c64977d2ef2807500c74d939f265a38f4398928e9c7b500c74d928f1c7a324c7648e2319da3c1c61393dd273e4e2448d94031d364ff495793fb1e3a3bdc4448f2b1a3a4efc6868c3f194e4b445f58bc1177e328c705864b0aa63ef4710829902ce402c1cd88d31a96471474a4ca39c7a33b47838ca31c6a34b45f093bf28063a6c61f8d0d25a22f046498ec91c46309c9ee939f2712246c9fe92af27f637247c4909f049e1a2c77b84fb15c63cac68e8fab1d1e0b5c7389307269233b47838ca31c6a34b47648e23184e3e2484f824f0d163eac747938905ae39c42238be11dee2b8c98384331bd64f749cf891b0eda06fc6118ceb19ee0df46f39155144a) (q (ReplayFast.packedGroup 6 0x3bdc7d1908107a245f422a8dbb035e3bcc6159265250a4fd45b18ce91a2236945dd92732422395c7478e7d1c7238ac7798b831b763ebc7404b83995238ac77b8b831cd24e3c9bf8cfb11862d8c67483ff22323bcc5cc8d4117522fac6f98bcb1c1a448c654800b1eda4e3c5c18e6926fe33ec41191f7210e50fa891d2111af22e1ca3592a3035e3ebca2693491d0237ac16f80bb08aa4c6c89d90ed224641948aa8f2b057649647098ce31c1638848738feb181602cc70b833e9c73353c04c922aa40f3ebc74054539046514a8a6d14d282a38e49034b9f997e2924903517d99524a8aa34cca918563e8c8408ef325463bdc7158ca9118649940d7928527ea002c3e78b631eda4634674946922fa4c249088c8119162e7c6228c431af23ebc34f8b87289a3a046fa8e0f1b7641946888cbd1b4e478c88353f59c564fd47d78e8098573bcc61593ef250930ae6548f1b1c563bdc7d1933f1efa2f8c6158b931de642046188faf20d23a0442988d31b7e486c7c4923525ae355c6ac8e0f17f23a0c5ee90c5059651c46fa8e0500162d8c674942f251e369c8f18e8ca7df32a46158ef3210230c49f78e8118ca3a0c79992a2a49f32a492753ef9952420461892f7254530ae654933f1de642046188c2b1d064fbc7158ca91dee30c47d1933f21023bcc7be8be318563a0c6e28faf1d024f5c5c98e571d1e49441e887791a424fd400587cf059646345b18d1b19d250bc6d28c5d18822fb46398e0f1b4e3c2c1ff92a31a06362c79e8d4119c643146678df5249233845ee91e32105492677b8b9327224c6c9bd8bdd279600c492453efa50a3ccc9515083a51e3a325f6cca91c562fdc5f6919d119633ac7644ce19dee32a46ab8d59179a431434f8df519c232f46679083220d31ce715944d1af64c6c9bd837d19d5494665488271cf930ae6548f7d094239f472b8e8e986342047798e571d1e30c46548ef71e363b6c7d18ef324224cfc7be8e571d1e2fbc8ec8fa91bea34f48408c2b250a1b0c5c984bb1a1631d486a8cdd17c638245ee8c011ffe41a46ff8a3928163a0c0d78da124a240d46998c7f0f1a1f3c63993ef22114946675932b24a23d0c7464da19bfa3bdc5f18c471a7a2e4c6a48d7d1b42409419b91bf286d3d0e6e18f4300161f3c1ff8f0b1dd247f49368caf188645542a98ed122113e8e9c79118985738ac78d8ca9267e3bcc7be921117262f9c9c58e571d1e2fbc4299068a71f32a4779938e98eb3c6c77b8d41173243146a48beb104e43545f18fff18ea41a281dc0f50d2a40ea995cceb25853ff6a2285f71ff9312e6548bad24c539d673a8c4b1fbd4d166fe8d3d268938f677b8b931586350471e4eef9dee3bbc8e44c9598d23bda9c1cf2b2677465c710517f9cae1a2c6e18dbd1ea645fc7384d0397d6503a74ecca91d393ed64658fb49f5b375c8154fa999523bdc9c79211190e3df28c1cc5511860e447ee5363881a3bda902c6fd1ded339618c8ef6a2b313ec77b544581f23bda76dcae31ded4f763b68ef69c5705f477b4dfd85123bda78dc8071ded3dd662b8c59209d50b62bf942ca1870df48284cbb995247647838e2d22fa3df2a16cc5528593c1e6548f06a25f3ba400587e11bae44bc1659104a23f32a4881800b1c85393e6548dcb1356393c8ff8c4f21fe1f827ecd26525d146be61091f2a86f2fac5f188071ffe41a486a88d321c646bca1b4bef99521c6473e4f3f97d23cfaa11cd451726508a8fccdc51f4d42066549080a6cf32a46bb8be926ce2f248fc4fe99b1e315c81c4d8f99523db46c7935d989a313c83c51959ce22ee48bfc4a118c933766548d491dee201c6c591d917d62e647168f7d1df62f8c87188d320d1409e758868b27b12dde6548ced1dee29a425d8fd300163db479e8b631a363e7ca3489b11bfe381c6f28b1b16f22ddc7058bbb1bd237cc75a9027195233b47e98b631a363e7c78c87531e7a12ec0058f6d28d226c4411933320f2322c2c98cdd1d5e45fc8ca8f0b07fe371470b939d26ba303455c8fe8a6bb385c0d78ec509764d72813d02717de3f6488f8460a6bb3a2c9ae81dd0c6a32ec8614fd9a04e2f0c80f54179d6a385c59a939d2659361e84f8ead1f8e4b248e48d871a85344e0058fa6a4a34b0c8e150fd9bb2372c81a8b391cd61f8477490fd24a2344c3ef902900fa505c2b38fd89a270ebc9fd4c399daa2e6c77b84fb163a3a7c61c8c07251e3a3465091c4987330e425252e39dee2b8c7958ceb1cca388274fce171afe106c74f92e3177a11d2971d2e90b26452c2fb800d17363bdc75692e31a263aa47cf8c851dd63bcc0d48c8b250a377c7ba93909d3f4a3c8e14c398cca20b2607cca923b238b46078b9b1dee30e473e8d410dca435261ccc3919523a7c63291d91c5a303c6a48b9b1dee35fc5f08b7d25262b8c5d3934b1a824e9479c90d51e3632a48ec8e2d25d238246fe92931ace35dc6b98d751c56442a78dd22119e643cc78d90ef24b20aec8738d011b0a2fd261ccca91cf938ae41185930a5e38ac4118593187138ae98490791902322c715892903520f14774918d233246849d68e2927ba11d47568eb10d1639c41e883c920ca2e0434f8ce11982481a9eeceb51e324f749964e2b9046164c2978f9f1c5636946cc8edb0b260f441e49343288a0ba48ac8ce9231a2d14858869f1362) (ReplayFast.packedGroup 6 0x3bbe777943ea86f50dc77b4f3f9db63cfa8ecd4231ded4d9e76d936696eb50fc77b8ca91b322dd48ec8e2d25764a4c53483191b0e11d475a91c91d6a29a487a8ac3265a407c70b939ca393472475b8377282e407a672d43f19ca361a998d331213d38d671a8ef697933b6c5e452d59c564b52997cf1b265d460676d9180a20732a48814e859e363a1290ece2b24394e6e9cd8ef6a7473c6c9d1544d9c565132977d36325dd4e7e654939ea60f3b6c9834f8d99523e329afce2b26bd49de65492769c4f32a47134ced995233b29e6d3cb27993ece7158fb29cc3398484f4d4399ca350a829cca920a5305e76d8c16a5d732a49754e7d995239f297fcca925fd399676d8e64a6974d2c77b4d4b9a963bda5c3cb871ded5266a4c8ef69c8f391c77b4ba197423bda7d2cfa51ded45068a08ef6a80732a4a014c6998d23bdaa37cca928dd4f7676d8b7ea2c732a48b15031a7ba40c2a35d46b1ded4cde6549336a1bf437c77b52c7a58e3bda69ccd391ded48466549210a88738aca214c9d99523272700d09f1e36380292bcedb24ad40866549020a803500477b4cb19c5632c29c5ce2b27153ebe7158fae9cff37f473f4efb99523bea8c3cca9230d3a9e753943ea6534ca477b4eb99e363ae2909cf1b24254ffe84f8f1b27fd353e6a78ef6a57332a495c4c87990e3bda7b7cf6f1ded311e6238ef6a4c732a49314d619db635829e4d3c91ded527ea4f8ef6a91b38aca464bd19c563ebaa05cedb28153d5678d8f54a0e341c477b4ff19c563fc26abcd571ded45668ac8bd0a7234e4477b5395a72a3bda9cbd3971ded4c76654931ca7f33b6c9fc5313a6263bda9a3cedb268d41ee87a8ef6a6c34d8477b53a5a74a3bda9c9cdfd27254e9e76d93a6a6d74dac77b52d79c564b5a85fce2b1f5d43168628ef6a5634ac477b52b3a5663bda7fccff91ded435686a8ef69f8f3f1c84f4cf39db633ca5bed1c9287d3ce66548f38a51b2df494650b9995242e2883cca9220d4676654919c995732a465550a599524292781cf03213d2e8e754943ea1ff32a487f4ec799523b1a948cca923b1476e65491daa12732a496852f199524bc296fcdfd25bd3d766fe8f5ca1cf439c77b50e3a1c63bda964d2c9287d4b36a1f92cd1ded2f1e78d8bc69ebf38ac7af4f879c563e1a794cce51e5148169029092a46b38ac91a52219db64882951cedb243d41a678d9068a02b38ac90e50639bfa418a830d36320c1486676d9218a42f3b6c90b4f0f99ca3c3a7c1cdfd1f0540966fe9024a04737f48115019a6c6406280bd363202d5116a229014a02751148095011a88a4042807d445201d3ffe78d8ffe98db45642524ff79e363fda7f7cf1b1fdd3fb678d8fec976f3b6c6158b7ea2eb45d47eb4c4b98962eda6c1cef71c2a4b8c8cb80211b053e8e77b8b1b031e431469e8d411e89475669e8d4123a942a62c98a0f215136be15393089ceb009473a8e6b070636bc8ef51179dee361469e87d311ba445a73ac59d1ce9357e6ad8d5f17fd35ae6728d5b1ab23c3a779c7b3286142067a992849d074b1c77b509fa13e50fa615d27d1d91503e77b8b9b083643146a0940ea87f3b6c654943f1be230ac74190811de635ac5f092172432385c7d1928518da32a4a1f83c9254531b674092a300ce31b49488c8b18aa2e8c7748e791c9224a485f82a71186004483d917d1dd64bcc851939d0e5e492a8bed3011cae3a3a5d1cd052602395c7474fa3995250fc7798fa31c563eba7d1ce8107924a8aa1fcc2b1d0642047798d6b287e32047d19291250a291c9a4529198ca34ac9808e571d1d3e8e7d18ef31d0230ac74190811ad650fc6409291174645f499f8ca911863af49278a7f2422208c9df907897473b6c5f08d6b24422e8c90b517d8556493a6b5cd6b22fa3a02a1fcef31d0650fc613943f1de642046d485931fae481c9424da99b5230ac8408ef3287e230c7d8914b1a0a4bb42058cbf2039452e90392849f633ec494791c3185642048a58da91de650fc461921b250a34147eb8eeb25da102c1de8e99228a455491c80350d3d309e63293011cae3a3a90dce2b1d062f84523921a9b5338ac74190811de637ac361928517ca486a851cdaf214536c66d48db0a7074e0c96152079c563ebaa1fcfa31de63ec48408e8325224cfc6548edb1c562f8474080bb1d7a395c7478ba324424c0497b92d725094cfe6548ef31cae3a3c73e8edb195245647d18ef31cae3a3c7418be1242e48647408c2b2102230c99f9291287e35045cc8bc32602208c97a93bf25ee41ec9428dff240e3bdc6bf8c192721481e903928f184d481e90384751d5a3b8477b94991db63bdc5f092191afe43149c891b91d3e47b2770cee123963a7c61c84a51e06301c142937aa40f4a3c7624fc9a2761ec48164bff9dee38ac5ff8bfb1f912e8e77b813d17c235246bf924f1732438c6a0812d183243c45d190e717fe46e27d8cedb1dee3e8c77990811a923a0c6bf929117c2495c740917d280a04b409e924f1a822e649a582ab21c643549108c211f6243c48f58ba317fe439a8becca91aea35cc908928525ee3f5aa02cedb28093a0e7158e8318564204779917d24ca4a149038ef322fa30ac8409265250a4fd45b18ce9001646648c68e3f035e51a446183d108aa36ec83290b319c6344464080ef0d3e2e7c5c04d119952))))) (q (q (q (ReplayFast.packedGroup 6 0x32e49cd92a4a55f4abc5ee929122162f849808fc51aea488461591c297bb3d4c9428bdd170d34c634a852f1f3e34c483f4f6fa52238b47838f7d200e442c0c78f6f17a2362c7838b1b252238b47be8c751d6a11d49df8b9927fe3c1c58d91d31b164a447168f7d19922f446a08b99218a31d46fa92a506be01c481e84eb0976456a7b7d2911c5a3df45e88f071636362c6a08b991d621a2c8ca8e29218a31d4a35937aa00f4efc6c58f0716363dbc8034bd1a77e3c1c8e984bb17a2164ca0789f3031e23c480d83c5144a46848d2941517d236fc1e483d122aa41949728553247a39dc6554be9a52238b48e98bd11e0e4efca0788f127fa3df45f4901b12523b0c0c789f31636362c6a08b991d621a2c8ca8e291f5e41c47408d731ea5503e8e98bd11e0e164ca0784bb277e2c6c6c58b991d6235fc34592911c5a2e8c7f88f531c0238a48a38eb123a635fc7838b1b1b162e64a078ba3277e2f447f88f531c0238a49488e2d25ea46bc7be51479ce246549838f7d1c2e31541c8882327fa32ec1be83bd04ce1f5c5b48011041a3db48a390f91c8a346c6d8923f19422cb46e99151018237ec77a8e4b00623e3c7dd523fa29e441c91f8cc51bba32347dd8d890b9e154c8604f8f80ce4552700cbe11e0e2c6ca4c92d71ae602ec9c8913b23d6306490c4ff19e0e2c6c6c58d4117324a44716928517be52647f890c5217e100c7408bbd26364bd423a8ceb1efa38047e3837d27be366430b904d1d263e3a5e8d40f1e0e2c6c6c58d4117323ac46bf8d4916f24a448858bd1252238b4a07910b200e3df49df8f070d2a513c9488e2d281e442c8038f7d1e0e2c6c6c58b99170e3c1c58d8b69277e27cc6fc92912216503c8e98d8b1a822e647588d7f25262f747148bb917c24c047e28d75281640947628df11d963a9a5e8cba3218a1f4ca4a8f53250a35e45e8939121da44ec92c91eb183a439aa4ad2912216362c7838b1b1cfe2f8498084472815401e6c592911c5a3c1c58d8d39292a401a5eecc550d2a37d40088ed316d239143eb914717be35e480a93911c1e2f747ef89d7028637eaa07d3bf1e0e2c6c8e98d8b1a822e649488e2d281e4ca45d191491e0e2c6c8e98d8b1a823ac47208f53250a4ca45d193bf281e2e649488e2d031e23c480d892903523db476190fb1c6e49dc97e8f7d17d24ac486290711f8e37d48408475207e4ecc78c5149a2163dbc5c38f7d2562106c297869518aa41fc7cd87d716d2452471b92fd1f8e2ef423a4e41a3a6362c9df940f1e0e2c6c9488e2d258e3df47208c691745390662a8f070a5e362c949869520fe3e6c3eb8b690022452471b8d1b25fa406c98093a51f8e11d49478ec4a58f3c1c58d92c71b15503e7838b1b13e632545d153bf9e0e2c6c6c58b7d277e31a45d153bf96fa362c75892911c5a3c1c58d93bf2216311c7be940f01ea3c1c9488e2d23a6362c5be8b1b277e442c6238f7d0d2a12ec94993090fae00448a38e411da6314c83792131c522ee49808fc5181e3b14642540f9b164a44885939b1e0e2c6c8e18fc51ea6503c9bd4c8588ea3c0a909cd41173235e45ef933108de41c27e2d29122163c1c58d8d8b1a822e646ba930117c234b46799382a77f3c1c0c791d30b2612ec9df901b144a50547e280f5164e3a2c9094fc5a3a64efc783901b1252464c629818f0b2612ec51294151f8a3db40d4927720de3a2c909d2911c5a3df45be92931d8a11d49098f02a0df054483753bf9e0e063c5be91d31d624a4471693bf16fa3ac46c58f07163632149638f52990b3c1c58d8d8b1c7a503c9bd53bf9efa4efc7838d8b16364d2c94791c2a77f3d4c94293bf1e0e2c6c9478c8525263c1c58d8d8b17322f7c9478ec508ea37fc0c78593097632047648ba11d92456467583611f392e86a218e811b7e0f241e88ba10ea64b247cf935f12520f1451289231702469c34f834120ba4532642cc850ea62e829dfd309277e42fc7404ba19d9233ac5d08f9d9f3a3a328acc18f0b2612ec3a98f9f144a50548e252c99bb6375c7e392c922b238925f4cbe917ce401a806ccaf201936263d68ccf03ba441c646cd9f198a323262fce8d1f3b32848e25007977238a283dd28f1d92470c675907b1c4933269488e2d1efa3c1c58d8eb10d16164c22a8d8b2216311ca4a91951c5140268048cc9200d42066bd8d7721013c1649a85fd205240ac45b8f0498c34d5c6308c5f1f393fbe3228feea91f32749fb4c7f9bb2367c63f800b1dd21f3c6e38c8f1672246c990948f220a1fc48fa4fd9985e30b46e18fd91ca63b648564c0d8e3e1a8460650df9b12437a6d0cdd91cd932ee9488e2d1efa315465d4f299a8a3ca277dceff1d35496e6b9925a9e531394794548f8e3e523a978cb9314263ffa808c7d32021391e20d8e46a2ff442c9488e8f22fe4bc2689cba71d5a2c6c7588b930b3a1b0c5f18de517723d4c7478f390976344c9088fa919ba3bec6fa8bdd180241a49ff8da111ca3c0c0a18e75081639e48a884eb1bce40f47038f829ceb522c73a8dcb26563a32689c4bb163616746e48d050b26102c7748c75287e24a479192a49d831b0c6e193cb1d82344a8d7cd41218a2fac5f18d4917462ee43e991d9094250dc86a9069084a234c8d790e29aff35fc7a98d02a87f1674a0a52e3a5c600848cb5263a3b644349d38a7f24c5) (ReplayFast.packedGroup 6 0x3a74805800b1dd24f2c6478dc51cda341486f8caf28ba2e8c63482d31eaa4aea736cf071d621a2c77f8e9b26ae2d8c757800b273e39b46cf8beb17ce2e545e590e3179a3b5498993910482365c1698d7b246a466c5d18ceb1c1e32cc47890289cdb46748c693d89f434ae438c936a995f32bc7d050df80163ba48ce8c4d26162e8c70790df251e3a32706cf071d621a2c77f8e9b26ae2e546058f2b1c4216ec8058b631a36002c8c58f0b1c7e1f3c6478b7d1c1a4ae46e28e6d1b8a302c7958e210b76002c77483ff279639f48ce8c4d03ba4c2c65b8ba31fb630d475c89d1190939b69ec918d2172367c6628c51215a30bc62b8c591cda414485188f11f0946365b18ce90016463471f81dd0f52386475990ac9cfb32848e24e0d97c62e548978bab17522fac69d871927464354a1a8c211a92438c4699068a0174f2c6058f2b20163882716d11b23b54a466ba8a7f19e544be84c912f1dfe1a2c7588ead186a11d2897ce9b23b531366e18a2f2915446e88d8e9aa75f313c62693aea83f323c897941e9a333a3c783511ba2363bfa783cf07163634649488e2d1c1a3df463a8e7c9c1b346470693bf17de37147838b1b1046421c9848dff23a6362c297933327aa3cf471894531c863cd46cc8e0b19163c2c7038b7516ee11d4966508797de4efc6e2820d1c7e33c48e98e31835e4efa68ccd191c624a3c8e14e319e0e2fbc41193bf1b8a38c47d3800b23a63db484393089a334a447168f7d1a32474a794c00d1e51346668c8bef277e3c1c79e8b1b1726362c5c08c351d721f4c23a8f0302a24dea68ccd1917de4efc7e98b631a363c1c58d91d920363c1c58d8b931b162e041048bbca03711d47568ba320364a3c8e14d199a3230d423a4d1997de4efc7838ead1f8e2e8c0c78d1897df3c1c58d8d49252238b48858d3d1b162e645f7928f20f12fbe7be8bef190e2f8c62390d518ea3ffc8348cdd1802239461091f10ed2084c83a91d9286d41e69df907928e2474c7838b1b1b162e64948910b1a7a4a4c76284751d5a483404c939b1c6a4354a008b7d1c123f1c0d78d1f0f9e3b246758e251bb64fea906d2931d8a11d475691c31d924efc83c947123a63c1c675920d0ace1a5407a8e26a0f34a3c948910b1afa3c1c8e9852f1636362c69e92931d8a11d47569079238602649cd8f23013e408c5be8ba31bce50b434a87d7282a471283cd2931d8a11d47648e311d5a474c9df8d8b1e0e2c6c906869501ea41e47138c5508de381c67250799e0e14bc9df9079041a38fc9e6520da3a64efc6f2929122163c1c58d8eef035e4832718d3bf19774f2c7644f23950a3c8a906d2911c5a3df49df93cb072248347188cbaa06b372c81a8c8b1cb13c8e7838b1b1a7a409404c8e7ca77f4efc756847525264a3c7624d13918641e25c0cd412189501e2c984bb1702501a600d2911c5a3df47838b1b2216321c6008cdca77f4a447168f07277e4a3c6898b7d1e462e8c2ce8dc92216311c7be946f261203d48e1939b1b1551be2ce86c328dd37269488e2d1b92470c71e8f7d1e72362a791cf07163632546c54d13a77e4a4c9478ec508ea3ac47838b1b2522344c8e18f23221634f49809291277e4a3c6898f2325be442a980cba3150a4c047a99127054e362c5cc80991c6a431486a9401204a37d43e98e091f8e359c6be8e8d1bc251fc66287e11dd240d41bc900927f63bf2791d1c31e0e2c6c9488e2d18923df463a8e7c9a274efc7839293251e3b1423a92911c5a2c6c6898ba323a63c8c7838b1b277e344c5d18d8b1a822e648e9928f1b3a3ac46f49397292a43147a98df50fa6449c98c8cc51d193c8e8858c490b263df497991d91b323f1a689d3bf25223c1c8e992df221623c477552df9b164a447168f07277e4b7c7be9293251e3b1423a8b1b1a72344a893cf0716364e5c69e8de91a924a447168f7d1f522e4c5f791d90fa639f486a943719ba449c1094dc99e0e34147748929141e37248e985931e45311e7838b1b188e39f279ccf07118616743619291174e4e6c79c910b0b263bac68292ed1c9222ec00893089c7b3c1c58d8e3d1cf94b7e15386c328de50b2980d29122163c1c58d8d3d26024b7a9dfceb10d163c1c58d91d31b162e646a093bf17a23dbc70392c71c523dbc7038bd11e0e2c6c6c58d4117324a44862946b1d6a3c1c58d91d31b162e646a090c5258e2f449df8eb125ea2f7c85f8d311d023d4c96b8d73200d3ad68858d79204a02649bd4e299c522ee48628eb51e0e2c6c6c58d4125220aac96f8c652102442a75aceb5238611d4758868b1e0e2c6c7e292f51ce24c1c96192e302c21d4c7e384031745420697a8e70a5c74b8c995549f9e1e36349bd500781765012963d2911c5a3df45e88f071636362c6a08b99218a31d46988e2917724b1c6c59291177212845e88f07163631d48e1900722163dbc5cc8eb1235e1d4ca4f9081265534c6a35937a9edf2f447838b1b1b1635045cc92911c5a3dbc5d18d31277e474c7b78ba317a23ac47838b1b1b1635045cc8bbb25223b549fe910b292a3d4c86292850fa64dec04c8d4e9a633df48628c750fa64dea7b7cbd1277e3c1c58d91d31b162e647588d7f25223dbc2bf8d3122164abc8e993bf1ede2f442bf8f070d2a14bc58d8d8b1a822e6494890c51bea41fc0088d1b1da63e7c7b9903d2216)) (q (ReplayFast.packedGroup 6 0x3ab45be50d3975e3ee486951059d5a3ac267accf51e0d4a2675692889e07440c7814ba39d5a2e8aa1acfb9175e50d2738ce711a3149365d7924ca59b440c96650d19f722ebc8684e739ce6346268fcead1e0e3ac43458eff19e9507e7838ead1d621a2ca0f8d1f283e304ca388ead1b8e383c758868b250e4e7c8828dc7288a34747748ca69a3f3bfc67a94711b8633ac7078ebf26163ba400593bca88b371ca228fa6a20b3ab47078eb10d16441468f8fbd1df63ab45d18f1d26a63ab46ce8dc7250e323c6eb8f0518b6330c663910728ba2df468e91f91dd22e9c3ef93151c5d4d4e98d8f2b26a6389268fce0f1a3e4e62717ceef21313c163f08d1d1e093c767568dc7191e3c74717800b0f9e2d8c8ce8ee91d5e36849d68f6116fa2e9c703939721313ef66e38c8f1f7a393c6218f1ca20b44149bd8d9d1b8e4a1c7078c8f1f4e002c3e78f0b1dd234748ff919d18fe50ca882ce0f1a3e4e62a0fd4711826507c7568eb10d16371c943939f220a355451f9445277935568828bf728ba4ef2a0fcceb1d91315e6698cd118b547d65c98ffea88b2fdc8b4545d80163ba468e919ca20b441468f8a3f16723a2c7465105a20a28fc59c945ca20b44bc6e393991f7a4ef47568baf1f722e8c5be800b0f9e2d8c7748eaf1a3a4eb45d38eef286a441461a8dd91ec240ac70388b7288a163c73051059d163a32a2ece8b1d193ef69cc8dc70efe47fc774800b27794c568818e0702424c52a19cdd9217a330c62d53999d5a2ebc7dc8dc727322df46ce912f1d621a2c94393371d3a323c7be94331b8e4e646478fbd000e4ef46ce800b0f9e3ba468e945d233a3d846ec865d23ea4412a19cba328663a14a1a5169a33a002a5d3cead1d621a2c8b48ba69c9f36746e3877f23fe393c62b941e9887002c6d08ee91a3a467298ad0291bb63f1aa19d10323b24e5c64a8fc72866343a68fcd1f1b8e323c77493151a3a10cc9078da12339347e00593bc9b4333146d054339bb63664a1991050bf94f2e77993caa7b33ab4758868b22c645a677f8e9a982739ac6094d43a206381c3a9865d1a86343a867cfb9175e31a48b490ce9cd751c473593d91d5a3c1c68f8dc716c633a40d78ded18854f666758ec89cd739ac8568e3f1b8e3e9a735cceb1d912f066ed94329887310c8134f61a0523d846eb8dd9221218d48ce4c4387a2115462190649827304c7078bc11e0e3ab46098e0f1d621a2c0d78eff19ea370c7358ee9001633c25e0cead1d621a2c855939f1dd24fda90ed3291ab248726b3c8cb00e241926a1cd431f8d304e6b38c129abf2f7c5cd8d491abe391a6b3d4711d5a3ac43458d671dfe3a6a6b3cd67178242b471f8fa697832f7c6f68b1b035e483c5e093d917b2355477b4d679ace51325e0cead1e0e06bc6f68b1b1d621a2c907800b07fe4f645fb949928d62e8c7d18bc109761154a0a919ca7b33ab47838b6319d206bc758868b17820f4422a90652166310e46591c4a16733ac98d4c1398263c1c7568eb10d1642cc7ec8eff19e942ce76a94711d5a37cc758868b2166310c6e181af241e4f646758ec8988742ac7748d0522c63bfc74d4c139d5a2df460994711885383600593bc98273ab47838eb10d163bfc67a4c43988642b471f93bca1673ab47838eb10d163bfc67a4c439d5a1b0c6e18b1b1d621a2c0d78f33241e002c7748eff29163a6c5d191db272e49966348d0e9fb33ab4758868b1fb2499474e4ec1a1564e7c7748d04a2c73ab48818eb10d163a748b192b8a7b3002c3e78ee9291d2ebe7568bae9f733ee4756cead220730d423a4d1f835e347a9e5cdd91e0b1f3c6e38e551e3a3c129e7cc5507224f3c68a501399ee2ea49d353938a324e4a97bd2f717633b64856539389424baa5d5c61925d54ebe7f794349c6736f416b8e33275e147c75990fea50f4c743e78fa698b7314462d9100a5ff17ac4e291569f7b3c2c73c8fbc975329fc9754ff78c8a3fda87eccc321f9395e72b8d18975f2ebc758868a975f2ebc77f8e9a975f2ebc5bc8ba925fd3ee67dc8ca9250d414e4138d8d91524baa75bcd191a7629fc5e18bb91b1a3ada84cd1db21322c6c8298bab286a4e6c97f811527252e9e8ed8d0f221a442c5d392e91d8d2eae5d58bb125fd5116a228507202537063d48e951b821e746d38fb4a017075c91a4f0f9eda42aa6c6cd8d1e1d302e6058f2b1c42402c0058e3f279624b42a9910327b212ec7608c4321654f66805800b2796440c6058f2b1c4238fc758868b1e0e154c49684bb216611549ec53cb9e0e402c00593cb18163cac7108c131c1a464c5f58b9d1b8a002c7748c8f1fae4eb465790de973b2e7465091c4973b46748c6902697d73ac43458eff1d364ae47068e9d17d62e746048cad1a3234ec805800b1dd24f2c6058f2b1c42323c758868b1b86394c86f8caf23fe4e643bf8c7f1ce22e8c6758d6f272e129c7d092ba995b4e7c6bc9390a15b30b48564d9f9b3e38fc3e78cad195e3144856cc2f2159464e7838e3f13de002c8c9918f1dd246247b687cf191e3ac43458b7d28060e4468a907d2556313c1ea861d1bf642b48668c57233a46349ec8d9d1b861dfc8fe9105193a403430b904d19263bd28c6c5bb1b7646327d0c3fd20c53836758868b1dfe3a6c9ab8e0d1f4238346048eb10d163bfc74d9357172a302c7958e210b76) (q (ReplayFast.packedGroup 6 0x1a2c77f8cf4a73f4414345939f1d824414a38868b205651c476a8593163644143458eff177238b467a8a0f1a0a50c477489291bd23df488d8e7f16362e646828e791dd21f7c6e68dd9167240a48ee837d1f8e4a3ca0091c29cff4a3c746502ba08a2df29cfcb1b28e24414345939f163651c48158ed5163644143458eff177238b467a9431174637d47be910d223639fc53f8c64a05735245be5379941e164c9bc4dd79bae2c6c6178c2d220a51c46bf917f25821f847748e4922021f7c008902b258239240088c2d185e1f848808ed9054e1b0c4618b1b18923bac854930916fa381c3a98df71bfe3ff45d1502ba05637545be8b9b180e3e9420d8e471f8e356c6b48e7b1dde48447a98be11a9604f471692171a1e2f0c6d78dff18d940ae9608e4900223ba43ef8c2d185e1f8488090f9054e2c6c9878b7d177240ac58d92c11dd21f7c6e591050d1626ac77d8bb6a0573bbc7168c9d1a1e4d2c94790349baf33ac7644e7b9b9626ac73d4dd5a582392400882a7261d40d66e58e8d2386376481490350fe237525dbd28f1d1a3764814856723864d2c5db8f44a2ff44143458eff19e932566758ec8a72f4e5c64a8d0ea3b72ee436191db163644143458ed51a7237d48bf8d0f2572522c8ca84bb08161154a1f4c05a20a1a2c77f8cf4a5672c6c5078d051dd224a42c987df26f22e8c3e986c3081612ec8a887e1193a1f7c6e68bf717823f1c9598c051d9238948838dd7198240aaa4fcb1b220a1a2c9cf949f163644146bf8bb91c5a2f848d78b1b1c5a2ee4882868b1daa2efc3618dcb09762fdc2ce89ab29161f842058e7909d64a3c883835f287e410422a85671ce2495c8e14bbf974637d43e98f7d223647548ec51af96fa2e6c7238bad1a96356c7be813d242e446c53f910ca3b32e64862549fa20a1a2c77f8cf4a08b164c6e68eff177233d45078d051dd224a43ef9379208a2c6c5d185f719523514439934b1dd6381c1be949ea08b3f1c0b09044a6f337343a989ab26f1500615594009bd32e8c6e68de9172647648d78fc7177e0584827539fa1563a749cf933718763ba47be8dcb0d86522c5d68df49a932e6c6a4910528e235fc5dc8e2d17c22eb47be911b23aa44346968d75252229fc87990f118ca4e9492c91e91ac92eb65cd8e831a1e35d434c93c89beb34e45c991af1a1d477e6ec8cc523ba477c7e38df5195235145cc90c4a8631b0c6e589ab29161f8473c9431217230363618dcb291639e427589ab0fc250c4205859d09760d7ca1f904108aa159c73892571a6551c6882868b28e23bfc9449281181a2eb488d92e9291e39ac67a548f9c1a4ef4774948f0f9d51c6a388ceb1d9133a66749024a8e351c46e3941f1826510c5f390bf17f62ff439e8ba31fd235e285fcbe71826507ca218e0f225e371c6f690bf17ce304ca0f94431c1e44bc882868b1fd22e9c9e5948d201650d432e9330a17f2e8c85f8e551b8e323c84c8da123f14266882868b1dfe3a6c5d18ba721324dec7d393cf0016462c6c84e5597be3c1c72a800b0f9e2d8c7578f611c0e3d745d3837d02c24dec7e392cd0982297c2b09435201e35ac7af50bf9b8e323c5be8f071b423952674cb9b19d135e689791050d164a1c5d38d79179637b485f948d269250d46f58d3d170e2f545cc90e71a163534715924307fe39527aed397204b5234a1a4da19b424a3c74653cb9af244143458b7d291a4f2c80594351c0e159c69e8eff204a3d746998e9b01324baa5f3cc13283e510c70791050d16371c9438e9d1efa2f9c5c6941f225e44143458c131b8e4a1c74e8f7d28864cdc8168bfb17fa440c9c58d431a31440e6e392871be62df488187531a3140b66fc941f182640b4a214b8d97461cf477f8e9b171a2e5c1698fff178e4bac7638fa70e32209c885800b0f9e2d8c9bd8eaf06fa3d825c6d1050d16371c6478b7d1f6639546d0928f1d194e2e882868b17ce2e5c77f8e9b271633a4a1a8b8d17563c6c7b54bab975641a268cd1050d1642fca218e0f1a31402e85f8d18a05b40b489d87b0a88744bca21900b1ab23fa477b8ba6a0172e8ca4c943517be402a674c41b170d510e6ac912f288633a45d1921d97be4874805943499d335647f48ef7174d4f2e65093ca9fd3371c8fc83ab0ea6002c5b18d1b1fd1510e882868b1b8e323c5be8bdf28863bdc5d391f900162d8c6d08ce91d5e3a347398e71246a3a2c6f588cb1f6a3acc8328da71b1e08ac8bc4ef79af251326acd12f220a1a2c6e392871d3a3df45f39235202a356477b902703ae50d277bd12f220a1a2c6e392871d3a3df45f390151ab248d477b91050d16371c9438e9d1efa2f9c80a8d79174e35b464787531ce634649078d9f0da23a2c7464ef797463bdc5cb939505a63fb277bcbe7202a35b46e38c8f220a1a2c5be8e73241e36849478e8ca04f2e4ca3590c49fdb50d45c68fec9a33371c739920f00161f3c5b18eaf1ec142669cb8a85213138b67568e2ca2373ab488d909298c32ebc63051af9d5a46bc68c51959a323ab48ca4f079e0e3ab48134ca99d5a32a477b8eb10d163bfc74d8d8b25a23a3c7be8c9728463aa2777cead1ddd38ae7568e2b19523eaa7d9cfb31a31398661a8e60987734647568c3aa8073ab4a014bb99d5a2ee468c5103a20632a46ae5243a486346292ccbaf24b13f1e8818fc696fb) (ReplayFast.packedGroup 6 0x42e49608ded28e235fc69c910d23d64b0458d90b91c5a44143458eff1d3634e48868ded28e235fc9408f7d1d3a424c7838b1b1a822e645f285931b9a44143458eff1d3635cc5e583c918325264a358bff17463e8c87387531a9a39bc798929ea5034b0485c8be51ae6486405d92d6a3d747ac7be8e9d21263c1c58d8d4117324a04675932b07a24fe43f291c321665264a358ebf17463e8ca0351eba5822f946b9921901764b5aa03c35f11e2501a60ccd73227744ec9c88c1923d54fe65f28d7317964fe490b90d5017604f460d8f8721c643bc5fc91f29efb35cc7be8b9317224e4460c8bf9227647aa886cd731a1e44345cc8f7d09424f2269ccbe51ae632c469c80bb1efa485c53f9092a17351c45dc52c1a20a51c49608e571ea6347c85c8e170d162f849839221220a395c7a98dcb193a385c5f091050d163bfc74d9393268e4a8c9758a39172a41a264ecc9d1f19488677f8e9b1ce236f464e8f8d27264d1c91092a325d604f40968b9526c249fc6108d569db33d9448d8ee91c923b64494801126b9327670b9307220a1a2c77f8e711d360b5c8098ba71eca246c7748e491db224a4008935ca58342e49608c9d28e2522c6758ec8a58342e470b9471220a1a2c5be92c1258a31545dc93071ce236f472c52c5a58a33ac76452c1a20a1a2c77f8cf4a9172ee4a4582a71b9630bc61686c325821f842058ee9220224a479791050d163bfc74d8e17260e39c41e484552702419466c8ec9251e3cac9ef91c31c4204b476d8be116fe41cc90f548b977230b46178dcb1c5a522c3f091011dd224a42058f2f0d86385c882868b24c6283c2c99381260e39c2931cb1b1c2e498a9c0c3c920ca27d49c05263a20a1a2c77f8e9b1c5a2eb4931548b8d862c6c682948b272e2e8a64ed1050d163bfc67a52c59636385c88294710d162ee496289ab1dfe38b464e8e9b0fc234146fa52c59c2e51c48828bb9260e2df46178c2d0d164b143f09101258a102c7978e790fc2372c58d8e71079211546b391071de6477a97bcdf525ee34126facdf524c7498c7be50b9a172347c997932118ca342451f91c49a1344143458eff1d36372ca388e571ea634245d3891b275a3ba47248ed9125200449ae4c6599d63b22990d32f220a51c485c8e571ea6347c7648ceb264228fc8e25321a20a1a2c77f8e9b264239c4632928f20412ea64cd8ba8a6bb4d7494190a49a1334246258be11aea33dc9d38cf325d64dac9cd8d01224a1a9a9e2c37d278940865be8d09174e246c9d687e11c924c74008902128ae470a684ccf717514cbe9978ceb1d914cbe85c932f1a3d3e3689791050d163df474e8f8d1a114cbe897910528e2395c7a9868b265e31844d58ba31d0a3bfc74d4c61a25e441472b8f530d163bfc74d8c61232a3a145cb8ba3145a04d478191c5251e172446591c30ace33f497f81eea65f51c49978a3f23894cbe89791050d163bfc9908e9b23292e5e5cb8be1265e4bac74184a11fee50d2742cc6105a63a145cb932f286a376674192eaa6432df46e58d9d26421f842058ee91e5e1f7c6ec9107119637047d64dd9a63a37646628e9518b6373c8845195a20a395c7a9868b18c239c48ca8f3f25d536665e081611b324ea400350b9a172375c6968b1b185e30b4a388bfd208a4b043f091011dde4b047248011054e4c3a777ceef16fa30b461792c10fc2440477489290fbe4de446182a71c9200445ed8b1b173644146bf8bb91c5a2f846a5813d1a4e4a3c8e14eef97463bbc63492c11cf21f8477591751a56164c1be92f319164e748844c699c5a2df46348d0ea08b44143458eff19e942e66758ec89a4f4d2c693940497fb2ff47078b1b185e30b4882868b21724b143f09101208a383c5fe94151daa4b1477487df163647545e08fc71a8a32a45cc90c4a3ab44143458eff1d3638b45dc8df51efa47548ec9092a08b2df48228b9b220a35fc3458fa91ea62f846a5813d1dfe38b474d8bad1efa424c8868a7f28153eb67d69108a82b4b1477487df125230b461787e122024de4882868b1dfe3a6c7168bb90b3a30b461792c50fc2440425d8e49002239e4275840b17ee441ca0a835f23b611548208f7d1ce22de4703865d21263adc6324b7996362de48869129261e3df285cd1050d163bfc67a4d2d9a5a42e46eb8e0f28e245fc87c8c2d185e42e48bf92c10fc2440460287531dd5301685c88c322fe0a9c9608e4900222f6c6028b7d1dd21f7c6eb8b1b220a51c43458eff17723a6c6998dcb1c1e2c6c6ec90291cf6381c7e38f29263643f47124d339a664c6c9a5927d27ba3d1287ccb1b180a3bbc5be8c2d185e4b043f091011dd224a42058f2f054e44143458eff17723a6c87c934b24ae3d149a18e70a1f33ba43ef87e121f24a3c81a4d2d99d64c6a602d2c11c9200446168c2f0fc24404153930ea17342e4a388dd7180a34b45be8c2d185e383c96287e12202388c58d91050d1641146a450b999d64c6a696cc2d185e383c96287e122023ba43ef8e79163644143458ed51a5a3bcc5dc8c0d217134b65d18d2d17823f1c6a2840319522e648624d2d97722f84882868b1dfe38b48ef8e9b1bea3a347be91d5221a424c5cc8d2d25224e0a6ebd4711bae325494492811c4644143458eff19ea4acca4f4c95992a30bc6169471273e527c7608d050fc24acc8804ec1a20a)))) (q (q (ReplayFast.packedGroup 6 0x32ec676912f18963e345f18b7d28e22e9c9ec9163263a50d43f09345189a4a9263acba318ea470a62bcc5720f545a69de947122822e8c5fb8e15225e470c8b48ee91b8630b4617949d0fc244040d78cf0a2d33e345f18a2d22d22ebc7dc8a1325e24eba8b4cced174d4ef6a38914117462fdc9de8ee980163ba4626916899db2bdc6768cbb1b86323c6ce8bf7238a28bc0e38c4d0fc2102c7748e79227a3a64494837918b6320c669900519b6336466f92ff2405470e65d928f2385461ea388d851636461c5d188dd222e1f4c7fc8bd9170234147998bb097032c6c7168b811a1d383670694711b0a2fdc89793f723f22e9c6be920f1746445c253943511ba418497790191c2652246e192872806483c5d18b7d1f4e0e4400583ff22d23db4774907d1b4e3b2419a8cc7232e333aa44d489166a4cec76453f79c1a3e349fb8ee900164ef29fbd3f7174651c446e912f220a1a2c77f8e9b1c1a370c6c2928f1d9247149858cb7196a414c5178f2b1b864a1c5be8c8f1b3a51c4882868b277a1f3c80891971c4244246118cc718a2377c87f8fc718b214846908e8d203140463e78b7d191e51c4882868b20220ffca3891050d1616ec8c68fdb1ce2095c6b88e61003a4182808d109198e31446ef90ff1f8e31642908d211d1a4182829d1c320a624cc38e901128694cee99d8f2aa9134a3c8e1520f96fa370c6ce877f0afe483c626948922d2328a63acbe320a624cca1a8c751b1a47d28cbc3ff220a1a2c77f8e9b28e216ec8c691971fb639c47058ead1815382e70589d104ae4bac7818e610402007414c886924094fde5fb93bd00163ba462691689c1b51c46c28b1b1c1a3ba49fb949d1a0a383c5d187d3222e3fe45ec90c51a8238b4687520f98aa323c3f08ee91cf239240058011241e4c347ee90bd14663c828fccdc323f2246c0058b631c7e3db468d935c98b7314462d90ff19a23dd44f09244a2c73e346258b7d174e2eec8b150539266414c7f74bbb97764e8c9754e8d9ae239c2650cca1251e3a326d3d1050d163bfc74d8c8f1b863674a3887cf07fe45a462d8a2f1b4e3d949218ba71ae22d2c25383fd20c6354469d903125d5328665091c4a30f30bc616949d0fc244040d79186a8e351c49c98e17258235cc5f2921901764b5aa38d47117714e4e9c98ceb1d914e4e9c9912f220a1a2c77f8e9b28e2366472b8f532582496c96a93b6a4b744bc88292c128e2395c7a9925b272644bc882868b1dfe3a6c96094711b32395c7a98d731bda35fc5cd8ba9174e37347838df91f9235cca264f0797463c1c90e9329219e4c6c7078d471a8a35841978fc726f605846ed8bc1000e17f475290c3008641244ca93911812389292dd25b28694b5696a8dd919d22e9c1d58b909bb3496ca1a52d597461cf490e53b79ae644bc7c693b725aa50d29dbcf8d276e37625d4cba919ee353a9c9d12f220a1a2c77f8e9b258251c46cc8e571ea64e4c7c6922b216644143458eff1d3632c45d38bcb29322e8c5be93891a2a02ec96b53899ae651325e5cceb1d9142ce92d9434a45744bc960910528e2395c7a9922b21663664960910528e2395c7a9868b1dfe3a6c6588ba716fa2f946b98bcb1bda35fc6e68f07271237bc70792d7017650149bd837d22762e14876522ba4b650d268ace0f1b9a0eac2bf8c5517ca35cca028d15002248ac68d8eaf278943b6a02937b26362fd4876924d22ee35a460b90291c4a30fc2fe513b97ca35cc96b80bb22764862658cbe51ae632c45d480bb242d4e4e6b992d527264b64a1a4d999b323d849608b1b1e5a52645d1869527fa42e46e687531abe383c8d38f9f207242b46db93589abf357c58d50b9a5822c6c7969499174644bc9fe8ce9173642e45f2910528e235fc6a58c0728d63d846f2868b1dfe3a6c7168d732572343c297934b25622fec6a18ecd1c1e2c6ca4c8ba30d2a31542bf922b1f3640ec1af91c49d9b04f490b8bc31d9936666758ec8a563357c58d4f2da1663d84796882327fa4b0485c8be5163637b46e693891e0e383c95887791b323f1a796cb1b1c5a4b049fe8f2d225e3d749324f2da58242e46b98fc928992e466e68b912562383c7e38bc11a1a3cb27b0d0b916364ff45cd8f6116364b049fe8b9b272e37349ab949928d62e8c3a9818f234e3ecc8278d4721894d5e882868b1dfe3a6c9608b1b21724edc9fe90cf21724b046b98fc928993d868598c07258235cc88294711afe4e427d9d1050d161de47d951a7a9322e8c3a98dcd125206a41e291a71abe383c7b053b797764edc9ab5397a25e2c6c71692c121722f949fe8b9b1ae64e5c80a946b19d243146a08d0ea02b3f2480a50cf9c46433a9fed3fd1a722df496090b9163637b493c88231a2650b45d18f0729324bd48558f6d1856460c9bd52799a7244143458eff1d362c6c71692c1217235cca388d7f24f234e4882868b1dfe3a6c58d92c121722f946b98cb119ee3bdc6858dfd1db62f7c7728d369a1702ec90b8a7f1a163b1c8dc8b7d27ca48aa8dccba30e7a388c8dc90d2a4f34ae46879279173235048a993f90fca3c3c5be928f27ca470a787cba3293244ea8a9cbe51ae6486405d92d6a7fb33ac764542d96fa30bc616942d0ea61f5c9fe91529a27208c5be8c55220a1a2c9838e711a264bd478753e58ace4f9269cd1050d163bfc74d8b1b1c5a) (ReplayFast.packedGroup 4 0x404c76c8ba697c351c47328be100424cec7644be197ea2f8498d94711aee2f247114f67854e441434593071ce236f40db8f67240214bc5d8531b854e51c47328b7d0d86230c62a931b00424cec764531ba20a1a2c9838e711b7a3d9a5fad47117ea3e349b38e6500424cec98d4bf5a8e22f846bb8bf51c5a51c4732802126764c6a716cbc91c452fd65fa94711cca37cc010933b1d9137ce58d8df3220a1a2c9838eff1ce238b474d92f697eb51c47328c2d1f1a4d9c010933b1d914d9ea3891050d164d9c77f8e9a9c4751c47118bf52636360c8684c2da8e23994617802126763b22617c6c30b3a30bc6168be128e23854882868b23024c1c6f88e711b7a3d3c3f0840b1c924404797914f09761154832943f22a242c467188db247932866508d1f177238348b493bd28e245045d18dc3191e367470a8fd9223e32ec8e28c4d18ae1f82706cb7d1c1a461c8978e1728e23614882868b238635c462a8dc30efe51542bf877f220a1a2c6e1911f1d3a3154a388d8517ee35f404f9061202e383c70991ff0fc2102c7248f2f00224a347ee8e33145e0cd4738915710d215147305455974e51542198f589ae32e8c46e871d20c235c46be8e71174e246c933512f9c1a461c7c6912f220a1a2c77f8e9b18ea44143458eff1d3638348c394711c2a)) (q (ReplayFast.packedGroup 2 0x3e3468f8ca118aa3d9a5becb7d185e45045d14f8d994251c47c68ca126ce51c45f08df322822e8c68f8c2f19413e3699d8ec8a6cf4d9c7c64df39a3e32846168df297c332845f091050d163bfc67a533b804206fc99d4be197c22fd4a388e65260e008499d8ec8a60f441434593071ce23bfc6de82d71d36) (q (ReplayFast.packedGroup 1 0x35eca26528f994251c41b0928f18bd3286a388ca117c24cec7644be197c2347c7c6930719412f86a388ca117c24cec7644be19a3e2f84650947116fa) (ReplayFast.packedGroup 0 0x94794711942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180011000000000050440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180011000000000050440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,102,106,112,114,156,160,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b56,b57,b78,b80,b87,b88,b93,b117,b120,b121]) rfl
