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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440477)) (leaf 52229017165851)) (.fork (leaf 4489697) (leaf 70925010329681))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4465183)) (leaf 4358453)) (.fork (leaf 56482521) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 58219437)) (leaf 4588001)) (.fork (leaf 50601672770) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140204577906811)) (leaf 4506089)) (.fork (leaf 123710025162959) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 46574649350)) (leaf 53331750412361)) (.fork (leaf 100617059377319) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4260113)) (leaf 136903762026697)) (.fork (leaf 4555177) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 121510330736797)) (leaf 66526426882133)) (.fork (leaf 31339638497305) (leaf 84122371432583))) (.fork (.fork (leaf 136901614280873) (leaf 58384727)) (.fork (leaf 68726792233005) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1257824460501553204927940493436)) (leaf 40669405231)) (.fork (leaf 92918464454791) (leaf 4358465))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 118207768879239)) (leaf 140204444672231)) (.fork (leaf 99517816021045) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4407755)) (leaf 53330676293649)) (.fork (leaf 45636067449) (leaf 139104127590573))) (.fork (.fork (leaf 4571585) (leaf 43488321625)) (.fork (leaf 72019286728707) (leaf 4391297))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 92919001325703)) (leaf 4342049)) (.fork (leaf 1134023806189555049689116655690) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 657)) (leaf 4325655)) (.fork (leaf 1163737994057491022556762914902) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 124806046703747)) (leaf 56892171)) (.fork (leaf 4588027) (leaf 54319569))) (.fork (.fork (leaf 4227361) (leaf 26941189365777)) (.fork (leaf 127008023044231) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 56154801)) (leaf 98)) (.fork (leaf 4276503) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 54843921)) (leaf 70926889394241)) (.fork (leaf 16079734143533146123) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 136904835915945)) (leaf 47833655336967)) (.fork (leaf 4571549) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 58384741) (leaf 96218744414255)) (.fork (leaf 56531679) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4342039)) (leaf 693292364427837485998026178568)) (.fork (leaf 647) (leaf 54483429))) (.fork (.fork (.fork (leaf 4325659) (leaf 105015105872015)) (leaf 792339655980340863884071403552)) (.fork (leaf 55204413) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 56302275)) (leaf 111610833232003)) (.fork (leaf 120406926319643) (leaf 4587991))) (.fork (.fork (leaf 53017886822) (leaf 4424117)) (.fork (leaf 135805189939383) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1138976170440675999679115264076)) (leaf 105015105675311)) (.fork (leaf 4473321) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 58384681) (leaf 57432909)) (leaf 25839664226311)) (.fork (leaf 4424129) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1049843277800703140339202981928)) (leaf 673482905652376172523805573128)) (.fork (leaf 127007083520135) (leaf 4260119))) (.fork (.fork (leaf 40132468775) (leaf 52228882915351)) (.fork (leaf 615) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 16084304263614980227)) (leaf 136904835801289)) (.fork (leaf 1247920940039705221736103870584) (leaf 39192829977))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 138003542139035)) (leaf 35736342700049)) (.fork (leaf 4555253) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 643)) (leaf 250)) (.fork (leaf 437334549187) (leaf 54628696190))) (.fork (.fork (leaf 130307497500845) (leaf 475322802985)) (.fork (leaf 53778831) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 66526963769429)) (leaf 54876693)) (.fork (leaf 58384665) (leaf 471966950177))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 464584073995)) (leaf 4424093)) (.fork (leaf 58399683) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 70927023808609)) (leaf 58384685)) (.fork (leaf 53332689936415) (leaf 4522489))) (.fork (.fork (leaf 55530505183301) (leaf 54335955)) (.fork (leaf 123709622493385) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 58384671)) (leaf 846815667870933741150711365654)) (.fork (leaf 96214716899367) (leaf 4227345))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 732911281978543932467369508872)) (leaf 139104127393965)) (.fork (leaf 4555201) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 86322064891931)) (leaf 55958169)) (.fork (leaf 99509359501333) (leaf 4334095))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 18144022437911)) (.fork (leaf 5014110) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(endC h 11 true (by decide)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 55630449)) (leaf 35736342749201)) (.fork (leaf 141304224751841) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4227393) (leaf 437468783299)) (leaf 846815668756404478836625424406)) (.fork (leaf 83022322917507) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 46734412161093)) (leaf 4456879)) (.fork (leaf 136905775308983) (leaf 4456929))) (.fork (.fork (leaf 4506083) (leaf 4522419)) (.fork (leaf 1119166712108040132263515553860) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 469148033815)) (leaf 53332555767885)) (.fork (leaf 127008828317795) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 473711993635)) (leaf 41877512257)) (.fork (leaf 101715094462601) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 693292363247137775041065943048)) (leaf 42336097181701)) (.fork (leaf 128108608643271) (leaf 96210421866511))) (.fork (.fork (leaf 4325683) (leaf 1010224360840251973481186525208)) (.fork (leaf 4456887) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 140204444672215)) (leaf 134705812644067)) (.fork (leaf 453979579121) (leaf 56711925))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 130304812884013)) (leaf 136901614280857)) (.fork (leaf 112711552868493) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 139104664461493)) (leaf 629)) (.fork (leaf 141304358969569) (leaf 136904298930389))) (.fork (.fork (leaf 95111044505613) (leaf 44535120453701)) (.fork (leaf 4424161) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 454113813233)) (leaf 639)) (.fork (leaf 57662313) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 136904835899561)) (leaf 72018749874179)) (.fork (leaf 57039645) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 69823216607263)) (leaf 861672762837928402911926845468)) (.fork (leaf 4325697) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 42682916941) (leaf 121510062301381)) (.fork (leaf 105015105904807) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 107212249784323)) (leaf 56171187)) (.fork (leaf 106115691372719) (leaf 4243789))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1129071441495734758279226654792)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4243781)) (leaf 114912858317001)) (.fork (leaf 1005271995260933923337441165334) (leaf 55417431))) (.fork (.fork (leaf 57056031) (leaf 48185458718)) (.fork (leaf 822053845287203943693542785036) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 2163392811492445440261135065858036871672676356)) (leaf 45631544647683)) (.fork (leaf 140204578660475) (leaf 466194883345))) (.fork (.fork (.fork (leaf 53926305) (leaf 4489665)) (leaf 141304224751809)) (.fork (leaf 807196751205662006868798095366) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4440525)) (leaf 4555235)) (.fork (leaf 4506031) (leaf 43354087511))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 693292364427729395758477246472)) (.fork (leaf 57645927) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4243717)) (leaf 464718308107)) (.fork (leaf 732911281978543932467369525284) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4538837) (leaf 4506057)) (leaf 91819355463811)) (.fork (leaf 4473335) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140204578889967)) (leaf 114912724066449)) (.fork (leaf 14844279480323) (leaf 451160662759))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4555257)) (leaf 673482905652448238364382052360)) (.fork (leaf 68727329169461) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4227369)) (leaf 58006419)) (.fork (leaf 4334095) (leaf 4571545))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1188490447982663666200514658400)) (leaf 1129071441495734758279361364040)) (.fork (leaf 140204713140347) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 57219891)) (leaf 85214231765019)) (.fork (leaf 123709890896077) (leaf 53328528777233))) (.fork (.fork (leaf 44535523156041) (leaf 4325717)) (.fork (leaf 1010224360840251973481320841240) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53286355050)) (leaf 965653078595662189055595044870)) (.fork (leaf 469013799703) (leaf 58384695))) (.fork (.fork (.fork (leaf 56679153) (leaf 633)) (leaf 74225826193411)) (.fork (leaf 101716972740661) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 1109271653573455062323789299776)) (leaf 822024830477183337389646970892)) (.fork (leaf 1143928535577249675705230868558) (leaf 4342033))) (.fork (.fork (leaf 49796268086) (leaf 136905641074869)) (.fork (leaf 940910596906454227163330347068) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53328528744465)) (leaf 4325749)) (.fork (leaf 99515801968661) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 926053502972490749277473914966)) (leaf 4506085)) (.fork (leaf 4358505) (leaf 1005271996146404661023355322390)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4268551)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023825015) (leaf 125906229502117))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 698225385127853240133640929290)) (.fork (leaf 4407703) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 443375084243)) (leaf 4440531)) (.fork (leaf 51407077454) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 836910939368709853920291733522)) (leaf 119309428007063)) (.fork (leaf 136901614297269) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 649)) (leaf 454248047345)) (.fork (leaf 4374789) (leaf 4391245))) (.fork (.fork (leaf 4571561) (leaf 4325657)) (.fork (leaf 80814775779332) (leaf 4211039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 43435608825863)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4587981) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4456857) (leaf 70926889590881)) (leaf 732911280207620468745741565960)) (.fork (leaf 138003407855771) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4366867)) (leaf 134705544077493)) (.fork (leaf 29138736029701) (leaf 120406925860891))) (.fork (.fork (leaf 55614063) (leaf 4473223)) (.fork (leaf 58186665) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 1267728283084220674327277469824)) (leaf 57730333810761)) (.fork (leaf 461496689413) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 119311441666201)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 72018481422339)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53823291506) (leaf 4342085))) (.fork (.fork (leaf 138003407790235) (leaf 1109271653573446052925511303232)) (.fork (leaf 139103053652125) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 461630923525)) (leaf 120407194820635)) (.fork (leaf 58384725) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 43756789853) (leaf 56924943)) (leaf 57269049)) (.fork (leaf 1059748007188411278803332268172) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4456841)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4227405) (leaf 55810695))) (.fork (.fork (leaf 56548065) (leaf 4522493)) (.fork (leaf 4506061) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 57730333745221)) (leaf 1247920940039705215139034103928)) (.fork (leaf 1252872095844639916863203786938) (leaf 4555265))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 47380054034)) (leaf 96218475782191)) (.fork (leaf 53332287348809) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 15971647750865510403)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53008689) (leaf 58384765))) (.fork (.fork (leaf 450892194535) (leaf 96218610196615)) (.fork (leaf 1129071441495703231432567619656) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4440571)) (leaf 4587989)) (.fork (leaf 4473239) (leaf 133))) (.fork (.fork (.fork (leaf 4407727) (leaf 127005338427527)) (leaf 125909315919971)) (.fork (leaf 4473315) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 812149115899509319876720754696)) (leaf 653)) (.fork (leaf 4432411) (leaf 57252663))) (.fork (.fork (leaf 4440533) (leaf 117110136316053)) (.fork (leaf 4407759) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 970595771292620742025836265480)) (leaf 57088803)) (.fork (leaf 4227437) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 54696447) (leaf 66528305913909)) (leaf 4473301)) (.fork (leaf 56908557) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 55040553)) (leaf 123709622509769)) (.fork (leaf 58022805) (leaf 58384657))) (.fork (.fork (leaf 55220799) (leaf 99513654550581)) (.fork (leaf 24740152582149) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 128107668906181)) (leaf 136904298930377)) (.fork (leaf 137997233119323) (leaf 442032743119))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 585)) (leaf 110510650499207)) (.fork (leaf 665) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 119311441272983)) (leaf 4456953)) (.fork (leaf 631) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 107211712913411) (leaf 123709890961617)) (.fork (leaf 1183547452611514839355532492894) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 76424849481731)) (leaf 55253571)) (.fork (leaf 4571573) (leaf 4276579))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1158785629363652716749034913876)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4211023) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4563499)) (leaf 110512261111943)) (.fork (leaf 4407767) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 4292987) (leaf 4522391)) (.fork (leaf 114912858284177) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 625)) (leaf 114912455172233)) (.fork (leaf 99509896388629) (leaf 4407751))) (.fork (.fork (.fork (leaf 54352341) (leaf 106115288703129)) (leaf 4309293)) (.fork (leaf 48934106505241) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53331750412305)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 56335047))) (.fork (.fork (leaf 140202833862871) (leaf 66526963769417)) (.fork (leaf 135804250415255) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1218209169838954549289179250796)) (leaf 443509318355)) (.fork (leaf 444985893593) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 42145980485) (leaf 87421711769627)) (leaf 67626341195803)) (.fork (leaf 4424105) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4440501)) (leaf 4399639)) (.fork (leaf 25840603750407) (leaf 41743278143))) (.fork (.fork (leaf 57729796874309) (leaf 55024167)) (.fork (leaf 141304358772929) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53331750395921)) (leaf 46843117578)) (.fork (leaf 70926889607261) (leaf 4243813))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4456849)) (leaf 119311441764553)) (.fork (leaf 635) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 57629541)) (leaf 452368769771)) (.fork (leaf 76425118900227) (leaf 29140078338053))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4211015)) (.fork (leaf 68725718556749) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 57072417)) (leaf 4587977)) (.fork (leaf 54663675) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4506029) (leaf 18144022454287)) (leaf 123709890928845)) (.fork (leaf 1188499817268455153417153937504) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53332287348821)) (leaf 4276521)) (.fork (leaf 99516339658901) (leaf 4424081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 841863304062557166928214392852)) (leaf 56351433)) (.fork (leaf 437603017411) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4538849)) (leaf 136905775440087)) (.fork (leaf 58203051) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1105924)) (leaf 89620063739907)) (.fork (leaf 841863304062539150880236142612) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53025075)) (leaf 140204578889919)) (.fork (leaf 128106594902153) (leaf 53188935))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 172)) (.fork (leaf 812149115899509316028228730888) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 127007486189767)) (leaf 139103322218701)) (.fork (leaf 53205321) (leaf 4374825))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 455321920243)) (leaf 473980461859)) (.fork (leaf 583) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56875785)) (leaf 130306960629957)) (.fork (leaf 443643552467) (leaf 463107498759))) (.fork (.fork (leaf 4391269) (leaf 827006209390692394298373619726)) (.fork (leaf 134705007239381) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 53221707)) (leaf 1138976170883411369896697167948)) (.fork (leaf 464852542219) (leaf 55990941))) (.fork (.fork (.fork (leaf 476933612333) (leaf 30239724199943)) (leaf 1119161876109595754168954421316)) (.fork (leaf 85214231748619) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 58039191)) (leaf 30238650343447)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456911))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4456919)) (.fork (leaf 54494462076) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 35738356146207)) (leaf 95111849811981)) (.fork (leaf 1119166711812874212685653246020) (leaf 4440451))) (.fork (.fork (.fork (leaf 42817151055) (leaf 137997098901595)) (leaf 85218258313243)) (.fork (leaf 458543538941) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4571575)) (leaf 131407277777123)) (.fork (leaf 57105189) (leaf 64328208916533))) (.fork (.fork (leaf 122) (leaf 141304358985919)) (.fork (leaf 4309265) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 114912724066501)) (leaf 4407783)) (.fork (leaf 55528894341157) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53332287348761)) (leaf 54680061)) (.fork (leaf 101716973494325) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 106115557138605)) (leaf 53942691)) (.fork (leaf 464449839883) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 5021748)) (.fork (leaf 99517413531813) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 67626072694811)) (leaf 66526426865737)) (.fork (leaf 1010214688548219814063071363096) (leaf 53401953))) (.fork (.fork (.fork (leaf 4489723) (leaf 99517815234611)) (leaf 1084509830362490931463398277174)) (.fork (leaf 48856629288) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 58384737)) (leaf 140200686117039)) (.fork (leaf 66527500738601) (leaf 51272843340))) (.fork (.fork (leaf 4325685) (leaf 56859399)) (.fork (leaf 767577834835439090877182820374) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4424089)) (leaf 4440557)) (.fork (leaf 1049843277800734667185862017064) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 109410601984131)) (leaf 121510062301261)) (.fork (leaf 473846227747) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 66524279119897)) (leaf 841863303177095435342177665044)) (.fork (leaf 68727597867061) (leaf 4342087))) (.fork (.fork (leaf 120407060602907) (leaf 4243715)) (.fork (leaf 29140078370853) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 1163730740281207899548793618518)) (leaf 48934106603603)) (.fork (leaf 130303739125805) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4309347)) (leaf 4227333)) (.fork (leaf 96218744217647) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4342041)) (leaf 4522491)) (.fork (leaf 139103322218653) (leaf 4456873))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4506063)) (.fork (leaf 80823433846787) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 72019286745091)) (leaf 4440573)) (.fork (leaf 4276505) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 57285435) (leaf 123709085573321)) (leaf 463241732871)) (.fork (leaf 55530505150469) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 128107668906183)) (leaf 101717107974313)) (.fork (leaf 136904298930329) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 96210421899303) (leaf 125907840344261)) (.fork (leaf 54303183) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 140202833862863)) (leaf 4522397)) (.fork (leaf 4210971) (leaf 4440517))) (.fork (.fork (.fork (leaf 4563499) (leaf 713101823203226734181224775704)) (leaf 139105067180253)) (.fork (leaf 4210975) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 990414902064898750246649167888)) (leaf 141304224555201)) (.fork (leaf 124805644050563) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4538769) (leaf 38655893521)) (.fork (leaf 55401045) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4292891)) (leaf 99509896388659)) (.fork (leaf 990414902064898750246514917392) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4374809) (leaf 4243805)) (leaf 767577834835439091427274276886)) (.fork (leaf 101716973658265) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 118211393151111)) (leaf 55056939)) (.fork (leaf 95117218521101) (leaf 4260121))) (.fork (.fork (leaf 123709622493337) (leaf 681)) (.fork (leaf 645) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 57990033)) (leaf 98416693764227)) (.fork (leaf 42334217707533) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 470893077275) (leaf 141304224768237)) (leaf 54122937)) (.fork (leaf 53959077) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 577)) (leaf 4210999)) (.fork (leaf 35737416622125) (leaf 89619526868995))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 136904835915977)) (.fork (leaf 54532587) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 42334217674757)) (leaf 35737953542169)) (.fork (leaf 4473267) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 458677773053)) (leaf 4407803)) (.fork (leaf 105015105871919) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 443777786579)) (leaf 99513654485013)) (.fork (leaf 4358441) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 31339772813353) (leaf 467805692693)) (.fork (leaf 141304358985975) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4211019)) (leaf 45501833335)) (.fork (leaf 113811198697607) (leaf 470356140827))) (.fork (.fork (.fork (leaf 55450203) (leaf 4309321)) (leaf 470758843163)) (.fork (leaf 4497955) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 117110136348821)) (leaf 58383297)) (.fork (leaf 55761537) (leaf 4555189))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 127008828055651)) (.fork (leaf 66526426767385) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 445120127705)) (leaf 4407743)) (.fork (leaf 95115071037453) (leaf 4456897))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4407779)) (leaf 35737416605713)) (.fork (leaf 455456154355) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 69827109511223)) (leaf 4571537)) (.fork (leaf 4227417) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 57731139051561)) (.fork (leaf 4407731) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 131403384938543)) (leaf 46732801122309)) (.fork (leaf 123709085573265) (leaf 53746059))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 120406926254107)) (leaf 18144022437905)) (.fork (leaf 100617059360903) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 96211495673871)) (leaf 4260177)) (.fork (leaf 1079557465668652625655670014100) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4473257)) (leaf 5218911)) (.fork (leaf 4243763) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 123709085556937)) (leaf 4555181)) (.fork (leaf 141304358985951) (leaf 56498907))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 54499815)) (leaf 44535523156043)) (.fork (leaf 47830836371463) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287234073)) (leaf 48933703852103)) (.fork (leaf 57613155) (leaf 130306960662733))) (.fork (.fork (leaf 4588021) (leaf 742796666782183246296282071052)) (.fork (leaf 139100905971885) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 118209782145159)) (leaf 52822711)) (.fork (leaf 851768033450251791294590943256) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 110512261243017)) (leaf 4440493)) (.fork (leaf 4522457) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 64328745918563)) (leaf 469282267927)) (.fork (leaf 44535523123217) (leaf 734096635537178628))) (.fork (.fork (leaf 55531042021381) (leaf 472369652513)) (.fork (leaf 4210967) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 822053844696854088489839919116)) (leaf 4530727)) (.fork (leaf 64328477483107) (leaf 44025258081))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4473333)) (leaf 55433817)) (.fork (leaf 48933703852101) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4211031)) (leaf 64328209031237)) (.fork (leaf 52212482138) (leaf 476665144109))) (.fork (.fork (leaf 67626206978075) (leaf 1208304440598833875863278518376)) (.fork (leaf 457066963705) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 1143928535577249675704961974350)) (leaf 124808194449539)) (.fork (leaf 47834058006599) (leaf 4473289))) (.fork (.fork (.fork (leaf 53598585) (leaf 58384705)) (leaf 56138415)) (.fork (leaf 655) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 30239724216359)) (leaf 866625127531766708720460546126)) (.fork (leaf 66526426865689) (leaf 470624609051))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 15976151900248694787)) (.fork (leaf 792339658304644129070137081888) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4555237)) (leaf 53332690018385)) (.fork (leaf 136905641205941) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 56367819) (leaf 85218258296859)) (leaf 4301323)) (.fork (leaf 121506572230797) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46173003905)) (leaf 473443525411)) (.fork (leaf 4243811) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 17043571204103) (leaf 53002939)) (.fork (leaf 4301323) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(endC h 31 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 119311307448473)) (leaf 1208304440598833875861399470184)) (.fork (leaf 673482905652448238364382035976) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4325757) (leaf 89619258433539)) (leaf 970605442699177659059233914888)) (.fork (leaf 55073325) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 48934106112023)) (leaf 445254361817)) (.fork (leaf 4473319) (leaf 4440549))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 57731139264581)) (.fork (leaf 434515632827) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 673482905652448238364382052364)) (leaf 464315605771)) (.fork (leaf 44) (leaf 4587979))) (.fork (.fork (.fork (leaf 4407775) (leaf 47832447000599)) (leaf 1064700371882249584611865968782)) (.fork (leaf 52883652708) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 53762445)) (leaf 4596271)) (.fork (leaf 4210951) (leaf 4473271))) (.fork (.fork (leaf 4374801) (leaf 4235779)) (.fork (leaf 827006209981051255601953816590) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 136904835670185)) (leaf 58384717)) (.fork (leaf 4292909) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 455724622579) (leaf 125909316690019)) (leaf 53332287332425)) (.fork (leaf 70927023611969) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 48933166964805)) (leaf 51944013910)) (.fork (leaf 53330676293663) (leaf 70925010083873))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 476799378221)) (.fork (leaf 86322065793051) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4358445)) (leaf 69827243532351)) (.fork (leaf 457201197817) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 7129)) (leaf 46440415236)) (.fork (leaf 4506001) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1010224360840251973481320742936)) (leaf 4456927)) (.fork (leaf 4456905) (leaf 26941055115281))) (.fork (.fork (leaf 69827243728991) (leaf 452771472107)) (.fork (leaf 53331750395977) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 438945358537)) (leaf 4309253)) (.fork (leaf 812149115309177476872504115208) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4260137) (leaf 4292941)) (leaf 455590388467)) (.fork (leaf 30238247673863) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1247920940039705221737177874552)) (leaf 4473241)) (.fork (leaf 4235779) (leaf 4243757))) (.fork (.fork (leaf 134702591025205) (leaf 4538755)) (.fork (leaf 4522421) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4292973)) (leaf 955748349207967563039883952259)) (.fork (leaf 4243795) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 55941783) (leaf 4227381)) (leaf 435857973953)) (.fork (leaf 35738356211759) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 43433863536647)) (leaf 1049843277800734667185996464168)) (.fork (leaf 110511187435657) (leaf 66527500509225))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 124805778268291)) (.fork (leaf 4505993) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4489645)) (leaf 134702322458677)) (.fork (leaf 623) (leaf 47245819920))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 135805726941411)) (leaf 53331750412365)) (.fork (leaf 473577759523) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 34636696870927)) (leaf 436126442177)) (.fork (leaf 56187573) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 47832447049751) (leaf 55827081)) (.fork (leaf 58384647) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 767577834835439091427274276902)) (leaf 439079592649)) (.fork (leaf 4530727) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 871577492225609516479219892256)) (leaf 4268551)) (.fork (leaf 4432411) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 140204310323383)) (leaf 131407143362735)) (.fork (leaf 130303739076653) (leaf 5014111))) (.fork (.fork (leaf 53565813) (leaf 141304358969537)) (.fork (leaf 4227353) (leaf 1148880900271092483464258715728))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(endC h 2 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 14844950634499)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44535388905489) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 56515293)) (leaf 4358451)) (.fork (leaf 130) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 5021876)) (leaf 105015105904687)) (.fork (leaf 641) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 56122029) (leaf 1247920940039705221737177612408)) (.fork (leaf 35737416605737) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 127005338443943)) (leaf 4260161)) (.fork (leaf 117111747322053) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4440523) (leaf 4506065)) (leaf 4243739)) (.fork (leaf 35737953558581) (leaf 4489709)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 99509896421429)) (leaf 599)) (.fork (leaf 4538777) (leaf 66528440148023))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55777923)) (.fork (leaf 99509627953173) (leaf 130306960629963))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e06564808d0b8529c65388ac896ff14645644b7d83822b225bdc36b15912de60168ac896ef25745644b758cca2b225b9c31515912dc63dc8ac896df132c5644b6d82e22b225b5c28715912da6564872d15952d9e564841f15952d9656480df15952d8e56481af15952d86564835315952d7e564801515952d76564866f15952d6e564832115952d6656487c315952d5e56486e50b852d5656483d30b852d4e45d8ac896a317345644b4f85062b225a6c64d10592d2e326853696931934237833e968f1a4c5654b45870a2b2a5a1c04b15952d064968aca967f18dc5654b3d85e62b2a59dcacb006209da59ccacb0cd209da59bc8f315952cd63028aca96670b045654b318ede2b2a597c45b15952cb608a8aca965714d45654b2983b62b2a593c37f15952c96564867315952c8e564832515952c863e38aca963f2b2c26d8ac8963b2b2c2d68ac896372b2c12e8ac896332b2c3838ac8962f2b241ff8aca962b2b2c05b8ac896272b2c47f8ac896232b2c3078ac8961f2b2c1648ac8961b2b2c2358ac896172b2c4998ac896132b2c1298276960f2b2c37e827693a327445654b05959609945644b03880e2b2a580c61b15952bfe16a8aca95fb19340dd4afb91e2180c0664af98bfe132428b86dd046a204409c87b7106e0f9c0384af78ece0a0257ac01315e70cec2574ac19582148c15a4aef95aa134c3df88f70a7224a45634af1904a18642708ae70a760fe45788ac115122b8c1738405056a0cb4291842d04b2046c5774af1855a0dcc15a4aef894e0742573c80315122b9a576c22503a12bae5458ae990062b9e43481d095c72af44a78a0b1412090c0b1865515852b964da8ae51366292c5278ae30b712b96526890c95c72b7c336822311ee14e44944ae1913616ac1354adf91862b7c4c4898b108211f403e842695bf2aec3fd80e50e6601f4420898f08f92b7656a8add09a623dc29c87bf158e24a4111807d149e11f256ecad50f7e26c456dca4b0b712b5630381df15b31e7411188c315ae2b644c5898f15a92b6656c828d0d861e741788223121a01f4511847c95b3039421387fb157626244208a1b143a11f448685d705e21b0a56bc98d13222b564a18abb10822b4e39987fa95a30ab41b983f8959b200c2ba88690e722b32567c3b708f92b361bb8a8303a12b2645f8ac89597174c564c6df07912b1e56389af149a2432563ca4b0b712b161f18a070de12b0e1f18a9d0de12b064718abf91022af64a78308957719342a74ab98cb213c255bc4c309e12ad60b284f0956722142784ab18b2613c2557c24709e12ab61ed84f0955714ac2784aa9807613c2553c91b09e12a9631384f0954708342784aa189e209e40c94a9f89e21fa40c94a9d89e20d140c94a9b8a92170a54cc1f10b852a5e35085c2952b247c38e4a9385d21c72548c4930e392a3e20c871c951b1a0438e4a8b8e3a16ec2084a898e3a09a42084a878e3a03142084a858e3a243c2084a838e3a1e1c2084a8189e206d40694a7f89e20d540694a7d89e200640694a7b89e225c40694a798e3a1c9419f4a778e3a105c19f4a758e3a035c19f4a738e3a1fb419f4a7191a6170a537c3750b8529b62e1803904ed29ae2e1891904ed29a62e182df04ed299e2e1820b04ed29962e1806904ed298e19f80970e39298619f88e10e39297e19f85ef0e39297619f82ab0e39296e1ab80d294b3007c0694a5781a6241c3f24a5581a60b443f24a5381a611d43f24a5181a607cc3f24a4f81a60e3c3f24a4d81a6015c3f24a4b81a624f43f24a4981a61ca419f4a4781a6106c19f4a4581a6036c19f4a438cd6170a520c3190b8528fe3de85c2947b0cfc26880d294771fe419f4a398a0a0cfa51bc01b067d28d64b9833e946719d419f4a3186520cfa517c7c9067d28b619f8123000128ae19f8839000128a619f85430001289e19f81ed0001289619f869b0001288e19f838b0001288619f80510001287e19f89370001287619f86410001286e19f82fd000128662278192942f073c0c94a1585ca064a509c27d032528460c9898109e1283e0c9868709e1283619c81929417064c13684f09413064c48984f0940f064c3c684f0940b0f0413b4a03810a09da500c4e7082127fe0c2841093fb229c20849fb8b6e10424fcc267082127de388841093eb10442a6871c93e707ec20849f1832604743f249ef832620cc3f249ed832614f43f249eb8326079c3f249e98af609da4f3c6cf04ed27961df827693c7178413b49e1853609da4efc74104ed277613b806d0b85276e2e3827693b309dc13d85c293af09dc20985c293ab09dc0cc85c293a709dc06485c293a30fcc13b49cf913e1f924e6c5b10fc9272e38687e4939310043f249c781761f924e2c9030fc9270e30a87e49383190c3f249bf8fca1b5406949bd8fca020c06949bb8fca232406949b98bca1f924dbc7e50e86034a4dac7e501e2034a4d9c7e50a26034a4d8c7e506c6034a4d7c7e5004e034a4d6c7e512ae034a4d5c7e5098a034a4d4c7e508f200024d3c7e5107e00024d2c27705d6170a4d1c85b04ed268610d8276933f0eb413b499d80020a143f2499b804600024ccc001103a0cfa4cbc0010a4a0cfa4cac1c90001264e000878f067d2646000884b067d263e0008559067d263600083a1067d262e0008067067d262600088b5067d) (q (ReplayFast.packedGroup 6 0x13841738c3315d133e6364839299ef14bc10c4ac393ea2e7c5838949025e2394402867d15fa2c7c3eb4ae3888a27ac4f78a0914162b8c56185f104ea028c5a08196986f30dc2c44cf5975624e451a854495b723dc3368ada99e729c45d287d497ab2b8c5ea82b499e328846088186958b2a8454f8abd84862af45e68ac499df2e5c08887350f4930be06e8c2e99db30943f74ceb88ce0d3a5f0cbe10fc533a63cd8ace99cf10345b188ae99cb2e7c3cd8cde99c32e9459c8ce099c71d742e4810699c31ff4597855099bf2d543f18be115c133766688be315c12ff61a48bfd15c1336e5cb89e30a62056266cc8590e4d335e12185f099ab05b43d688b099a729c42da81270fa933465398a7503dd333e4238c98999b0b344bd8a8c99972e643b24cc982ba236a663cba514e21f52624c33b0fc12bde1738c5103ea055c14f802b0b3e20a457b86f515e23122568ca9d07c62b4415a4cc587261b2416c4cc398b61e8a5e5c43d179616e2660caf312f1292641b8b51067a1a2c0018341059a240412f889d01aa07343d180bd187a02240f78bb302ce292265fc0290b9624e264ccba514e212ac2118c98992305b46484c33904a14ec61983f8959310245648332997b0d7c0564c33954230ca65dcb51106e17a2619cc33140e1bc415a8bcd19730dcc12182ac996f2d144c14aed95da06e265ac44507aa163c3d78ac49967209454481b9056a25a40e888fd19631a5c1124caf8dba03d2566cacd09c132b61578009141932ae40184e099532ed41a14ca7951610b461481d0994b2ed44c14ca392d202ca650c4dd0341327e24a8726993b2b9c2704c9b8b061d1410a4c5798ae209264cc4b5180616d264bc7ef0e5613aa64ac0a307c62af42f84c938d762daa648c2b100a5323e57584e0991b11143788c8b8f5e0f52644c4bb04860ab41b982b498eb10b463a8574990f118c5368118984b13f46124c23831a308a627cc4f00412b0656085a697b708f45ed4c5198a2098a626cc4d0bb530a661484a6958712ec5614c7198e2206a642c8fd12d20ad2641c281190314bc35c4c7f867614b263ecb7b0bd21f8c63dc7a318f3119c0014c77879a0d7c1cc4c75856a20941b98c5698e71edc1f34c718de231be3d786e698db04ac1a04c6b97662922634c4210b0e0762633c33b0c2d31962228ac387aa163c3d78ac298c724c411281d098c32eb434f4bd197a20ad262fc7030ec53176151866c986730cc15a4c438cc6310a62dc25f1209316634b86cc98af0fe429d4c09981222b262acb8310412b3e5aa8ace98a70d7c14e4ac9825a018443d4acb97422b2a50cc909127d285e50b8a1915970ecc35f8acb023e2b22628c975189f0a4c626c14b185330a45608258988302a43db8c411021312e33186f4987330e42c44c498cc60e44623c5830871311657487d1007d310e1278070957f0dcc55f80a29883160c43a84390272198c61e824f04fe01c261fc4dd0c8930f648e8b690c5130ee38a8788987301843f7812d0e5613ac2044c37881204b40304c3586be0532619ca9f07c62b464128abd15a214ea524ca4914f229fc0cd4c3181d6228a617c8ad185b1b840638553128d30ae39c84e09853046c4124c2780ea0d44612c5bd18472444101865107962f6a610c94310812b1e5e5843d0dc2251c2a980c7115a037435c81d50a5e159c20e872b066e13ac38a84090f1204b41cd806102ba162446d82a3006619b41f888f7022e14e4563886315ae2434494822317fe0a0260fc13900e221d41f388110f6d307626e819498372d540c74c198472305e3f781a50e561f72608cc11131221042138add087a1b844a38553018e22b406e87ee982b283c1d24c1389de28cc13949c582b2271411b4c1195761fec0728add087a1b844a38553018e22b406e87ee981f2b544864c0d8dc21fbc4a380dd0aa622b40634bf1974a29c44be834f1202097c293800d17e1302e50d847c981303743f74be197c2261a603cbb504fe20dc5a88134980b0d045fe818a98070d240958842959f2dec3f14ad793262b3c56b4ac78c660e0c29c88f70cda2b1a600c58d0fc52ffe5108a2715bd2ff644e81aa97f7290454d842305ba1dca5fcc33b130d2fde3ac88f897eb06dc40089010d5212d25f9c35f07992fc63ea84bf14dd2fbe44e834897db137427d4beb9536078a5f4c75903992f9e0e6875909d92f963548843120222744008349036e2d842da4be38c2e2f8619d801297bf261c19d897897bb23dc29c4ad59252088a5edc51b17b620540bc8ad497b72bbc0c3822317b3287c5128ade97af0f8c15a8abd17ab0ab41b94bd3979a1bc25e8c243055a0dcc1fc853b10492f3e222858f07c52f364a78654957b2af40b14abf957e02625e5c7bf15a92b664178ad89793193443c4bc78122235a5e2c5eb05412f0e3a3843a97830db40174bbf92c2199a5dec3170f752eee2668174977322542d04bb784a21be25dac3eb01612ece478860297630afc3b64baf88b2044a5d6c37d00892eae492862e97530bb43cb4ba7893204f25d2c85d0ad12e8e10f86bc97430ec403c4b9f81c21fd25cec4ff03612e6e4b6867097330c8c3e24b97913616aa5cac4d515912e4e0be8ac8972322645644b8f8b4a2b225c6c25715912e2e3808ac8971319342b14b878c9a084a5c2c64d07512e0e56483c70b85) (ReplayFast.packedGroup 6 0x2d22704c7590f31381e3ac84149c0b1d640bf4e038eb218aa60ac137182938063468c14941b06745064dff83662c826fec96f164137ee10789da9bf312244ed4df7803a354a6fac8491aa537ce43589b89be305444dc4def873e35526f6c73b15f937ae2858afc9bd3019457e4de782662a8a6f2c2e11545378e2458aa29bc302940854ddf8fe22a326eec5d116d5376e1d78b6a9bb3207c5374dd78b5e2d226eac9310d99374e0dc88a29ba31edc0544dcf81f20c6a6e6c3f1022d2f6e4a38bda95a7127c5694d0f90c62b4e1db8ad299bb2eac66e4ac39a1e2b0a667cbbf199d32665df8c989a732e7c69c4cbf975632fa699cb411a65338e5cd8ce2938b2e5c4e24dcb977e251265dcb9b197532de5da8cb69b932edc2244dc7976e1d5a6e2cbb70a51370e5da80049b832ee43844dbf977e0c0a5d7cbaf087d36f65d788169b772e6c4744db9978210da6dbcb97115536d65cb87da9b67277441e4db19782179a6d7cbb100c536b65dc82269b572e5c3d24da9974214ca6d3cb9b0eb936965da848c9b472e040db4da1978a1c626cfcbb50f2536765da81349b372ed41714d99977e193a6cbcbbf0f4d36565cd83c49b272e6c0444d91977e12d26c7cbbf128936365db880a9b172edc1b04d8997560e326c3cbab127136165d581ee9b072eac0294d81973617a26bfcbab0a89265e4cb84249afb298c05a4d7b974204fa6bccbc10f6535de5e285be9aeb2f140674d73977e257a6b8cb9b020d35be5df81c29adb2ed40cb4d6b9756021a6b4cbab0785359e5d588cc9acb2eac1174d63964a1f026b0cbaf07ed357e5e388349abb2e5c11b4d5b97561b626acc9f50fad355e5cb88769aab265c3cf4d53937a1f2a6a8cb970961353e5cb85849a9b2e5c0ac4d4b97621f7a6a4cbaf0b45351e5ab80729a8b2eac34e4d43972e062a55eca711579350653e8bbd0df52ba65d28ae895c72ed45714d01973e3402668cbab19a1334e5d28cd2942f2e8450b4acf973e2b3a61ecbb51879339e5e28ce69a272e6c6894afd960e2bf260acb3b182933f65cd8cfc9a7f2ed43f38b1f09e5349669283949a7b2ed44f589ef066a2c0c2794d3b94e22ddc55e4d3993a22ccc4a44d37827221d44084d3588ce162a699cbb5115210cc4c14d2196a2348256dcad70a7228b456d82a3030d34c65d0876a9a5f2e8422a4c0196aa2e7c1108c009a5b25e4695c33b0ded2bbe40989e119c12b163978c8698eb08a414c8ac695a3123c40886a30db930865268a4f15c233743418b4906be1dea4c7cbaf01f5302e2eb828d084e302c4c7898b1841302e6058ad099931c543c4839b1991314662880bf065a31d41568ac5085a2bbc2ba4c25984a1fba4ccc32d08092aee55d863b10492aee4628aba9903191c613c08b15cb145c57bc4c919db17fc608cc11075633b2573c13b186730cc5738bd115ed2bbe5e882e6986730cc5734abb86b216cc55d81250c8e022c28b84c90bfe2bbc50f8c11075606b445680c70aa6251c37080f915c92aee52882e7024a191c0458517099217fc02186b91576309c15d816f037e234423b8300984f248c6134aef830e30441d581ad115a031c2a989470dc210f4577822319021fbc612837b0755304602186b906f62aea56acad50d7214bc515828095ab2b5450e8c1095ab28a40c34abb99e20a02640cbff0501289e5138c811575289e513828095772aec50d8c10957728940c34ad395a62aea67dcd2919f614e2694cd2915aa26644c58d269a53264c692890c9a4f250c56f4cf1945a33c2692cd251a4e034c438833e9a4f349c3f287b501a5349e000888d067d34966928d270002165c19f4d278fca0c440694d2581a6054c19f4cb38b2a09143c58bcd93be2e7c4e8889716521552576cbc504e12b5e5ff82231456289c319892910c62b5c4864add94422b4456e8a2d087a061a55ecba50b692b1e5168cf10d72010c2ff84c90a2e022c3238a51158e0b9c1698825157a0ab44518a8915da1a5c15a83730e061d8a563ca4b145a28241f18cf10d72010c2ff84c90a2e022c3238a0b0fde1bc45638bcd1146163c2228cb2958f29445278a4d0f020b4c49f82e70dba26cc0c388110b721edc0548ac69a472ebc28e4d21976a29e45398121171e1e4a68fca3f14a22d545cb8d1f07b225443ed868312fa0b34480855b0a4e29bc5538aa29a3f10c45f04d1d8e9616345f0cb9f16aa2e5c5f087da9a37173c19b4bd1941628245e84d19931a262c32482af045626e268bcba110bd34565e386d295d72e6c1194d0f93ea2c1c58c8d0e95d32ce407b89e103fd329e5168281194e043c5048a0b0dea2ba45e88aea95d32ba43314c2381ba308a689c6db16c2233a688c9290add343e3eb8b1703462bf425e82949a1b239435789da9383211424182af07ae08ac3c281ff00be271c4e089b89a17155c2414d098906155c3c24d07974215aa682c781127d30be57287ef185e03e2681c6dd102134064e88204957f2afc15a4cff975e29d453b82a499fb114458b85f899d32e7c6744cfb93622b6c07c86e1128e154c06388ad01ba1fba573c575085a0cb405f81f502ae0a7c015859f10521d9c37a82810cc62b9c574c43909c2160c30c839095a3039421387fb1082262455d4bd197a22b445e94ca7945a2a2c6538281065a043c37a86630872160c1c88619080a))) (q (ReplayFast.packedGroup 6 0x3ca45e54c3983aa320c2b38c391e313ce65a78d809e6f2b5c7948e109e6b317c65c8ca7994e2f5a799cf2f13663a9456c8e1518ba2b5c798cc3718963cb264accd7192a329e54e8bd29e5328a47944c9f993e325c61b89b317ba3c9c6168c0919b2329c511ca4b18b934466888a230c3e18cc0a24a23943a288c56f4f2f9a361d346648c37194e3cb62b38c969e572d3c5218acf19ca1a2c2b98f029e53303c5ec4f2797ba26cc792ca4b1d4d3c8e5ba8ec09e4323b47734f1f829227644334f1d900e2eba78dcb75048208e47608bdf19e53c664d98ada9e2f282c50484bb18c93c5678a89b31496317278ac9b517ba3c4e5278a4d181e349a788c74d13663a946e689b51a22302c5ee8bd918b93c3e520865315c129265d58bb514912fd64dd8b8117e931f65cf8b5518f92f965d28a7117c92f264a1805d179133862b88b9713d2338466287a499bf2e7c66f4d0f80ba11f4420890d0706343a569c05d08fa210430f804715a533965bd8ce49e1b2ce45d2836f0aa1324624e8bab1921358e09583711ac53c2e19d89671ac53c2658588d50a7e18fa6d1c9bb09ee0a446d14f0786be0fec6be4d59961617dc027863e96132c242af867d1ab13156585855f070e18fa507ca0f0eb2112c62a4db38eb211cc6d94f058eb21c146be4f0393761d644008da29e032c240d18d589dff2c240c88d589dfb2c2c0f4863e9df7283c04d8c549df3283c2fa8c549def071c6b14ef5806e358a779c77f1b653bc62d48d7c9ddf26ec2848da29ddb26ec39b8da29dd726ec0748da29dd326ec2158da2980b2e7c5be8a4116aa2e5c3188485101e30141394cd596aa2e7c24e8cd4948b29145cc82b8999729146654ee7948a2e640864ee59786057a771cba914ea1bb2770c9d1173e1aaa76fcba701b131864f88c609dbb27ac5dd84d89db72f0c4b24ed99752074a76bcba906f13b565de89ed092d269e5cc89a70fd53b4e5cc89a70e453b4659c8ba500bd3b3e59c8ba5072d3b364e88b9f12913b2e4e88b9f0aa93b2659c8ba503fd29fe59c8ba50aa12ece5d98a7f09e93b1e5d28a7109c93b165d28a7111493b0e5d181f894fb2ef453e83ec9d832d545cf87e298372e7c60d4c13973e2d546094ebf973e2d541394ebd973e2d542774a81977629ec0a04bad94ee2eb4540870e9d7729dc5d68a8104c126a65d989a912293ae602e847d108218cc6874afb93522bea5c4cba714e62e225c2cba714e62e125c3cba714e62e1a75bc9dd10de1b5a75ac9dd045a1b5a759cb2508ca07926a3c9f50256215c6a34eb193ea119c2b28d469d5f27d43ac86b71a8d2b9e3f781a515ce173c3424c238fde308c0d24d1b8fde2b9c68d4c3b866630ec1cd84b697b70ccc5ed80c70aa531760c38c5d0b712f2e5e58186999333240c34ead830e0a8c18d4abb830e10f42694c6f856a0f8c05186f118de2aec08084d695771dd455d4ca3856a328c3b14eab856a1d8c55d831f0c1132e665c82b49d530ad418f82c6989b0ddc01f87390fa126661bb82e7189a2662612c377007e313433c4c2b98560dda618cc3106ed309e173848f184e242402c4c4f85ce00fc627840495ef0b9c2168998943328641734c8199020b4c1734ae595ca08d409c4caf842a32bc57b4cf785021c9c67b8c2498970a04625810e9d4f16e407c866c9d4b00cc2dc4ea387c6028c2c7875298e331c41f14c8b81461bc4645875299af335c0514c5198a2152c2474ea18d46123a74fc6b300e230444ad83e69d3b1acc4ad80a899db33b418986b298e701c46398c109963209465881d0958320943b18ac10a75316662c88249d372094026807e9d3321a40e84c299852074274bc03f085a19e2619c03f10061f4264fcc33193d27ce364890b13e5276e364855d13b52bf6364842f15f93a56364893a9d271b243c54e918aae18744f94e8f8aae03b457e4e8d8aae092a745c55704212a8e095879115452a3609584f91519324e0958c9294df04ac2238a6e9d1304ac3064e8782562612742c46703522a32741c467020629ba5a4c4670e162d22740c4670b0139fe233897e9cfb119c3e64e7b88ce00f273cc46705f139de23383ee9ceb119c1fa4e7386760adc0854e7186760d345464b6b867601dc5b54997867617544cb4e6f867602e45a44e6d86760c12735c33b046139a619d87209ccf0cec1264e6581860a5457e4e638186188a730c0c302d5397e06181f69cbb235406089f2964323542808b209cb7235442789da9cb323541b24e5791aa188272ac8d505b5394e27b821d16d5394627b875514dd393e27b88929c9b0d7c2ad8aa29c970d7c229810a9c930d7c39889969c8f0d7c0bb4e4586be0352721c35f114139061af865c9c7f0d7c23d4e3d86be0f9271dc5f70f0627ca6a9c5f70656354a4dcc5f7045626e26aac5f705ee355271cc5f7006938de2fb87949c6b17dc4734e338bee0c72718c5f7107538be2fb85fc9c5b17dc1d34e2b8bee1c5a714c5f70935389e2af82d713e538962af80171641388e2af857f137126562af85f3132938862af880515f9387e2af896a9c3b157c38f4e1b8abe09ba70cc55f0c71385e2af88b89c2b1c4c1f8845e95b31c4c47b8ad89817243430f838302893446486861f1a22302a709c759109a2a8a708c75900222a32707c759117a2daa706c7590a4e29ba705c7590c26) (q (ReplayFast.packedGroup 6 0x29447fe8bd51432340c6e881d50ace292c5168ad717ba3fb461b8c5d1d5a322448b8add185a2bbc4f088131c2a29fc5918b31164e2cb455f8c1715920b2c120879b1e7231ec674503d985217ec626503b949628b456b8bdd17aa3ff47f68c3718ba32243568fe3145627a47df50398e5e290c5fa503796c23c0a81ac23919e5281e65c85df0af2281a7d7c5df1f5d40ce3298db6a0630904672502f99d636d2816caf31e7140ae61b8adaa0532d4c69b50279b461132812cbef1dd9355e3b48d569b3f0a246b74e018c1628144aa8e0094f329e45398b53171e367a59ec2891ac1407e80f8cb89c032cf4700502397da1202810c1eb1a6d407e14c8229140d3fd67fa8c16a03b3da404e8a7ea0371cbc562900b04a940664548cb6a02f2fd46c88b69040231245765015956a365a809cbe51b2140465a980e317e940268048cb8a01f0b2c55f500d9ba22ec43d48c9b0ed2353a805cca11b462d8455e5009877a12ac503500794fe40164438daaa007268411f8d5ca00321546f74fff9cea3ba27fecac119393fee1de84ab158d3fe65ba8abc9fef2af47628b7518323fd65e68ac89fe7278c7f8c1111b553f5e3bc8f389e9729447a54fdf936226bc7ef8cfd15fe3f5a7f7c9b1135e08247ed8fdd03f93cd67d58fa3061e144479a4fed9f8a3f527f5cead1c293d2e30c839119e232bc64d8f4a9fb326c44d786ad04123f646d54fe9971e04147438d749fcf11a46524fe194a23f827f2cf1914a2286264fccf115ae336464f81d51ba2340c5288a189fc733245168dcd1d5a29445258c371d4a3f864d98fd49fbf2ccc6b84d2d9a5a36a27eecaff13463e9a7edc18319f93ece7d98ada9fb333f44cf8fd7830607f27eaca19192e340c7ea85669fa737446818fd314313f566e881d4980b024c6024fd39f563e8c7e28c5e9fa329dc5398c8719d93f3e35689e9134204446d54fcd9b262da46ba4cc9945a346c6644fcb9ba2354650c8d0293ab020455f4d4f9a9e27546a84b45968a38027e4cb3302623eac5448a8513be3b2c0bd8e9903fa30c457f89a3069637a27e3caff03f93f165508a9f1972281e5eb8a0717a534e64ef8d389f8727844098ece9f8329d45398d8908ba35fa7dfc1111a9d319625d8511061e31925ffc4ed1ae928ae5158bff14423ef6605898d1322264c5694fbb801e29ea7dccaff1f4d3ede7568c97186d3ed62ef8f9295e32bc41c88cf115ca34dc7a5cf4b14313ece4f181111a9d3ec64f181111aad3ebe2bc8ac69f5b3eac5448e9918653eae6788d051902340c7a54fa994f229cc5c98da49f4f13a46f44f0796163c1a7d2cf0312fa36d27d1cdd3151232c27d0cdbb1f3f3a343c24f9d953201bc7584f9b950630aa7cccb011b4d3e5e5e885749f2b258c6bd4f9389663b1a7c8ca4f149a2d22789ce151e253e3e1b78ec895632ae45588dbe9afb2c2c19d825b1af93e367c68f2917ba292c7534f8d94962f2a7c5c22110c238546884f8998e6340c5288a189f0f311c6214dad994a370c6d6840b05f638ac4d44dad994a370c2058dac9f0b2bcc7754c3d8a06211c13f8d85187a1d7c6354c1f94962f2a608cc11001e13a460f4af995f230427b9ca27190633ec67b8f7314d62b546078d271e523e146048c2c9f0b267c5258bcb0852204c0888ecf05b233e46d54f838b1a2dec4308ec118f62baa7c0cb2d1d953dfe6428c589efb340c657810918e53dee67c8f799d961ba46d54f7799f236aa7bacb451ead3c9e5978d709ee73dcc48b8f269ee73dcc5ee8c09185a292c4098ea69ee73b3c7928c0918593dc66d586e91ed32cb47654a4984fe2922793cc09185a2f7455d8f271ed232027b7c17b1d953db64d78dab1b76267c0c18d0e9ed7297c50f88f50d163b0475e82c316953da67a78c8918bd3d9670784ed15d93c965ee84291e492f666238dd11d3a3d8453d8d369ecf245c0988b2d1d9202747654f61988e374474e800f1a6d323e0bd8dee94db2df46094a6b931a26444a18eb8990329446404a5998122f6a53dc9a3160637a26eecaab150e2de46ee8abd0cf636cc56086c70e5e2aac53d8b791bba2af433d8e130966298c52c8a6b14ba383c5c789791a56003463c8ceb149629b47a68f4f1e522f745168a8b14be2a1c6478f5118be32245ea81310c4a034450c8d0315ca37446418dcf181237346168ea7135e3d845ed8ec11d7a0b0c5e08c730a1e3d9c5ec8a290f5611047b24f679ace1f6474c8c309ecb302c6578f63812636da7aeca6314be03fc6974f61945a28646818dd11906298c52f8f611786206407f8c271846067c3a48f5c9ec334bc5e68c229ebb225c5654ddd96f229645558a6b13ba29ec7a68f4f1776298c52e8bc70bbe39346ee8b251eba317a65ac4bb19693d7e74c8c309ebb32247008bd69eb7292c5ee8dcf1812385461680e71d4d3d666148e969eaf370c65b840b13513d5662b8c0919122f6c0988bcc9b9f373c7a9cc0918593ca650f8d291e5226344c88eb89ea330cc5458e989e9f374c5458cb09e9b287c6828c811a0630bc7a5cdd118713d260098af30d0638f47a3cb4f14962bac7908f389b1b1d7c6c64f4398b23d1678b8c849e5f3cbc4da89b31e8a3d0c7944f4593663cf27a1ce1514963a927a0cb9500de140c6ce4f3f93e227ac78f8e9c9e7b2b645258c5c9e7726d44d98f271496) (ReplayFast.packedGroup 6 0x30dc62e899d1ffa30dc7f28d031ba207542b389b1135e28b475689b5147e294409882091f9e2b5c56e89d5136226bc5168c371d5a26d456b8add001a19ec6758c7917d22b8467f8ffd15ae3f4c7e84cff959233fc70a8ac11f9127567fb8faf209e27545644fff94ee29cc1da8a9b0ee52a9e7e78aa71a7540d65b690349f6728fc5288ffd169e0bbc7818c7b177623047d98d6e9fdf3ff47f78ad6954f3f3c53b8a73169e2ddc6698ac7154e2aa47ff87729f833f3c5388ffd15ae2dd455e8cf319a6347c7f7c79b1fa1413e51f8fcf16aa2dd46798cd308622b1c6db8aa717e133fe4da8ffd1f563e8c1778cff18f53f463188fd0933b3ff461b8fe51a0637440ea8567136226bc5168ead026208247e789b515ae2b744ce8ac9209e2b744da8a2d186e3ab44ce8ac9026208247fe8ad7001a316c7f7897915e619ec56e89b5145a30dc756899d159226c44d78a3f14a222cc7e78ffd169e2ddc7818bbb1f820bbc1ce8f391e962ee46cf4fc18cf62fa47fe8fab1f4633fc63d4fef9c2a3fbc7ef8d391f8231ea827cff71f5e27564ea8ffd1fca340c6e881d50ace3f3c56e8c2d16ee33cc5e68c1893ab38547e48fdf13aa315a67fccff18bd3fde7e78ff715b9267651f8fcf14e23ff456b8b75133a3f3c7fe8ad719d631e47e98e151fde31ec22e904f1e4526760068abd19e6334c68f879b08ba3f4670a8fef18f53f1e67e8b2b065e3f1c6b84fef918e3fba6a8cb331d953f667fe8fab1f463f6461b8c7518bd3f667fe8ad717ba28b47568c5d1fca340c6e881d50ace3ff47f08fab1f463f64006867b19d631e462d8c5f17d23ff47f089b1135e26d451f813104122b5c56e8d5117d226d451f8add1fa62b244da8a3f14a23ff467f8c7b1fa226d40658ac11f593f461778ae09aa338546fa8c7b1aa2032c5608fac9aa32b843188d5115913f660988fcf15ba3f640988fcf15ba3f447fb4fd998ae3eb47fd8ff69aa33f7c69c8fc197722f047e04cff93be04c47d58a89150a412455f8d2115e222a453d8b4583fa05ec77085fb15823d7a7e8d00915823eb26faca511ffa3fbc5dc83bb0e7e2afc53cca7915e13f4e3cd8ce9209f14346da5049966a1bbc76649b5949626d43568fcf2092413c7fe8fe3145621f44f188dd1e961eac63d8cf117623eac7d18ad717ba28b453a8a7714e629445218c5f17aa32e47f68fd3143230dc0ea8d0318ba159c6fa800d12f239d462d8d351cce34ac7e8883117760ed446089dd158e2f5c57884b30f9e2d145d78cff12aa18040b9850d0ee22ad455f8c2719de3f3c5bc8a2d15ae2f7461b8c5d02223ab44f18bb114ea29cc6a88fd9178238543088d7e9beb278c6778111136226bc0988fcf15ba30b44cf81fd1bea2dd45b68ff49beb18946798cd3174630645e9800b12c6285c6fa49b59f563e8c6448c5ea09f292c7fe8fe314563eac7d1904f15ae2f7451686ad136a1ab44f18fbe936b31744f18d5d1ffa30dc4da899d133e07f42988d4ea09f322462f504d9e061a2a825cfdf1591403e33d8b051e053ece2878af0a07717744448d729fef3fdc61649b594a226d2824ca4b20922b047d650499f563e8c824903b1f662ec480d8ffd1f563e8c8078c5f18ea30da807c6ad15ae2f74516900f18b941266448c5e99a329d45448a73150a316c7408d7f19a20b0c6d8501b9f9e3fec80d50318956384a79ac3bd095632d27d9cfb31912411a6a8c11113c626c44d781311f9e2b746168a21133e07f41a38df50e92027460b8ee11b522b2452289271e35406e7e78a4314ee29cc80d500f9ffa3f8c51589a11fe540ae78182ce95b7409469d4fb38d5a3eac7d18ffd1f662b6c61b8c7518bd3ece7fe8fe314563f8461b8fb2a0773ff47f18a2b1f563e8c81d902b18bd40ee7fe8cf11f563e8c56b8bdd145a268462f8bd51fda30dc7f98c5ca0571ab46444b15962a2c4c6fc4b4599122d145eb4fd58f362f82678ca5119e13c665978a7e94a7294c78c8fd4a08729d4539904298eb2f547f649b5936a3f527e7cffd193e3f3c7d58fa318ea317c64489171ffa2f54653902a98eb278463a903b17623ff45288cf11486411c5608fad0e5e403a81dcfab1f4640ec6a88ffd1f563e8c48b8c5f1e6a2f54815503b9912317a815cfc31fda40aa6a8cffd14a233c44f08a4b15ae2f7456e8a2d208e32245ea8d51122e28647f68d03186e2b046e88c5d20763eb40ea881305ba159c53f8a3f206230b263acc7515823eb2823cfab18be3e8a6a8c6ad1ffa3f8c51589e115ae2f745168bd51fda30dc7df8c5c99e318641c88c4719e23a746768c391aa131d65e38fab1f4631d462f8c89157e245c5988ed0a08b1e6c79550438ef236127e7cfab1f463f3c62f50419fc2317263dc6190722311c6788c4318723e2281dcad717ba28b47568c5d15de3852818cb27165a305c8188ac89f9f3ff464f8fcf149628b456b8bdd17aa3ff47f68c3718ba322448b8c9f2076329c7e1503ba0762b0463d8fac9f9f2ec45288ffd17aa28646818dd103aa159c5258a2d15ae2f747f68c3718ba3ab464489171fc62b746168aef13c2204c70a8a7f164e2cb460b8ac904823f3c5158a3f19c9329e65c830f0a22329a81fcb4f05962fd2807ca4b145a2b5c5ee8bd51ffa3fb461b8c5d1d5a322448b8aef13c2204c70a8a7f169e2cc48078bf498f7)))) (q (q (ReplayFast.packedGroup 6 0x418c82f9060a0cb30246168ea6a0c73034792506193c63efc7538c091859417e3d58ac11ea141765ee8f539ea62aea82dc8610b1a2b3a82cc861159d415e6068bcaa0ab30245ed4fd19606414619a8de89fef2d1c72e4df5924e3c8a53cc9431a1d3fbe5a881eb1b013f0619a8e209f031eac6198c5f18b133fe3b48cfe9ee3278c7b88887013a36ac7c08d0b00b531967a78c8918ae3d446328c84a0372c9c7864beb860e34c27d9cecd207717ec71d8eb49b3f04c46f48ecd174e2f046c34f71933e2cb44f18a7f05b23a4c67c8f709dcf2c0c7734d999b2e0b146cc5053986615d474c8a8318993ffe6448275194a2d0455f4fc793be3da45ce8e991fbf0ac4724503d95162a1c7a88c57191204c481e8ecc9dcf0cd457e8deb0b8a32945a38e3a9fab2dec7ea4b6794fe2bb63478ec899931b045bd8d1c95b73b347f0c5fb1c75296e6518e9a98032c8c5968c0115913eae706867aa08f29ac6074d1194d634427f2cc0d1e7533b630c8391188e33b474e8d0314a2286479d8c2d19063022752cea51fca30dc8238ac11939411e63a90469d4b3a947d58ac119393eae7f18a2b1f563e8c56b8bdd145a296c6108ad7145a3f842148735186e327c7568e1519e22b6c5608fac94b7317461b8c7518bd33fe1538d4c95b72d3c521872f1ff62b6a752cfab1f463a947f28c3719fe2b0464e4cff98ea317a752cfab1f462b5c5ee8a2d1d4a3f8c5158cff1d4a3eac7d18ad717ba28b452d8cc91d4a3f8c5158c210852327c56b8a2d1fc2290c3978ffb186e3ab470a8b77169e3c0c33d8abc94b7317461b8c7518bd33fe67f8c210e6a2b047d64cff98ba30dc63a8c5e94f7003c53d504f977e1de45a78bf49d4b2b0464e4cc99f563e8c6648fe5186e3a945608c9c9d4b31d462f4fe598422b5c5ee8a2d1d5a31746e68507145533266648ad7145a3f947528fe51fc628ac8278fab1f4633fc63d8a5b18ea317a52dcc2115ae2f745168c3718ba1cd42148c9f14b62b047d64a5b96ee2d3c5c08a21150a1de47fd8d3b001a19ec4bc8ca11cce2bcc6958c49090236546cb8d9114b60a2c5638db309662bb40ee8ab516ce2d747738d2f0b22383267fcfe51fc628ac7d58fa315ae2f74516823f19fd2a9e64d904b8ed235327f2cac11939413e8278ac11939413e7f18a2b1f563e8c56b8bdd145a413c5d889e313423eac7d189c50d5a322462f504f98ba30dc63a8c5e9d4b38547568ea51fc230da67fccff13c626847d58fa3138a1ab46448c5e99ff317461b8c7518bd33463b08faf94063bfa7e7ca0507fa0ee27f6cb77147e1e6c80a8f1b19e63d240068c791fa53f664e881311bf2072c7654a1397de3b12610ca4b18413ff67d58a89150a26d62fd8f5e98433eac7d18c5f184226d47fe8cf11482284c7ec8ad717ba2b745168c8917aa3fb410488b3186e3ab462e8fcf18f63ebc70a8cd115ae28b45ea8ffd1fda30dc75689b5142630846788fd9191208244598bdd18ba3f3c63d8faf1c2a2b7467f904f1fc93346006867b19d62fa45708cd10c62412a7e7ca511ffa28646818dd103aa159c4d889af145a30dc7568a411f9e2b746168ad7154e38544638fdf1f8e33f45648c1718322e643e98b75209e0904613800d12f239d46958fff20a636a2553ca5114823ff45a78aa7001a19ec6758f031b6e2eec460809315e23d2c28784411b3d284e7d58fa318be3ff44da8c2119e2121463d86531e962ec47ec8a411f9e2b5c5ee8a2d14ee29cc6448bd51fda22cc61b8ead18ba0a245098ffd136a308467886531e963f645168ad717ba2f547f68c3718ba0a2464488b3090a31ec5d88a411f9e2d3c5bb903b0cf625e47818fb315e62eec79c8bb91add40ee64488b319723f3c67f8cd3157e40ec5e94a139c2a231c6b98d6f178e2eec509900b17ae09545f54fd99ffa26d46108cf11fb2406c5608faca0a702545634fd985ba2b047d64c219f563e8c6108ffd1fb2414c1e78c7b136a28fc5d88fab1f462b5c5ee8add145a08247d78c5f17aa3fb461b8ead18ba38547e0800d0cf633ac5f48ae119a23fbc8254fc195ae26d47ec8bb11ffa414c1e78c7b1f5e28b47d58fa318be2f547f68c371d5a38545ee8c5d04122b7467f8fc11fc930866448c5e9fcb2afc56480811fbd414e8298ffd1f563e8c7f28c3718ea317a7f2c131041226d451f8fd917623ff456b8bdd15ba28b453a8a731d5a31747f28fe11a0637440ea856718423ff47f0813117623f3c4da8fab1f462b5c0e28f4b18be2b047d68ffb14f238546fa844d19423fda610cc7b1f5e3854610800d19d6316c570863115923f7c5dc8d7f178234e2610cffd18f63f8410489b51f9e2b746108bb91fbe2b245ba9051157930864da8ffd18f63f844d889af147e2b745168a21184218c47e88ac8a0a732247d58c5f1f453f465608fc89f5f28fc7e78b4f16ee0bbc5fe8ae11ff63ebc4be81ab1e062fbc7448fd097fb34ec1778bfc94f33f3c7fd8a3f1a7600346758f6299a32ee453c8cd0a0a329c45ba863119e6334c68f504f9f9e2dd48278abc9fa3334c5548d5e94f329445dc80ef14f133fe7e78b791f5e2af24eacd3f042e26a280acb77147e10c411c8f491b693f667d58fa31fb2322462f4aed99a24054576499d95fe3882561c5fb15853f667fe8fab1f463f6463a8c5e9fb33f6456b8bdd145a) (q (ReplayFast.packedGroup 6 0x2cbc7d08a7e95a7278459787fd15de0b643c28e931d1a3b346dd8d7117821f4c5dc8d830ebe309a4e0ca430e9636d4341897d17022704521874b1b6a1a0c65e8aff16b241d45e58c09185927067068a99153630d43a58ccd1c9a25340c08576a0eb2cbc3fe8aef20ee1e146118e8d060e34c45cc8dbaa0bf292c82f8c8320e9417e525906f20be2b545138f73190633ec4e08a1f15be2b4c6418a1f185e29447a68a5d1516297c5308a8719da2e045a78e5120da33dc7a48b2316f62dfc5b88a591b7e27847a78e3518460dbc5e68ec90262321425d8afa9b7f3e241778b81169e41b452184851b7e1a0c4be8013186a39045f98e4d1e0638346338e6b09461ffc6d88d871a8a24d477180930f9e15dc55c898e9e9327845c08a6114ba2d3c8368a431e522f7450f8c2f1e9a298c5438f4905de1e6c7c48a59165a30246168ea7102638d453f8ec9051e2f1c81e82dd0e5e2fd47758da3207e07ac77b8b6a9e9327845c08a6114ba2d3c8368a43143e30bc50c8f491b7e2b846da8f0f05ba10c46578c6517f23f4c5968f89169e3d347a78a6314be287c7338af31a562bac6c08b9911da2ee47908c271a5e085c5e1903d0fe637142e08c8918bd3f4e7e98a5898cb290c5c08eeb0d8e37624e0cc8319da27045bb8cfb14a22b545138fe520ba28645a78a431a22411c6938adf0d821d2c8318cc11f4a36d482a8c2317761cbc1da88c1002606ac44b8b2915ca2bcc5f78e8916062bac6c08cf31a76334c5cc8bb91746357c7c4833518c927066418ced19ee33ec5288ad5144e3f9482e8a19169e290c68890471a4e2b7c360874b19923e946da9055177623040098ae515e627044608ae516062cb45dd8cfb20ba29ac7f289e113922dc4611836f112e2f34422812f1caa342c71489b91c3a1e1480d8ec90d1e270c6bd8acb162241844cd8ca50e9e36b2830c8c115ca2c0c8308dec939323045728b0317762d3c57589c90c5a308c5e69061108937266e48db4a0ef2cb44ef8bcd1a123c3283ac9ab1ca630247948c2d1d4e2f72839ca4105ba2b82838c9df15162a1c59689b51d9937266758b77001a33ca57dcbcf004a335a7c0c9af20c938d659689e102520b647498fe11d992b4e605898d13222b4a6dfc48515c13d265218b4f1702298c52e8a1f150e1a0c4be80131e9232f47268f031c1e192c7ae8dbea05f40bc0064d5f8c22357a7abc83704fe33d26a3ca990b96351a50ac5151476360a4e0cb03165a33ec82e8a6b1fca278459c833513922dc4611836f112e2f34422812f1a1638a471589b91c3a38843c289c12036270c6bd8acb162228547ab8cac93932cb45a78f3915d62ee45cc862d18460dbc44b8c65979a21140978e291c3a35ec5888ca4a0df320c7a98f291b9e38527a9cf5315b1417e525905f1ca6320c4d58f2917ba3a9c6048c2ca0bf292c5288ced20be3944641905f19da33ec5bb89e314a22b545138fe520ba28645359047169e290c6938adf133e418c82a906f20c641544cf8b4f1fca28645bb89e318ca30246168bcb1392271c4e18e35133e290c5a78fe51902278c781872f11822b9458183351f8237a44a08c891f02271271ac1550cf633cc11c8c23179a225c5948845025e39547148e2b1c6a1a946bd89c5161e3f047108ae515f60d9c2cc8dc9184e053c4908d9498cb267c5218cfb20ba29ac7f28c651e0619ec679823918462f344228e5513721a947f9506f9f12050c6608c23179a225c5948845025e395471489b90d4a3fcc4e389c3138a35ec5d88b0f1c422e9c8308f031b46055433d86e3099e19dc12a8aeb1b0233cc6698c87124228dc51d87790e7a2eb46a08dbca0d328c46ca4e539356320c82b4e5194c629745308a8716ee29c45a78a4320d6334c8368de51bce368c72890691ca541b652183b5153629bc776506b9486298c52e8a61150e29c4006867b12f23a0c7818e0f153641a66ee8dbf91823c2a524c62d17d53bd65818fc0a0c3230457281a71c7533065bb82390c5a33cc6608aea98cb267c4608ae516060cd47e08afd12823fcc6f8506394862d3c5bb858d20b21a2c5fc8c791e0625e41da8cd31bc53dce6e68c831b9d417e82f8c8319ee278c6768f731fca3e245288bc719f62b545139063169e250c4cf8fe51f12050c4f18c65143e10a45e58c09185931967b88c6520aa1a945bd858d1cae416480d8c7918461e8c3168aea98cb250c4cf8a1f1fe62f2c6048c2ca0c72b7c823905d209e290c5a78b8114c6297452f8a61150e2f747f28c8113c6418c63286ad122e418480d8bb11812308c6168b711d4e204c53f8b2d14b2249c567868b067a307463c8e0d1c1e32f454d8de50c963d7477a88c114913c165858f04a09f290c3978847209d419e084823b1c913bbe76689f720a5417e6418a5119da417c6418a5119da3f9450c8cf719063bbc4a1899f143e3dc421490569ddf4154430858d159e31e42c68b7b0f46290c4308acf18da2d3c4a1899f1dda3ce45dd88c117722b94581833515fa37b42e28ff71949417e6178a19190630bc6408ad519f6289c56f904719ee278c7b9905d20be2d3c521872f1e061aa47778ee9170230bc6408f4f14ba29845e38ad519f6289c56f904717ba29447418a9b1c9a419c5d882a71b7e20ac6575067a0ce302461650679e4a41843568c8918bd417e5ee8c650d5a) (ReplayFast.packedGroup 6 0x1a94445878518ae3fcc6a78f6d19fa2bbc4ec8bb1163e2c145808bb919ee2b94460898f015e115c0b98c151bee2364506498f9ea2368c8369011077a37927cfca4b20f2417c7b98f9e9ebb3b0481bc2c31d79337e5708cdf206e25f265ecbb90e7e40445724a45890a29127cfcf29131a2f745138a1f15be29447f28a1919022e6c56a8ced181230b47538f9f1812290c5c08aff1fca32047a78a5d14c22e6c5288b9713c6267c088850719c236ac67b86ad00b612ec746903f1846321411c8b6d197a2ccc59b8bdb19ae3dac7068a9b1c263d742ef898e997b2db45318a5f1b762e646988cbd0662331a7cfcc0b20f63e7c7ad87fd19ee399c6118e3515fe3d5271acf8915fe3d3c6428e3514862bfc4ef8bcd207a32cc09882dd0e5e338c25d8bb907763cd271acbdb16ea41ac572873f19c608246448c5e9f3f3ca45ee8c09185a3a9c6768a4317022bfc7f28c811e9e29745308a5114323e7c7948bdd181230b47538a4315fe297c2428e351e522f746048c2d1d4e2bfc52f8b9b1cce308c5228e4114b138d667b8b3913c22bbc409812905b211fc7498e3518122bfc583898d184635647128f2117b618c45b78cde9f3f3e247cf8f2917ba30246168ea715fe3f946408f4f1736399c611903f0412322462f4f9f99ee2bbc7cf89171772231c1dd873f097632245728c5716a623047a88c8505ba404466b8da320da0a646f2506b94862e0452e8a6116a623048358da320da334c6f24f35a02618f466b4f5594863f946408f4f14be12145228a591eaa2f347a881311caa3214397888b19c62ee479a9012a0f72e6c5978b2b19ee399c6114a4596ea18c466f4e6794c6297c50f823916da40d44bc8e671a5634bc69880a71489263e65e83311d8d41e65258cfb20be2b54513905d208e349c56f9079144e2b5467d905d208e2b7c6938ced1fca29444c78a2715aa33ec82e904715be1d2c6938aff19da41ec5138ad519f641748238adf0e96349c6768fe514a227042b68f8915fe3f9450c8ad313c22cbc52187fd15de204c7cf812905b23e8439f8e331d26272c4e68ae51ed23b345a988c1049210d432f8f031ac225f48198cae95a72f2c6048c2c93831d2c57f8ced14862e045288fe5143236d44be89c119da290c3a58db50026319c57f8a511fca12145698bcb181230b24e0cf8913822d5c54c8e0d097e30246168bcb1f3e41d439f8b611e9141d6521874b1b6a1a0c65e90751f3e2d6c39f8f4893833f947c4874b15fe33b45218a1913822d847d288c115ca1cfc7cf8bcb181230b24e0cfe51f1233b4521874b1b6a2bfc4e085911aca1a0c00989e11fca1ff44098fa117321f4c666899707c2309a6b2cbcb181230b24e0cced14861d2c6da801315fe3f944e08d6506b62e8c4f08b2f14321ff45778fa102520b643c28b99139627343e98e331d263a344cb8c271ed23b346b88ba911d6092421a8c2e9acb2f2c6048c2ca0f741542c6822113c2290c5f08b6f18460dbc71a8bcb181230b24c7ccf7131e08842b68a35146241547c4907b1666290c3a58aff1fca28646b28b3315fe290c50c8897179a32cc2718749108a338c7148bb90e7e0d745658ae5184e2f0c771897d0cf6178c2678db71b160b743298a7c9acb308c11c8b6d206a003433d897917de33ac7718d2b1b6e2b945f58bb10ca61cfc19a8b5b195e338c77683df0b2a1bac5dd8e2b1d2a38744ea8d64a0f72f2c6048c2c931f289c56a8cfb20ba411c56f874b1a4e33b45218a511b6a004c5fc898f1fca290c3a58db503562fbc81a8c2315fe33ec82e8a6b179a21144dc8a430e9636d40d58bef206a308c5e68e5511162ccc7f28a1912fa3b8c5728e4119c641ec2428b3314861d2c6da801318ce25f47f289c713862d945b08b6d1e06308c44b8bcd108a04bc72a8e291c5638744458d7b19c62c4457d4b659386271c2428b3314861d2c6da81ab17de004c63386831fca334c67982391846225c5e68845025e39547148e2b1c3a222c6bd8ce316222bec7d28b6517e22a6c726507b8e7e3e224c7d0550b1a3c8a83ccd1120f2263c67b899f13c62bfc6768a510a0e3fcc352894100b639547108e8d15fe40fc6118b6d060e08e45218fe5143240d433d897906623b8c6958ae5066a3e2483d849d146241545f58da916662d6c6718dbb1e0622dc1da8c27012a393283dd03f184641ec5d38fe5166639047668ce31b76308c5e0880d177222dc81a8f89184e00343af8bf4a0f73c6c82a5079979630246164dad9b4e35a4830cb991752392261ec389187927261108b751a3937162c68a41090a15b46a1801303562fe46fd8c1a9e433b344fc8e269fa735c46dd88b7134d37ee0b6802915193ad64cf89e3160e04bc76689fb1d2238ec75a8dfa9def1a4477b81e2955f41b45514f7793c62f3476589a70dd23ddc2b04e4f97d22db46ce8b5d172634c47098cbd1c9e025419886d11b162abc7634c6596663b344068ce29e1f2ec425c8c2e9def12e45d6503f9656138c6dd4bf598b636224c7c99f19c22f2c6048c2c99c304444098ce094fb29f42598aaf1d893b8e5218b5311823c0a720cb33179a138c72a888b1b752bee5dc8a191776230457287b1184e26a43af8dc3174e361271ac7fd09c63e826dfc4850ebe350c4cb80129e933e944608ae49f3f2cbc5778f9f19c530be6b08cae9f43))) (q (ReplayFast.packedGroup 6 0x311c625856715fe37446818d051e8629142598239097e30645958e2b160235bc6b88d37186616545a98cf915fa40345d38ba2948b267c57f8a45160234dc6638ee30cf53dde30c8391188e312c2b38aff13163e7c6e88d031a0a33b45288a1913663cec64b8c2d186e2b244ef8b331eee2d845b68c17179a225c0988845025e39547a18e291c721a944458a231a22267c7108ba720d621946198dcb174541ae4c589b31446344457f8dd11a060e446dd8d7112ee3a848358dd114963b6a7bbc391188e312c2b38c97186e3cec5648b33185a294457f8dd11a0634147bb8eb502b612cc60c8bcd149a290c098812f1caa3c447a1888b133e2194619872f1dce340c68288651e8630cc6e988471d56211c5dc8c711d523a6a755cda712ee3a842568c711d553b9e6218ee71f8219ec69b8abd16a612ac5518eec9d6b0e446238c4b0ace325c61b8dd119e619ec75a8a4b1dcd3ad61c88c471896159c64b8c371eee37446218a4b19e6003462d867b16660e446238c4b0ace325c61b8bd1141227ac4f78aff1a0634145268f911dc63c4469b899f10ca3ad47bd83df0b2a2bf40d38e3a9923336459c8b2f13c2294450c89b3192e30dc5118d110ae2267c6488d711b7622dc6548dab110e1d6c78c812905b22bf44ed89ff1c7532a64f086490d4a38b472b8f0d134d401e4f086ad122e401a648c9e11116165472b8cf9200d32fe24e8cbf19223cda4d4caff19e6291433d8b011dc634da715ca43149a29c41dd873f1a6e2d4c460906d1dd63bb46378d7d171e324a6b7c7ab1aba35bc72f808e96030cd469e8e659cca01aa601ca9b1bb12c366818a5114312e8e521872f1e063ba47758eed095239d473e8f910e5e290c5278ac50d22299c54c8a9b175a39c4551823b129a137c25985769b972ec43d48aa69447288c5ee4edb9772385c5058aff160e340c6828a4d1e22267c6ae8e211b562ec444387690eb6326c76d8a430e5e0e0478186a91b953b9e4f58a4d1dc63c4469b899f0e7e3b9a659c99f13be04c46f48eb51d9a27ec76f8e5d0d6931065dc8be91c0e374468183911d4231ac3d88d370a06310275ac99f13be04c413a8de91d963b345d381a703962f0471390531d6a211c58e8cf5177235b27bdca4319e625e4695867b1e7630b46828dd31e8630cc39788471e062d6c74d8ea918e22ee42568da71d422e644bb8beb182d3dde59989df1e7630b457f8dd11eee3dec0ad8c19179a32cc526812f1caa35c478886a520d53dee1c88a4b13663c247a18b3313be2bfc5268f11133e29147bd8d709eef37446818d0513663c247a18b3313be3cec6168a0b15fe2c1c4c58391188e310c7bb8ba302b610c439e8c1918ba2f3444b8a4f149a2f74422812f1caa3c448238e291c72385c352888b133e357456f8dbb1ae236ac7108bb112ee2ee43b4875b1d42326c3af8b0d1db53dde5258b3313be282c4d98a4d1e22267c7bd899f1666277c57f8b071312340c68283911b7635c45dc88b71d423ddc422812f1caa38a47168e391c2e388435289a71b56357444b88870ed21d6c5d88c9b1db61cbc66383811806363a835c99f1aba0d9c7104a459486340c68288c70e7e30cc69b8d178e5e331c5a99024961b1cbc1c08dcb18ef31dc6de4f099666277c57f8b07131a262410481311b7635c47668bcd116e269c42886b11cba3c2479089fb1c4a275c6f44f7b9116165472a8f7a9db730cc04080ef1dbe27fc76d8d0d161a345a638ca43141628243978ccf20260ef46384f559fca294450c4f5b93c6267c08885071b553fc64f1899f1fe13e7e4dd8f9e9f4327845978fa11b7602744458e551d952ef64bc8cf296971ab41048de91aba0d9c6b84f2394be287c63c8e7716963c8a81bcb75206d40764ef812f08fe407283dcc551c493f7e4a68fde9a9f2904242856d0ebe36dc82fcbe31b0941e66448c569f3f320c5258f9f20f2417c7b98cfb143e2b547948bdd1f02343c6768a4314be29447f28a19173630246168ea7057a060c6a7907b177a3ca483d8bdd181230b4753818319da290c7f28c811e9e2e6c4ef817b1d9604c44228e551a1612ec6448e2911161e1462b8aef19ee32147338c230e9235ec587903f19c63d6c5dc8f511eaa0b7439790131f1218f41dd8cd6977b2f6c5de89c70ffa33dc5ba8a451cce41ac7c48c2315ca258c580873f1f320f7c3758e291c56355470e8d7b09222c444d48e270fb232a25ded07b1e522f746048c2d1d4e060c15e8ced1fca294450c8bbd1e522f746048c2d1d4e060c15e8a4314be3f9450c8b9b16ea2914733906b1f12308c572874912c62c0439f903f07be1bac7148e2b1c6e35546a98e1d1af6124442a8a17162226a476a8cad0eee35b25deccf713c22bbc409891702521e1425d8c891aa63a3462b8c811e9e32145de8fa119fa2c045dc8ae511823054463808105123e2466b8c05195d30567a882dd1b1e3b8c3544d4f9736353c5978b2b19ee399c6114d4f981233b467d8fe514a228647948bdd1f02287c56a8d0f185a3a9c5138adf1816353c5ed850713c60af460a86ad0412245c7b68aef160233dc5728b7520d530567f28c811e9e322462f498f93be2ccc7b74f9596560cbc7ca4cdf8e5e337a81bd0371e45353e28389e303060af45218b8114ba298450f8c8114a22b545998f6f026239546858e931912) (q (ReplayFast.packedGroup 6 0x2bfc4c58f9f1ba2340c7aa8d05164226a45288a1917a23cec64b8c2d161a286c3a58dfd0722311c6258567192e3cec4d98a41172e37446818ba513922b244ef8b3317d60e446238c4b0ace325c79d8a4113922b245998ba514e21d2c61689b3172e2bfc242856d1b6e1a0c4be81ab17de40d460b8bcd1caa222c2308635013e369c5cc89771fbe3a846df859106b633cc5af8c6e97d7310c7f08635013e2fac5e681311e2e37446818d051ba6328c74d4beb8722311c62585671e7629044e4874b185a27bc4f68d031a0a374c60b8c19060e2db481a800d12f233ac6958db51b6e28c43298e9b17d636a464d8b5d1786371c6818d051ba63a6c7408aff05520f446dc8e851f3a34dc5718ca29b8f3a8410b8dc70b823c5c6514dfd99b22ce459789e1028e37f43a58391188e312c2b38c971e7629046e88d031a0a2ee47e383bb0e7e34dc6a789e1165e2ce43a58a4115fe2c1c4c68eb306de2f340988d0b1e861e146198ec905ba140c5e390231b6d3ace3a58a0914823acc0988f4318660b746db8ee312f9353e56482211b6a3b8c4be4fc797722784597874b1e760e446238c4b0ace325c4f589ef14822bfc6e88d031a0a310c242856d1b8a36dc564868312fa004c6338fc70ebe353c6c18ba70b9609fc5e08d371d9a04c40978f431c3a30c45a38dc29f8f0e446238c4317722f446e88d031a0a3a8462087b1186634dc7a1827f0262361451d8fc69bfb37f4597874b1e760e446238c4b0ace325c5208aff1a0612142b68dc51b6e2b24341897d002606ac6338e950e9629042428db70026319c4be8be90d0639142b68f3b185a27ac4f78d031a0a3bf460b8bcd026204bc7a18e1d186630f42568d371a9e2e9c69f4e959d423a545e689771caa222c6d34e9597ee3cec6168d031a0a305c1838e951c862cbc59c8a1b13d627bc57f8b07131a32c40988845025e39547498f431ab238744458dff1a7e369c5a38ba7173230c48338a99175a20c2658c9e1165e2f444f589ef1d9a32c459789e11d9a2f0410482751b4e34fc6b68b9914022c947e38d47186132c66e98e9b1d522f046e98f451e8632c46198a83056230c46c182b308da322a74acee31a6d37f66218dfd0e9629046818d05072204c40978f431c3a30cc69e82dd1a6e36dc771897c9bfb37f45048b07131a2f348248ecd1d6617ec69e89f30b8937f6564858d044234746da8b6f0d0625f40098c171c862fdc5fc8c1b178237f457f83351a7a17140358e951cc236b26fecd371bfa2ec416e8c331e8608240688da720c235aa6fecdfd041203446d38b9912ee39247508ba9152623ac6b48bad174e321c2818c449bfb374c74d8f17194526a66768c910c320e446238c4b0ace2bfc7cf8dd11a063d546828dd3135233646fe8a5114323c9c4c58c97161a3cec4d9839106ba1cfc69b8f7713c22cbc59c8aff160e26344c49077203a3e8462a89a71c4a29144284f77959208843a58a4116a623047d24f279e4e082478b8ca31d3537f630c8391188e312c7cf8dd11a063d544d48cd913c22cbc59c8c910ace2bfc583898d131633b46218a5114323cec64b8c2d161a37145649077203a37f42b6874b148241dc7d08c17173222dc1838dbf1d4137f662a8f271c4a29144454efd8e960c1c7515023a0463642759cecd0bf627cc71d8eb31dfa37f2751c56d1482209c6df4c8b8976282c5048c8b153a3a8a7f0c1e11fc21182637ce0d15323842590ca51143226cc64b8c371445291672a8f209b8b1d2c6e249a999da324452086190722311c625856713163e7c6e889a91e76325c5868a45090a0e446238c4b0ace325c79d8a4115fe2c1c4c6874b0ada350c0098bf918c62b244ef8b331642340c4d98391188e312c2b38c971e7612143a58a410ada350c0098bf918c62b247848b3303562fbc633897d0d0630b457f8bb918de2db460b8bcd1caa222c6dd8b99116e3f7c7508e110ebe3dda637cbb91a0634147a18a0b14123b8c55e8cd31a6e03bc14b8c330c7a333c6374b219ae20f7c44585950dd639547668bcd1e4238ec6ac89fb1642275c57e4a45988629143a58d031a0a0e4439f88c71a6e3cec4d98a4116a623047718fa512fa08846db8ac905ba3c247a18c32948b29145648b75044234724d4cf9f1ba2340c5288a18948b2bfc4ef8b331ae20f7c4458fe19caa3f847664b0d949e29348238ade9eef172c6c24c638b1a40da6eacdd31baa318c5418c3098cb2bfc352894100b639547108e8d18c932466488f9f1ba2340c4d68a511431324630c8391188e312c2b38aff160e262c4c48f9f1ba2340c7aa8c910c320e446238c4b0ace262c7cf8dd119da3ddc5aa8b75161a26cc64b8c37144634444cf8a4510ca26a44df8b7516aa29c44c58a4f149a290c8238adf0b1a40dc3458bf912f233cc66984bf1c1a2a6c6f349a9988626fc5388aff148626a46f483351a6e2d4c4608ee31dda19ec6798cd3097e2aba4d4ca43141628244df8a7115fe340c6828f4318661cbc4d484b3047212fc7158b011a6e2d4c776906d154529161c8899f13c628245ba8b55188e2bfc583898b149e29348238adf148a163481b8c1d17f225e452189bf16aa29c45a584b3097e300c6f24b4b96ea33ca522cc43148a1ab45a58de91b562c4c33f875b1bf23a4475b4a45933e278c79d8c2d141628244f589ed137e) (ReplayFast.packedGroup 6 0x26d47705039969e40e2711c7350d8a388a67fc9e319fd37160d38e20954f278c5d884b9154d396e3528e5512822c1c7658ecd039639744fb89fb1cb62c6c7104f9f9f3e37147cf8dd11a0629545288c909b8b37147e28dd11a06341462f8f4e9b8b37446818a191ba2340c6828bd518be3d3a77cca9b1c1941b65c08a5d14c22a6c8368e8316d23be27ccc73f1f3140c655e8cd320613c8e52f8c79206e3c8a80ecd71116e36ea676c97915e634ac6ca8b5b14913de64f1812f12823de2648cf9f1ba2340c30c8391188e312c2b38b2119223d546768a1913160e446238c4b0ace325c61b8b0d1e5e3cec61689b3135a3744681901d13160e446238c4b0ace325c61b8b0d1e5e3cec50489eb13da37446818d051ba6278c4cf8dc51ada267c4f18391188e312c2b38c97186e3cbc79d8bb918de33647b884a11b7e3acc1c88c97186e3cbc5dc8dbf1672267c4f18f3b185a282c50489b31312340c682886114622b2456d8d3716a23ecc7a18c330a063e746ca8b6316e2305c1b78bcd108a04bc72a8e631a1638a471686a50f421e146e58ec9178e36443548e0717d2366c6ce8c6b174e2edc7108d151da62c3c3a78d069ee30e446238c4b0ace278c4cf8bb918de336464b8f3b1a0634147b88ac916f621842c68ec118f21e8c5af8dc718663d0c3568a571aba2c5c7404d6d9ada3f1c69b812117a21eac6b784a119b2418c5648e9b20923aa435681311a9a1ba43ad8ecb1dc240ec58a4bd1988e312c2b38c97186e3cbc4cf8fc71a6e07ac5e88d031a0a30cc7a18d69162e37a433f90529ad3311c6258567192e30dc7978f3b1ad2267c4f18c471896159c64b8c371e5e26cc4d68d031a0a3f8456d8d3703d630cc7a18a571f662ce44954d6995922dec430858d1d823b8c3454d6d933e278c4f589ed0722311c625856718de33646b68b39133e278c64b8f3b185a26246818d05072221845188ac9165a3dc456d8fb3094234dc7a18b5118663e742818d9516c62dc460b836f179a211472a8d0b1c5e1a9402a87851b963b245e38d910d52381c5f48f411b3636746188c6b174e17ec5db8d671ad20a9c76b4d6d9ada3cec6168c9716462c5c5968b2716022b2460b8d370b1a3b043168b511cd135b66b684a11add35b61c88c471896159c4f1899f18de336464b8eb31e7537164c58391188e312c2b38c97186e2c347978dd11a0634146218dc51ada050c79d8c2d0722311c6258567192e2ee46fe8cd90942303c4f18391188e312c2b38c971e7630b46818d0519662dec5b88ac9182e0dbc5e681311a163d0c3c28c331d922f1c8274cb397720e446598d031a0a2ee40a18f4317d630ca6b6cd6d192e30dc79781431bfa20dc3088d371a0634146e98e9b16062b8c6514d6d99b212846b68779106e18446198d3716062b8c7bf4d6d93c6311c6258567192e3cec6168d031a0a36fc6b68b7b16e22b2460b836f179a04c46858f430f0a30cc7648bc7209d35b60a18d031a0a32cc7a18beb186537166e28bb9106e184469b8d031a0a374c74d8b0315c6328a6e2c98b188e2c340a1899f13c637143568a571aba36ac5918b1717621da46f48c9b174e04246c28403187e3ce26e2cd031a0a3c5c6e98ca31d3540766888a410d821d2c80e8391188e312c2b38c9713162c343a586c114823cec6168d031a0a37142428d4300262bcc5fc8c8b17721de441b8d37160635b47448cd9180234245fe4d6d97a227ac4f78c331e8609d46b68b4720a540766da8cc91886004c5648af317f2277c6458bb9203a29046da897d1e7630b46e48c19179a3b8c0978d371c3a34f280eccd918023f8480e80491a12305c5b8862d169e2baa80ecf3b185a407483b8e1d182e34f45b8862d1abd3c361b78aed1e19357e69b8b5115d52ff660b8b7117f9342683b868f1a112ff6579862d169e2baa684c9df06de2f346848ec89d131de4360874b148212146a181ab1d122fbc6758b7717fa334c5a78ee9076a357a645c6c11e7630b42b38d051ba63ce46898b7716fe2dc45cc892119b2305c7508e9b06de2f3444b8131108a3aa471486ff15953aa66458ea8a093412437788451caa01546b3867f1c753f1e5818b009cd331e43d18d929d673acc59c899f13c6340c682839115b63ecc69b8f4316a230cc7ce8d810a06344c5b1892114863bac7348c7f1f8d3ace5648d4f96f616347608c790f463ce27e3cc6b1b353e7677181549f6728240988fb31fb13a061b38de89b8f21845bd8bea96bf2ee46818391061a143c7508d3712422d446c94c6f992e3cec4f589ef1bfa21845188ac918de2ddc5a88d951dc60552637cd37066a2c0c56d8afd163217146e14adb866a3bd45818deb025e2b6a6dfcf3b185a325c607cb2d164e2b2460b862d169e3e0a659cf3b17a228244f589ef0286340c6828a431e7240b43d188c118f2316c69b8b031966303a5f5ca430e5e40b26fecb7714863ce481682ff15e60ed45f78cd31bcd303e564858d1d8140b65a7902d1dd5295e4f18c4b0ace325c79d86ad0262401c6d58cd90dd23b2c8318ac894ab18641c88c471e2a286452a8a571a4e411c5908c4b0acd411e8238993181d3c5678a8c37192e312c2b34c919f3e37446818c91135a294450c4dc58ace3cec64b8ac91b8a2c3250dc9df1d9926a64ef9048992333b46488a410c320e446238c4b0ace))))) (q (q (q (ReplayFast.packedGroup 6 0x2b54505904715be2a7c8378cc30d8228fc528874b199236d45619054a0af204c82b4cc39a0637447298a0b131634446418a9f20de3f945138ad5208e2b7c7cf8f530d5a2b044f18cc319ee3e0c7c48dbf179630246164f83922e04c435689e3169e3e0c4f189a31ed22f348258b9d18463fdc6574f83a0aa3e0c3168c23203610a46068bca9bf708fc6ae4bb7962e29fa83dc14320ce0cf482c4d5793c603f46ab4cc39a0637445288ad518d2330a54fcd031ba2282c6418f5313162a7c688891720f6320c7f28f9f1ea63f747c48a2715aa282c8238adf176e372c82a507ba0f633da60dc56d0e9636d400981ab17f216346fd8c1a953f340c6e88c830d5a3d6c5e58c0918593d4e7a98a551a0637445138ad515b626b68238d269fa7268c2748d189ea73d4c7e98e53135a286454f8cb516be37427e9cf531a0637447294e8b9a163a34745898916663f4a5c4cb891d5d346668c8bcc9ea73d4c6e88dc71ea637446818d051ba63a6c78b8ca29b8f340c6828dd314322a7c65a8ca31d352d7e6818d051ba6328c74d4dc3801e370a683c2210ada2b247168c429da71d2c6348a3f1ba23e945a98d371ec2370a716c4e915fe268c4ef8b871bd537568238ade9827004c5f68bf9183605b46094d7995fe268c6bc4f2185b23a4c5e68f209d832da47814f539ea6289c56a8adb208e2b7c7608c8314a23f9450c8f9f147e1b043a58db519922b0c82a4f85947e332252dcb4f14b61cbc7c24ac3969e1a0c4be80131e062bcc6488c23179a04bc6358ae500f63932813cb75204d34563a58d42976f28fc4e44ec1a0de3b045288c83144e2b5456d904715be3e7c7a98ac1176e28fc68a8a3f15fe3f9450c8c81134626344c589df1666372c7c484e915863884747812f0dd62f346118b6d1be637540738ce320a61cfc7164d15939241525dbccf70ffa3e346048c2c9b3705845b78f5c9b9715b451f8aff134640bc6118bcd025e38841a58e269d832bfc5288c831fca28646408a2715aa2b6c8238adf1f3e268c7a98ac1147e3b047c484e91c4211fc83d8cf71b962bfc4d184e91c421bac09789df16662b0c5e68d7118463754463873f16da38b48294dcb93924152716cae501c62d4c7768bef157a12ac65a8ca29d83320c57f8f9f13463b0451f89c91c5a4152760ccf720f604a416c8afd069638ea83dcaef181a2f2a790caff160e263416c847f1d263c8483d4e2d9c5a15b451f8aff1c8240bc6114e2d97963024616502f8e9640bc81a4f539ea626b47168dd11a06286454f8cb51ba23b046814e2d9ca63d4a801c4e920063a3c02d4f9d8212348a52dc1430ef2344a68cce21025d3d4e7a98d191ba2340c6828f1714b534667a98dd11a06286454f8cb51ba2340c6828dd319463a6a7fbcb710c5a3bd252dca5b1ba5370e4d18b031bda2bf42e28ff71b853d5e1a58e3a9e87250470c86a51caa050c4f18b4f0ace3cec61689f113d6268c5e68c6b182e34dc5b8862d106e364c3d18c5b1e8633645968ecd1cba2f04501834b0d9612945d88f569e872d3c6604fd3979a3f4a760cd051ba6328c74d4f53944e2b5456d90471a4e3d4c6418a511316344456f8ac11f3e3b046348f9e9d83330c67b8fe51432388c82a8b7b10c216347608c790f4636947c48f4309d2268c35289411cae388458b8b511a313d0e7d98bcb181230b2609c0291bbd335663c8cd5182600a47424b87958638ea813ccf31ce300344bc8c7919aa304c0148e70958713a44d18a031585301e5218b4f1182409c6034da59b4a3ecc5e58c09185936964a08c6b19762b92635c9a3001e2c0c7104e23998a2f2c6048c2c9deb050c833887315d5412e4f180fd2095330e5bb8b4f1702330c4f18b4f1fca28644d18ef51efa3e242748e231b7e2f2c6048c2c9deb2ddc4f18b4f1fca28644d18cc7184618b41838cc1047240d40a1800d0cf625e46508f891cf6381c5f48af31a5639b411f8d95149236a46ae8b5d1282379477a8ae50242053c03d8ee518d62a0c6d24cc3a0aa2d54430858d1e363b043458bf918f23c144bc8ddb1a762a946f14e2396ee278c640898d13161a944a08e551dea38845e68ae5162e308c766862d206a17ec4bc8af31b2a388c0f590529efb2ddc4f18b4f1fca268c4c6898b1756050c6608c231652225c5e688451caa38a44dc86a50e92270c4e28d7b176203f45878f7d1bda2e9c0078ae515f232ec6618d849b4b2e1c6d24cc7931a262c5e688451caa26e43528ff09df31a2c77c8cc697d71de45f54fb388523fc25a8c9e3102610a453f4cc5965a278c409842914fe33147f84adb990641727a9cc831ea6262c5058d1115b630b46418c0895b7289c56a8a0b208e2b7c5288c831fca2bfc7cf89a315822f2c7ad850719c2250402d8cf71c423a34274903f1f12308c72c9055093a3c6a6bcc4e915f9331e5fc8de6984f320c6044e5996da08e41838a1913462bfc7ad89411c42003c5728b5309d23e241a58ba700b63a343528e591caa141c4f18c8116663b34671901d1b762ee46138b990ebe331c0408d78998f414c0718cc71c9e19ea505cc8320b93ace62d8cf49b7f268411f89c49ee32d3c6b68c6e99232dc46484c6f96ee334a6b6ca43001a19ec6758f030ae62b824e7cdab139e29fa51bca3715d540b64608121205932463168aea9ebf0acc7af49b582f6) (q (ReplayFast.packedGroup 6 0x2a7e3a5858d182636d252aca550c320e446238a9f1542286478a8c4b0ace3eec4db8b21161a3d546418dd115823e7c6e98f33169e1b0451f8567192e268c79d8c2d13d627bc68283910e96342c6da8ac9002606ac4ef8af317de32446458c6f182e33645948d091b8640847774dd38c320e446238a9f14aa3d545508a191e2a26dc625856716422c3479d8d051ba63a6c4f589b313de341c78b8ca29f773e7c54f8a550c320e446238aa114323c546258f551906159c59089b71a223eec7998c2713c6325c5868dd113463cec6828ac118d2306c564886116f6163482c8c790f463cfc54f8aa114aa286479d86190722311c78a8c4b0ace325c7cf8ac11a0a3d5464189b716422c346888fbb1e66309c60d8ac90b1a416463c87a316f621846348dd1134627ac4f78d4f1976399279fcc43047e13a479f8e5f081e24bc7a28e8f18662c0c7f78d36983731a44f18dd1188e306c4f589ef1b8634dc4f189a313e227b47a18d49106e412c7a98c9b1dde20ac4a587cf0476038c63b8d8e984f2d3c5508a19136e159c5908b0d1eaa18641c88cd916ee325c79d84b319e600344bc8c7915e6309c63489e313463cec6168c471a7e2ddc6e881431976330469b8f61182e2c0c68c4d3f988608fc2748d3f1e7d309e82d8ac89f7718641c88c47153e2a8452a8a191e2a2e6c6828dd31d363eec78b8ca294ab292c52a498b98122f6a802d00515b129566818dd114aa320c505898b184e34445c3905514aa289c56a8a0b208e2b7c7cf89a31f0a41bc57f8c0d05b211fc57e834b1c4d342e51f8cc8981b320c5138ad51416411c56f89c919ee2bbc6068bca970f2a7c6818dd114aa282c4c58c271a22289c56a904715be1d2c6418a3f1f3e2e1c6858d031ba22954505898b184e34445c389df144e2b548238adf19063e7c5998f2115fe28fc6e5902f18e63f4c6114f2199ee2ce47908aef179630246164d0ba0de2d3c6f58db5002606ac5798bef192231bc6118cf716523f946408bcd026204bc6858c6b0f0a2b940718bb6970f277c6e88a2715aa2954505904715be3e7c360856d20de31cc57f8b869a5b40d45b68d2c976f27847868bb69ca72bcc6484f7587fa3dd26f5ca3f0d823e924e4ca3f13912e1e27489a3170e37aa613cd031ba229546418f9f184e31cc4f18e5319ee415c6fd8429179630246164bb79912317c6194dfb89d2268c6fd86a51282395c5db8e209ca7340c6138c731ba2289c56a8a9f14aa282c8238adf1ca6320c7f28f9f1af2278c7cf8d03184e31cc6e88a5519062f7c4f18b870c912f7e6df8bcb181230b26bcd0550b1a35e48378c6f17be41626bcc9e3131a262c57f8d792006141c6f84c279a0637445138ad5153e2954505904715be320c7cf8c2720de050c7388a551a0637447298c83184e41bc5a78a2715aa282c8238adf02863f947cf8e2319ee3df46608cc7184539c682a8b7b1ce2335467b87a31b49309e6418c2720aa39645138ad5153e2954505904715be3e7c4d18ce119ee12cc8134e59979630246164c2794aa2bfc5138ad5153e282c8238adf19063f947cf89a315422b046138c2d1796141c6708e4119ee39646114e7196f639c46374b6996d22baa6a4cba90212352464d4f57934619244a08f571c413d4e43e84a11ab9352607e87692096352471986489837310c11f84e91e7e34fe5c382f49cbf21f42508f3f1aba397c34a4eef965a2ce46198f4502623bbc7ec4e8b9d16016a732cbb91a6e3d845818e651a7d30ce62c8c32a00b303455d4adb95fe37a254fca4b153d41ee2c6907aa007268c8014a9f953e295652a8d031ba2289c56a8d2715b6411a6fdc9a31bf5406e4f0901a980f3b8c0aa8143180e2d8c65d4a9f8c320e446238c4b0ace2a7c590898b161a401460d8f5316f61b0451f8d1c9ea740144c58a9f0c320e446238c4b0ace2c845868c1b1ea61d2c7694acf93be2cb44098a7e9da71b042b3813114a228fc5a78a191b6a3cec0098c97185a2bcc5648c91179a305a60dc6190722311c6258567153e2c844c58d111eaa320c7cf8f53081e31a460d8f9f18d218641c88c471896159c54f8b21131634448028b0d1eaa320c7a981431da62dec2c68acf18f21e8c65d8bd89da737444d181310d5a18641c88a51169e286479d8c97185a2b245e6904b182e3b4c64d4c1b988608fc2748f3f14a22862769cb710c5a0c1c77a5005953e3d544c586190722311c625856716422c346828f531f76294450c89ef136627ac79d8f331a0f18641c88c4719063e7c7ee8c43147e312c2b38c971a0e268c0988ac118d2401466c8ed3183627845978b3902623d9c5ec8f091fb21a3c0718eee9837306c5645005985a325c4e4902f15922f3460b4fbb8c320e446238c4b0ace2c844c58d111eaa320c6e8898b0c320e446238c4b0ace2c845868d051f3e268c3568ac114a228644d98f3b1e662bfc7ee8fbb188634dc8258de919360d2c4f18567122e1ab4802810915fe37a45d38b53185a325c5c08a1d041215d48298ac916aa12742c68c6316ea1a2c19e8c1d18f238f4833840317323c6c60b8f0519962cac6ed857d1b4e36ec5ca8d85013e252c626500599b215c48028f18a0a72bfc6f48ba713c604c43568b33179a35447848ecd182e1ba44328bc1206a3534829800d17620e247594a9f9a0637447cf8c83144e) (ReplayFast.packedGroup 6 0x308c5d38ecd1d96338c6dd901d206a2f041248bb9139a3b640068f0f1d6531966398c651e9a30246164c6598ca30246164c6599f6277c82e8bcb1a22411c693899f18ca3fc27a6ccfb20ba2f2c2838d109eab30246164c25984a3a5c4dfca831851295652a89bf14963d524dfc9bf1e9a3d3c5ea8c5e9eab29546408f4f1eaa320c6e88d0314323f1462f4d019bf2072c6804f559eaa340c6e88bbd1902289452a8a6314ba297c5308b81169e28fc6ee8f891f3e2a1c67b904514b204c4560907094b329645bd8ce90f363944672504594aa32047a78c8918bd39463458c791c123c0c7068e0f0f462aac6c083a30bda2a02543ca251f3e29545de8a3f169e2e046408a5d14c2287c5438fed14b239440988bcd184640d4006867b1d063c0c5558db29ca33d3c6448c5e9f3f37747c48a55177a28947aa8d031ba229446408a5f1f3e394467b904514b227945968a8b150e3bcc0988ecd0bf630c45608e989de73d3c6448c5e9bbb2ef45128a3f169e2e0452a8a5d14be29845438f9f05de37746748f2b1de537767aa8d031ba22ef46408a2514aa29646ee8131122e405467b8f2916e22f346114f299e522f747538af5159e0a3c5608f509d4f3a9c6048c2c9de71a2c5fc8f031c1a2aac7794af585de28fc5a78af49bbb29546408f4f1912317a57ac0cb0ef22b8457a8d80a02b0bbc51f8b4f1702298c52e8a61143e2a1c5bb901519e6003433d89791d063c0c7078af31556377465d8f0a977b292c5de906f14a23f2a5decbbd144a267452a8f9f14a228646818dd119062b945288a19147e320452f8b75206e3e245658b2b1cce308a565cf2917ba2b2c7948bdd1f0233ec7ee86a7057a060c10486251f322a2c5438e6718461d247ca896316222c3c6f78ce3111e197c74c8faf18612b2e7538c0918592b9667b8f2917ba245c5778ea7181230b27cccf991656399c6114f999e522f746048c2d1d4e060c62b8b8114c629747cc8ae516a6399c61187491f2a258c5878acb19c62f0c5dc83bb157e281c5c78f64977b29546448c8118be3d3a66fca3f19bd40de5ba8631206e2f845fc8431177926765258a59133a3e245128a551f3e294450c8d031ba2320c8378e931e522f747c08cfb1c5a04c47ee898f0d4d38b67948bdd1f0233ec51f8c811e9e12ec6048c85185a38b47534e939d2633da52cca5914a23f2c6414e2d966626ec71686a7131e05ec15e8183108a04bc72a8e631c62355470c8e1f111621546308e3b140617ec0c48f01163e2d0c5a38b3f19c636ec5e78ae519ae027c263807b0af23b748368f1e933b26746e88d0314a228624cecc8114aa3e7c5288c8320de286452c899d14aa320c80b8131179a399c6115017944a29546418f2917ba30246168ea71e9e41e464284bb166628fc7338c230e922f342718897108a3954714888b159635ec5e18b0f1c82369c0738bb91ea2032c80b8bb9052e23ec5728c8d077a404280bccd716f22e0452e8a610c7a405c55e8ddd1f55267667b8a591d2727945998f2917ba3e0467d8c09185a3a9c577812905b211fc7498ecd131e38ec35389fb134626727c7cb271f1d289652a8a2514963d5a512c9bf1e9a3d3c5ea8c5e9eaf3d5c52a8f2917ba289450f8adf14523e7c5288a191a0637446418f7319f63e047de86a713423c8c3568dcf15422d3c35689a119023ca45ee8a5f13c614c466d8dab176221f411f8f8915823d4463e8a511ca131f663e8a5920ca270c3bc8b77169e04c45c08a6314ba2a2c52f8a87179a05ec6478c231dc22ea481a82391782003433d8979194239ec62d8e0f15e634ac73684811afe36546978b850082038c5c78ee5077a3642832cea7181230b2550ccf7154230246164dcf9e46245c3568f9f14aa289450f8adf1452294450c8d031ba23dcc7de89a119063ca45ee906f1b9e33dc59789cf20c92a864f48bdd1d4e3c945504c7d8ef22e6c4938c7c9e4729546408f4f1912317a6e7cf9f1eae29546408f2917ba294450c8d031ba2320c67d8f811b9e1a9c78989a11e522f744f185311e461ab46d585071d4e30246164f2394e23d3c7948bdd14c6297425d9079181232146168ea70a0e060c7f986a500b63954746898f19fa29647918b75001a3dac8188f5101de02045728ddb19ad2a860eb8daa9bb72d4c5c78ddaa06329448184f5794aa3d5c6e88d03143232047e28aa09eaf292c7ab4aa198be3d3a7abca551eae289450f8adf14522a8452a8c8320de294450c8f9f1e522f745c08b4f198a278c50c8f2917ba297c6fd8b77169e2e044f18a19134632047948bdd14c6297452f8c09185a3a9c72b86ad026229ec6df89c519de2f345728af91762308c81a82390cf625e46508e0f1a5612045c98d2f1c262ad45568d9715823d4272bcc811e9e322462f4dfb94b237ec3568a7b15ca37d47c48dbf1d4e30246164dfb99023d3c6448c5e998b33dc66286ad1f663a9c6048c2c998b278c6408f4f1e522f745318a5d14be12ec6048c85185a3a9c7928fb3198a204c352894114b237ec72b8c6b16f63e245a88ae51eba2cc43458f1519ad273e4f48429139d37d65bb8df5124e31e43d18cba9e2b2e3c7074f579eae37446818a5114313d5e5258a55144a287c56f8a29154229546418f2915fe2f747cf8f571eb63a9c6048c2c95433dcc7de4a5594962952786cb271e19))) (q (ReplayFast.packedGroup 6 0x2b32823c9431619415652a867f159941be8378f41188e2f2c6168d0f188e312c2b38bcb148634a45868a5114e2325c5648b5516ea318c5fc897919e6334c25f8ef8a0df34a48378d291a22141c7a08c4714aa2bfc4cf8f5b18961ab44a0805b20f23884746903f20aa34a46888aff0a0e3d6c02d8e8d207e29548238dd1133e2bfc7ad89411c421ab483c857500b63a3425d850714a22bdc5288d0315fe26ac6558e251d322b346718cfd034e3dfc5918b370fa634dc66b8ea11dc6166c2218b8f0a8213b46d0505599b233dc82a8c231ba22c346cd868b1dc634dc0d38acca0df250c5865047944e2b54641904720aa308c56f849d1e353d066238f41188e41bc6238c651eaa37447bc8c2d176a343c79889d6a0df2b648378dd1189640142b38cd91f6e38546948d1115fa38546948a6b15b22aec6168c471896159c52a8b491e26270c39a8b0d133e30640988845025e395483c8e290d4a15d45538dc51d2d30665218a5119562f3460c8c1716da40d4183800d0cf625e46508bef1dc634ac2408d3718b62cd46978b031cfa39e473a899f0d5a37a45538ba7034e290c5278c250e5e2b143488bad14ce2a6411d85771856137c6144d2f897641e42ba8e97108e1cbc7768b5b1a5e32642368cd71efd326664c8e13077a2ad46cc4c5ba06a19ec7718d371606003462d8307133e277c6558ecd1cb62f047038aa7146228ec6a28d83174e37a425d90790aea2b3474b82b308da316466b8c849e833d046238b2917ba35ec6238bdd1e5a2f746238a5514162aec6258dd1188630b42b389d115f93cb6796905d1e622f24422812f1caa1a944458c4b0ace293c5268d271906310c4d789df132a3edc15e817b030635546e68c0b0a0e3efc2638fda979326bc4c78d25179135ee6878c2d15753d0656c906f1886312c802856719b23edc70a8d291a223d0470a8d2914d62b6455d8c2d188e312c2b38dd113be2954789899f1af604c4422812f1caa41e471486a50aea3fc44e28cef1d2e270c5d88dc49af7267c6e88bcd182e35ec81a867b1dc631fa6bdccab1912317c62c4f4198ba325c61b4c7f9fa234da4e8caff1666290c4e88131108a04bc72a90791c52222c2ba8ce317721cfc4638d371d2e2d4c4608eeb1e0631fc33d8f41206a30ac60b85fb0cfe138c44b8d7b1a322c444ec8b0893a3290c57f8b3313be27447668bcd1ab217ec60c8c1719c62db439f88c71a6e345c6124b299a52344453589bb165240a459989df15fe267c5a68bcb1aa23b3461686e91cb635346f98c091d1e320c0de8c42a053250c5864b2996662ca44cf8e5b1eb52ca66948943161937163978a55159a371433d9035182e225c5948a51174e069c8148ba296532ca46bd8b0f1bd937165218ee31e0634dc5828dc49693277c0888c97186e3ab4789899f1b561ab4352894120f2395472d8b13162e388456689df13a227ec4ff8ee10396343272dc9df1cb53cc64d88f311445343e6048c4b19b1275e4eb8bdd188e3cb44a18b33188e29544d789ab14a2343c09888451caa12ec83c8e291116312c2b38f91001a40d460b84e3112e35ec5878e2519c5343e4a1898f179a01746928d0f169237340068ead206a2b9c61b49d797ba2ccc6238a5515fe312c2b389d70262395425d907915fa222c4d58ce314a238924ebcc471896159c5ee8b3313be2f347668ecb173a2bf45e08a5513a22ccc57f8d59188e312c2b38ce31832305c5dc9035001a19ec62d8f911dc634dc0778e071462275a712ca43149e2ee42ba8cab18b232147128d3716a609fc4608ee31dda3ba4775867b1cea39f463f8ef71b3a2a6c5b18cd3154538965218bb901de0a5c74b8cd7108e1cbc31e901293af28ec6c4cd8910a6360a703d03512f234ac521867b16da34c45ad8f030e5e381a57ecc5d192e30da796cc5d186e312c7964e4f96da0f4472783e91b5135664c6820907be16543759079159a27e44fd8d5915fa275c7124e079d2e2b042ba4bb59a522ed46948d1113763d546238c651ef230b45358dd114aa312c2b38b4d1c0e34a468889bb1666277c5cf8bcd1d9a3b2c5ce86e91d162f0457f899f17563d6c2838c171282016c81a8e171c423a340068ba713f635c473b8c5b1dbe2ee40778c25108e361a745ce8b10ca2f0457f899f1a5229ac60c8c171be226e45b6903519f22bf41ef800d12f22fbc5538ba713f6316c6958c25161a290c3978cf51dda2ee45ad8da7173234c2703ccd918112ed64a18b0c9af71d246bd4b4d908a39543528f5b13713a2e57f899f13be3a2c6d54d8799ea2d346c34f7996662eac4ef8a5514a22aec5e58bdd136234442838a4f149a2c345218943133e3fc457f8f790d4a016c70b8e211caa3a345d38ecd1b7635c480e8bc113f62e645dc8edf176a03bc612884719ea0b3c3be8e0517ee381c6298bb30e5e211c643869115322eb44cc8ea1070236327aaca55144e2b546418cf71eaa2eac67d8b3313be3d3482e8bcb1a22411c5868d27133e3fc457f8f790d4a016c7208e171c4239547468c23174e3b346b89035178227ec5dc800d1dbe316c0778cf5108e3092632cd031ba2289c56a906f190631946818dd1190633dc7aa8cfb17562ccc6818dd115aa289c4ef905d179634448238b0d0a0e04446938989133e3fc457f8f790c921a9402d8e411c4238bc7198e551d1a) (q (ReplayFast.packedGroup 6 0x81c5d7500198be322447790009ee325e46248d7495d32cc40b48ae899e33fb46788ac119393fb656b8a2d1582317c63a8c9d17aa30dc61d905d1a0637440ea8fed1ee22b0464e8c21193e3fb45168c75186e3ab462f8c8904ea2f5461d8a211f12290466e8ad7151229dc5398c4520123fe4006867b19d639d45708bfb0f3618c45eb8e1518f61cbc6d18cbd1e062bc458283fd2031308663a8c3715822a247e48c2120e631127f6cc5f17aa2b0464e8c3b1a0637440ea8ad7145a417463a8c3715123fb45608c5f144233745448a7714e62b1463a8c37158232747524ac5988a40247fc8ac51cea00327f6ccd91f9230848398c4494433e2466e8a2105ba2b0463a8c9d1f5a30dc6108feb1fda327a63acac118be327463a4ea594963a9466e8a211fd630847f68c9ea017402c77d50738e5e33745258ea513fe2d3c781879b12fa41ca6d1c9ff19ba23045a98da318b211347d48ac69ee3292c7528b8119ba3fac6108b7b0f362d3c66c8f711ada3fe468f8cf29fd72b5c5168fea9d7f249c75f49ff949628fc7524d1b9342412c7a54cdd99ba3e265258ea499bb33745608c9c99bb33747c48d1b13fe2c8c58b8b3516662b0464f8a8917d23ff463d80cb08ba2fd46224be9993e2ec456b8a2d1512317c7fd8c8918ea2afc55e80d1186e19ec4bc8ead17d22bcc70a8d2115e22ac463d89b505ba194c6228f4b0a1e35ac6b38855066a26c24dac9b519e12ac622e86111e7127fe7c48cdd1a36327c4ff8d1b1562341409889df1d9934166448c5e93ff31ec065848519e22b044ef8ad7145a2a245428c4513fe2f0462f8c8918ea04c461b8ecb1a0a3ab462e817b1ff62afc70a89b10c2229ec7f48af097eb2b5c5168a75151229cc5428bc118be31d461b8d051d5a31747fd8abf16f2385455e861117ea00324ffc9df1d9a04c46448c5e936b277c5448a8502623e9c4da89b099bb337461089ff1f12032c5f249ff95823eb266ecc3719ba2b0464e4cdd98ea317a7e4cad7145a3ab47e48e149f133e2466e89ff15ae28b462f8ac118ea30dc7568c211f9238547d68be52086100c5f68db09f132b0464e4eff94063bfa69dc1ab147e2b8266ecc5f158232245ea8c9d193e31d461b8a2d1d5a346c09889ff15ae36c40d58ceb19ba34ec7c48e15156234e269dcbef1a7631bc5518a3f169e2aa47744db1947e2b8266eca3f13fe29d45448a73150a2b8466e801318ce39ac6a284711b612f9662f8ac1191232740988d1b18f63ff480949ff93fe346c5608c9c9843308456b8a2d17c93fa65bf8fe91a4127fe4ff8ac1193926c64d8900f03f927fe4ff8c5f1f8a2f5450c8d031ba207542b38c9719120bbc5a28c7a9a0b3d7c68249b5936a3412622cc451a092bc67e28af0989f3f1430c8c4f1f2e3a5a4cccfc51331317e62f8fa295473f145514de39f8a378a6f3cfc51bcd39367e28e4ca0833f147094af79f8a2bda642cc851f4530ee7e28a18a01f2b5c51689af144526c656b8a2d1362288a7d3c9a31f4d2ac65608ffc968b30dc56b8a2d144626bc4d88d0502622a2454289df168a2a247f28c3115823a62809cb2d13ca3b325f2c28f14453fee7d18c5f140e2afa7f5cfeb18bb308456b8a2d01ce288a4ffc9ff158232727e4cc2115ae28b43fe8a2293ff346c5608fa318422b5c5ee8a2d14ee29cc4ff8ead1c2a2ccc7e48a41149631744dd80e70ffa3eb464f872f1ff6402c5f2901304aa2ee462f8bfb19122b1c1048ab119c6403c7624d1b9a362b5c5ee8add145a2b2461d8a5320813f265258fa319e22b5c51689ff1d5a38545ee8c5d135e26c47e48c8918bd27fe7d18c3718ea317a7e2cfa31f8a317a803c99f165e401a59ec0ab16793b1e11c8ec69dff2cfc159834b1dfd27ee4fd89ff1625266e3a8859b19cd2c4e4ef8b129bf32bfc6f44b13960e04c47668ee116322c4c0e58eff133637e2701ce031711360e2b6874b1b062f8c6a14ebf96f63afa7f3cb03001e3f9a4c9cfdd18853f9e5a088091fcd30e66db8a2f15c13f9633f813113be17ec7668b19162e276677f89d91bd134466948d1099032f746878c2d157531665ba8f030cf6334a618cd05195629545428c309f4734147d18a5518b232aa682cd051a0637446408c391fc93f8e7f18a54932326444c6894313263ae2823cab51a8141e66949079208e41bc7a08c47179630b46878d291a222f2c6948a6b204a2e844dd8a43149a29445388c471896159c616899f15fe37cc6048c971d1e320c5648dd118862d545ba83351a6e2d4c4608ee31b463bac33d8d7d19a62af45b58aa51bc940966948a6b179630b44dd8a43188e312c2b3899f15fe37cc6048c171d1e320c6e88c43066a34dc5a988c1204941e64a18b0c935b289c56a89aca04b409481a50479a52411c8378d291a223d046238a5515fe267c7ad86ad128241e471089ab1a5234442838f5b00b63a344cf89410d5a41e425d89e315fe40fc71085751a52311c52a8a51161a2bdc7128cfd16ea2d545218a5114e22c1c6558b13166e2b344ff8e991a1a274c62c8c8519ae22445368bf91df225e47da4cfd99fa08e42c68a51174e2bfc52a8cab1b76338c80e8b99177241546398d031d422b340d38e991a6e0f845a988c11c9d33f66118c83188619fc5664e2595fe38846238a551316320c621867f159926ae67b8c430cfe) (ReplayFast.packedGroup 6 0x32245458b15162e274c6f48577174e2acc54a8e4d1d5e38427e4ccf114362cd47cd8c2505962afa7f5cccd151633bc60f4f1d951634442148c1f181230b282eca27190630246168a4b143d26b64d68a8b19064172636ce971b632afc7e24b4194ee32dc6528b41192926ce54589b314452b565218b5315a9264e64489931d393ffe5818ffe97a732145e94e0b9516293c5268e0a9a7722cc6444a7784ea322253ac71b191128ae2078c889a37245c6444cf182623222503c209191133363568c889f2712147c9502b95162aec7838bdd187234427c9ca411a293b061da8a43157a402c760867aa0172a6c52183b5201529b65458f91001a40d2783ca8b1e0d315e5ba8c57151629b45ba868b18f200347c9902b208129b653689591122333262bc33d14da22441988c57140e2af2815cc79001a15e455e4f938bbe3e4a828cb03133e41427f9cff31a21296e0a18a43169e2fac52d872f205628527f1c3071a593a965bb8abc9f5b290c7754a279516289a63acc4b0ace3fd266aca8b16ea33540068abc9b670e446238d0e9c930c2c2c88e4893ff27fc1dc4ae99912245c65c8abf15d22f4a4ffc5470d953f566258566990b2a745eb4c95992a3212571cae3190936765b68ec6943f32243568943143e2aec5e58bdd1b3a2b626eccb551bb132766278ad0938f050c6484dd58e9636d256ac8c11dd1289e5138ad514163752768c9c71da13e265bf81211ae9271e4e38ec89c27302c56f4d9d9eb634427f6c3b51fd92f9e6ba8be71b393fce4cf87351fe53c1e55d8bdd161933065a786c11b0133b6316823919da40d251bc6c1169e28fc55e800d12f233ac5798a371b693f46644891715dd2826644813113be3b2a7facc2d191204c464b8ff49de3322409889df166a3b2a762c4b31d8926264c48abb17ba3bc280dcc89122e406a826ca430e5e413270eca1f12862aec5258bcb1e76267c3568af70722387474b89e31eb63ecc4e28ad9141233dc6419059131528265a78c471286267c621823f1d3a3f44504505996ee2d3c5268b8116aa1634430905919821a2c19e8c791e0e00347078abd18de2a947094a098e5e290c6238c4b143e3c0c77481551412374469b81eb1d762dec5bb8cd91315387650f894314962f2c4cf86ad19dd282667b8c8320c6262a644cc8918bd35de54a8d769c37386c70e8a089b070ac46c14fa58ada2d4c3a58fa49413003c5818a0895133a1c4214c3f987e001a52ac6c10e9628fc6da4b9397261fdc5074c13950a304a83cca8520f13cc65428f30984b309452a4c81950a3202687ca851a1d3d065428f4094172a145055027950a409a66aca8519a93e465428f909cdf2a147374e979d2e2952625ca851895377e5428dde999b2a146664e11950a3842742ca851d092a365428a8c9baf2a146eb4c2b98562952705ca851c15320e5428c8299ef2a1467b4fed9536283a7b7cf051c1d2a5e1108cde9bd72f74688874b17ba2b646f58d10a09b2d3c8269058999329046644eaf952e3aba523c9e1148e3dba509c28f1f85404e5239012937f2f544df4f9b9f3629525eaca5517aa3e6a776ca430e5e284c7764cdd9c2a2c327accf5914a92e465428c4a9927317c4cc8bd515ed2e0e5ab8683035639345c18b9119252b065118b0c9d33250c5118b0c95172a2c6554ebb950a2d3c7c890691e71291e0988c8918bd3bc64a18b0c9f373f147cd8c569a4b33bc6884f7593ce0acc59a8ecc9a2b15b468a4a0994123dd2696c2391a5940e65df90389a3b088468e4cd1967e06246684f0d93c23c3253ccd2514f12c2e5858ef09e0b291c7824a3d947a3aea5d6ca3d175932ae6558ac11d31315e6558c571d31266656085749f8b315c2ba4cbf932232fa7ecc9df1fb128561b48a149f4b28fc7d24cdf85ba337a6f5cb4f1bd5296e5218a5a9c273f147094a4996e22922831cfc520c533be4f18ceea00f15c4803504b9342412a6abc9a11aad3d9e4f28f669f1f27847c74adb933e2b6a7b4c9e51ed12c366948b0c937f2bdc4df8998995732ac52aca55150b2a1466e8b551fda2a247c48c9d1faa14341858ce9170227fc5a7868b1b663c0a7eaccdd15123e243cd8fed16aa2a145c089ff169e36d47ea8fa512fa16446d94c9d9582327463a8c371d4a3eb26d9c28b1b6638327c4cf8918be32243568ac1193a3f8c6788d1b14553e267c48c75186e2b0464e8a75040e3a947d64a7581263374544879b14ea29dc69d8db118da1a0c6748bf31e392a2663a8c371582327462f8cdd15123e247f58fc9188a327c8048ff9001a33ac7a58c75186e317c6448ad7145a3ab470a8cf11582327466e8fc9193e2dd45448feb188a40247fc800d18f226c45448ac118ea30dc7f58c4515ae28b47568e151f12317c5ea8c9d1876340c6e881d50ace32246788cdd15ba30b45ce8241182e2ebc65789a5019631ec7ee9000934b317c5ea8ac1193a30ec5d78caf1a0637440ea856715ba30b466e8241182e14345ce8a8918ea30dc7f58c451f92327c8048ff9001a33ac5f78ad7145a3ab470a8f89191233c469d8db70c62269463d8fb9200126c67ae8c7b1fba26c475e8bc101a2071442a8d5b03123a646184f4b9e96081c4ff8f62a00326c41979000975f14344038cdd18be2b045448c75186e3fac6228c9d1f92327c8048ff9001a34d47c48a7514ee)))) (q (q (ReplayFast.packedGroup 6 0x29ba5dfcbbf1e0e250c4d18bbb1e76266462f8af707222ccc071828b1ec22f5c5028a2a977f3c1c4a189a317762e5c79d899918be2bdc55f839116662efc071828b1e6e3d845eb8b031a66386c2438daf1f9d2cce62f8abf13323a5c5998fe700f63cda541cc2b150632aa6dccdb915062f040794c3993322bda5edcd0f17b534de67b8bcd93323a5a599c99918be3a5c55f8e0117ad32765e58abb15b232745ed8fd11a1d32766258c9d147e3c1c4a18abb15b22bfc5e58b3319c63f4466c8bcd184634dc5e08c3917563c1c4a18b3314122e744ef8aff19c62ee44c482491a2a3c1c3a58bab17723cec2428f931d46360c4be80131852319c57b8cf5188209fc6e84d159d3a268c6fc834b137e0e4468a8bb1073a032c64d8c2512a62cf472e86f31db134562b689431a2a2f8c6cf4c39947e3c1c4a18c4313263f9439f88c7137e30941c882dd18723cda69bcfd119b234dc4c54c39987233ac56a4c9d943e3c1a69bcb331435417e2b6848520be3e4a641cb351662320a709ca4f149a384a768caff166e0eec671502b95762f746888a4120552b6e5818ada93ff159c4d6cc97186d291e5968a4695b70ff465b4faf86963eba7d8c7351f61273e6888fd114453e2e4a18ead10c226346f48b1715fe3e2c4e78f3c936712747ef4f2f9e5e26cc56d8d109327264c4d64ccd893a31e43d18b7b1e7141468288c889fe733347f94a2b945627fa68dcd1b1da137466e88d3701de1ec464e4d379a6e0e446288953189d3aee5458eba93132a2c4c44cf199e23b3250dccf114353e3e68d8f8e95a32b446e84a7795163aea692cccd1a492b065458ac0983f2a2c60f4e9995163a62509cd1b142537e66fc8c889fcf29dc7f34fe59fca32227d7cfaf19113bfe77f8c8899a333446444c139516304a542ca8b150a2a7a83cca8b20f127ee4fd8c889f6f2a2c7db4b3d94ea2cf24e7cd1b199a273a803d00719113c3668d8f0c935333c44d450279516409a620cc4113593e9e7d38c8896a3346c5a84fb3999a3eca7adcccd1eb536fe6668dbe99ff333467f504b999a412a553cdd1199a2a9a56dcadb1911288e5458a229aaf33346ab4acf9a362b3a4c7ccf1131d2f366788bcc9b3f367c6444fcf94563f3a7eccfd919113f767ee8c889f87346c7e14fb1999a3ec2700ce0119113e465458f909ed333c47b44a0799e22f32737ca8b1cdd37a66f48c8894f729ec6444d3394ee34ca79bcd371ba13d9e7b38c889d3b3a744d64bcb95162f2a4c8c9911e6d38465458e109d0b2a2c7424a8d95162a326ebca8b1bad326e64d8dd09887310c4d64abb95162aea756ca8b1d593cf65458f3c99c7281c6714f619ec226b25ecc9ad17b23222677cccd19dd271666689c4996f29dc65b4ee199e23b8269dccf11d993b2668d8ec8994b29dc6524d739a7635ca6aecccd1ab93e1e64489ad1d2e313c6128db1072233447c34b3f99122cfc57f867f0ec2276258ccb19163a27f2641ccd91315289e545859b0cc22a326e8cdd1135933de6538c5e935b26b467b8a27190636dc6418cf7200a26b45138c8315de3b2c685898aa00b2a2c8028fd11f1a30246164ecb99e233dc4f088971d952da65b18b6895df346c5458cf71906308c51389ad181230b460f8aef200a394e3608a55169e394c00949fd991233c44fe89f91a0136de5458b2f165a4014685898a96cf346c5b34cf799ee2a2c6db8c83137a30246168c1e9b6f33c45458db717f229c44d68a270e96320c51f89c9131640d4006867b12f20cc46508ceb1cf239f469a8e7f1a5629546da8a3d200a11745198a31146a2ccc5e68a1b18462f045b682391b5234c45ac8b5d16b63c0c5558ab511be2acc6918e110aee352c53380e31c052aae5458e7d147a391c73f8d351c9a2aac145807b1d06352c70186571a46377c1e88d40a06b33c44e4898b206a2f346114db799e226b4513874b190628fc4e48db7131606ac5f79035179a308a5fcc9ad144e320c5fc8cf1151626b45208a270e96320c4e4898b1416003433d8979194233ac6958a551b6a40145198a3116662f3450d8c2317822db411c8da91a622d745ad8f030d8e0ed42ec90411d62237c6ef4a0b99e2320c4d68a271392262c81a8bcd18452fe66788a410e9627244c58db703562fbc81a8bcd184526b664189ad17f2262a4d6ca8b199a33c464489ad141634444f18f1d133e320c513905d179a36ac61186e90eb62dc47658ef11dc23da458a8b17178227dc67b89dd1bd208e47fd8ba71d8e00344bc8d2b149226645ae8eb118552fe678e8c83144e41745fc8c232036416467b4a7f9a3629fc7678b311b623a5c187851119292fe6513905d20b631e43d18861169e324278eca8b1416320c513905d1e3a33dc5388b7717f2333454589ad1416344464189e3133e30246168f1b19e22a2c82e89ad1416289c6418d111e3a33dc5bb8bcd184633b44cf8c09185a3fac183862d1a5a40d4006867b047239e44bc8af31a5629245ad8c91145e27d44e38b5d066232244f1899f1f922f044e989dd1782317c4cc8e97185607ac8048eed1c05274e4e98fd9137e3e6c6128b1b16760e440f590091bd22f5c6238c11201606f474f4f1b938a307a5fcc98b16aa416c430868b18f22fe478d800d1e0a2d3c6378abd1c1e2a946f349f5951633c44fa8f751d0a1d4455f8c5e93a7) (q (ReplayFast.packedGroup 6 0x26be4d78e129e0f3c1c6238c749517311c4c94ff59fea3c1a5c8cc47172141e674c90789903311c5458c809a1f311c6878c2c9e833a645458f40954f3a645534f379d323cda74ecc471d39302e4d78c0a9897311c6254ac995923c1a64dce991935310e6238c429a5334a44d78a78982f305c6164bd99d322f626f8cd29135e37c2673cc471e0e312c2b38c9715913f167e28e969d5b311c62585671d5a325c61b4f89971e3e226bacd7519ce2e2c5c690410a423a1258cce990a822f627d7cfa7162e33c2583c9df13462c1c58c8fae931b2afc7cd49af988e26ba694cd29188f311c74ccc930721392e26f88231c9526be4d78c4b0acd26be4d78c97186d26be4d7898d1d3134a66948a8b1e613ab67568cdc9dc305ec7704b479606069c5a38ca49fab3f547564beb9896159c64b8c371d593d765ba887f1eb93f567ea8c36985b30b47834fd59faa325a783cf0712862fac55d8bdd193a344460f899f19dd327664e8f0714aa2b6264ecad9193a1a0c4be81ab17de3a946378b4f147e3c0c5548e4c97d72fac67589991d2d33ae7838ad9193a2ddc6758a3697d72fac649839097d72aec5ee8d11193a2b645bb8f07188e2fac6238abb17ba34445258bcb19fe327456c8b77180e0bfc7ad8bef19d62af2603cc07193a3c1c56c814312862ddc65d8bd899ff310c4f18dbe97d73a745f58a4b188e3a744f18c9d17963c1c4a1899f15b22ddc8288cff1e6e271464d8ee315aa2ec411d81550cf61b8c2678a7718de33cc0a781eb1eb2350439e80a11b792fae621814317d6266474b4adb801e2b6a603cad91e0e250c6038a7b1e6d3d6e4cc8e9699d7402464e4ad995762b645ee8ceb183e3c1c4a18abb1eb62b62675cd1119d63c1c4a18c1f166e2bfc4cc8f3b19c540268048c5e9e773cec57b8391188e3c1c4a18c1f1da2310c14b80811e6e3a5c0718fa499d728fc64e8f071ff633ac64e8b79157e317a675cabd001a33ac4cc8c5f172e15b46da4b979e762bdc1c88c47193a2af40068ceb0cf63c1c4a18aff1886264c7718b971d823cdc74b8bd70e7e0cd43bb8cb6a05712ac1de9040972f2e5c16e902a993b327462383911e76266457b4db58e9636d27d6c72f1f5936065a78b7f0c22360264ecabb17ba3c1c64e8999152e3a747ee8c43093a333456c8ef51a221d2c4f38a3f1b69279e24e858d1825333655d8bdd1e0e333474b89e71a1634427eecb9f15762f7478389431fba2b645d58d0b1a212a5e64e899915762a5c74b8cc915b22e6c64e8999152e33247838a1d1496287a5cdcc4317363c1c5208943118e2bfc60f8ce316463472664ce971e0e250c55d8bdd1992344460f899f19dd2eae7838bab1c3a322254bcc9d1e0e16347838a4b209a2a5c50f4b9b9e0e2e6c5258a1e999b1de47838ccd20b53bd678389431eb6307a4f3cf071286268c43e8fb1183d2876110858d18263e4a64eca4b19393e1e41b81211f0d3ffe5dc8611106e3ffc79b4c9d98962aec5ee8bcb193a287468889e71dea3c1c4a18abb17ba2874688899f193a2d3c5e58c4b1486336464e8d3b15762f7450e8d1113ce2f2c4cc8ff299b3310c8288fb319de33644c58a071fca308c61289bf16e21cbc7d683911dd22bcc79b81eb1d753bd674e8dbf18863c1c55d8bdd1a22250c77a8fb319b13bd67838abb17ba34445a7898b140e412c6118b710c5a0c1c77a8c9b19260e427f9cf0712862aec5ee8d11133e3fcc4e28e971762296a4f3c9e913ce2f6a69dcc4b179628745e08d3b1646320c64e8abb17ba344458b8fc9188634940aa8c4b179628745e08d3b19062c8c55d8bdd1a223c1c64e8a4312862d3c7818ee30e5e324c1c88f3720a2310c0a18a27133e18446d88cef1d2d289e6c082ff144e2afc62f4fc993c63c1c4a1899f1bd23ecc67789c50cfe33645d8898b1f923e6c6129039203e2afa692cbcb15762f7450e8d111e0e250c4cf8c9d02862fac79c86111b62349474b4d938c5a18446c94d3b95762f7468889e316a2336469d898a943b32745a78b9b17023c1c50e8abb172e28fc52a8deb1ca61a0c4be8013035633ac5dd8b0b15e639ac7b08c9d1e0e29540098c4915e625f470486831c7e30d450e8ceb1ca62c2c5cd8b97157637ac3a586c1169e2e045ee8c69177e2dfc5758cc1147204841658a81153a2e2c5548ec31706383c4c88a650aee2a446bb4bbf98d232747838b9b172e2aec5df8dea9ec33a741da872f11823d847ef8db91c9a28445998bf31c8630d4783874b0d82250c79d848518720e4479b8b031a2628ec51c892115a2358c51d8b570b962a3c82f85151edd358e6b18ba717ee14544368e0f14ca29a42bb883115722eb25d3d05f174e2d04260888318d93f7e5cd8f07172e2aec6f583b514aa1a0c5c08b4f147e1b043a58e5312fa30d40098af31c9a3d840d58b3311823f7c7838a550d062e6c5cb8abb1bd60ed4460872f1776250c7268a1119260e4479b833516062d04219850f18d93f7e62184851fbe319c55d8bdd1e0e28ec51c8a151a8a172c6b189911ede39cc5328ab70aed3f7e7ef8b691a8e38425d6cdbd1759344e7ef8d131c22232c7248a6e9ec33c1c52a8b9b172e2aec6f583b51182004c5798bbb16fe33045dc861118863c1c4a18c9307223cdc19a8b03196e32945eb8b471f352cce32b8e4d03023844537cb571532) (ReplayFast.packedGroup 6 0x30927b4cd0f183a02747b44b399fca30927b3cf671a1e2e7c59c8b2d183a3a744a189a320d2312c2b38bc7194e263c55f90131fea2f647ec8bc116e62e3c4ee8a0514062f5c6128b930d322ffa834c9431d3a268c7cd4ce7969e2dfc1658e8720d2339a743cb2d13ca30743d1815505fe3a1c6ba8bc119e13d9e6878f6718393c1e5cf8b4f19223c1a7cdcb39165a30747ec8a031f35339e5cf8b4f19223c1a4f2cc1d13ca343a596cc1d165a343a5cfcb9f183b30746738c1d1896159c7058c4b0ace30746858c971591382e7058d0f0442163462585670e9628fc6348e9d19be34dc7c78c1716de2f82705cc971591339e6738d0f1c163ab47e88ac09c17382c3458f910f4616745bd8ce90f3609047a34c6998d2304c4a18c4b0ace325c61b8221147e3cf468789e1044216343a58a3f16462f8279ecf3d150a2a2a591cd0f16462df48268d1a982731a44a18c4b0ace325c61b82210b1a28fc6098d0f13c208842c6874b147e204c7e28d0f174a27841108a3f1baa34744be8b6116462df47818d1b051630b462f8bd7157e324c0128db29f8b3f145b38b2317c1304e79e8a8b1826311c4a189930ada36d260ecc1d19ce293c6878c4b0ace375c56f8beb1722325c66e8c37165e32e26ebca4d149e382c3458e6f1bae2b7c5c88fad1d7e05b40148a8c9f5b310c7d68a4f1a1e2b7c5c889a1181627a27d6ce9d1f5a2b0468784291a6e3f0a560cc4b13fe2b02605cc4b13fd2e465268b911816159c7db8dcc9f5b2d3c7d64c1d9a1e30744a18fd7188613a44f089a31c2a312c2b38c97186e2b247c5905b16f631e43d190511a22288c5e68fef1e723cdc5dc82cb15b6317c6428ae8979b343c63c87a31286310c27489a31896159c64b8c371f162f32828cd0f1592416c63c87a316f6250c27489a3186e3e2c8288f371aba3fbc7c38f389faf38540a18c1d1896159c64b8c371592416c5bd8c790f461a247eb8d0f20b631e43d18b7b0286312c2b389c71a1e312c2b38f0d0942305c6ab862d20f6326a4e3c9c7182e3e3c6c08f390ef241347e24fd79a22288c7eb8d0f13c22dec8038fc51a1e204c0a189e11896159c7868a13051e305c5e38a7f0c5a3f32803cd0f02862d3c6258567200d41364c78abe938f416c63c87a3169e271a6aecd0f0f5612846ae4c1d9d3a38546258567192e30dc5648c1d20b631e43d1858d209a21845e64c1d9446344482d8e9d0d1630744a18ee31a1e26ec4a1899f1896159c64b8c371f66288c2018e9d154e32fc5dc8611106e3cdc5818de915c6069c4f98df09dc7310c8288ee31e6d34de69b8d0e979b343c40989e1169e312c2b38bcd164e324460b4bcd9a1e2d9c5e65007a00e2cc45938abf1b26305a803cd0f1a36263c6c08abe9c2b250c6258567139e325c61b49cf9a1e312c2b38fb7139e385479e8fb31a21273e6879007139d2ce659c8d0e974b2e94687cc4b0ace343c6408e11173e29b47fa4d0f9a1e250c7088a4b17ce310c7d38b1714f63cdc58d8fe51346312c2b389a9140e3f647fd8c17131a27745028f9b1b3a2e3c5eb867b00f6283a525ca4b195638444a189fb18863f944d4898d173e3c1c3a88bd51d3a290c7f18a310c5a40bc7a04be792862f9c5e28eff15052f1655f8c5e9ff73fec77f8a8297cf2f9c4a18bc51ff62de42cd8c29178219845838c2a96f32de46258567173e2c645ec8ff5171e3dc46ce4be797ce2f147fd8b5297cf250c5f38eff15052f9e55f8c5e96a732ac2cd8b79128629ec79b88c116a609fc2a08b8f17cd27ee7088a8313f63fec59a82b3143527ee4a18e11150627ec74e8a431f2626b45a78b7702862af433d89791e062bcc62f8bbb1ffe3ce24d6ca4b1d3a312c2b38e111e8226b47974f939f2625f40d58bef157a3b145b18fed208138467088ce719022dd4705868b170232ac7ae8c43161a3fec6688a82961b3e440068abc990332045864b81949a293c5c08e9d14863e440068e6f16ea33cc6ec8a9b19a6378a708cd0f1c22250c8318c6916aa312c2b38c9696ab30dc5aa8c6918c61a2c7028a3d067a12744a189a30b1a272462b8c4b0ace3edc655816d2056391c64d8b3f209632ec7f3851f1e6e3ec46888df50a3e0a24700808101ce35cc62f888917a537d66fa8e14a097288c8258d1096ab310c5458b5513c636fc82c8f3c96ab272462585671f6e344482c8e14a0c738444e48c5716ea250c62585671d3a418c5aa8c43167e41e462585671f6e3b4470a8d11133e41446778f3720123b8c33d8abca0f341e464b8c369c8f292c7238bf30476137c8338e4b1f3a196c8234b3f957e317a83cca4b1d3a288c79e9079167e2f525aace9d16aa40ac0b6849d0562318c60e84031b1231e4193833d0d16418c2c68c57204e3b8c39e84311b8237841ee89b2a057318c345902b19a938466258567192e2b22679cb751f22003425f8cf296ab2e04631868b16aa3a745218e111532383425f902695072664541498f804a05a45e94cb996a22b02804d00913323a5a5e9cbd3197132ee4cc8e9693bf277c65d898f1d5a0bbc7c44cbb948e34a24efcc430bf6277a7c4cb7f202629ec5e08f371f1230fc65d49e993d208fc4e28ac09f9b2dfc308880f1f99263e4c789a31bf1263e4c78d289bf30d2c6fc49df93be3ebc7708d289fab311c7ea4beb988e2faa7ffce991ffd))) (q (ReplayFast.packedGroup 3 0x3a744d1898f157e30745ec80e31849268e74e89a31f35317e62f8ac09d5b317c756498f931e343a60ecd0f18be277c60e4fd19fa2343a4d7cc5f135d2cb66878b2d13ca346a523cc1d148e343a5a8cb2d16a2343a567cc1d159e343a775ca4d1dd5293e3478d0e949b317c5268a4f1cdd317e59689e51a1e317c7b48ec898bf343c62f8f671286263c69b8abf0e5e33dc16e8b9f183a34dc5e38c4b0ace3fd45418cab1fca310c2368d911512266a67bcd0f18be263c55f8cf7183a2f1c4a18c4b0ace325c61b89cf19ce2dfc0a18b3918852dfe6738b7f169e3d9c52189431e0e40b40aa8e871e6e3c0c5dc8bbb168e) (q (ReplayFast.packedGroup 1 0x317c7e88ead169e3f546e68b2d159e2d4452789af147e3bac5e3872f13323a5a5e3cc5f159e3f447568b4f1faa37345a889af147e3bac5968a4f178e) (ReplayFast.packedGroup 0 0xc5f17d637345238d2898bf))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180012000000000050440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180012000000000050440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [8,34,47,58,66,102,106,112,114,157,160,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b56,b57,b78,b80,b87,b88,b93,b117,b120,b121]) rfl
