import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4334095)) (leaf 4276533)) (.fork (.fork (leaf 47832447049751) (leaf 461630923525)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 4391291) (leaf 4374811)) (leaf 45501833335)) (.fork (.fork (leaf 134706081079523) (leaf 53332287348761)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 141304358969585)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 47834058006599) (leaf 58039191)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 70926621089889)) (leaf 105015105904687)) (.fork (leaf 95117218521101) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 51132995575837)) (leaf 4342093)) (.fork (.fork (leaf 135805190037703) (leaf 46734412161093)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 881482221023039860632889884708)) (leaf 4260161)) (.fork (.fork (leaf 53823291506) (leaf 4555257)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 13745036271621)) (leaf 4587977)) (.fork (.fork (leaf 647) (leaf 130304812884013)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4374835)) (leaf 95115071070253)) (.fork (leaf 4211023) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 141304358985967)) (leaf 35738356211759)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 15971647750865510403)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 441898509007)) (leaf 35737953542169)) (.fork (.fork (leaf 56187573) (leaf 44535120011273)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4465183)) (leaf 4227353)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4506057)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 61027123585067)) (leaf 861672762837928402911926845468)) (.fork (leaf 4473335) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 124808731320451)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 57219891)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 85222151577731)) (leaf 141303419347153)) (.fork (leaf 4342091) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 72019286777859)) (leaf 124808194449539)) (.fork (.fork (leaf 64328477483107) (leaf 141303419248833)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4538779) (leaf 42334217674757)) (leaf 85218258313243)) (.fork (leaf 4497955) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 56335047)) (leaf 70926889525345)) (.fork (.fork (leaf 134702591025205) (leaf 58219437)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 52828443) (leaf 48934106603545)) (leaf 4440573)) (.fork (.fork (leaf 57105189) (leaf 871577492225609516479219892256)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 679)) (leaf 4407759)) (.fork (.fork (leaf 4358513) (leaf 53762445)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1143928535577249675704961974350)) (leaf 55958169)) (.fork (leaf 141303956250817) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 114909770817673)) (leaf 80814775779332)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4342101)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4276597) (leaf 58384753)) (leaf 454248047345)) (.fork (leaf 22541129293829) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 29139004497941)) (leaf 132505178546321)) (.fork (.fork (leaf 68725718556701) (leaf 633)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 4407775) (leaf 4538849)) (leaf 4358453)) (.fork (leaf 56908557) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1183547452611514839356069363806)) (leaf 52883652708)) (.fork (.fork (leaf 4489613) (leaf 4571571)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 78624276406403)) (leaf 136904298930377)) (.fork (.fork (leaf 136905775308983) (leaf 4489665)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 455858856691)) (leaf 53778831)) (.fork (.fork (leaf 100617059377319) (leaf 125909316690019)) (leaf 4538755))) (.fork (.fork (.fork (leaf 54352341) (leaf 1084509830141125496230477217846)) (leaf 1109271653573455062324326301760)) (.fork (leaf 85214097530891) (leaf 95110776053773))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4972590)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 136905775554777) (leaf 26940249612297)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4563499) (leaf 52642485)) (leaf 1188499817268446144018875940960)) (.fork (leaf 130303739076653) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 4440541)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 58384725) (leaf 70922862534689)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424185) (leaf 141303419347177)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4243835) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4587991)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 55531042021381) (leaf 4538831)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4456951)) (leaf 53331750412361)) (.fork (.fork (leaf 4456839) (leaf 48933166964745)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 119311039013063)) (leaf 68726792233005)) (.fork (.fork (leaf 623) (leaf 66528037642313)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 45099130993)) (leaf 70927023743073)) (.fork (leaf 68727597867061) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4407707)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 53565813) (leaf 1247920940039705221737177874552)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1148880900271092483464258715728)) (leaf 96210556149799)) (.fork (leaf 128106594902153) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4342045)) (leaf 46732801122309)) (.fork (.fork (leaf 136905641205941) (leaf 4473285)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4571543) (leaf 123709622460617)) (leaf 4571537)) (.fork (leaf 583) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4456855)) (leaf 473846227747)) (.fork (.fork (leaf 136901614280873) (leaf 649)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 861672761804897222335639683100)) (leaf 4530727)) (.fork (.fork (leaf 113809185431687) (leaf 109410601984131)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 118210990497927)) (leaf 4407703)) (.fork (.fork (leaf 70927023349823) (leaf 29139004465157)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456857) (leaf 66528037642341)) (leaf 131407143362735)) (.fork (leaf 96218744217647) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 452637237995)) (leaf 24740152582149)) (.fork (.fork (leaf 4489697) (leaf 62125695688749)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 56679153) (leaf 40266702889)) (leaf 123709622509769)) (.fork (leaf 29138736029701) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4391293)) (leaf 40669405231)) (.fork (.fork (leaf 137997233119323) (leaf 132507057823917)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 92919001325703)) (leaf 136901614280857)) (.fork (leaf 4555177) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 62127843418185)) (leaf 458812007165)) (.fork (.fork (leaf 4374815) (leaf 96211495673871)) (leaf 4260129))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 132506789388489)) (leaf 4407783)) (.fork (.fork (leaf 35737416622125) (leaf 53975463)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 136905775440055)) (leaf 58186665)) (.fork (.fork (leaf 141304224751841) (leaf 4588033)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 57285435) (leaf 57990033)) (leaf 53942691)) (.fork (leaf 4538777) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1247918824308831417896466317432)) (leaf 114912858284177)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 5021876)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 124807791796355)) (leaf 110512261111943)) (.fork (leaf 136904298930329) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 54712833)) (leaf 58384717)) (.fork (.fork (leaf 140203907735727) (leaf 4292941)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4358445)) (leaf 96218475782191)) (.fork (leaf 123709085196433) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 29 8 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 827006209981051255601953849358)) (leaf 35737953558581)) (.fork (.fork (leaf 4440533) (leaf 4563499)) (leaf 54680061))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 140203773255855)) (leaf 4440557)) (.fork (.fork (leaf 96214716899371) (leaf 4456849)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 66524816023605)) (leaf 569)) (.fork (.fork (leaf 4276505) (leaf 137997098901595)) (leaf 56859399))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 438945358537)) (leaf 4456953)) (.fork (leaf 458543538941) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 911196409186092210184164016176)) (leaf 4309361)) (.fork (.fork (leaf 134704738771141) (leaf 69823216607263)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4489723) (leaf 131403384938543)) (leaf 4407799)) (.fork (leaf 48929945346057) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53332555735117)) (leaf 70926620958785)) (.fork (.fork (leaf 95115071037453) (leaf 123709085573321)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4571561) (leaf 136903762043093)) (leaf 473980461859)) (.fork (leaf 4506001) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57252663)) (leaf 4342047)) (.fork (.fork (leaf 4391269) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4473301))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 1188499817268455151218130681952)) (leaf 443509318355)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 70926889590881)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70926084087873)) (leaf 141304358772929)) (.fork (.fork (leaf 42334217707533) (leaf 4555261)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4588005) (leaf 56154801)) (leaf 96214716899343)) (.fork (leaf 110511187435657) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 99513654517813)) (leaf 123709622493385)) (.fork (.fork (leaf 17043571204103) (leaf 55040553)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 990405230067978467210733617168)) (leaf 58384685)) (.fork (.fork (leaf 25840603750407) (leaf 58384767)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 123709622395033)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 53795217) (leaf 1158785629363652716749034913876)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4374809) (leaf 107212249784323)) (leaf 4596271)) (.fork (leaf 473577759523) (leaf 13745036271623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 54628696190)) (leaf 4391247)) (.fork (.fork (leaf 136905372803241) (leaf 457335431929)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4227425) (leaf 62129856716879)) (leaf 439079592649)) (.fork (.fork (leaf 45636067449) (leaf 585)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 122610110881991)) (leaf 54494462076)) (.fork (.fork (leaf 106115691372719) (leaf 120406926254107)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4325659) (leaf 48932092846089)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 128108474425541)) (leaf 4424165)) (.fork (.fork (leaf 7194383321030331514884) (leaf 53332287234073)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 134702859460661)) (leaf 39035280089091)) (.fork (leaf 120406926319643) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 96211495690287)) (leaf 134702322458677)) (.fork (.fork (leaf 127008828317795) (leaf 51129505521691)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 48453926946) (leaf 767577834835439091427274276902)) (leaf 56138415)) (.fork (leaf 58384761) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 54319569)) (leaf 48933703852101)) (.fork (.fork (leaf 138003407790235) (leaf 53332287348821)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 85214097530899)) (leaf 69827243532351)) (.fork (.fork (leaf 66526426865689) (leaf 33538661785629)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 96216999387271)) (leaf 135805189939383)) (.fork (.fork (leaf 469013799703) (leaf 57629541)) (leaf 55827081))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 140204444672215)) (leaf 653)) (.fork (leaf 76425118900227) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 132506252353681)) (leaf 4424161)) (.fork (.fork (leaf 107211712913411) (leaf 134705544192197)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4506097) (leaf 841863304062557166928214507588)) (leaf 629)) (.fork (leaf 4522497) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4292929)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4530727) (leaf 437468783299)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 53926305) (leaf 72019286745091)) (leaf 18144022437905)) (.fork (leaf 4424129) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 29140078338053)) (leaf 455456154355)) (.fork (.fork (leaf 4424097) (leaf 99509359386645)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4506059)) (leaf 4325661)) (.fork (.fork (leaf 4235779) (leaf 55531042086981)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1084492905179650891422031331382)) (leaf 57645927)) (.fork (.fork (leaf 4334095) (leaf 737863646672391243276268879882)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 66524279136309)) (leaf 42336097181701)) (.fork (leaf 16079734143533146123) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 432904823479)) (leaf 434515632827)) (.fork (.fork (leaf 130303739125805) (leaf 4366867)) (leaf 56351433))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 911196409186092210183895384112)) (leaf 931005867666333555936184696888)) (.fork (leaf 96210556149775) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53385567)) (leaf 105015105675311)) (.fork (.fork (leaf 4276565) (leaf 4407695)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 58384741) (leaf 141304224686305)) (leaf 140204444672231)) (.fork (leaf 55530505150469) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 120406925860891)) (leaf 105015105871919)) (.fork (.fork (leaf 4538769) (leaf 1242968575382764907675556167798)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 478275953455)) (leaf 4538785)) (.fork (.fork (leaf 53330676293663) (leaf 458677773053)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 48933703852041)) (leaf 5014110)) (.fork (.fork (leaf 53205321) (leaf 643)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 42145980485) (leaf 123710025179345)) (leaf 114912858284231)) (.fork (leaf 1228113899115946189564484649072) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 59930430972003)) (leaf 56531679)) (.fork (.fork (leaf 4424177) (leaf 58384737)) (leaf 55433817))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4473337)) (leaf 4358525)) (.fork (leaf 4588017) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4489709)) (leaf 114909770817677)) (.fork (.fork (leaf 57662313) (leaf 118207768879239)) (leaf 4325717))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1218209169838954549289179250796)) (leaf 4260105)) (.fork (leaf 4522457) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 4473271)) (leaf 139105067245805)) (.fork (.fork (leaf 44964896879) (leaf 139104664461493)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 762606125262424593148619816980)) (leaf 4456961)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 56924943)) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53689057392)) (leaf 645)) (.fork (.fork (leaf 4489679) (leaf 47380054034)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 118209782145159)) (leaf 56892171)) (.fork (leaf 122609976533143) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 134702322327605)) (leaf 69825364418591)) (.fork (.fork (leaf 123709085573265) (leaf 1208304440598833875863278780520)) (leaf 4243739))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 139103322218709)) (leaf 461765157637)) (.fork (leaf 4325697) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 100617327796375)) (leaf 52822711)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4260113)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4374827) (leaf 53328528744465)) (leaf 671)) (.fork (leaf 140204713140347) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 125906229502117)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 57056031) (leaf 4342041)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 101717107974297)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 68727060930605) (leaf 1030033818471898054197563752480)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 475188568873)) (leaf 141304358985975)) (.fork (.fork (leaf 128107132035269) (leaf 4465183)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4489645)) (leaf 473443525411)) (.fork (leaf 931005867408065628105368862776) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 226)) (leaf 4227373)) (.fork (.fork (leaf 56548065) (leaf 35736342732825)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4424193) (leaf 802244385921482852506127581188)) (leaf 53330676293649)) (.fork (leaf 4374813) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 141303956283609)) (leaf 4440531)) (.fork (.fork (leaf 464852542219) (leaf 4571567)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4440523) (leaf 43435608825863)) (leaf 4210991)) (.fork (leaf 141303419248849) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 472235418401)) (leaf 437603017411)) (.fork (.fork (leaf 4587973) (leaf 56875785)) (leaf 4301323))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 47830836387863)) (leaf 4407743)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 140204577906811)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4555249)) (leaf 4497955)) (.fork (.fork (leaf 457201197817) (leaf 141303956054201)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 67626072694811)) (leaf 250)) (.fork (leaf 655) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 131404458745903)) (leaf 132507192074449)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 66528440164409)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4522495)) (leaf 58383297)) (.fork (leaf 52212482138) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 141303956250849)) (leaf 56171187)) (.fork (.fork (leaf 50601672770) (leaf 127005338427527)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 16084304263614980227)) (leaf 4440493)) (.fork (leaf 4325725) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 822053845287203942044074016780)) (leaf 138003407855771)) (.fork (.fork (leaf 4571585) (leaf 673482905652448238364382052364)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4522393)) (leaf 123710025179297)) (.fork (.fork (leaf 14844279480323) (leaf 1262776220732490710621275799678)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136905775325399)) (leaf 66526426767385)) (.fork (.fork (leaf 453979579121) (leaf 4268551)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 51809779796) (leaf 136904835670185)) (leaf 66526426882133)) (.fork (leaf 631) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 38521659407)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 55614063) (leaf 990414902064898750246649167888)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55531042054213)) (leaf 4588001)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4473257)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 68725987057749)) (leaf 132507192058031)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 141304224768237)) (leaf 55024167))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 119311307448473)) (leaf 4325755)) (.fork (leaf 1030033819615609698666218127392) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4260121)) (leaf 4440461)) (.fork (.fork (leaf 70926889525313) (leaf 136904835915945)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 460020114175) (leaf 926053502751125314043747418166)) (leaf 114912455172233)) (.fork (.fork (leaf 4325729) (leaf 4243805)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 96210421899279)) (leaf 127008023044231)) (.fork (.fork (leaf 461496689413) (leaf 140203907735783)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4522453)) (leaf 99513654485013)) (.fork (leaf 100617059360903) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 50467438656)) (leaf 4309317)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 12644987756547)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4292893) (leaf 4276489)) (leaf 469282267927)) (.fork (leaf 4506093) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4555259)) (leaf 98416693764227)) (.fork (.fork (leaf 48051224604) (leaf 99517815234611)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 625)) (leaf 132506789159081)) (.fork (leaf 4424105) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 5014111)) (leaf 85214231748619)) (.fork (.fork (leaf 40132468775) (leaf 4366867)) (leaf 5218380))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 70927023743041)) (leaf 4587989)) (.fork (.fork (leaf 131403384741935) (leaf 657)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 34638307647519)) (leaf 53331750395977)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 69827109511223)) (leaf 4522391))) (.fork (.fork (.fork (leaf 435992208065) (leaf 62127843434573)) (leaf 101717107974313)) (.fork (leaf 123709622509721) (leaf 18143619719177))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 54893079)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 123709622493337) (leaf 125908377215173)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 26)) (leaf 663578176264681548157429039108)) (.fork (leaf 53332555767837) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4211043)) (leaf 48934106603603)) (.fork (.fork (leaf 575) (leaf 110512261243017)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 58384671)) (leaf 91819355463811)) (.fork (leaf 30238247673863) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 440556167885)) (leaf 131407143526567)) (.fork (.fork (leaf 44535523156041) (leaf 577)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4522401) (leaf 708149458509379421723259224078)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 58022805) (leaf 4276581)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 43433863553039)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 58203051) (leaf 54843921)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4587983) (leaf 5218508)) (leaf 64328209031237)) (.fork (leaf 70926621089897) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4407687)) (leaf 4571527)) (.fork (.fork (leaf 58384665) (leaf 106115557138605)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 54696447) (leaf 35736342749209)) (leaf 985462536780692576485103419406)) (.fork (leaf 4588027) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 92919001391241)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 1188490447982663666200514658400)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 469148033815)) (leaf 53331750412365)) (.fork (leaf 4555201) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 950815326183454880137596502112)) (leaf 57039645)) (.fork (.fork (leaf 4506083) (leaf 53331750395921)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4309257) (leaf 127004935774343)) (leaf 136905775440087)) (.fork (.fork (leaf 53008689) (leaf 136904835899561)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 62129722662957)) (leaf 139100905971885)) (.fork (.fork (leaf 92918464454791) (leaf 119311441272983)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 35738356146207)) (leaf 85214231765019)) (.fork (leaf 4227405) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 141300197744801)) (leaf 69826572574767)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 1049843277800703140339202981928)) (leaf 4522389))) (.fork (.fork (.fork (leaf 42817151055) (leaf 51133264076869)) (leaf 1158785629363639204299945443412)) (.fork (leaf 439213826761) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4424137)) (leaf 4391267)) (.fork (.fork (leaf 106113677861009) (leaf 135805726941411)) (leaf 172))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4211019)) (leaf 452368769771)) (.fork (leaf 101716972740661) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 55810695)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 85221748859011)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 39058595863)) (leaf 53332555767885)) (.fork (.fork (leaf 443643552467) (leaf 4292895)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 66527500738633)) (leaf 457066963705)) (.fork (.fork (leaf 113811198697607) (leaf 4309347)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 56367819) (leaf 53286355050)) (leaf 4571547)) (.fork (leaf 53332287348809) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4374793)) (leaf 4522421)) (.fork (.fork (leaf 54663675) (leaf 68726792429613)) (leaf 4260225))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4374837)) (leaf 4473241)) (.fork (leaf 4522431) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 135805324288227)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4243795) (leaf 56515293)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53221707)) (leaf 871577492225609516479488393296)) (.fork (leaf 841863304062539150880236142612) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1242968575345848894931856703606)) (leaf 101716973658265)) (.fork (.fork (leaf 4407791) (leaf 70927023808609)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 55974555)) (leaf 43432789811215)) (.fork (.fork (leaf 4407767) (leaf 30239724199943)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4571553)) (leaf 4301323)) (.fork (.fork (leaf 4210971) (leaf 99509896421429)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4407727) (leaf 76424849481731)) (leaf 134705544077493)) (.fork (leaf 1188499817268455153417153937504) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 58384719)) (leaf 72019286728707)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 53025075)) (leaf 4391281))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 50064736314)) (leaf 436126442177)) (.fork (leaf 4432411) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 137997233135739)) (leaf 98)) (.fork (.fork (leaf 4440475) (leaf 1228113899115955198962762645616)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4571523) (leaf 4292989)) (leaf 53332287332425)) (.fork (leaf 55073325) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 139104933028021)) (leaf 123710025162959)) (.fork (.fork (leaf 69827243728991) (leaf 4522395)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4538837) (leaf 466060649233)) (leaf 45631544647683)) (.fork (.fork (leaf 4211071) (leaf 95115071037483)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 53614971)) (leaf 99509627953173)) (.fork (.fork (leaf 132506789404841) (leaf 836910939368709853920291733522)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4489713)) (leaf 1049843277800734667185996464168)) (.fork (leaf 136901614297269) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 467671458581)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4243837) (leaf 443777786579)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4374829) (leaf 66526963769429)) (leaf 127005875314855)) (.fork (leaf 4424133) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 141303419314385)) (leaf 57730333810761)) (.fork (.fork (leaf 70926889607261) (leaf 931005867666333557036501762104)) (leaf 681))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4292891)) (leaf 74225826193411)) (.fork (leaf 101716973494325) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 141304224751857)) (leaf 51132727140365)) (.fork (.fork (leaf 49796268086) (leaf 123709622460577)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 931005867666333557035696324664)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53332689936415) (leaf 85218258296859)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 85218258280459)) (leaf 4538839)) (.fork (.fork (leaf 4571573) (leaf 135804250415303)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 55450203) (leaf 44531361898505)) (leaf 135804116164759)) (.fork (leaf 437334549187) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4505987)) (leaf 80823433846787)) (.fork (.fork (leaf 140202833862871) (leaf 1148880900271092483464258256976)) (leaf 4268551))) (.fork (.fork (.fork (leaf 455724622579) (leaf 451026428647)) (leaf 4522491)) (.fork (leaf 641) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4407683)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 70927023824991)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4243741)) (leaf 4555235)) (.fork (leaf 99517816021045) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 132506789404873)) (leaf 141302345244833)) (.fork (.fork (leaf 18143082831881) (leaf 4571575)) (leaf 4227357))) (.fork (.fork (.fork (leaf 673) (leaf 1238016210762704572061983604852)) (leaf 4342049)) (.fork (.fork (leaf 69823216672815) (leaf 138003542139035)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 945862961526514563876414799934)) (leaf 136905372803303)) (.fork (.fork (leaf 42686259806) (leaf 464584073995)) (leaf 4522419))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 127007486189767)) (leaf 52231030431771)) (.fork (leaf 11545476112387) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 116008879808643)) (leaf 55401045)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 141304358904033)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4243787) (leaf 53332690001999)) (leaf 141304224555201)) (.fork (leaf 464449839883) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 1158785629216065251710269030484)) (leaf 53332690001951)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 1129071441495734758279226654792)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1178586625400023222798062420060)) (leaf 26939175854089)) (.fork (leaf 130) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4456911)) (leaf 136905372803273)) (.fork (.fork (leaf 109411004637315) (leaf 140204578889967)) (leaf 53582199))) (.fork (.fork (.fork (leaf 467537224469) (leaf 16084238292916330507)) (leaf 127008023060679)) (.fork (.fork (leaf 141304358969569) (leaf 980510172086854270676569718796)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1143923699357457876775989264462)) (leaf 99517413531813)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 53332555702301)) (leaf 4555191))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4489633)) (leaf 111610833232003)) (.fork (leaf 18143888236565) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4211027)) (leaf 54532587)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4440501)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 470893077275) (leaf 139105067032699)) (leaf 4210999)) (.fork (leaf 99509359501333) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 127008962797667)) (leaf 128104447402121)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 66528305913909)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4440571)) (leaf 911196409186092209084383756336)) (.fork (leaf 4227429) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66528440148023)) (leaf 635)) (.fork (.fork (leaf 96210421899303) (leaf 141303956119769)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4506029) (leaf 51132727140421)) (leaf 4292939)) (.fork (.fork (leaf 4489725) (leaf 4407779)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 42951385169)) (leaf 68725718556749)) (.fork (.fork (leaf 4391295) (leaf 132506252353737)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 140202833862863)) (leaf 55056939)) (.fork (leaf 119307280507029) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53328528793617)) (leaf 35736342732817)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 46173003905)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 57072417)) (leaf 62128917192777)) (.fork (leaf 1158785629363652716749034520660) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 713101823203226734181090525200)) (leaf 66526426865737)) (.fork (.fork (leaf 140204578660475) (leaf 54499815)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 122) (leaf 62126769446957)) (leaf 4456865)) (.fork (leaf 4473315) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1010224359954776731096469012504)) (leaf 4432411)) (.fork (.fork (leaf 4227337) (leaf 127005338443943)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 601) (leaf 7147429601283)) (leaf 58006419)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 106115288703129)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 460154348287)) (leaf 54303183)) (.fork (.fork (leaf 53330676293661) (leaf 66524279119897)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 443375084243)) (leaf 136905372803301)) (.fork (leaf 4506031) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 47782756376)) (leaf 4309265)) (.fork (.fork (leaf 67626206978075) (leaf 72018481422339)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 53598585) (leaf 1049828770395719859609753681960)) (leaf 51944013910)) (.fork (leaf 57613155) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 56695539)) (leaf 54876693)) (.fork (.fork (leaf 40133852274697) (leaf 4292877)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 43756789853) (leaf 46574649350)) (leaf 599)) (.fork (leaf 4210975) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 43354087511)) (leaf 4424149)) (.fork (.fork (leaf 35738356211743) (leaf 123708011454617)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4473305)) (leaf 99509896388659)) (.fork (.fork (leaf 44535523123217) (leaf 47832447000599)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 1005271996146404661023355322390)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 44535388905489) (leaf 4374849)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 55630449)) (leaf 30238650343447)) (.fork (leaf 70927023611969) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69825498701903)) (leaf 615)) (.fork (.fork (leaf 4276601) (leaf 1010224360840251973481320742936)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4227393) (leaf 109411541508227)) (leaf 140200686117039)) (.fork (leaf 4309329) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 42280214599)) (leaf 35736342749201)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1105924)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4342099) (leaf 822053844696854088489839919116)) (leaf 4505997)) (.fork (leaf 4587985) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 476665144109)) (leaf 665)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1124114240803434059977488121926)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 43891023967)) (leaf 639)) (.fork (.fork (leaf 57729796874249) (leaf 473711993635)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4571565)) (leaf 4325759)) (.fork (.fork (leaf 4473321) (leaf 18144022454287)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1257824460501553204927940493436)) (leaf 653673446877058986333161201670)) (.fork (leaf 62127843385361) (leaf 44535388872717))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4243797)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4374801) (leaf 4260209)) (leaf 57269049))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4588003)) (leaf 822024830477183337389646970892)) (.fork (leaf 4456905) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 58384687)) (leaf 70926889607285)) (.fork (.fork (leaf 99515801968661) (leaf 4276569)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 454113813233)) (leaf 70926889394241)) (.fork (leaf 935920755438411884356153589818) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4440499)) (leaf 68727329169461)) (.fork (.fork (leaf 53017886822) (leaf 1109271653573455062323789299776)) (leaf 58384669))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1109252612881106658073752371264)) (leaf 46843117578)) (.fork (.fork (leaf 127007083520135) (leaf 841863304062557166928214392852)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 57596769)) (leaf 52229017165851)) (.fork (.fork (leaf 4522423) (leaf 58384705)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1267728283084220674327277469824)) (leaf 841863303177095435342177665044)) (.fork (leaf 53959077) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 48933972287513)) (leaf 39033266823171)) (.fork (.fork (leaf 51407077454) (leaf 53331750412305)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4325757) (leaf 1163730740281207899548793618518)) (leaf 4399639)) (.fork (leaf 128108608643271) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 136904298930391)) (leaf 4260193)) (.fork (.fork (leaf 51132995575877) (leaf 7129)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4292987) (leaf 53332287299657)) (leaf 846815668756404478836625424406)) (.fork (leaf 593) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe41794bc5978a32a2697cca90f160bca696ca8f195134ae45c8ca89a5314846544d27936a32a2692c6151951348e21c8ca89a4332ac3cc8ca89a3f32ac1e58ca89a3b24b46544d1b9952168c6554d19995228d46554d1799521ab46554d15995221146554d13995612ec6544d11995203746554d0f99522a6c6554d0d99521c646554d0b99520d5c6554d09995214bc6554d0799522b8c6554d0599520b1c1794d03995220d41794d0199520b7c6554cff899232a267ec0eb195133ee5548ca899f31c946544cf786d232a267ac8d1195133ce6558ca90df612ec2d18325106e1db2678c70b0b22179440882a3130a060c48d89c30956021a677c8b105f933b665588f30836251437a801519d70f842b54c9f993e17e41a04ce9910a32a45e28bc1195933966648cc30b3224840688ca499cf26ac39185ad19ba187425a8ce7193e316466d837d098e0d041e885f909e60b340ab8ce499cf0ccc214834099cb158c11f4cdd92ee316466e4ce3858220bc6238c4b12fd338614a823e99bf25dc66ec9f3047d336e64d8aff17d62fa415981bb0eea328266cca9119af185c56a4cd5993225c45778b91171e01cc22889cf0a7e2ab443a843d13d611d2669c8791159334632f861d096a10a41a04ccf94661aac1734ccd94b633345a38b49139e14fc04b84ec999b32644b8811110ea025c4e78b4d0a7d332e661859901a2332c5c082e299971c3c49086be99931c3c661c249198f23d41468a5b198a331c5a48b4d1985331e663830b0ffa23d41c3828d155a025c605853e998f0444276897119322d1c4e78c05180e14fc55686dd070e1ff2662cb4b169e330e5778c99139e330643a8970997f0ccc21484b4997b327c12180c5123626144088aeb154e16b465e844d0cea13f43c1882b028e0bf462c823f068217e41668c5702ae10c42b1887a997b327c26383d11962055c16685f9068132de65b84b0997726ac65cc7230b5a32bc30e84b508520d02657c9770cbe27cc43d8cae996f2c6401e869f196b1afc5c082e2996711d429f4cb1833213cc3718563195f10c462a823e995b0a3c03a4cab94b2329a654c6db194f204c2464ca58d7e2e041714ca3894a2f9c4124ca1894a31f44124c9f950232765088c9b95fe0e9264cc7630c65325e0df85bc992b285c2de4c938d0e16f2648c8210b79323e24e85bc991b18042de4c8b885a16f2644c0470b79321e56185bc990b1cd42de4c8384ee16f2640c5bd05ee07da63fc5bd12ae07da63ec5bd07da07da63dc7d30d9531e603886ca98ef2ba43654c758c122172639c24110b931c6219885c98df014442e4c6d95962172635c73d10b931a61bf885c98cf23ac42e4c6594aa2172631c6d110b93186180885c98bf219442e4c5d820a217262dc7ab10b9316642e82e509b5315e42e8ab109b5315642e88d709b5314e2de821501f931462de840301f9313e2de801b01f931362de8b2701f9312e42e886107cd312642e84e107cd311e42e810307cd311642e895907cd310e53986ca988310ac3654c3f8d9601141794c3d8d962b041794c3b8d961ccc1794c398d960dc41794c378d9609d41794c358d961f8c1794c33898a03f2618c0fd154a254a617c0fd06ca254a616c0fd10ce0f9a615c0fd09c60f9a614c0fd020e0f9a613c0fd12c20f9a612c3e70b2e03f2611c3e703a603f2610c3e7145603f260fc3e70d3a03f260ec96f07cd306e2e983e69833085c1f34c17803a0f9a60acb2907cd304e3cd83e6982324c41f34c0f87ce27140004c0d87ce09540004c0b87ce111c0004c0987ce01ac0004c0787ce1d540004c0587ce0e540004c038a2a07da600c13d03ed2ffe11d81f697fb01340fb4bfb958e07da5fcc73903ed2fde04281f697eb0bec0fb4bf389be07da5f8c1f7167a16f25f7c1f70f6616f25f6c3df03ed2fae0fb82e90b792fa60fb8ab90b792f9e0fb88db0b792f9624482f297c7029c1794be194d60bca5efc6f105e52f7618e82f297b7222c1794bd98b66136a5ebc6bd09b52f5617084da97a7213426d4bd189b618c442e4bcf84c6136a5e6c1f702b6254a5e5c1f7137a254a5e4c1f70c42254a5e3c1f7049e254a5e2cb1505e52f0e0d082f2978327dc1794bbf8cce0bca5deca6905e52eee37582f297730c641794bb785e6020c3654bb58d9e0bca5d9c2f305f21b2a5d8c2f30b821b2a5d7c2f303f61b2a5d6c2f316761b2a5d5c2f30f621b2a5d4c2f301ea1b2a5d3c5a712a52e963598952974712fc4a94ba181c6254a5cfca9f12a52e763e5895297372b944a94b998eae254a5cbc39712a52e564a9880d01f92e4e37789529723254c44380fc971f254c08f80fc971b254c2f080fc9717254c20980fc9713254c01580fc970f254c58380fc970b254c1d880fc9707254c48a80fc9703254c2c580fc96ff254c29d800096fb254c0b5800096f7254c317800096f30bcc1c086ca96ef06241794b7593c20bca5b9c64f05e52dc614282f296df1fc41794b6d88d20bca5b5c0010dae254a5b4c0010606254a5b3c56500012d9623f800096c7027c0004b6194c600025afc6e500012d76011800096b71ddc0004b59874e00025abc90f00012d56000899b07cd2d4e00085fb07cd2d4600088e107cd2d3e00089d507cd2d36000864107cd2d2e000845b07cd2d26000808107cd2d1e0008a4f07cd) (ReplayFast.packedGroup 6 0x307c6a04ec19d163a2474382dd04ba031448d888f0cea113426383d100421b8c0278ec108613afe5e28b5b16ae340c5da8ebf13b2367c50984410cb93b060d580c51236223c37b856d0f06060c15e808714a62adc7224ebf978a2e1c5ad8b571a062d245da845d13b20cd450989cb08821f4432e4ebd9b920d0275dcdc906813ae641e88ac9d6f04544564eb58ada060a655c78d00f232aa759c1ab064200c415e8a250f06051c27e864d0ada21a40c185b704a6133c4278173198e01e454886791d630cac3c64eaf8306021c2b682bd09fa1e0a72bce5706813ab62b684fc9d57228c43889b3194d39166a48d8112323912754c8a10fb53a9e3c18e689d4b383c6638cb3109d3a8e16a8aa09d431f0c4024e9f896a187274ecc2f1862391c0f24e079c0e291274dcd6f133d3a66450861a9967351c6594e979bc21eda721cc9f0d4a390a74aca9d06be2b9a749c40f06353a464ad86d5186230bc34082b1199a081c14687af19b2133c747c32b02e601e433c4ca99b2632a2746caa715d532ae33c832a995311c43fb8ca902be32aa745cb2d1d130c44743c1991c93392464f82cc9d0b348c31a4e8386be0962740cdb30d1939fe33a814709fa39f63c1882a9cf712c41df832b1cbb397433c4e798042013a736c0c5123626144088aeb154e0f443d084c7009e113433a8a0109fa060c3c18e6c9cef1e0c2268e758cea13f2739c0631ce338b438f4e6f923616b44c287231022113457586751402233c27e818312761e0c0278e6d857a11140434e6b99be24ec0274e69857a021a733c429193a02fa732ca391179398e4ef88631a8e358c1774e618b4a1d6a72fcac51aae1cda72ec07912b605cc43485b7099d396e267817300f13966207819a9caf31fc2528cbf9356326c65f861c985b30b46258c5103f939566a98d551881394e08b8a3c9ca32e0435f895b1b8204242828e4f948a393640a80f30c722bda725c87b0b5939260ab89aa9c8f2e0435f8e3912b539160458ae71c6738cc3f54e438c3a26aa720ce3d0b96256a71fcdb709e138f63618cc9956609ac3b5848f199138ee57789ce9c733704282881515ee18e40798a4502121fbc121860b0c9a21a42db84cf02e601e433c832b0f1a2a4430b8ca513d633145568ad5051a37d417e4e378956261448d4e358b4a07e2719c8a106bd37ae4d98ca710e2365c6218231133a2cc46a08dea9c6337843d24e2f88a6218a716c3e1137538ae29481549c53018c61f81e89c4f351c0f94e2598b208fa711c2a51c43256c1038869128d387e5f7845e9c371c8c2d68977100a1f0c54a8b1f0a1e386c4128dc31b921a0c32f84a509e631fc1e884c706f938764ba8bb1061d386e63e8c81094a0df464d84c706660f4421484f3096a187432f4e199a92315c1ea87a506b62a7446385fd1a7e307c6118c409c2f018c4564c138b76304c1774e15978a33ec54b82569c27332c282881515ee18e40798a450212256a708cdd11559383e54885990a0a383640a895b15ee042431c8a4501e5382e602853e9c13185c41982e29c0f04244ad4ddd9bba2d0a702cd471ac6071c1774e039be626ea700c40f07c537fe1f9817113a137f66db89f50d6a2b6a659cd69129d33165a88cb3198937ee697830d110a114a652c3bf0e8a185c54888330f1a32926fcc681129d37de4d98ca69beb30246068ccc9be70f845a14df19ade11dc3ff88630d76159c0274def82aa14a431b4ded881e12426f5c93f0b0231026f4ca3907e5379e2d285c89bcb21c46534de386be378645082389bbf1c7c6eec3e10029376e1778dd98d76375e5a183e11661339602987ef03ca3394282881515ee18e40798a450212256a66ccb8117061afc556878d19b1375654886169ba7330c2cc850503c9374656a828c999307944c781d51991373e25283411936373619984289b97370c4124dc985660ccc21484b50c3a26aa6e3c50f0d0612926e2c243018a246c4c2881115d62a9c2d6865f19ba13cc1e884c7089a19d427e87831056051c17e4dc395fe1dd264dcc9b0375327664e80b89b8324846644cc381a2330a663c9b9198d36fe3b18a04994f0a9c6534dbd816629da6ddc6fb064936e644885009b6f049c4c44db58bda08b26d9c41f006d36c658987889b5f0ef448f4dad8b2a073a6d5ca290d3536a6160882e9b4f12b40664da5951a1c326d1c347116d368628f814a9b3f10dc02b4d9d95a21d026cdc38311dd36662aa818c9b2f278c3284d9585121fd26c9c46f0125364608789689b1f173c1094d8d87fe005a6c5cb250f2d36261e4892a9b0f28cc3554d8585a6210a6c1c4b901b536062cd8caa9aff075c6554d7d945a32aa6bdc6a1195535e61648caa9aef20ec6554d758ec619226b9c76304f935c63b184609adf32ac24586ca9887310c6554d6d8bd232aa6b5c229195535a620d8caa9acf00cc6554d65961e32aa6b1c785195535861dd8caa9abf24746554d5d8b2632aa6adc1cb195535661828caa9aaf32ac4368ca89aab32ac2728ca89aa732ac4b28ca89aa332ac1088ca89a9f32ac1fd8ca89a9b32ac3ca8ca89a9732ac1e38ca89a9332ac40e86ca9a8f32ac24b86ca9a8b1d8c0464d438da632aa6a0c763162d34fe3b1853307cd34f63df8ca89a7710fc6544d3980be32a269bcad7195134d63a38ca89a670e246544d319952)) (q (ReplayFast.packedGroup 6 0xa345488ccd198e04fc340884f112e32cc700ce0109213c3619f806c9e1719a4312854f017e043450d8b109e1315f41598333018a2e1c7848be70fd22c3427e8675089a1c8c2d68977100a39e41be84c71dbe0f42784c57d018a2e1c658844d0cea13f458687e89cf332044128341135624343e184991cf13c1e28788251e0b243424c4f038afa0acc199842906813b7e2798edf0cbd32c675e865f09e60f4439184c70b5a0df44bb8edb100938f62e58e3c999307ac6644e899d12008264fcc9f0d4939267248cb09d173a2c16e4e879d0e1b8a780ce490ac53bfe2d2834c9dfb0e3477dce0305dd39ee121864d1cf62d2c66385251c1e1fbc30582fd181e38446fa4ca18afa3282760cec113313be654a8b1f06813bde7238ae69deb0bf4779c60b0fdd3bc66de89f51d6d3bbe1f086049ddb35a451786f5129e3bae4818ee98a52000a734c7830a6239a2655cdb10f0e2fec1154e6f9cde031448d89851702395c35f895b0cbe337427981e505fa0f44074825d1dca013c3d08723089a19d450084fd03061e0c41582bd028e021c32689c319553b9e43181c308a53b9675a8eb3028e021c32688c5195721a442785b7198e133c548817319553ad60d58321006220ac5128783010e13f42228eb49dc7269c0364ee18922103c22a4edf868238de4d584291d3d3a666d98e3e9d93112c08a4e47898238d45254ebf9b7a188a76dcc7f094a0d044d586830f8639e62878edd963e2a5273fc44d1cfd3b3e5708e2e9d571f0c4d54b57844e261c2f388c10e262d645ab8d031d563b3c76e8e791366329c76d8871152e21044598ebf17c6391c2d68ec91d0e090c3268b871696395c1be8e990c1607943f78e129d330bf46078c571bea2ab40f28431051a39ec70986e315aa1fbc3d0852500a6013c42788c51d3238dc0434ec999ba079417e860b0fde384a678c91b09553a661e887a1098e013c22682531402060a723cb8711821c4c0f28e411c8e119c1be8ed39d1a090c3268e7b16963b4c30584350fde33c474c4ed385fa303c6fa8e13155a0a343f78ad500a61494678884e9d33383c663884e9c8f30bc6188e469cf33b6c4208e8b1d0e3a244d98ca710e222cc062891b130a3b746818b5716b2179c1138eab1d9e2e1c4c387131db63afc6d68a97176e2f8c5ef8e791cde395c6574e7986fa39b416e84f30dc6097432f84311c86352445689ab0682187425a84290666326c2528d7d1cf21e0c15e808712323a64769844504fe3b540c14e99809e0084263844d0cea2804447818304fe294c35a807b0116385c74c87ea9dab15b44474e799d163a2416e825d035613f437b867504fe11347698e79098d39be73780c49d83209462fc90d103d3b766818b5716b2179c1138eab178a3b7442082570c4e14d419a82b511a619145da8be3179d32ee0728ecd82e20fa276dc227130e3b6a76ecedd1d9a0bf46068c0f1c8e07926e4cd4303053a0e38585910bca02b43ae83670b5a24ec553804f15d6204415189850246060c48d827f1cbe12ac7414ecd8c161fbc70981e49db3350c6c080ab06ee2b34616cda518593b76062891b130a204457588cf147a340c5ab8b590bce089c7558ecf170e3b7462b83411db22f8c4d58431022e20143e18a95163e143c7668e150c7e15f46e4868319ba12942d68c7f19753b367438d0316ae2d642f382271d563b3c76e8ed9018a246c4c2881115d6315c5f184310dc62f7c5db8c4b1892311c6228b87130e1c4c6c28d831366329c43888b31d9a36b462f8cdd1c86395c456837d19ce3b04553844d04fe1e8450086b5009e060c3ee8e5f1daa141a74ac3e10e3d32ee553837c98bf312c6238c45018a246c4c2881115d6233c2d6893b0e46013c2268675140213f444781830f0609fc72f82bd1d0708e40438a9d15f23a0a76cc5e7130e26cc76c8ebe9d9f2f145f286a9176a095c32288010a693b767558bc5044e179c5ab8d031dba38543138535066a0ad44698645176a2f8c5e74edd9d562e1c11389870bce1c4c6c28d831dba22cc75f8bb717c62f7c7668dad1d9e031448d898510222bac4678a3d18a231fc72b84a5068226ac64d83330852317c062891b111e19d465d844c98bf09fc62f80c5123626144088aeb119e32bc49d4c5f809e317c41e87c3100a25dc08b85ad08621c8c2268675140213f40c18783057a021c5298af91cbe3a5411c4c5f915a1ad44568c5318a2313c062891b130a1f740968491102e0d6c54e842f049a004c70b8cbb089a19d450084fd03061e0c72f82bd18be021c4138c5a9d9f0df47678e43115a3b0413f8ec9009e3b7c74388ad0fba031448d89851da610c437183d1098e113450081831dc2326c199842906813b862528d6f1bfa27d46bf8ed09dbf12d430e89aa9dbb21c44d98ca69db726cc7668ed9994e22cc4384ed78a1e328624c8683121a328276acded085d3b4e3ee834108520ccc64d84a51ade37f44fa8d7d1da305544cf82d50e053b3e062891b130a20445758aa7195e16b274ac02f1d293b365e28b8716b22d6c5ab8b4904ae189c29a8335056a272c03089ef1d97367c3e84ec99d123a1c062891b130a20445758aa700421e8426386e3089a10c433a8a0109fa060c3c182bd010e01ec722ca531c893b1e4ef8e129d8b1f746b78dfd13ea186c54e84230bfa14444cf8e551d87) (q (ReplayFast.packedGroup 6 0x30c46178bb7018a184c65388710fd22c3420c84fd0dee20ac15e856d04fe051c04381830c9a21a42db84cf02e601e433c832b19b21e341468a91199a331c09f8681109e350c65983e30f6e0d6c54e8491084617f411c85f11a820ddc3bc8e549c6716b4391844d0cea13f458687e89ce70df4745825d03560c843f48b0d083213f437b82bd0cea15b413f8087089a131c1e88e8909e63a1c32f8e431ce601ec2c68af9115a013c5ed83530862060c6a48d8114a626ac1a08e1b0b1238746d9808b1c661122739c4f30cbe390c7808e49176e2f6c11f8e73115939ee2be8cb1089a19d427e8b0d0fd13c265b98d03178a179c5ab8613194e21c44518bb50a8a3c2274ece9d06fa39ec7208b7319f62f145f08bf704ae189c19a88d3179d39065da86450a8a0ad47a4853504ae36b406c82d103ca39042338ce51ea2182c17e8c45188e312c66e8e830b5a3b4a7a8c7ef1c2539ee73d8b871d3a0df47a88bdb1e9a182c17e8c5708623d4c4088aeb154e16b462c887b1e0208fa7a6c1e50fde384a73dcb73178a340c5da845d0fca151419a8a8311a6002452f8b8717da07942be8ebd170e3a741be8e411cf6213c6728d471ad21c2c7a68db71c7e04546d98dbd0b12244c1778b43097a2cc47ac865f09e616b43d08cdd009e0bf4305828310c6310c51786ba9eb32a9c5758811130a0ee43f44f578c7e095a7a9c98519ca1c2c1dc87e89ea307945db8e9d1cf6213c6728d691ea2113433a8f530956021c7ab8f4f1eb2316417e860b0fde384a7acce4319ca1c2c5c38e9d06fa1fa41dc898510222bac5538cdf0b593d5e672870b04fe223c1dc87e89eab311462387cc9ea73a747a8844d0cea13f458687e89ea3339c17e860b0fde384a7a7cf4b11593d365c38e9d06fa33943858e7b109e35a42be8ebd179e2f447a6857d1962113433a888f07721fa27a6c27f1e9a12ac0438f4f115a3d045758811130a0ee43f44f4f9a8e01ec2f187e905de0ee43db83e9130a2a7451c88110e7603945758aa70b5a337466f89a71c8e01b40c08d709e9b15f4658844d0cea13f458687e89e9701ec77d4f499e0612d430e89aa9e8f1c8c26385ad06fa25dc73c88049e8b369c1f54f439b4e2cfa7a0c57d1e06233c51e821d013a20f47a08c7f094a0d044d5868300ca143c79f4f4186fa2a9c2d68eab92ee3aac4024f3f963e034a79ec0c51e7a0c8420c87e89e7b0af4043807b0fd209fc37b8b0c9e2b19a478a8b109e772f3c5f687270c7a07fa79cc5a504053cde33a844d098e39241e84f358aa2218a799cb0d0fd13c5e37b888f0f0632e633a882b089a051c67382fc9e2b04342a74e63970e395c1be84fd0cea113426383d109e63c04794825d03561bdc13f856d1c8636b45e288ad0d6a398c1a98183047e26ac1a08cd11c363c541994e63970e3ca412e81ab0dee09fc35a8e5706fa13f433a844d098e0f442798f011d122f14027823f13560d046688e1b0666326c2528d6f1da237f44fa8d511aee09344dd8155017e0d6c25e82d509222d0c0068e1313be3b9c6cb86bb0a06398c63489909c8f351c4d38a0f038e391c3e64efb9a8e1ad42f18efb00c53c2e64d83330852204457588cf147a087404e80651b6236ac069883d163e1f0c28786ff100a1a0c4bb8dc30b5a2094391844d0faa280478581829d9f2c3420c84fd105619d40a3844d05fa1c8c798ccdd0b5939b632f84f3176e031448d898510222bac5e28b871cda246c4c2881115d6233c51e8c7f1e2612944d5864d19363cbc0278f3117b63b3c1998cb89d9f113433a84fd161a1fa2798c34118fe129464d8333085219344d58b871e5209740d58321176e08745e28f3118a6313c35a812d0fd2124420c835b105609344d78adb0aa23b3a798c8ad107a1f0c402829512ee08fc2d68c590e4639fa736c37d154e39b46e285ad0f42013c462884f198e383c4ef8ec71e62351c35a85e31df63c5a798cf31178a3b1c6a3853112ee27cc4028dab195e34f45e9823f0b52269c50781c7068226ac52587c307c62d0c41e835b097a10a4248851916620ccc64e899102860acc64d80bf0256140c4db8db91b8612941ce88251ade34ac35d8ee69e6322b45ed8cae9d8f347c6b18ec69e5f197c27987a112761c8c66e8e7f9cfe0bf2767cdbd1d9d3cb632f84f303562e0437b888f0f0619d42b6882b089a1c8c2d687a119ba0bf435f895b028e193443485b7099e05cc03c867906561e345488cc7109e270c462818306a6013a795c65f09e60f445c38f2904ba06ac190803117020af4512878309fa1bdc33a827f089a1c8c26385ad06fa33746178c31189e314c17e86bf12b6051c32688690b6e133c0b980790cf20cac66c878d051a2a446668cc70d02213c65983e306b6124409685a919bd3ca60748e8b07a20df42798e570cbd3c9e6dc881a9e4b19d4447827e9c6f327471b83409d3f3a7c4d54f2395c228bc2b84f219bfe1aea739c5a91ce53c7e4ad88690b6d3c7605f84a519361bfa78dc077084e2bca78ccc9b06653c5e6db85e300c539ce4d388271ce601b2763c63510c53c5664d84a51ade35fc78a861b153a14444cf8807033e02fc7638ee69e2b0aec0314ed19ade27d47688dfc9e27256c5c086bf18a6313c6188c2f10d216dc2678f0e9e2319d427e80c5161a1fa2787c17300f219e41958cd90f1a) (ReplayFast.packedGroup 6 0x1e0c41589af030e1c4c15e8087190231fc0f28b5711820d446c184a51db6326c2be8dc306661bfc31f88df12a220942148e71107a253c1778d8f1b66178c4c188ad017e2f0c3448f150896334c5d68e91064e087a787c5ad170e398c062891b130a20445758aa706fa233c49d8a3d16e633ec5e2804f1e1e16b4391844d0cea13f43c1882b028e19347898bbb10e226cc6534f0f85fa31646708f0f17ce03647ab8e789ea339e431f82570d521fa2741ce83168639c425e89c704d22a0c78d8aed1ea13a0e7028ce09ea3368c5014e419a8e398c46083510e26360c31f8e710d02253a787cb871cc6031448d898510222bac553837d0e46113433a8edb1c8e15f2789cb871cc6031448d898510222bac2d68aa706fa30c461781e512b621a42db84cf02e601e433c832b19b20a346668351119e24ec02787130e46113433a84fd0f060af4043888f16ae23046c18d8716e63b444e38a8315da280c6d18a7f04fe0aac7894e559056051a719c40f0191395e6408e569c8f398c27e80c5161a18fc5b98e150fd13bee6a189c30de9395e72b8be7104a0d046e18e1788520acc1994e718b5a1c8c226867509fa1e0c15e8087018a2c3448d89851402000c16a890316e633ec5e282571da2231437a8d43030621043f44ed196e6031448d898510222bac46785ad12761c8c027844d1c2a19d427e8b0d0fd13b1e6498c829dbb25dc40289ab06823b743e14ec9915a2f7c7644e0f967e38dc6a0cd37017d327669d8b3e9c73361c5b98a0b1c2a280c4e3864715d932f62b58b4314de306c4a74f3398b21c2c2c885e5015a1d741b38a3d19c226ac3e18d471ac62cc425e8b4305de36cc4a7871f0f4a2a742fe84231886311c6228c0d0d0a3ccc6b18d47166212f45a1894f0d0a26ac1778db3181a1e9454e85fd0846310c62c8c570a8a13640fa8951197a38e466e83411c86187425a8429193a35045f0843110f63c0411f4d41976a0ce471f88ad044a02fc6998941086221ec780823e997b254426c85451356310c6b18d47181a1e945988a9d097a108c2fe8b4305de253c6d986851c7233741a08e430c3a12d421483331936129465e8c431a8e2edc6a08c40997b2ed419c8e3f115a31e46a08c409e673c0c25a883d0c3a33742d6893b1c722a9c027874915d62a0c4088a5f130a048c48d83b90956021c2f188c5115a096457c87e904fe2f7c3e784f09c731c2c2d68aa715d620444c283b90fd2350423d8e49976e3102731c1e51cc6392471c895a99c3338410e4e39970238e435f4e63981a398a724cc0f1cc73bd47094e6d8a1e1264341890d19453cde4d58c591e6e0872785cd9f04b53c5643889b3194d3cde1a08b1f047e2a5479ec7c305293cb640881229d0b3a144314f2b995e16b2739c33500122fb2794c9770b5939ee103873f1cf53a162108e849cf722d41034de58c263792784c13917693a766cb8a2f127d2d5e5ab8613194e21c445185851166089c4c385e711820d443898b5b1b062dcc67d8bc5170e340c74e8b570c26329c4388a190b0a22cc11389870bce361446083510e26360c6c38b7319f62f147848e7b17c22fdc12b8627066a234c5e74e7b83ca03145c38e7b170e3ca412e81ab018a2dcc67d8bc50c7e2afc526895107ca095c7398f2b1e5a390c72b837d1e7a22b45ed8f3709fa2c343f44f2d9b562e1c794825d018a197c27983d11e5a2f6c78a878309fa19d42268723195e16b278ac2bd010e27243f48b0d09fa19d42b6844d0c5a1c8c65884c70f42370c1be804f19020d4c41281830b123c52796c65f09e60f445c38f2904ba031448d89851e5a3ca412e81ab064210643f44f2d857a021c79689c904fe01ec3f488ad161a13f433a844d0e46131c3d0837d1356013c63f8c8106a6129478583409e57031448d8985170e3cac72b837d1c6e39b45c38e5706fa38dc794825d03560c840188bb7057a28943c184fd0cea11342638ce707a20bf40a38e6317b63922736c0871cda2f6c7998cbd13553cce4088aeb154e36ac5c38e4907a21e84263844d0faa2804799864d1b6e36ac5e28b87118a15a42988445109e153c05f8183198e34dc5488e0f0b32277c2828d471d8e205457b863901e62f3c393849b03fe2fb438886891dce38743b68c431b2e36cc69382ef1c462d0c25e8b310b6206bc49f4f33809e0d4c0c186690c4a153c05f89811622043479d4e6d92362e1c72b837d1c8636b4794825d03562edc4568e6d13563c5c13f86b51e6613f433a856d089a131c1e884f31e023b441a98183030208fc4d388270f9a39c470b4ed189fa19d422684c707a213cc74488ad176e013c6688333193612947688d511df539b671b8bb71cc62c343f44f2b970e3ca412e80c5123626144088aeb178a197c27983d11e56021c796827f1cda0d4c7238b871e5209740d583211e26193476787e89c8f0df455384c71b8a16b42268a01030606044e1884f198e383c4ef8ec71c8e337a739ccfb16e62f1431f825712a22edc0628b871ce603147198e570cbe13cc1e880e904ba06ac190895b17021afc6298c4f186230bc67d8b73178a18fc12b8dad018a337417e8e5506a61fa4586841909fa1bdc41582bd0cea09fc0a38087089a193439188690f4216dc02784cf15f23c3a72ace570cbe13cc1e880e904ba06ac190895b17021afc6298c51189e)))) (q (q (ReplayFast.packedGroup 6 0xd641c982530a9e060c1688e37017e39c469b87110d7e3704282881515ee18e4079894719a22cc425e8b4319660bbc1588db3040e349c1ce4ed19da2361c4388bbb14063a146598a0f047d3b464d98ca6975b33746a38d871d060bbc1f183e906b628e446380e51a7e2eb46d18a03177621c44d98ca6975b3c3466f4edb9236261472b865f09e6270c462804f0f421c8c2268675140213f40c18b0d10821fa273cc57d1cf22f9c76d4e159cae197c27983d101d209740d583211e1e25dc40289ab0f8627cc63f8e63018a2d5c1a887131b06361c5b98cfb178a1f8431f82571c2a03641a98613094a329c64d887106662eec5018da30ede29fc5d68183068210a441e88ad1da2021c15e84190fd12eb62b68e4699a328bc6cb8c431d3a1aec7118dbd1a4e1db278ccb0d0fd21aa40da812f115a09fc7a7cf4f18f226ac2528f1919a13816702823e9dc7071c7714ef79b46351c6218a2f1d0a32cc177840d0d020ac42f18e9d115a0f5459883f3016e0d6c25e8a3904fe12a42b589d114de3c6c6148d8908760512742cda3168612f41348f23115a3a1405b827e9d23031448d898510222bac5c3837d154e351c6cb8c430cbe13cc1e887a1098e013c2268a2f0cea280427e8783057a021c7488a2f12ee27cc6a38bc50c7e095c77b8bbb10e2329c309884103063bec481823f05aa071c00182ee9def2f1431f82571b5a1f844628a2f1b2e310c6c38a031b463d441f18b4300060fa4742835b097a0b5451c81d1166209a448180e5127e3c6c537856f1b5e033c1d68e8300d93a462be8edd0a1e1264341890d1d060bbc5a184bd16621aec242856719453a0e0e38cde9ea332cc5078cde9d0b28bc6cb8c4307c62d0c001835b097a0b542548849166209a4481893f1e3629bc152843b185236246198c0502893c4e6c78f491cc6031432f84f307a2131c226867509fa2c347898bbb10e226cc6534f1396ae38e43f44d8f9d1609740d583211cc603145ab83510e26360c6c38b7319f62f143f0863f04ae38541a98613194e21c45dd8a031b461dbc53f8d8f1c86391c45686750ada11340c184c707a213cc7808ed1010e0af420c87e89ce30d0470d89aa9da3351c4e185e305de0fa451c80e500da1fa4586823f0dee269c13f4d8f818a197c27983d1098e113433a84fd161a1fa2787c1e51cc6031448d898510222bac4678a3d170e16b43918aa7089a0df433a8c7f1902394427e878310563c3c6c78db11da2189c4e3863f066a2a0c2be80090a8239c45f38825121a12642878f3705fa051c32689df10c62efc7894ed19b623b426c7ce630b5a1c8c226867509fa1e0c41580c5161a2e1c48d898510222bac553837d119e28f45b98cfb178a363c5f38e85028e0bf462c8f5119c13a165c38e63018a246c4c2881115d616b4553837d1b1e2f9c3898723089a19d427e8783057a021c467893b009e23141a881e51e1e2e0435f8dc10a0a205457b863901e628f4586895b1ca2313c6268c31185e2d5c4608b5b1b062dcc32689df10d2218c2db8947177e133c78a817300f219e41958cd9051a333473d8e791d0a23147414e859b0e368c50187e915da2f943548a830e9211ea6c7c7131cc616b4391844d0cea13f43c182bd010e031448d898510222bac467893b009e23141a881e5170e2a9c1be882b1e1e351c4d7818712b6320463f8c2f147a2d5c6c18d8716e62f142528c9b1b1e051c17e8c4518b237d479b8ce1051a1bfc76d8cd90afa370c19587e1157e209433c807902e6133c2db88690aa2218c5df8f1514063a140948da31dce02fc74889831ded363e5c38e63018a246c4c2881115d616b4553837d18fe12943898723089a19d427e8783057a021c467893b009e23141a881e51e1e2e0435f8dc10a0a205457b863901e628f410e809d135601941a7895b1ca232046278c4d186230bc5ab88c11b062dcc5e2864d13be21a443185b7128e133c78a817300f219e41958cd9051a333473d857d1e823b6c1a083c51332207c48688250252363c741cd470d02253c1f48a3901ca3c346704cd3929e39066f982689b1f218c5df8d871b462adc50188ad089e244c15a836d1c5d3c360e38f0c9cf7218c5df8d471b0e2f143f08abf14063a146d1820703721cfc4a783e31686000c1ad84bd05aa0324134890300ee02ac6de8d4b1c5e365473d4e719cc6031448d898510222bac4678a3d178a2e1c2528bed0d06143c79b82fd028e277c4318bbf075e3c540948e2e9caf26ac30e8e5709693c3e73185ad0e46113433a84fd1e1e28bc0628b0d170e246c4c2881115d62a9c1be88cf147a2dcc67d8bc51ce21c4c73185ad0e46113433a84fd0f060af404388c5145e36c44158b87018a246c4c2881115d62a9c1be895b189e31346188c2f03ca233c51e8b5711820d446c18d8716e6051c32688690b6e133c0b980790cf20cac66c828d199a363c5dd8e4119a62f9c73c8e8299a72e1c73180c5123626144088aeb0b5a2a9c1be8c31185e07944ad88690b6e133c0b980790cf20cac66c828d199a1c4c391844d0cea13f43c182bd010e23145178db1189e31344678a3d16ae23041a88d831b0e2dcc720857d1db63a0a6c7c8711366329a738c2fd18b23cdc6708e7117ce3d42738cb871cc6031448d898510222bac2d68aa706fa26ac3e183411a8e1c8c226867509fa) (q (ReplayFast.packedGroup 6 0x3a1404382bd0f0613f433a844d170e395c1be8cbf1d7a370c4128e3719ce0bf4745825d03560c840188a25028e106437b8cfb16e62f147a4863f04ae2afc2a287e11c863c4c0f28b5706a2360c6c38d031e2a280c6d187e9003e06d40978bb5115a09fc09c86b51c26277c6a38e2f1dce36f405f82251dfe0bba787ce630e263a1404382bd0f0613f433a844d0e463c4c7878977100a07945ab88c106a2360c5b98cfb178a2e1c5c08d030cbe337427982fd1dba0d041e887a101d2131c12e837d035630bc6188c4d189e31fc7288e7906421afc4ad89ab0c7e2afc0188dc104ae28942828147102a19344ef8af710d2218c31c85b7177e03cc2678f15128e05cc03c867917ee0cac70a84a51c3633640278c9b02520a3437f8ee7199a02fc1ac8e7a9d0b398c0628f0f1d0a395c4bb88051366329c4388bbb1d8a2d5c6c38e790fc22dcc5018da319f62f1431f825719ba30c461783510e26360c76d8f5107c60fa41ad8a39118e039469f8f0d19bd3b167878977100a385473c4f179366329c4388bbb1b5a2e1c48d8f490a8a390c1be8e8b04ba06ac1908d8716e62f1468189ab1e2e32e430e87e9096a007c0da812f1c4a2ed4456827f18f22ea47624f2187c22532742cb571b0e2e1c73180c51d0a3d243f08b731366329c4388bbb140633ec5e2863f04ae390c790837d1d1609740d583211e2607941a88d831a063c6402788c51c263d043548bf70fd232e44ef4f419366329c5ab8d87170e398c0628f490fc22dcc4388bbb1406368c67d8bc50c7e095c55f85451c860df4745825d03560c841a8871316b6360c6818f4113be26ac30e84b51c4a32e43f481b51ced3d064d98ca71a8e368c4388bbb1c86246c5e28f4110c626cc6538d4710e2390c5e28b8719ce32c471b8cbf1b8620947848129115a38bc77385e31b7a02fc17787b71686000c1f48a9d097a0b5451c873b13761ed4072838d01f22b9c63b8d7b1ae13d06226867509fa223c58687e9003e06d40978bb5115a09fc09c85e30d6a38bc1778dbd1dfd39de4568c791df932e65868419197213f277fc1f91dfe1d2a78cc91b130a20445758aa71d121e8426384f3089a19d427e888f1e3133be1be8e8b04ba06ac19080310d2a26bc677882b19ce39da77ecd47115a178c4fa8efc997f31f42528cbf06813c2678488629d0b398c062891b170e0df47878b5706a22d6c6c18d8716e633ec5e2865f1d5613cc1e884c7089a19d427e888f161a3a147878edd0a1e398c0628b8706fa197c27983d1098e113433a84fd161a246c447898514023c844088aeb154e1e8402788c516ae0d443898d831b0e2dcc6d689b30fd2329c354884110e2060c5dd8f4117763c3c4628b5706a21c4c6c18d8716e61f845018da3025e09fc7a883e9147203947484f418afa3d0465082b30d061bfc2528d7f1eae368c55b8a03115a1f5c5ef844b14260a4471f8ec91de236cc1d980bf01f2001c71a8f509eaf35fc4628d431d063d441f187b707d20d6c54e8a3901fe08e40728cdf06ee01b428b8c2c9d0b095c31389c70a6a18fc19a8a83056a3c0c4e58aed00c220f44d987e9194e21c45dd8a03036a04bc456827f1ce2200c5db8f4a9ce32d247654ef7889e3b46400836c9c5b38b44a64e919dc6337a6c7cbbf10c6277c7094f098252244c7174bf7957e15145fa8bf71e1238ba790cb8706fa3c846c78f489e43398c0628b5716b62dcc67d8bc50cbe13cc1e884c7089a19d427e8b0d1e42398c062865f09e60f44263844d0cea13f45868a970fd13c8612b8535056a01843f48e3914162ec423d4e25894a326c1998429068139fe74487a1098e39fc2798f011c493c8e5178d9718862b847908f229b9320f4214834099a338ac0064eb38a0a370435f4cd399d62cc2789cf0f12ee20140f28e6316ae23041a887131b062dcc67d8bc51a8e3c4c6178c31189a313c72b895b0cbe337427982fd07a203a412e81ab064200c473c87e10c7e385412b8cd3170e03144bb88051cf20f9472b865f09e60f44074825d03560c840188b810d7e3704282881515ee18e407989ab12b631fc6188c2f1a8e36ac76d8087057a28943c1814709fa193433a8869089a18b42db8723099e1e840b9804f00f20d641c98eb30cf2153c168832b094a336464d8edd06820a3437f8e1b199a02fc3408d370e22253c6eb8cd099a72eb404382bd144a1e0c0a384fd0c9a19d42b68869089a16dc39184cf0f4205cc02780790cf20cac66c828d199a334c5dd8871194e1a043098eed10823722669c7e11a8e361c5018da31e361a046694f139e1e07947318b5711820d443898d8316e633ec5e28b8706fa3a2c12e81ab064200c47898e911c86256c7a487e10c7e0f947688f0f19f62dcc6c1871306a223045ab8e63170e0df47898e911c863a2c12e81ab1a8e031448d8d87178a1f8431f82571b5a3bdc48d8985170e0df446289c3009e3a24263844d0cea280427e8183161a21043f44ef79366329c4388bbb1406368c77b86f7111e2c3433a87e9089a06d426388ad1d12178c02782ef1c823c8a77bc9b3194e21c46d6891b130a20445758b8706fa2a9c77b804f1d121e8426384f3089a19d427e8f189da3095c0438dad057a28943c184fd0dee19d42b6844d0c5a131c67383d11d120bf4279804f028e3c0432688691da2351c5c38b811b56) (ReplayFast.packedGroup 6 0x5cc03c8679065633643c6828d15223334663884f197a12f459882ad0d7636f457088ad1d6e36d4037827f047e02f415585f09d6f22b475b8bdb195d391e5c38e63018a246c4c2881115d60df45538e4713563c4c5ad871317361ffc745825d03560c840188f4f010e371430e84b51c4a3d2426c8e7f009e390c65c80af06a2360c5b987e908f62edc5ef88ad156e3bf265ecd471979329e55b87e9115a2f7c23d4e3792b6394463f8c4f189a30c46178ec79a8e2e0435f864d13be21a443185b71886133c0b980790cf20cac66c878d051a2a446668cc7109e1a044a787b71686000c1f48a9d097a0b5451c8539166209a46f5890301ca1aec5798bb70ac229bc4e68c1d005e318c2244f2f9cae197c279895b17021afc7288c31185e031448d898510222bac467893b0f423cbc4bb8cdd0e4619344ef88051dba113443488631cf21bfc33a8a010b6e0bc427e8d47099e1e0c0b982bd00f2021c33c8e8306560bbc66c878d0f6e2d0c00183e9051a2a4454e84bd05aa28e46668cc70e76240c072884f1df6060c7638a6f183a11246b88c631bd53b1e6d5871b1a83350459f4f0f988a311c12c4f4f857a28943c1814709fa0bf433a8ce70899391e789847703ca391c32688c103ca256c7a78f130ffe2e1c1be8e630e263c3c04382bd0f0613f433a844d098e3a240278cb11b860f4467381e51b062d6c1a888c114e202bc7638b9b08ee36342798f011c6e0bf45c3837d1e922544178854512b6390c745825d03ca33ec5c086bf194e36ac1ac82531c1e3b92653cca71c9212f45a18cb3141e08fa653cca709d2184c74e8b31097a2d0c6598a0f047d3a766218b73178a340c5a486bb1b7a1d3c57080bf1d3a22b27a7cf4f109d391e43189df1c253c3e0f28f1308ee3c3c5c38e63018a246c4c2881115d60df45538b731b062d6c389835103ca3c4c0578ec71e9213647218b9b08ee36346218e471d121e842638e87089a19d427e8b0d0fd211ec5db8bdf17c622b476f84310666352448c8c9b094a067c6be86bb0f4a003454e82d511e21fac28881550116267c1c68a53156e279a723c8c103ca256c3268e471e261ffc02789b3194e398c6c18b5b0e260d4446081e514e202bc7638f4912a215147218b9b08ee36346c38ce51b863aea723cf4f109d3c3e43189df1c253cce1ad8b3718b53a765ef8bb50bae2ea455a89a903da2f3c2bf84ca99cb23146218d47170e0df46728b73178a340c4388e49097a03842b58b4314de0bbc4a78c291b66178c20686810d0a22b474e87a51e662a7469f85fd183e31045db8bb5067213c2724c8711886351c35b899d16623a1435d840d0ade16046de8ae11dda20944568c27089630cc75b8c1f1c913b1e062891b130a20445758b8706fa2a9c2d6865f09e60f443d084c7089a19d427e8783057a021c7418df113be384a6f8cd470ffe013c23b8d8d10c6310c17783e316860d6c25e8643166237c47428ec70d753c4e7898bbb10e226cc6534f1391823c4c4278cc71522079473180c5123626144088aeb119e2d5c1a887131b062dcc67d8bc5170e2e045a58f0f17ce391c6178c311cae1afc556895b0cbe1e34279832b07a219e4074807904ba05cc0d584cf064216dc01888690c9a3cbc65b882b144a1e0c04384fd0cea11343918f470b5a1f8431f8cdd04ae0bf406c82d1009e3b945d64e479e1e07944608f13109e398c0628b7319f62f145c3837d1d1609740d583211c8e3d244ad863f04ae1aa43f48cb90c9a3d3a723cf0f1cc603145ab8b5b1b0e2dcc67d8bc5170e2d2432f84f307a2131c226867509fa2c343f486a917ca095c31389c70a6a0cd454182b513962bb40308a03100604bc7654f0f91823c4c4278cc71522079473180c516ae0d443898d831b0e2dcc5c38b8116963c3c6178c3118a631fc72b86bf155a256c252865f0f1a326c279832b06660f4433c80e900f209740b981ab099e0c842db803110d219347678d47196e20ac5128783010e13f437b8675089a1c8c65885ad0afa3aac66e8e830fc2372450182ef07c60d6c46384911a7e368c3f481b5025e22b413f86b5055604fc2834e399b1222ba65bc9af028e061c17e86d51bea0f6c146885315aa23642928457196e363e0d88a7a9e1f2d5c4608f13109e361c5b98cfb178a3c3c7a487e10c7e280c12b8d8f16e62d5c7878f491b0e1f845018e390ede29fc7234d8f9cc603145c3837d12b6390c0f283510e26360c6c780871e32013c78b8f149c5f365c6218b31137616c443e8ada9b1f2e1c1be8e8b04ba06ac1908031057a28943c184fd0cea113467382fd028e3c563268f4f998e2a445c088690b6e133c0b980790cf20cac3c686be9c8f390c4568b871cc603141be8f491d1609740d5832106a21c4c6c18e470cea113426383d109e61fa458684190dee0af413f8f4f010d3c3e4608f13109e331c0f28b8706fa37143268a911702256c43485b7099e05cc03c867906561e3435f4e859b2e310c49f84270b613c4e0f28e630e262dcc67d8bc5170e340c7898e85010e0af43c184fd0cea11347878e571e920df4673863f1d160bf412b825d03560c840188a25028e3c5473187131d0a021c15e878309fa19d42268f0f1cae339c17e8b8706fa3a2c12e81ab064200c451281471e26363c0f24f159e2a38bc5fb89df1c2538be7878e630e26))) (q (ReplayFast.packedGroup 6 0xf9a73dc953076a03f270ac0fd034e0f9a77fc03d10653b9e6dd82ec998b37d41468c0f181a1d1456a89eb198a2ab25fbcd37062a15d278bcdb314d93c566cb86ba9e3321dc5058034975b31246238ebb9b4217c2672cda7189631140b08d7b11cd3a7644a86811e8f36446a38d871e8e2512724cd87002a26ec360831300c5383e36a83da9dfb2fac5f48ebc9c87364c4f24e259b7a202a661ccc305c53d3e6108c230cc137066c582a0996b34bc0948bb904cd3a9660482fd0c161fbc6c581e513d23a926e9c1e50a0a374c6e08cb4995f112c2784eb7977234bc489844b10f2099c768ced108f133260848cc89c0b36ec68d8d1315f537c6732820c9d07203c6a78a6e9e932f743bd89a90bad32e66c6805c9b8b2f345e38bdf0b6a157a65ecad50cad3aae0da8bdf05253b7654187e517693b3e6c986529cdf233c5754e3790222612733ce6706813ad66d08c4718920cb2728cd911ca1337632f84f307a203a412e81ab064200c434a89af116220ac17e878319ba13f42d686750e46113265bc11109da25c44e78b471931329e6dd88fd0a1639fa75ecebd1dcb32fc6e54d419002113a6ecc60b0505396e72d8678982b36745738c150c51376e1df883305c5328e5ee8411022937366218d97127d336e66d8dcd0681335e121864c99b3384c0f24ca5986230bc1df8ca519b227ac1718cc51066335c5564dc380fa34544834c9b990231fc1598c9b1b86328a727c1091c9d3cde29483f89e8f37744a74e5191e632ca656cbc51b2e2ee469584f9195939fe26a8d5114913cbe6cb8d2f12e634a431a4e799a8e253c6ee8cce9c8f3c3c6ef8cce96c3362c5b0833c9d53369c6258c451cbe2bcc75482389bef21c46fb4f139e2602bc3ff8b9b14e211dc6c681e51cc6031448d898510222bac4678a3d11820d443898b5b1b06361c5b98cfb170e2d2c7238be71cf230bc6408e57155a209432f8dc309e60acc1e88f2f01d2013c12e8e7f0682031448d898510222bac4678a3d043a02744d58065069e0f1472b865f09e60f445f38c81104a39445e28b8710be0bd41788a8309363d1c4868a5f13b6113424c86750a1e227427e8f37163e1e0c17e80d310560af40a3808713be351c6ed886305de310c6a08dd89cff39fc6d581ab064200c44ad8c2f1dca0cac33c807902e6133c2db88690c9a329c6d588c5088a213c64e8eb5196d329e04382bd144a1e0c65b84fd109e15b41298ca69dcb36ac5c086bf19b21e341468a911bea331c17e884f1dca094c64e4e7f9cfe395c32f84f307a203a412e81ab0642031426c87b91c6e3b3c7374e3786822f9c64088251b860acc199842912b62e0435f8e51189e31346188c2f178a19344ef88691c6e218c2db8087099e0af40b9878300f213f433c86750656113466c878d0e460a3454885ad199a331c76e8eab109e1bfc41e8cbd1a8212f413487669cff3d1c486844d093219d428784fd1e6e1e0c17e882b057a051c71b80869cf3391c78980af1736398c3898b5b16e62e1c1be8e8b04ba06ac1908e791e262d6c7318b9b015e391c5c3837d1d1609740d58321018a2dcc73f8dc519723d2426c8e6e9cff3c4c6c18b5b0e260d4473181e51b1a11dc5cd80af1c8e39fc0628e831e9213645c3837d03ca2dcc7378b0d09fa19d422684c707a213cc7808e1313be218c6f884bd16863812741c91b130a20445758b8706fa2a9c2d68e8313be384a73cc087057a1e0c20c84fd0cea113426383d109e6197c7a484d91cdd33864ef8862994f32740c14dc985661bfa6edcdb30bc6260c45680bf17ba1dec2eb4d4197de36f43a78ae1017e22b46998bdd08bd37c65f78b3102f2386c6414e839d0637c273fc0c5123626144088aeb170e0df45538e890f4239fc263844d0cea13f43c182bd010e2fbc2798f011a8e350459881791906386c6ed4ec7838e242c5254ddb90c6277c7094d41897a2d0c17781c7047d39be3f48be508f5386e62186bb02da24fa723cf13015e1ffc5cd8a7108ee36340f28e63018a23041a8871316b6360c6c38b7319f62e1c5c08b4b1c8e30bc6188c4f18a631fc7288e570d7e2ab44ad84a51356197c64d84f306660f44074825d03560c840188f2f009e386c72b865f09e60f44074825d03560c840188c7f094a326c4ad8b4b185e2ab45c086bf1ca233ec5c38dab1cde36ac72b865f09e60f44074825d18fe129464d88c50a6211144278cc715221e34195867900f205cc26785b710d2193465b882b1d6a1e0c27e8675089a1c8c65885ad1dba15f437f82f11a8139be04382bd144a1e0c27e86751a8e11343918cb10b5a3b74737857d19ba21ec37f8da705e20bf459f81471a7a34dc4ef8431017e218c51b8b0b1886376a70dce1b1cae197c27983d101d209740d5832118fe129464d8333189e31345c38ec709fa19d42268723196216b42be8eab09b2372471b8ecf194e2bcc13484bd1686351c74182ee9d8f31fc2528c9b066626ac4ad8e51189e31346188c2f123626144088aeb119e28f43c18b0d105626bc7638cb7028e213c17e8c591bea33841468e790f86336426c8dc9065619e403c8173099e16dc434855110c61fa423d8bdf115a2adc7914e1b810e0af4512878309fa1bdc33a844d0e4632c42d683410afa25dc7558cdd1c3625444f98dc905fa051c32689df10d2218c2db8c43099e) (q (ReplayFast.packedGroup 6 0x316a6acc3e1011e356286bc3e101c234fa86ac3e10741434e1f0829ea1a30f8449750cf87c22b22866c0ef12d63472865c0ef02f62ed25c9c0ef12022e4a7b2c0ef06ba3d92864c0ef155d431e07781c4a18b03bc12f50c381de21aa860ca7501da2f3a85fca750ba2347285eca7513b22ed270fca750a9a387a85dca75052142e653a872aa16f17141438d58a16b171444f8c40986717142d58c3296a717142398b52a16717140ed8d3ea163171444d50af8b8a0722856c5c5144d42ae2e28adc9ed7103c0128f6aa153103c28c8142a14f103c4248c32a14b103c4398b52a147103c2bc50a1881e086a84fc40f03a14276207877ca137103c29e5099881e12a284bc40f15e93dee382833b1ef5425638288d3179d424e38283cf12654246382829b1725423e382803ea11b1c141e0508b8e0a272a844c70510ad421e3828556a10b1c142ee4bed8c8e0fc45f650838c8e006468e50818c8e19b45c9507f8c8e09ec70f507d8c8e271c7b2507b8c8e2c8a83cc64710bd41de32382eaa0eb191c3a450738c8e059a838c84f058a0d2a837c84f09621492836c84f1522331a65ecaad0e5210f40c94cb7955a1ca465e8cb6a0d722844eb8c82a0d322840098c5aa0cf228452b8d58a0cb22842fe8c40a0c7228416d8c32a0c3228438e8d3ea0bf2284478505d9142137282dc8a103b94166450873aa0af0adc7bd5055893e3dea829cb451ef541464748e1ea09f276c70f504d82fe387a825c7e71c3d41263dc8e1ea08f04045f6504583fe2fb2821c5c317d941062a28bb4a07f2cac499503d880a24ca81dc9d3126540e60b18f64a06f14d47b2503591923d92819c6271ec940c631f8f64a05f27ec5c9502d834a2e4a815c97d1ed540a60bc8c82a04f0dcc64150258a8e320a811c0c1028540864af8c5aa03f11ac6ac501d933a310280dc1e11865406635b8c32a02f28ec6195015812a2d4a809c30916a540463588d3ea01f087451e500d92360312805c4b1029d33062ad8cc0a01327ac660c475198139266db8e489c8f36747234f4b9b223d2a717cdb71c5d3c666d88f189d5336c47544e298c76361c6db86b5016a38a2771cd9d1dc53d4e69b8f5297ef36ec5fb4ca39b6e328a7a4cdb71e913c6e6d88f1a9df7362c77d4c9d9b4e32726d4cda90bfd401e6d38004a00b36ac06f50039b6e2b6a800cdb70f813ffe6db874a9ffb36dc2214ffb9b7a09427fccdb100ed3fde6d8839a9b4336841964ff59b42141a7f9cda1112d3fc66c687909fdf361c5214fed9b0e1b027f5cd8712893fa65db89cc9fcf368c5234fe596f2154a7f1cda300fd3f866c688f69fbf36ac3314fdd9b5606727edcd8d00853f666d480269faf364c4d84fd59b26183a7e9cdbb0ae93f466d3854a9f9f36ec42c4fcd9b4e239a7e5cda702f93f266d383769f8f36c43b34fc59b6224127e1cd8b01553f066d885709f7f36c45794fbd9b5225fa7ddcda902353ee66d482209f6f36742244fb59b3a2b9a7d9cd9d04b13ec66ce806c9f5f362c37a4fad9b3a18a25a9cb5309d53eae6dd8afa9f53364c0c74fa79b761b1a7d2cdbb01f13e8e6c68b1c9f4336341e14f9f9b561aba7cecdb116213e6e6c5833c9f3336c41154f979b6217aa7cacdb108393e4e6dd876c9f2334844934f8f9b4212ca7c6cdb702293e2e6db85d69f1336f44df4f879b621e1a7c2cdb100693e0e6ce866e9f0336dc43c4f7f97a225027becd8714053dee5f888a69ef3368c4a44f779b4220e27bacd4901153dce6ce87cc9ee336dc0314f6f9b06167a7b6cd8703d13dae5f88b029e9b34bc7a64f69989a36b44f34f1598863c527b3cc4f1b5e20c265acd9719693d965e282569eab36747aa4f0f9b3a3c3a70dcd971c3532ce6c88cb299d3365c6744e5f9b4e397a73fcdbb1cfd3a0e6c58e829a8b309c6a24e1f9a62387a6e1cdbb1b853d8e6d389551a3616fa70ecdb71c39385670a84509ec3310c6b28f149ebf36dc1c64f5d830628044c24ed391063b4a7adc5290cf53d665ef8a41103211ea7a9cda7148213dc59f4f4d9b2e01d4154863499cb350c6724ddb998a185c6ed832b03c93b4e62c8f269de3364c45a4e8f9b261472652cd8708fa0c4c3604eff8d6e303c6068c329d233a441ed885311b2115c0d881e514f6331430b8b8517160b8c77f86be9933393c3f7895b0486182c3268c9910d20a342db8ca5099e3a3c0f24df99a8e36441458df89d930f844164f5788320af2797c98b17723cba705c54f130a1f544084e3b9a7e103c4634b4d9b4204b265bc6dd061613b465b8b4d169238ea65bce0b196d363e42988d908ae363a650c0311ea30c8464dc1ab1dbf0974745ce8b01d20f4476f8333193613cc7a8865e9d23337436a895a9c7b38f44ad4f0987a2131a727c95b1c9e374a5aacb550e9a26aa5aaca6116a939de3ae80ad1e83179466fc59119df1c2c7794cdd830e3b6e76d8cdd1dfa33ba7a8cefd06f93b6e72b8cdc96ab102c35c81690eba02b42f285910e163bce02987ef19b1384e70987ef0c16303c17e4ccb99960792709ce1303c932666fa82fc9ba337447798c989ba3303417e4ccb8a0a332a64cce1303c933066608c989d8b3b146e88b55169239ea762cb511c2a2ab273dcaef1999385670a8e7b01fa27f41f34e7b9cf6254c48b80fc9cf7000451083e69c2b385473d80010d1e) (ReplayFast.packedGroup 6 0x481c64f92098d6a400a903c91304463b92902cef31c6e1c8c746844d193239d475352039d62330a757d11319853b7e76f82090f523aba8a9cc6702ea2a1c8a952018d0235a44f4912d1dd637028ffd115198d47f677c8ea0a3f736ac7e151bf9a7646fa8fcc4e71f2947de7ae8ef2a3eb1b647ca51f39ae23dca8f8ceeb1f5d47be88a8e08a3db2f7c82051eb89de11dc8f351e99cea403467880111eb9479e8868e08a3c344548f051e59ad6304a8f1ceb322262e0466151e1998e475c83651df9ad637e28eed00b163244345c08b54a3b72d2c5a791d995de448a8ebcb811d61475675c8ea09cef39bc73b8e3723a7403464c51d1935245a28e7cabf17ca1c542ae90491a2a451a8e6c6a91c3d472e69e9168a39321045bb847aa38f02d47f751c588224122736c57d1cd9470e8828e52a3833c0488151bfa00e32742698da4a37b381c72651bba01a46b28dccabf0afa43246e38dc9005234cc82851b791523ef28dad0bb088146ce750918da31a3be28d8d115170e331a8d7cb872226330a8d6c2431dea193472e918ea35733148344c0b9816373a8d4cb87198646745c6910d1c12331473e8eb1234f193472e519b9cb639f48cd51a5984e30a46e051a397d62fa48d0cdc91e3a302e63e8dca971f46745c78b8d170e302c165910d1c1232da605d19d171a2e1c8cf4cb7996e302c39487450325302e6038c0b1999467e8868cc6a33b383c6c7519b8c9a3c7a8cccd632259465e5459158a32b065c5d989eea327358c15882a5232344b46eb8dcca31f2e1c6ed4dbfa22a38225c8cb91171e38541328dbea31b2fac5f4857d1dad462e8c58b8d1d61462e5c38cc2a313384473d4ed99b4e362c76c4cc180e614fc4e78aad0e520b1445d87bb19813bb66c88d471dd936fe57780731b7d33b66c58cec9cf3364473c51879b6e3d2a791cdb11e4539165e88c771c894026039853f139e2ab421e9008a30b01cc29f89cf0e52016c66051839a5e365c21086349e1b15646ce8f0c9bfb31e46fe4f7f9a0a20040078f7ea3032da440080551fc945fe682863d16663dfa8becd070c7a1f1c3a84e9b97de05c45428e9a9fd314a41b18fe8a2f7341c07789c10ea145e62e28a3101ad45de683870500ce1d428bacd050c8e1e9c7bf517397de22842888e9a9f2322843c78f90a2e3228429c8fe8a2df228441f80d6a2db34141028f7ea2d734141eb8f7ea2d334140fa8f7ea2cf2fbc19b8e9aa2cb2fbc05d8e9aa2c72fbc3818e9aa2c323347f4515f8e423fa28aec6a701ad2fde6968bf6994f129c47f8ca69b8b20645ba8dc49d8f351c6c885591d8d456e6148d89068538e66148e38a2b330a46c48144a2af30a46c48708a2ab36e433f51539b7206da8a8cc471b36287a6fdcbc11b2e37ea8a7cd9912b93b2e5e68eca9e172f34785514d978e36b4494514b978e36b42d051499a5e365c3ec51479a5e365c03a51459a5e365c22951439a5e365c13351419a5e365c31a513f9b72283289ecc471b361a2a89dcd97188616c289ccd97188628fa89bcd9504c144d66da8408a26736bc62782c2a26336bc62784aea25f36146108572a25b351c6c8894e9c4f3644713512b9a8e36445254c139b22351c60951299b22351c17751279b22351c2dd5125989a36b43fc4d9f9892367c62982d69b4b36945bf8aba9d872de429485ef1d85448e039853f139e1d148044d459a0222843f68d44a2432de445084231d85447e680864b1a8944765bc82311d8535d66cc8c451ae935c66cc8c451ae135ce6cc8c451ae539c65e68e70a237348431e815104953dd65e888a10fd63dd288ccbd108ca3dd288bcbd1030a3dd266ec95b040e337436a87ae9993256c66482069c1f256c66e8e0e9d63079475886be9d673acc0f24d8f9b1e079288ac1e506560efa889c1e50a0a1662888c2e3109e1a7c2924cc785c6213c4198cc696ab0b8c34f814e98bf0d0425280bf104a317c5aa81350b392d5645f8b549e7f0d0479f88ac9c2f385c1a0510f86820f141a74e878862013c43d893a9e1310c41be8e871e113766218804f1d0e1e82725ce4b0861394e72984309d130df40278e89098d39561be84f31e113a36746837c9cef39dc1b3837c9dab060c13f8edf1da9337e0c1827f19be28040914f419e820a8c0c14ead83063b7c7564c9b99361bdc13f4f2d84fe3cb466f4f5185fa1fa47a884191ca9328617e8087194228940a34e3d85fa218c6ec8e3c9cfb0bf473e8146a21b00f435f510b894a02fc341889c9d833b042524f05817e2094782889c9b93372405f4e8b9d1618b42a751098faa153a7abc7e9010e3d447ab4cf18fd22c340624cef99de0ee43f44ef3810e33c47794f3d93563cf411f4c9f935622b464f861c9d433a844d551079356019404e510593e608fa780cf01047d440e02784f30f413b6e027897712753cd676d8f34979f20045558bce976b20043228bb4a20320041b750ff9002118a87ec801021543ee4008478a1f320040304d1d8c7a100468e50f78c7a09ba87ac63d15bd43ce31e86c4a1e318f43ac50ef8c7a0222876c63d057143ae31e8962990705c44718c8298b705c42e38c5aa1d305c438b50e782e22d02872c1710d2d438e294870702854386294820b18b531062948137188134fe29488471a7d437e2948670a1bb14a449a50db8a520e3a86cc3e107ee))))) (q (q (q (ReplayFast.packedGroup 6 0x49d66628dd51e3e396c939ceb1170247ba938cf1d1b9249be5f38dcaa4db2c64888906f24d72e04886526996ee2a5c8185267a4ce45148a48baf1772344c8188a971bc9499e9308abf24ce49845268abf16ee2a5c8188f851a36344c60191471b962ec490d8dc6a4cf37945dc8129228e372c68a8d131b8e03648188bb3209149965dc898b2289498e9308a4d157e3e1436c8ba71b9645148a48dc71762345482452618bbe0ebc92fcdcb1b8d49765ef8f8a9ddf403473a8dab1896311474a8eef1cbe3d742ed897b1d4e4964733525b988e31147db85231f5949666238c450e86260c7db525797be1f3c71f4de39bc63eca92accbb2251494e2be85df075e3b5a928cdcf1cce201c6bb822522e616e47d2524f9e62177c1d78ebca49b2dc46784cd59efa23045af8cd4a497396c88a524997162e246078c09246237945b88f7d1182491e5af9008a48b303c6fa8c09230b32f45a58b4f16a24612921cf011c95490662c91c0a47f39d491c8b7119e148f618387cf1f1d48ee7518d831e1d48e674f8f030fc248b46fb52379cb6403491accd71e3d48ce673844d19b23d047ae91bba3763a32918cb8b1712303c604922d16da48be3e29008a45b2eec0a48f7ca45748a462c91051db548a666c8e6f1cee38dc8dd5227989631146bf8fd0a44b2d84911c0d504c948868078c591e79487e15891269b27312c6238fbaa2b331547255197a33a2e345c3910d198d40ae65f865e98bb3bf432f521b8e2a177c82452199f4e30f46bd8ce11d5a39f28a8caef1b3a45441a68e35243145467ff87dd213b35ac5078c3907c638d484e90a9000e45425bdcd6b224d329e72a865f242e3c245db8e9f1e06079c90e8d3922d213645ba8ca70d522dea653ce550cbe485c7848bb71d3e3c0c0f3921d1a7245a40a08c9f1c2e2f9c6e58f01154622ac73385f51b66329c38a8e89062e2d2c7078d8f1632360c38980d52435329e5ba8e55242e3c240f3865f1d3e3c0c26c8bb7194e2dd472a92171e12079c32f8e9f1e0613645db8d3922d20c7c23d4ca79b9e31e423d8819193d45466539150a43335ac61c521b9ad644a471a834d000e3ffc73f885506b2444465b521d9d3e3c0c4a88bb71b9e3af463c8df7193e2ef440c8141195d485672a92171e12197c74f8f0305e213645db8a41242a373c25b8d3b2396487425b8a4119fa472427d8c9ca43b2dfc90e8b7516f5487672a865f1d3e290490a8dcf096e3c0c178921d2436354472a865f1d3e385c52092151b9e2f9c6e58bb7096e3c0c69d904924323c042fa8dbd18ba36ac73f87b51dd230e290ecc9d19f22bbc90d8d511caa197c74f8e17148248546e78be71b962edc25b8f031a76412490c92171e0217d478491cb0282327c5518dbd18ba367490e800d0f6a30f48158f350bbe3a246538a0f18720f8c6f9909d2152465c3ee9150a05729045db8e550cbe3a7c90a8dcf096e3c0c69d90492432317470b8be71b963c042fa8dbd243a1ed473f8d131a162bbc6fb84d90e623c7c72d9115198e0d648158e891b2a1d84249847b16d2330c8f791131d62448c7268e2100163ea2815ce550cbe3a7c70b8a41242a373c5f38dcb176e12dc7818d3b2092486490b8f010bea3c248e58141193e2a8c6de902b1b5e396c62e87b51cfe0afc48186932436355c6a88dbb149a13641ac80691d12124c7cc847b1b1a2dc48f78cb711e6283c6e091591b2622643638d4d0a392dee18f847a96ff2dfc5bd90069f532c6c7d4521da436354472a8a411e0231747748c38987b15bc89d521b9caa197c74f8e17148248546e78be71b962edc25b8f031a76412490c92171e0217d478491cb0282327c5518dbd18ba0bc4673921b1b56327467f8aef1ad63e9c3da800703e2436c61e521b9caa197c74f8a41242a373c5db84b71e0634ec82492191ad6395432f8bb71d3e3c0c52092171e12472c0a08c9f242a373c25b8d3b209248646de8e1717ce372c62e82f109b2339c7d287b5000e07c471590db1e662a8c7ff8da308f62dd45778c3d0de6327261cca0f224d30f661e8c391a02342c85b8c2b22f238ec3b087731e9d485e62a8f00a433395432f8e9f242a373c90c8e6718ee485a90ccbb71caa3c2432f8d3d1d3e3c0c73388ab22d1485e3bd8c9e98bb395432f8e9f1e062edc6d98c5d23963c2290ace550cbe3a7c7818bb718f631e47848c9f1f3f05048e551979376395432f8e9f1e062edc6908c8b18c240a48b08f0903ce45a46d988ab1ffe22047334ced970e2e347588cc2a27b347c6b28d5f1cf23374868cbb9242710848a14e799e6a3c7a869cc3f1ad223cc667801519d646946b488f3187e333c00a8df3225231746f3854321a62ce482f8e9d1cf20ac479b87ad1bee25e450785d924263034868913d18ba32346438c791f820d644628f16a27b457c4f8913d1b0e44946a1804b19d944f67fb8c4f214d434660690d11902429a868cc491bda311c6258c0d188a35a46f9912918ba434474a8ceb2146427c749909d213244f48cb8dc12422457c112913f1896312411285e31f3d44f66f68ff52146427c749909d21323a0c7d98c5d2262456489e913f044a48448b852139ad237cc8948c5d1e65484663f9016a27b2d3489e8fba9f3f350c1db8f9f242222947fa9130a4232d3489e8fd8a41f3e947168f5ea41b1ad47b8520b9b7a) (ReplayFast.packedGroup 6 0x2b4c7a552ad9d724aae48992a98446497a94eccc523de396c9428da31b56303c6068e571e3e339c326844d048639d480b8ea31b062234748cf0f1d4d4a169428e91253a492494e8b81203244348055249a452488477c9245177e491c3f0928f1cb649da94eccc523de396c94e8e91250a406458c8b55248a403471b8dab24924a1480c8cc516322d549228e0924723cc294ec2430c9a3c7a94ccd571f4948c646087c504c94926391844d1cea360c5df901916322d5491492211df233148f78e5b251e2afc3f08e09235244347468b891716492463f8c81254a44449028d6919c748a49108ef9252e178c4c18ce31a5649c2926cefd1cae3a3291cce5719ce113473a910d249a48e280cce0f1b1d4a9e7468e369d2349dc72d8e91253d4a9630f871304c94a7e121864d1e3d3a46748922924424a1477c92771cb64a3c3f08dab181e30247988e5719ce39e42268e75253e49146c192a517062e149238bc3193e358c78990090c3e4a9c75352a5a50a49147988cc5254a3822748c7231d22113473a91a89d23403471b922924424a1477c92771cb64a3c4a887e11b56331493a8e8d1e6a395c748927f1c1e363c58c90191c1e363c9149221250a3be472d928f0fc22e04886900b248a491c5dd8df6a03338245aa910d248a2e2480c92450fc23314517926d246237da80cd22b203249b46b2929904ca2db49168de51b061c4c94e9204a54f178c94b52a59c1e363c72b8ce7089a48fc88652a3998a303c6048a2f221a49b45c48b8b245f230491752a18d6a3fd294fce0f1b1e2c648058b551702443294ed297130636cc2f18eb917862f7c7c5929b8b1210444c091a0a5331c8c2268e5b251e48a491082451b06187c90292970bc63ae45e187e11cea3df45b88cf0a52f311c62292551f6d4a363e78f8ca0334a1492292311bed4a3e91492211e06463474f8f1f1e621934121900d1c6e3a3463f8c811cd9491e5b78b851706303c6048f7d16ae491a942d2851d3e383c6c78e5719ce113473a8f0312a23bf46d58cc5181e303470b928f197e372c93b8e5b1e3e1934121900d1c6e3a3480c92851dfa395c94792771cb63c7c3268243201a38dc7468e0f1b1e33145d9928d250a3bf472b8e9f251e385c65f8dcb24ee396c78f864d0486403471b8e8d1e062afc9278eef1bed406673c92810596076464f901724da49047518a651d4e496c6fb8cf11b66112c5de8bdf1c7d3bbe5dc9295825245125d9ce9f1c2e32fc6e58f03157e34a47a68bb91bed4a3e9428e9f1c2e395c77e8be71b964a4c9478e5b24ed4a3e7078d8f19ce11346d58cc5181e303478f8e790c9a0b2c0ec8243203649b480690e71c6e3a349208119160202847ae91091cce35ec4ca8d670dd23b9a940ce0f1b1e339c2268e751b5633146078c0d1e3e39e432682cb03b2090c80b926d201a3a8c71b8e8d248229940508ea72502399a949d293177237da949ce9f1c1e363c7818abf198a4a4c6d6928f228e451468a8d1320922ecc5f290311bca38244c5910ca5273a7c72b8efd25260f6494a8ce7089a303c606900d1c6e3a349208eef20314a56121864d1e3e396c93b52939d3e385c5f38dcb1c1e363c7818abf1cae339c2268dab198a303c6258c0d188a4a4c94a8ce7089a303c60692771cb63c7c32682431dde406294ad2410d4649dc853926d1cb610bc22a8d291e3e397c8a3864d1b7a090c7fc900d048e38dc7ae891122114a4e72b8efd1d1a38dc80682430c9a3c7c72d9276a5231aa4941528f9d3e383c6c78f031cae3bf466285df251e383c6c78ce7089a39d455f8cc524ee396c78f864d048633c49418e09221a3cbc6fb528fa4ee396c78f864d0486403471b8e8d251b490493dc6a324d94a166d59229244233146258c451e621c8c77c844d1cea4a147988723089a39d493d8c4d235249dc7468e5b1c6e4034121864d1e3d4a1691583d90d4607648d492771cb64a147078e791b1e49b478f8d290c9a090c8068e371d1a313c63f8c811cda2afc9448dcb1b8e4a1c8a38dbd00523fe46e486370fb63a8c6f08e5f1eba21fc902925b082e338a945c4b71a764122944cd291e9a4a1e5dc8df699c748a49108ce31df14a1693b8e5b0e46113473a91a9189a3a3471b900d0486193478f528399ea2ddc8184ce3a28e3d346e58e171b8e088c75c50af97ca4122931cd1320614a0620b925aa4f749ec121900d1c6e3cc4391844d1cea48a49108ef923523a3463f8c811cda49ec121900d1c6e3cc4391844d1cea46a47468e0f1b1e320463f8c4f24ea48a49108ef91b5633146258c4518124a04704910d24c649ec121900d1c6e3cc4391844d1cea46a47468e0f1b1e33149408e09221a2afc6408c7f24ee396c91492211df22f9c6c982cb1cf249849328df6a4c7372c6e392631e6a0b2c9368119160202847ae9109215e3722931cabf190231fc930926324ca1c546f24d939c6e3cc4391844d1cea46a47468e0f1b1e31fc627922924423be46d58cc518963114604926d02322c040508f5d22123c74857ce5f0a2610bc8578e931b26338c1989156a50349ec121900d1c6e3cc4391844d1cea46a47468e0f1b1e49d491492211df233149338f35059649b467a926919e1499e55f8c8118fe4984933527f990231fc93ed2791c2d49ee32692771e3e396a93cd26f1b9d49de66292731ba9)) (q (ReplayFast.packedGroup 6 0x37b4943900d193230ca6edce5b1bb54a1e391844d188e312471b8f251d1a313c7f987691b413f6e951924516e240649149221198a3f6c72d8ef9251e1f84704910d245a37da944c58924bd48de5e48bc71f313f6e8f78cc4a4eb3cd493a4f11a49a4ae478f52a3a0322c645aa52b1a5624a8c5c08f311cae339c2268e75198a37547588e5b1e3e19346788242a5634ac46d192a31e62395c673844d1d3e3c0c80c8cc5181e30347889245141604bc0da9241193e3f6c5178427202e406c9368e2b25064a446d688411b9e37f463c8e9b1afe337a7edcfdb1cf2396c93b4f1197024064886900a9b2733d493452b1a5464ac49518b8120324914886900aa5632e047988e9f1e061f8480c910d2016491c5dd8df6a47f0e441128ce3a276375c90f52a3a54649047988e5720322c6466292771c122d5472d92451e3e19341218ce31e6249dc72d8f1f0c9a090c80c910d1cae339c226923ea50b178c92ad2551ea932ee65d8f72a45f303c604922ea5473f6c80c8b19198a49dc7048b551cb649149518e78a53f089490f4eef81b22a5c65f8de51dde372a74bce9722593f6e6cb8f311cae339c2268e75203233146ea8c0f181a3f6c5c18b81170a44347589017214e402c94f8e5b1d4608d492492451e3e3e846d1864d0ce6090c9528ea71b063c3a7edcd971e62395c6078c0d1fb6429c11a8fa09d233ffc701921ea473372c38a8cbe9fb7365c7988e5719ce113473a9019163233146078c0d23de38245aa9017214e396c9228ea3046a3c7c7ed864d0ce6090c91c8da31b062c8474852399e62406491c52939a563d348a38dcb005232fa94ecb8917164a92940d281253a4a4c95a5281a452488477c92771cb64a3c94092850e46113494e929325622e1c80c8cc5201a38dc93a8e8d249a3cd4626922b0596364c93692911e214a06121864d1e3d4a1694e929325622e1c9428f311cae3a7c673844d1cea4ad492092771cb64a0478f8c9f0c9a19f46788242a56b076473c923b9cb649da94ed2b1250a4a7491d92771cb62e045c19019181e37d4886900b197a4ad4121864d1e3d3d067468f1f257338dc95c864ca56b1c8c2268e75201a38dc926922b141633c291dd29d2452488477c929325622e045c18b87250a368c6d5901919b233146078c4b188a37d493b910d1cb6402c9478cbd16de48ec95a8f3524e948ee1218c9919c23a345178e3724da33d48188dad111a481491d89a319de397c4208f40a5734034121529d9e62395c9588b81250a406493b8e5b1e3e1934121910d253a4ae2671ca0b19c54ae68059244a5274a4c121864d24ee3c7c72d5293a5622e1c9499285257248dc91581cd0e46113473a922924423be48068e371d1a31fc6408e6d157e4a246899287228d4a269348cf0a46f4a4c9268e37246e49da95cd2930e46113473a92b92452488477c92b1170e49ec93b8e5b251e3c7c55f864d0486403471b8e8d18fe32049448dcb1b8e4a446785293a5724ac49428f311d3e4a4c7818e17197e2ecc55f8dcb24f649040e680cb252a344c65a8df6a52b49a48188de5175e4a5293dd01924f6331295cd2b125724a1495e82430c9a49dc78f8e5aa57f38dc677524ba0163c7c92552bd8e4611345c08b83170e36ac80c8c0f1bea403471b8e8d189e49fc886900b197a223490292b39cea33c48068da3245248840da812f1d723c946238c450d6a3ad41568e951b063eca95dcea70485498e55f8bbf16de498c8a352b9a5723cc472b8ce7089a39d49588b8517022e0c9428da31b5640646238c0f181a31146fa910d202e402c7518cbd254a3a9c6c18fb2a573090c3268f1f1cb649da94fce9f1e062afc70b8b83198a303c6fa900b20de32f467a8d29177e2dbc81891471e9a2fd477252b1a50a406458c8b5525624a7c95c8f310e46113473a91a9250a406458c8b55256233148f78e5b253e4ae495d901916322d54958929f03b23cd495952bba4564aec4ff92b91e624814391844d245248846628ef91b56406458c8c4b188a49d47468f35189a320464c927f059640348888d93023202845f38f5d1e22372c72f867d1b9204ec75c8d67072235ec87384171f494aee71b900d0486193478f52b9998a47bc72d8efd1cae3a7c78f8ce7250239e4326844d193e07641218e75201a38dc74692410cfa33c295bc0b51ed94ace66291ef1e3e396a94fd29f198a47bc72d922924423be49478abf20323824942910d256640646628e09221a47bc72d922924423be49478abf16322d5495886a322223cbc6fb52b3a45607349328df6a53f406458c8b55256233148f78e5b250a368c6d58c47181e30346228efd1cae3c7c9498ce70c9a2ecc2268243222239d480686a3029a38dc80b8e8d1d4649047d989ff1d4d4ac66629285256249148f78e5b253e4acc7988723089a39d46d592751e6a4ad49158a0b19e14ad68068e370e46113473a8da3084e46a47468c4d189e3fe431b923b19e20abc90252b3998a47bc72d8e571e3e193494e824299c7339c2268e7519e14a76673844d1cea368c6d58c0f181a405c91d8ea7055e33c2958d01916322d5466291ef25624a747988723089a39d491492211df233148f78e5b251e2afc9228bbf1b2e4a146d18dab201a38dc8d48e8d1b06223463f8c811d4e3c3c26090b11fb635a467152b18486193478f8e5aa55f) (q (ReplayFast.packedGroup 6 0x3c447ed927b24564acc93b8e5b22921c8c2268e751e3e19346788242a56335ac9584c0381b22f748245149a5a64acc93b8e5b2452488477c8eef251e293455f92bf250249a454b8d1b1a263e546749149228e3ae46018bb11c2e486c60552b39e62395c673844d1cea4acc9628f1f0c9a33c412152c59cb649da95ac58908223b92959cf311d3e3c0c55f8e17257e327c9698fdb256633d49489269197e49046e592b5122648e46fb52b3a4ee396c7988e9f1e062afc95f8c9f25a63f6c93d92cd248239e49348d1319d14afe9698b87257e4acc9628723089a39d491a8e371d1a33c464c5235a01a48d2962d28125a64b1467a8b83170a4acc91492211df24a3c13992bf1e221c8c2268b871fb6312c6229269250621049158dad07b2076493a8d2916c2360c13280d5240a178c92a8f551a9e35441af8de11fa248cc7ae91d2a567396c93b52c5a57e49dc72d92c525a64afc7ed92771cb64b3493a922924423be493d8f1124563bbc9478abf24d2344c8a38bb91bed4b16391844d1cea3c7c3268cf104853cb67968f2523a53bbe5c392c19e3e1934121900d1c6e3a3463f92c0a57f4b4c7988e571d3e339c781844d1cea4afc7778cf524d24b1478f864d19e2090a962ce5b24ed3bbe95f8f311cae339c2268e751d3e3c0c5268abf1c2e4b4c7ed928124ee396c78f864d04864b3473c924f1dde3e546788abf24d2346c689914722922ec4601921b1dc94b3680c8cc5059649b295fcf311cae339c2268e751d3e3c0c55f82731c2e4b4c5c28b8117063f6c9408cc51baa490493d92b51d6233d46948e5b1bee2d8478f8bb904ca19347a68b730486372c8188cf10d5232fa969ccc523de396c96992bf0e46113473a900d19e24b349149221198a47bc72d92bf0e46113473a8fdb258a49d48d48e371d1a49fc75c8c8118fe4a0477c928f203238248868b19059644446b18f11256648ac4a88a4d0cfa4b2c9028743259e11646fb8f25177a4a22967d25513064a6c96752d38486193478f52d18b12104492f52cf9f3a3e1c36c871524bd4a2618387cf1f3a328c94452cd998a40647048fdb257e4b1493a910d16320b2c8888723089a39d48d48b8b17124b1c902815901aa0992964c0a3033e0e4493852c789a2358c96352cb97162e240ac80d504c94b1695f8cc523de396c78892b32456382494092c52452488477c928f149a2afc391844d1cea40648d4910d259648a49108ef918fe320493f926125914b2e7468e37201a090c3268f1ea5933ae49328dfb1bca2e9c33e8f9ca58b331480c8e09258a4432963c74325094b1666291ef1cb648a49108ef9251e2afc80c8b19258a4b1c5dc8df6a58f3f6c0a692bf198a47bc72d8f11256648ac6fb8e5b2452488477c928f157e303c606898b24ca45041d784f90bbe347c8d0822522521edc774906324224b02962d1111e5e37da961c3070be63e72960cc8124c14ace7ed8cc523de396c91492211df24a3c93d81d924ea4064704910d157e3cbc6fb4f41a4fe3d025d9c339176946ee88a906e9e5b1c8c2268cd91e5a3c948dd52bd82de42e437c8f9d1f0e1b6438a8e72a57f406458c8cc51e62395c673844d1cea4afc95e91ef1c12444472d8f1f0c9a090c6788f311cb63c7c3268243201a368c72b8ce7089a3f6c5d9867d0be6327c7928c0f181a405c7ad92a097673cc474f8f03157e3f6c80c9241256a44347978df6a543311c62480b525414af67988e5719ce113473a8cc5257a47bc72d8f1f0c9a33c41215239977234a48a352bd9e623a7c7818a4d1c2e395c7ed9281203233146078c0d257a07648f78e09202e406c9208e5b221a3ba491c8f1f0c9a090c8068bb31b7a3cc474f8e171b5a1c549598cbf1b9e355c6e58e9b0b1231e464f4bb39956372c65f8d8308222c1464f8e671ac62eca95ed2bf1e623a7c7818abf20322c6466291ef1c12444472d910d1cf23cbc6fb4bb3844a44a2959cdbd1e62395c673844d1d3e385c38a852b197e373c7ae8dcb1afe489c2c4813b193e31e474d52bf9e623a7c7818abf1fb6406466286a3059649dc9208e091cb6443473c924f24ca37da91ccf9d1f0e1b6491c52b193064952924d207193d3f6e7ed9249170e4ac495f8b870e46113473a8e371d1a33c464c52bfa01a326474692bea45f3a147d15249a5621c8c2268e75198a47bc8d48fdb1cb64ac4391844d1cea49247468e37201a090c3268f1ea49333c464c529599fa21048184fdb9fb62e145c08b83256240646628dd5221a3ac48058e5b248a3c4494a8fdb170233146ea8eb1203244348059245170a2e0c9589249245e0abc72d8f11141648ac33992b30486193478f522fa45e49b294ad275252a282c9158a2f245e49b294acb81198a37547588e5b2452488477c928f0fc24064886900b170a2e0c9238bc3252a396c91492211df24a3c5268f11170e4a045178d65245649a454b8cfd1f0e32ac5d9900d0486193478f5295a45e49b25d9cdbd2452488477c8723089a38dc7ae8e8d18fe320493f8dcb1d72371c5828dc9044a33940b08d7b250f04ec8738fa4a5672e1c9028723089a403471b8e8d189e49fc9594ddb8a563d0a7edd2b1254649147ed82af025e282c6d18723089a39d480c8b19198a311c6078c0d188a376c788922b1c1246a4886920517122e2c6c1922f222219cc7d984c11196) (ReplayFast.packedGroup 6 0x3c0c8a492951d6a37dc9208fdb10aa49449798f311d3e3c0c8a492951bee490455f8e5719ce113470b8cc5177234649498cbf1cce372c3e483591e9a3d74694900d234e41ba979d22525be4bb41a68c3f200621f41899139001a3cdc6c18feca4a3490475a88551e623a7c7819149252a37dc72b8ce7089a3f6c662925124823ad442a914916ee37dc7988e9f1e062afc70b8fdb177234649498cbf1b9e399c6e58c791aee3d3468990311b5a4bca928d25125be4bb42a1834d187e3f0480192491b5a0b64941902720de25b49234cc1809635fc8b252259b5645245c28b8324823cc472b8ce7089a39d474f8f0304e633646628e7919c2396c1219115201a3d743e48253088a399c8378ea71a5a33d491251a78486469c88a5247a22a3d7472d900d19af335c78f52519cf2396c93b52f39f823a6c4e84eb59e62395c673844d1cea3ad467882430c9a3c7c72d92769d6b37dc8a48b811e623a7c78187e120323ad49798df7229249047989251248e49446d58f311d3e3c0c8a49295170a2e0c9208e5719ce113473a827320322c646078c092016492c3268243201a3d743e48253088a399c8388ea719ea34b496b8cc0a48f49145dd924725be37f275acc9f1d6a44348054eb5a48a06d497852479d3e3c0c94a87e11cae339c2269245248e04bc1578f2519be11147794dfd869a06cc7988e570d6a37f475a89b7204d49469288f311d3e3c0c8a492f324823f6c80c8cc524164b7c2a192491f8236b4941926ca41739e472d9276a4933cc472b8fdb181e30347b090630f4949467988e9f1e06452494a8b7725e637dc9208abf1cae339c2268e171fb62ee49288d1924924a4c65f8dcf248a399c6e5812f036a35dc0948f4d193e45146898c79206236b48b987db0c363f0490587c919bd4bce8a48da31e623a7c78187e11bee4bc480c8b81221a402a977cba9208133065b080d519814a565bb9294a5e349145dd9246a4a337dc8a48f311cae339c2268e751d3e3c0c3f08bb9248e492c326824319e249267988e9f1e062afc70b8df717724a4c73391492482406458c8b771a3232fc6e581291e9a451468f8d131a5240c48388dad06b249246e78c7924a134665bb8df717722f1455f86a917ca40c468c8d13208204e48a05247a48e49128a4d2411e623a7c662914923de396c97892d91cf24b946fb52f19e6233148f78e5b1e3e19341218e5719ce113473a92f119e14bae4fa8a6724f14b966de8f311d3e3c0c55f8e1717724a4c8a28e6702520c5c6e552f19e624bc464f8cc523de396c78f864d0486403472b8ce7089a39d474f8e171e0637dc9448ea701ee4b7c26092e50a6211147338f5d1d7a4bac3448ee4a5cb360c78752f190aa33148f78e5b1fb637dc9788cc523de38247988df710aa396c72b8fdb2032303c6068d83202e443479b8e2b25de4b92978ce7925be0d349768c3f20063d7c43e9139001a3cdc6c18ca4a5db3cc472b8c0f181a405c80d8f371bd23fbc27a9138a5df4bbc65292eca5df36dc6678c3f07194bb661f90029d7b2f7c7988e9f1e06254462c8c57177a3c0472589a91a6a45a47c58f81126e112c8248ebca3a720648e952eb9a6e2f7c25b92e98ef64122973ca4119394b967988e9f1e062afc70b8fdb1772262c94991411cce347c6918cdd044a487c71a8df3069a00547ff92e386263fba7aacc971f894a267988c9f1bee2ef45ef8e9f1e06254462c8c571032474c7808e4b0282079c657916917e63af2962cdf71e62395c673844d1cea3a7c781895118b2315c8068ea71e4a1f3c78092db1c954b8605a81b31bce3fba8a4d14925c2406458c8cc5258a38245aa92d724894b16798924122923c7c32682431cae339c2268e751d3e3c0c4a89019163233146238c59188a315c7048b55222249149628dbd2512327c5ef8bc3036a3e2c8e98db31b063a9c78088c51f6e392c1af89a91cce0c5c14c906aa58b2dc479892c5193e06d47aa52e19e62395c673844d1cea3c7c3268cf104854b6696c8e16a5bf3cc472b8c0f181a30ca96ecd4f1e294b6e5ed81411c7d4b66242856724f14b5e80c910d24632e245c59230a5ab358c94252899e623a7c7818abf1c2e2b8447e8e791cce2efc94952cf8d121dec77251d39e623a7c781895118b2315c7c58fd18282490a7aacf311d3e3c0c3f090191bee48b48865299a5323eba962cb711e623c7c3268243201a395c673844d1cea3a7c78187e1181e30346fb8bbb258a3d547be82af1b063a9c4628f0f186613027aacbbb1e623c7c3268243201a3a7c7818abf1cae339c2268fdb188e31246c28a19114622cc79286b51fea06cc5048f391cca3d848018e79176e34bc91ad1411a224102962cbbb1b461f747be88b31e492ff65fd8bfd207545266628e5b23dd4ac69468f24a59b358c78a52bf9e723c52959c5e3118a4a5a969ceeb22513f6e91492211fb64b4c5c392b30e46113473a92771cb63be4788928f257e49d40ec92cd245633d49348cef1c6e3a346788c9899d33c7c3268243201a38dc7468c7f1902497a93dc86f1e494a0678f864d0486403471b8e8d18fe320496852bfa57e48a491092d3170e4acc93b8e5b1e823ae477c928f157e09cc7888b8517063f6c9408bc124f633d46948b6119d2451c7a68d8304ca48ac08e822301aa0f648d092b1240949ee95992771cb6)))) (q (q (ReplayFast.packedGroup 6 0x112c84a8e7317aa1aa483f530b96ee3b5c2be8bc11bfa45146898129206a3c1c3548c7d1b8d47363548b771a2a344c8e69034a6133b5c5e08d2f217242ec6fe91451f1a34444d090bca60f34a48a05305a53a48a49108ef912a22afc924927517822f7c6978723089a39d480c8cc5235249dc72d930324ca45148a38f8d221a34444d08e0916ee4102981c223122633a294ed22924423be494e928f1cb649da6f7cdef1ebd4c064208cfd20f94bfe53389f51cd94bf653389f524bd491e6238c45248d4bee66d8f40a5f33984289529da452488477c92490e46113473a91a924ee396c7888f4124563ae494e8df6a5ef35a4959529da49249d45dc92771cb61c8c2268e752352331480c8abf0fc23f6c94e910d201638249788d1910aa33a40948f4d228a348c6948dbd24da360c869920b1ca20ac466e529da49249d45dc8abf1fb6406458c8cc51702262c797926516aa45048888dbd1a3e4acc75a929d248a21546c190d32416394497ac9790bb2400c6f88feca41738d46f9834d002a392465290029daf15f411189131dad4a9e391844d1cea33646788cef235a4a9a90dcbe524353aa62228ea89bfb15f45e091471e9a088c76b4e478e86391a96bc223122639ca923c8c51f653bfe46a90ed1f3548d66fb8d2f0fc22afc7be8a19114648d275ac723089a39d466c8ea7235a481266fcbe523714ace56992b29817385c1d785df181549267988e9f2492337c6608c9f1d6a36f49278e671dfe37945de8e5719ce113473a8f0312a2385c6628c5918ae33c4121864d1e3e396c8f79227197e372c2258f011c962f6c4d48f80a44f34cc6014cc19c2e067c0519278a34f0a946e64eff9e623a7c9248cdf1d6a48a49108ef91dfe3c0c0cf91a725913bfe64f92b51bed493e70b86e90cca49e28d3d2f31b9d337e7988e5719ce113473a8cdf234e33c41214cdf99be493c6fb4cdf9cf2396c93b5249a49237da718c86f1b953a6e5aa9244a5c73d7c7ff8c3f25c53f3689c887d200549269248f311cae339c2268e75234e33c4121525b9e4a3bca772cb0514363b928d3c64d1e3e396c93b52499d6a3cc474f8f031c2e3f6c95a8c9f2492493c8d39269252a346c6808d1319ea496c6d184930be63f347988e5719ce11346238c451d3638c47928cdf1dfe3bcc74a841719813f3673392f3197e373c6e58a1b18f23cc474f8f0307ca395c673844d1896311496f81b30a260d349508f5f19be36cc6bf8fd31b563f3292dd1a71d6a3cc474f8f0324d2344c68d8a97256a327c92483e5149a395c673844d1c2e496c8d38eb51e623a7c781926919ea340494a924f2492395c7ed8c0f181a3a6c6b38f1520c61e9292dce6725e632fc6e78dcb18f2286c6558f851b561b9c4378bff1f5636cc96f84c1069a496c7af92271de533063128faca44f18ec79252dd98f235dc8b94e9b9e62395c673844d19b233146708e790486396c80691151eba41bc6728d6d02c2144c73088f31f5d469e9278f311d6a4ad464f92491cae339c2268e75198a47bc72d8f1f1cf2193412191a709264b1c75351a79e6233148f78e5b1e3e1934121900d249e39e475a92b5193e395c673844d1d3e385c7818fdb234e3cc472b8c0d181e3f6c9278cc523de396c73c8d671e2a418c3d251a79cce4bcc65f8dcf1b9631e48d38dad0a563d746bf8e9b22ca04ec79c92dd244d38c66b38f15001a3d6c95051a79d6a286c7988cc51c123a7c7818a4d20323e1436c910ca58b3694879d0f30a6d489669a9168a49f3ad47988e9f1c2e3c0c5dc924f244a4b140948d151b9632fc38a90aea4933cc475a8e5719ce113474f8f031fb6406458c924924d22a5c94a8d011a2633d496291a7249641c43268f351aca090c8068f5d1c6233028d3ceb51e623a7c78187e1234e4bc2924cf311d6a3a7c78187e120322c646628e0916aa49145b88a0b245a4432718ce311e29330675a8f311cae339c2268e751d3e3c0c5268e17189631146728e6725e632fc6e78dcb1afe3f346d589c31956124c75351a794164912962ceb51e623a7c7818abf1772493c8a352b59e623a7c78189511c2e316462b867d256a2ef45ef8f8d1f16112c7808dcb1c9632fc5ea871520914bb64598f7ca44b3ad47988e9f1e062afc9279144a527443480552f38e2a2f9458292f2a293452470b52f39a664122974cd3325d14b3e72d91ba9d7b3cc474f8e17259e3af2928cde70a854b9692282af25e13ad69208f311cae339c2268e751d3e385c66c8df71d6a36f496c92e519c2090c67892eb193e3af48a48e669d6b3cc472b8ce7089a39d475a8cf10486193478f8e5b24ed452618b829924f14bae9758e169d6b3ad46fb914924823cc474f8f031cae339c2268e171fb64a549288c9f25e64a4c91292df25da37dc5de92411b4609b407b92c50486193478f8e5b24ed4bb69768c3f234e3cc474f87c91982399c6e7877b1d79469e7ae900d0486193478f8e5b24ed4a4e7988e9f1e0645249288c9f17be4a545bb92411cae339c2268fdb25263cc49288c9f1bee2ef475a92411b4609b407b92c50486193478f8e5b24ed4a4e96f85130a863f046d690311a3634049498dad1e623a7c7818c4b188a25b47e68dcf1af641243bd8e66a5273d7480682430c9a3c7c72d9276a5e737dc5de8abf1a32481c65f91450252372a928cf311d3e) (q (ReplayFast.packedGroup 6 0x3b9a98cd22924423be49248723089a39d498c91a924ee396c78892fb25663ae46fb928397be25449148c5918ae2ef47a08ce90e2a47148828d391ca54ace95992490e46113473a91a924ee331480c9319149a425491492211df24bd47ed8df72506492484a92f5227e492484a92b326321c8c2268e75235249dc940800d1eb64a847968b3119d63ba479b87a51bee4c845fe513fa58e3ad2941d10d1c122e0c5c28a9724d24a0c6858d1319f649b41328d65227e1e9496592f51aca37dc9248fdb26423e1c6de920aa5974b1c75a513f9cb61cc49898dcd2592365415292f319ba33a45498b1b1c854a065c08df71cb6492452692f5212a48a49108ef91fb6406458c8cc5262636f496492f319d21b647ce92311b56028475a91111aca0e146e68f0f09ea13046f38feca567492493b8e5b25f63c44391844d1cea46a466290192632254452684d9212a48a49108ef918b2315c6fb92b317be4a0489f52b39d7218ec2688f2d1d6a4acc00687a516623cdc7748ceb26422ff48868e09152e2ddc6558ce917ca11ec0f391051ca54ace924909509a23ad498c8a4d25ea48a49108ef91fb6406466292b31702293497a90952452488477c92491fb6406458c8cc50c7613447968eb5060e4b2c8888f611b7a4a8c96452b3a21a382454b928324da4acc7b04bfda492396c52692f5212a48a49108ef91fb6406458c8cc517020c1c06392cb222235947ce8f991b7a36b438a8ce924622ff46c492f111e630fc6e091291aae08948b98f1ca6433784391844d189631146d585db2642313464c8e5f263d4c866078c0d20c54c7e7ae900c99e734c482051a79ab6469a7ecc983225144fe5de922918b2315c7c68f8b0f9e44147968e5308b2050475a522382b2488a98cd24924ee396c788922b25f6254497a90952452488477c8fdb181e30346fb93151d722f7c98b931b26321e9479c8543253a418a8abc7710c6e02943498cc5203249b469692771cb60f9413992f524921c8c6238c0f18b2312c6068c09054a405c66e9157227e31346278c991fb23c6c8068dab1c6e44245978cf31f354c766238c491b6a1f3c79680b51fe94c6e5de922918b2315c6de874f090a159c7c592711352470a98cd2f51fb6358c78a53179bee2ef49148c5918ae03dc1368eb51e5a1f3c96d91c2a62b425497a8fdb15c24c4c3d28f390a8630346078fdb10aa4bd4570929d20c54c4e6b18f149be33fb46f88ffea623031c3f981651f1d4bc64798e510bb23faa84ad24924d64254978924514164a9a978d2f124924a9a7d9c589082239ca959cdbd25921b9c7c34f2d8e46113479652e58bc63d7a951c6e71f394bc6935924516e248a49108ef91bee49ac9229019198a49dc72d928f0fc24bc491691e69e8316242258f8ca4631b9c50d8f9ca12b49249359245212a368c6628dd5254e06d41578eb5246249249359245254e06d497a922924424a8c7a05231a4563c4464f8e5b1d62396c88a92f524623312951d2d915c23ae2986c4850ace39b284ad22924423be484a928f1cb649da942cd63257d48c6918906f1b0635949424f41a4d6491491492211df23d04924926b248a4a9c1578eb5261a368c3f09249254e37dc391844d1fb640646628dd525462e0494a910d1d62402c9728eb5256631346278c991d524032959ce5b170e49247468e37201a090c3268f1ea547492495392a3248a0abc75a92f520322c646628e09221a48c4959530da51e4c327a0cda325ea49249538fdb245248846628dd5188e31140da82af1d723ad466d8f411cb64454758923120de360c7b088c5261e3eca935d019201649ac951530f9d460032754cea91eb94ace8888d6525654c3697a8cc51baa396c88a8eb1246241bc6b292b2a12b1f8492492a71bee406466292f1254649145b8922d221a3822982cbc7179a0a4a949cd111a1e4102978d01917024a4c97852f5a4924bd49534f4791e63d1a94ecc4d189e3fda953c723089a39d46788c99254d4bd691492211df24bd494e8df6a5eb4a3c72d9276a53f393468f8d2b1a46372494f8e20a6072ddc5dc9147228a345468981291eca40cc7398eef97ca4142960cdab1cbd4a7655f929d2452488477c924924ea2ee496092691a26451c7778e5b24ed4b0655f929d2452488477c8cc523de396c704924924ea1c8c2268e75203246a488692c124c94a7691492211df24a749478e5b24ed4c2e85c9034a53b37dc924929d24ea2f045ef8abf2452488477c92771cb64c2c5c39303228e45148e6812919d14c2e72d8abf198a382492492750e46113473a9019235244349819264a53b37dc94e8da32452488477c924924ee396c78892fb24563ae498592f52492396c5c3927517722afc7ed9019198a346467481291e9a451468f8d291b7a482c93652f5a452488477c924926162e0493a8bb90fc24064886900b25ca3ad49248b871cb62afc93a9019198a34646748f4d1a3e34a4959926ca617368c6628e0920322c645aa930b248a49d45dc8abf1fb64064662910d13163cbc932914124da36f468f920b91e6434c90592f522594c2e92482af1d6a40646628e0924ea2ee455f910d13163cbc8a0926d1a3e4aca94ed22924423be493a8cc5253a4c2c9828df6a6174a3c72d91ef1bee2ddc91492211df23b5c8c68bc117be4c24985816f06da150487d8f8d1f16) (ReplayFast.packedGroup 6 0x4ca639f932899a73594152873f1b9a334c6e0516f9a0e45ba99ac13f055642928ded1bd1fb14cbe7068fd8a49b3754996d1bd22254afe4f4868119654b2e4f48cb299b33834759533395a64662804caef20114be66a182531f5d4c3e0e18f06a48f348c8c1532987463bc278bcae10e9e3c5a998cedb0cbe441462a8e86a5ab0cfc8524f919f22419a7ecd11319853d1e6b48f469d3745047edc7bd22853a763fd8d691d39406668f8df8a3b7476c7084cb7a3b632da992ce0d235d33be391844d1cea33bc6788e3719323a348d78e4d1dea381a8ced19d16322e1c8884c4b9a86312a952d2a5264a4a9c84a8d8d203233146078c0d1e62395c74f927724da406c72d8de91fb63cc474f90951b1a406458c8b8116aa491427788771d353f6e886900b1c1249143ff84771d3739e492092d91ec14a9684a9019198a4a9484a901916322e042ea8e9aa54b44348058e090dbe4912914c7a50f6e359472d922924423be494789511e2242546c68f611b7a3e2c6d992811d6a2b4c8945325a64a42543c9901916324914805910d17022d52995caf91e494c9680c8cc524da37dc992926b248a2dc49959019245248849528eb51fb64c949528eb524d649149959095203233147ec8f1125aa443499892d52032443484a8d8d265249d46b28ae11e2a00347518d83248d4cc691587ff1c113f669359245198a375472d8eb1212a13bc93a8d651fb13f6e7ed92fb1df23c4475c928f17be06d426c8951260a4cc46fb90951b1a21dc277922b24ea360c98d9247261e3d82998d10d266206d491492211df24a3c5ef89511e2237dc84a8d8d265249d498d8f61001a3a8c6c192469fb7396c93b5329a12a331423b8e08a5ab425427792d524e94a96935924520324a92992d019198a49b46fb932517762dc47988e5719ce113473a8e9f1e06385c99590951b1a33146ea9329264a40641578fdb221a316462b92f91e02392a994d329212a406466293331e62395c74f90951b1a303c60692eb19b2359478a90630f4933667988e5719ce113484a9019198a336473c84ef221a11dc7044cd99cea42546628dd519b2396c75884ef19c2090c97b8ea6a667490443b87ff221a3822994cc9f1d7a2f7c95a81b51cce49048a48d6d26523ac472d8f1f0c9a090c75393271cf23c540068ea31b06491a96acd8325a94c9e4a88abf1bee481c7c6833903824a4c8a15325a0322c64922900b221a2e045aa4fd98bc62b4c92a532ba03233149958df7212a363480c8b19198a3cc472b8e9f19ce113473a8fd91e62395c673844d1cea425480c8b19198a4c9499393251e62395c74f90951b1a303c6069333259633047b090630f494cce80c8b19248a402c8868b8116a94c9e838906f248a44548868e5b10ee3c7c92093270c993f6664f8ebd256a399c920914925123f646d192891e623a7c6fb8c9f256a490475e8e6722922ef45ef8e5719ce113473a8f0312a2385c84a8d8d198a37546238c4506b235b499993291d62396c78f864d048640347538af91e4a1f3c71f8f8d1b0636cc9038fb71cf24afc2605333a0322c64922900b221a2e045aa4fd9a0e241bc9229115221a396c2778f1f1cf2360c3268d671e2a090c0068ea71dd23f62995d26b248a49b46fb8b711b4640649149221198a37549958eb526664cac75a8df71776368c84a8d8d2452488443b84ef24ea3594996924d24563be457c8f2d24ee396c97d928f1d7225445ef931b0f9e3c5471f8d83001a36cc9975333a21a3ac472d92fb1df23c4494784d92666396c7889095198a2adc91587ff1c114cce75c8bdf260a4cc472d922924423be494789511bee2eec6d189c915f23cb43e78e3f1b0636cc6b49296a6634a0c915532f9dd244a2926d24d1c6e4034121864d1e3e396c93b532da12a21dc55b922b249a38dc80682430c9a3c7c72d9276a6574064952cfdb221a33147048b83170a4a92994cd6d212a36346078c0d26523c5483187a4a65342542778e791cb649da965cf311cae339c2268e75212a33146ea92cb1e62395c673844d1cea425466c887709de49049938ce0a5973ac472d8f1f1cf219342ae824324822adc7535327956e4aea992d019163233149928f311d3e395c84a8d8d181e30349938cc11ec2418c3d25327a0324c9c88a910d1cb64b2c73c5327a01649146d18c5918ae4be47808e4aa64b41c483792451fb64432991cb651f054bc645592a397c645a2965d01916322e0484a84ef16aa49125feca4122af2f9425b847a9fb72e2c7ed52f996e23cc474f8f0309b242546628be303ce11ec5cd8e08989742546c68c4b188a094c7d792f91cbd3f6e5c492a4a62b150c7fb53179b464c5a98cc8f322514bd65f191caa49348a49108e9f1d7221549155095a12a49249535095a12a48a491092f524924c6493b8e5b1e224bec98a922b0cfa124c75c92c71d694c56924931924ee396c97d922924424c5475c89931e5a206475a8da3212a3f6c3a19157001a3cdc5fe5157a4924c6493b8e5b25f648a491093151d72206475a92f5212a358c6d1874324aa260c7ed89931e5a3c3c77c928f1e2a373470d8dbd0ace49c48ab80b51e6e3fb2787c385118a3c3c2608de717fb02d47f65319a452488477c9319251e396c93b52a1894228747d990bb1f194a069148c5918ae470e0a091c2a27f29e484952b39eaa))) (q (ReplayFast.packedGroup 6 0x22546778dab2716379c7308f6d187e2d4c6d58d9d1b1a38dc7378cef16ea340c391844d1f72442450a8f5d1c8a394c7998be325aa2ed4451932896a70934217815d16a6442450a8f5d1a863f246a88d7b23f63fec9048f24a71736ac26886a305961fec44a8e37089a144c404938b1b56367471b844d0f5a00541068fb9221228547ae8d431c8a3f2462d8d511aaa354c6a68827067e433a9c5cf6d187e4e2c54c834d0a2636746a18e451f9240846bd84c31ff6400a9c5cf5d142a4e2a8fcd2bd0be623e479291f9027e44247f981b316a72b344548b52993b00546f38df31c4e071c64e4f3d9df2071c79e539b9c6e113409f88a91e4a4424063939aa753134406a9204a5874b0c79253a79b1224f49d352c19b562c049c188a92211318626888510d0246643db8de11dd237cc6b18d47099a310c6038d8d186e4584630939718c60a94711916f0b5e407c7cd92c11a894e9e88488a921494e966d585691f3624f488453a39d923c929d0d1fd1db5356600a8f2298cb0ebc2ef8ec0a19f433c74a8fb11ee631940908d5898cb09e46328d70a73f2f7c33e8f8ca3f705bc2f99399257a36248fd539d9dea46f286ccd6321b14e6e0489092983338d46f99383002a30647b65399818e0c1c84953979a8e1cb426884591bf21a043db83e31be6419472c90a122c2198462a9134995722547b64f23912a3fb2995c1b91aba4cfa9c3d38726564e1c5c28723089a39d473e864d268e32dc791864d1e3e4d1c72d8b85196e23048f0532b99b240349a58e36a56336f47c34f239ad23c4a764c13f1fe54e4609f8eba9abf06444628e82a72b358c99e8df3245d4e1e9c3900d1c6e4d2c9ca8723089a39d48d4539596924e1c8068723089a39d473e864d268e32dc6618f1f1cb63ac49ca8d830e262d6c5ac8ea71bee35a471b8e8d1cde403c8838723089a39d473e864d1e3e396c6189347185e476c6668c7f1cda2d2465b8cef16ea4d0c5dd8d5f1ad238dc7468e6f201e441c391844d1cea39f43268f1f1cb630c49a38c2f23b6333463f8e6d189e31345a48cb726861d7c3eb90b927221f5c85d875f169238dc391844d1cea39f43269347196e05245dd8d691cde403c8838c31185e476c6668c7f1cda313c6268cef16ea3b247918ec71eba003405286372562363443b8f1526a636f457088c51e7e3c6c5ef8f8d0f9e4caa958caed20ea1f5c85d8d691a8e38dc737900f220e443c63f8e6d18a2313c6268c310e46113487291571be63b0453c92b1218a02c43af852b26521b646558f99236e285488452b1a6a623145178f1b1f8e37ac55b8af91b7a2edc9588f3ea72333849b292651b7a4b5c79f8ec70c6e4e3c9a988c5156e3fe26afcd5f1ad2351c6188723089a39d473e864d268e30bc8ed8ccd18fe2d2465b8cef16ea3c8c763922d120600346c688771e2a4d4c57088c51d06306c60e92cb1c6a37cc2608deb22c200bc6318fb69abf33849b2922d1abe368c50581b51e4a4d4c79f813f118a178c9c853958c9a3c7c72d9347169232dc46091e0a2f335a46a38e351cc242dc8958fc311da45e29c9c13f05563fca9c8d3831c6a304a9c7c3af0bbe39ca9c6c8c5145e3efa9c5d109159a46da9c4c4e7142a3e62791cd651cde403c8838c4d1b46282c0da9353118a3c8c79f4ec993d235a46a18dd31c9a1c8c4e18ec712063bec7e18d8d145e1cfc9a98ec91c414e1e77a91bca70b38d49c1c4c11f623c3464ec02f2041317e5058f7c9d8f3ba47638c13005e4382655d0c501622bb483c8dab0e363d0c6558c9d18bd43666e6800d16623ba47638c13005e43629c0cd2f16ea340c5ef88851dba15048a2537f9776262c9bec4ef22814dee77a924ca05337cc81453799dea493277ecefd1cae3a3471b900d19b23bd48de537797ca41026afc12f0a363df29b7cd5f26dd4dd66b28e1aa6e7070c9b8c02924bd4dbe39f8dc0a6db13bc916536b9ac6304a70ecbbd1cda254496885771c3937be47e8def1ff14da643b87ff23cd3cee5dd8e6d12a21dbc9688e1d9f1638745ee8bdb08963cea97ecbeb17d24bf29b3cc1d1f6d4306147830d24054b6e85d92db21814d96277847724054d8e43b87ff21014d8635a8b4ca6bf130c7b84ec99a86052444993291f86068c884820109ce424a994cd89159a424c273910899a7350c6c582531dd9469e6e98e4d1c42388c8d38cd31662352c7649328a6bb21dc3ff9202a6b73884711915ba13238cc8ad4f179e2e4a729acc1130132479a9abcb4d1e494d568868a5d1c114d4e6408c7f1cda325e7378edb1df23a82898c7b707c637847198fc91a9a4ca27edc4211fb6460a7dcd09f1d262b344548fbd266a3ee464b9130a6a330b47e4534f9b5638dc22683ab0bb644247ae8acd1a863f0a62fcd3718bd4d36340912ca6971c8c2268e7526923a346178c311cf6476c9a38e7d0c99476e8ed8b511c214d268c58e5b1e3e39f432653479baa4d1c5c08f1f1cb63ac29a3cf1f1cb636fa9a2ce5d23dd4396340933c9fab26b425184951f7a3f548728486a68738346e9522f932e2cc4917523d8dfa48f2917d22f1b994cf66b1933ca5ab2bf496a53419e063a7a7d4cd2507a63ea299ed33d23314cfe896933d8692449a8adce8f1de2030c8ad533b823a450a99ccdc700523722996cef5265a41b299bc237208133665c08ef519b1) (q (ReplayFast.packedGroup 6 0x38dc7468e6f201e441c887864d18fe313c62687fb26862dd4391844d112a2ff471b8e8d18fe313c62687fb0e4611346b291a725421fec46280f7230d4a8690292a10b6a224c6b28d971b6238dc737900f220e443c73687fb1b162dd46c38da304da21547928f3f018e1f3c5ef8bbd0d0237e46698df31dd23d7459889031ec236f433b91b525b63e3474184b70a4e1b846c48ec11fc21fcc84952a19e4600546f98df897fb33845dc898b218e48145fe8e371cde403c883910f1cda1fec6d1826d10aa3c9479f8d691bf23ba448192f91eba4a844898f4aa54333fc5ef87cf0b6a262c5dc8b75236a4b6c7c684b7008207bc528865b1d824324988914316120a0468a8da51e892ff679187ad002a08346f38ded1be643a42a190191f7e4a741ac839304a636f475f91091eba450c9b0816f06da3c9484690f904660a045fe93111d814e069ce900d1c6e3a346618723089a39d473e864d1e3e396c7588e6f201e441c8878c7f1cda4e1c9a391f9274a4e6c9a18cef26a64e049ce900d1c6e330c391844d1cea39f43268f1f1cb63ac49c3934723f24e949cd8d471aca310c8068e371d1a4d4c737900f220e443c63f8e6d0ff6301c391844d1cea39f4326934719de2dd444a8e9d0d02464c8d38df9187e224c3db83e31c6a37cc774916f1bda428c1f78a99002a2cc44818f231ec237346d18dbd10fa356490285b5269e4e5c1c8863b11f63c9418392a11eba350c900901f159a30746c09155204640829c0cce121823194932836d21f605bc4c58e371d1a39bc80791070e4611349c08f3f1ce2368c268863b257a481479285db018e3d7499493569ce322540b787fb1c6e113479187ad002a37b467593611e4a17cc06392bd265236ac7414f4b84463b02863c7fb118a431a9abcd4324014d866298c4f26c14a862be852b25423e5c760910b024a05945498f7aa72f416463f8c53189e3de47c48ebb183a02f49008e832356355c6a1872f1aea3dd26accda3201a2dd477d84d108b23d748f48f3f1e4a14ac9d4cbbd23694a865f291571a7643e482651b597be1f3c23d91b51f194e969cd939d201a38dc391844d1cea39f4326934723f24d0c9c393a50e46113473a91a8a74b3a346268c4f18fe330c7368f1f1cb63ac48f08cf705164e948068e371d1a0a2c9508723089a39d46778e7d0c9a044c391844d1cea403471b8dd3051639bc80791071c9a1a046b19193233238846f988930b5e00545988f231e2a368c9d48dbd1e7e2f7c5de80d51d4e116479287cf27321b847c652a1a6a6358c9508df31bf14e966708d2912e63cbc46a80d521da3a9c9d28cef1c6e39bc8078e8d18fe39b4797836d21f63cf44b9898b220e443c63286812702389c79f8df309a235629d2d353274a431e07b92519f7e494479152a1802a3c8c07b80d52409461e79192511e354e6e9ce900d1c6e1c8c2268e751cfa19349a391f9273637da91fcd691bf147e6391844d1cea46a47468c2f18623bae8ed8ccca73736349ce900d1c6e4d0c737900f0e46113473a8e7d0c9a4e1c677939b0ff60b2c8d486a319c2330c746935318fe39b478f8e5b220e3ac48878c6524ca3bac71b8723089a39d4737900f220e33bc6c68e7d26860b2c670898b24ca0db487d93811e7e3be4750868123f13bae9028493257a1a046b48eeb1ca14e6e391844d1cea46a49c388951b1a4e748068e37268639bc8078723089a39d473e864d1d1a31fc6618e6d1e3e396c75891e119ee4e6c8068e371d1a39bc80791070e46113473a8c7f1cda22546c68cef03b24d4c91f8bbd11ca3cfc14586811ac646641f18e351be600549d48f6d187e38bc06a8dbd1d4e4b049d391871e4a17cc1839399024a3e7291fd00d1c6e3a340ec935319ee39bc8079107221e1c8c2268e751cfa19346e98e4d18fe39b46298c4f112a36342be8cef247e403471b8e8d188639bc80791071ba6393463f8e6d0e46113442886811ac646646f98b312542343c6928e23227636f486384cd1b462dd468184d108b24e5c79f8f2517522f7c3e78edd14be3e32863c0d524094a86428900d1c6e3a346e987231b1a31447378c7f1cda3934807910703b24d4c34091991be62cc43db8d631a8e13346d18c4319ee443c6268b751a06113473a80d51d4e134422c8f3f1e4a2f7c18387cf254231848328ba90b0244ec6de8f8d0dc2297c85d8edd0df234c47ce8ec106f229e49cc523f85161a046b1919907c638d46f98e59002a2cc47b68c35187e2d6c06a8ea725824e9c91f919907c637b425090c71b2a21f49cc9356a18f431c05891991be62cc41f18e591ac644ec3308dbd1b6a3d2c5ef867d25413d2e79f8f4b258548fe7cd8d0f1a4a34b47108e23227619846de8db5247e2dd46818bdf0cfa3e343708a5f2176422c84690751dba1be432e88a31f3a39c40a9923ca47f3cfc91f910b17ce3c129cdcce105161a0406a8ea71e7a389c6f989971fe20f6479788d521da05bc4c58d291c6e39bc8078723274a3cf471383e31c6a4e9c9cd93829dd73bac9a7538197722f7c33e938106723e325a9d04727171c5477751f989a21c8c2268e751cfa38dc9a182cb19c2363493290b90df246a47468c53189e1fec44a8cef23f21344391844d1cea39f471b9343059633846c6926506da05bc4c591a91d1a31fc6288c4f189a2ee469786a30ff6) (ReplayFast.packedGroup 6 0x42640038a99002a2cc47918f1516b6368c07b84d108b236f47c48f2513064a3496b91d4a30733846948bb91e5e460c7a68eb11c42372c661932b1a3249a46f98dc7002a4e3c64b4e87a3523a32630cd470caa301c62190e51ac6464c3db83e31c6a37cc774916f1bc242642608007153200545988f231e2a03dc2688f8913064b5c82c8d45203e23746bc8d711e660cfc7db538f81ee3c8a96bd1b50c4a35ec71c8e5f1f9e294c2858f32a51b2f7c5de928c9e7f38bc391844d1cea39f4326934723f23c7c6e9935319de4d0c77a923f189a31447268e5b23c203547538681112a195467b8c7f18a6313c8068e6f1dfa363479f8bb9177a0dd44728ce121ca07646b187b707c638d46f98ded002a2cc45ad91d5236a307496b8f25271e43943db83e31be600548da8d891b1a09cc81d8c610122349488489ad1c414e3e7588cc324d24a4476d8ea1271e373c75c4f3f9b1a1c8c2268e751cfa193478f8dd326a633bc5ba8e2f26863bd49a391f9247e393472d91e101aa3a9c67b8c7f1cde403c6818abf1e7e3634391844d1cea39f43268f1f26a633bc71793431dea4d1c8fc923f189a314472d91e101aa3a9c67b8c7f201a39bc1398efd0cbe310c87281d90f6e0f8c71a8df3002a3a1c391935319de113473a8e7d0c9a38bc9a18ef5268e47e478f8e5b23c20354753923f0caa22543408d8d1ac643941f18b5b1be62cc47498ded03b233dc8068efd274e4ea43918e2f089a39d473e864d268e47e49a9923f112a3c7c6e98cef26863bd46268c511c9a396c8f080d51d4e1a0432a90e507c64e9c6c68d630f6e37846f98b31002a38d454c8007069a076467b8c7f201a29341398c611a4a34b44d28e211c4644ec96189830c4a35ec7e78e5f1132294c83452c39b7a31fc391844d24e23e2464b85e31c524b0a9d4d27f1ba6393463f8c5318a2313c737895105e209cc391844d1eba4ea47cd8d151a4a34b47a18e230a5612dc64b913b1db6371c6de92c91d42372c75c844b17be3e346d1899327453a1e7588cc3178a49a494a93a11eba46d46c48c1d1d0e36ac3128f9b1a5a49c2743cde11a8e19545ba8d031cbe4e0c52984cd09a23a1c8af8be325dd3cfe6708d2f1a523cbc983923923063d3475881391b7a38846e59107198641049958d1924d22edc5ef8e351b8e0d3464b8f3f07b24b929c7c4c10caa13442f1938303023dca96bc4591fe547567498f1f1cb647842268f5d252a330c75893a71ba6393463f8c51189e39bc178827324fe4ea47cd8d151a4a34b47a18e230a5644ec9d08edb25924752977d2ef20c946d66f08681112a195485292d520d236040178a531eea397c61f88891ed93d663128d7b1f9131868728df3166238d454c84c107c642643db8de11ac607646218d8d0d02351c44a86551f3636ac72f8a531e664b5478681c7067e133463084d120ca1de42c0902322763e2444c850b1c714ea67378dab0232244418a93a1221249c44548fbb0a1639aa669cce114ba3cbc901523f8e46113473a8e7d0c9a4d1c5a48cb71e3e396c46091e09c5f38dc8068ef519b246f299ac191266a0f8c96552ed977604bc97650c79b123e6a9d2ccd91dea46f29a9d3530e46113473a8e7d0c9a4e948638e2f1bed431e66c900d1c6e4d1c8fc5353a69638dc8068dd11c264dec9c3d1db1cf538be71793a50e46113473a8e7d19de4e1c66c8b87201a38dc7468e77201e441c63f8e6d189e31345c08eb31c9a381c3fd8723089a4d4c35190c7240a48fc2da86a30ff62dd46b286811bf2334c6f98f5d002a2cc44208f231ec2368c13688551b7a3c949d48f3ea47f338491f8bb90b6a1a8c5c38e77201e441c3fd8b751b4609b442a8f251e7e35a46fc8ee912064be47ae88411eb246d496b838aa47f3c8c00a8df3247d4d4e5c3900d1c6e3a3473b900f220e443c63f864d268e3c7c72d8b811d6639347038cfb16ea4d4c54b938f18ca403471b8e8d26a6225473b900f220e443c63f8e6d0ff62dd4391844d1aca3a746fc9191187e1edc1f18e351be63ba443e8ded07de2a6400a8b3112063c8c7b08da31b7a356490293970b6a4d3c31d83911e4a3b0487c847b17c62f3a632cce12182319483e854126053b061918f9710de3b047828be51a6641329c7ca97170e3634165907d206633842a0938f260538be9d28723089a39d473e864d270e38bc66c8f1f1cb647846fb8723089a39d45c38e771d1a0a2c8078c7f1cda4b04391844d1cea33bc5c38e771d1a39f4326828b201e441c8878c7f1cda40346288c4d26864d1c67d8b751a062d2c6c68fb326a607641ec8ce122fa150434080d526023a9c7ae8f3d088a389c3db8e351bc2130472f8f0d14a646aa960d2c101323eca960d3530d02035475380f71e7a4b02717d3a51c6e403466c52c19e4637747134fb3912a1c8c2268e7519de2e1c73b8e8d1cfa0a2c8079107221e31fc736900d268633ec5e28b751a062d2c54b903720fa40cc06a8fb30a8213fc7538f3f22fa13446708d6321ca0f8c71a8df31bda4b0400a93611eda3c9461f85f3256238ba8c8c28b0d02358c8c8517d977234a45e28f4d2472491c76086a917e640e48be8d1c9f6743ec5ef8bbd0cfa3ecc5d98f8ca74b37dc391844d1cea46a49d2939b273a403471b8723089a39d473e864d268e47e4677938719863c7c72d8eb12702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d227edcd231fb53836706906c9d0f38dc8068cd91dea46f29bdc4b7237d4d2e0cf8eb8a6174c2c8a04e0d9c1a444a717ce2f269638dc8068dd11c2639ec9bd91daa6a72f945fa847aa6870a047c751f997c641029a3cbb9248d38be7178df6a72b1a0415293949c5f1c8c2268e751cfa1934717934723f2301c9a18ef5201a4d4c07d8abf1d0e3f9c3fd8d471ad24e4c91f8c4d189e31fc6e98e4d112a1a046fc8e9d0f6e0f8c71a8df31dd23b3461a8c3f1876416472c8e33213642848518543002a240c791900f25f203dc13688551eba47a46ba8ea71e4a4054710916f226a1fec6b488950d0237e43db8ecd1d3a30fc1f18e3321463ba448190151be600547918da31662362c8c88f6110fa19dc3a78eed1d06355c5668c1d221245540de82811f0636cc7ba8ba2a26b338489b8bb90842348c3309143226a36f462a8c6f1f8e42941ac8f90a01f3f9c7178723089a39d473e864d268e47e47438d6926864e4c6fc8ee912060f8c8518e330f6e416474e8c3f1d9a1a0444a923f1e3e396c6e98e4d0ff64d4c55f900f19c22ee477e8cef2182491c710936f202a350c6ba4cef99de1c8c2268e751c5e4d0c77a93531d0e3f9c9c98e7d0c9a4d1c8fc923f201e338477e8ea70b6a2dd45dc8d691bf23ba44818df3002a0f8c851909b1c66396474e8c3f186a3b343db86811ba6393463f87fb201a39bc26c8abf192e3b6c93f8ea126e61fec7918da320b222546d391571aea371c6e590151c4244dc6918661196a244c0e18eb924e232942618d4b20d14dce7ae8d4326de3ebc71081610842348c938937322853e461db8f909a9735e47ba50158e7e4dbc74190151aae352c7eb915318e63dd48344efd99de2dd45dc8723089a39d473e864d268e47e43fd8d691bf237cc00a8f231b463ba44818f1f1cb62e546c88d871b164d0c77a900d1cde2d1c4a884d91b3a3bec77e84d108b23d748f490c11e4a455c7b78edb041e49fc7508e731d7205945ef89131f19403e3fd8d691bf237cc00a8f231b463ba44818b311c6a2a641f783e3214637b474e8c3b187e1edc340889518fe351c60393431dea4034737900f0e46113473a8e7d0c9a4d1c6778b75234e464c8c88f6122de365443e8dbd272e35a46fc8df316623d843fd9193002a3c8c77489031c6a2a6400384c107c6428c3db90591df613447c489830e363a0c7d78acd183a355c7db8fcf1ae2315479353979d4e4e5c2da863b11f60e4479292ad269e4e842da8b75149a0bc426c8cff22ae14ac7a98f97220e443c437910aa7433d746a18dc120ce2b3460e8d8122aa2e8a956cdb71b7a31fc73783e509b21c8c2268c9724fe4b2469392ad1a863d748ab84f71a6e4e846e393311f254ab66938dc11f5e419c5668dab1a424ab48844ba3a1523cca885cdcb22154cc65ff8dcaa55b20dc7c9523f8e46113473a91a91d194e4e7438d691fce38bc391844d1cea39f4326934723f21fec9a18ef5201a39bc8078cef26a62afc6c682cb0d4646a46708e8d1772491c63f8dd31c9a441c710873f037239447748903272633bc391844d1cea38bc9a18ef526a63a1c7f38d8d0d4646a473e82cb19c219349a391f91ad23a3455f8bb9248e374c7268e21037239443db8df307c638d477489031dfa3a9c2da87fb0e7e22548528d9b002a0d345ba900d05e233fc94a923f131649948a08d151a564ab49a78ddaa55b36f463f8e6f19de1c8c2268c971db649fc9388ea1255a216c26c8da322ae371c6e5931112263c9431d8eb8a55b3db461f91b51ebe4ab29c9cf5d1a863f0c0b09371192e2d64934923f24ca13e42ef83af1b96442c8875371a4e234ac8a38f4d26e146d65858a2320d13bf6391844d1cea39f4326934723f21fec55f8bb9248e3a346e98e4d1c4206e472883e30e7e22548528d9b1be600543db8cef16ea31446268d911b0e362c9a18ef5201a39bc5a38efd1b3a4cd48da92d51e4a3d748f48f33252a3dbc5e8923f0b9a4e4c2f99330a727216c26c915726222fb291fccc31cba3ac27f3c723089a39d473e864d268e2d2465b93431dea3f9c6778723089a39d473e864d1c5e4d1c5a48cb71d0e47e46038c0526863bd48068e6f16ea4d4c4a884d90fc2064491f8d471ad21a0465987b707c638d46f98ee920be37b426083ef0a862cc44818efb1eba47a47899063242244946618c4f18a63c7c72d8eb1272613bc43b80af17462e846709157234e436478a8deb09ea21f46de93911e4a4a348b0938d24fe4e829c9d2ed245a3c946d193929fcf1c4c75353a19b7a4e8476d8dc71d42372c75c81652592414e5499052a2c315848b08fe7005e318c0c889c926ce357a91fc64d268e47e40c88bbb180e30148068b750fc21c8c2268d8d25da3c9409f82ab0d0232cc3db83e31bda418c6278c531fe63c7c6d18e5b16af48b47be8eb116ae330a743ce2f0e46113473a8e870e46113473a8e2f26863bd49a98e7d0c9a3c7c72d91e101aa3a9c63f8c51189a48fc9a391f9157e3cfc8c18c6119a5460e79f8723089a39d473e864d1e3e374c9a98cef1c5e4d0c77a934723f248fc7268e5b23c20354753865519ee31fc55f91831e7e38bc391844d1cea39f4326934723f23c7c9a98cef26863bd491f8c4d18a2396c8f080d51d4e1a0444a865519ee31fc80689511dfa43946b191930f6e0f8c71a8df31bc2) (ReplayFast.packedGroup 6 0x30c4617934f1c5e395c32f8c6924424ab48878bd1250e1edc77c8c99190231fc6188c2f1ae6268c69f8aef202648846178c311ae6268c69f9019255a443c5e892870f6e3be46408c7f1faa477c93850139eae0fd489e91df24e131a688192ad221e2f44943852d0fb61bb43db81a910522ce4794910518a2313c44a8afd23be31a46408c7f189e31343518e450ff63f1c97c88551aca3afa634cdf91fae0a2c6ae8c6718d2404c7dd8e38a69f34fc71d89a306f64d3a6b9d22120324ab48878bd1250e1edc77c8c8118fe31446268c31185e397c6b9823d216639847ea91df24e139869108c31185e443c5e892ad189a314472f8d73047a42cc6cc92870f6e3be464c8c8118fe3d5c89e91df24e144f68d38d35254636cc7eb528798a2313482c8de1269f35cc72f4fd5a44234d472b8e2f1e52441477c91a707ca374c7268c99190231fc6288c4f186230bc45586e722163d44678864d1cea3c7c72d9397169e38446668e7b15fa1ea48b48be11b8e372c50d8fd31b86347c69387111c42388c7ea8e8aa217079c9515019a442443c9568ef9234e320463f901919423d440f3910b2442395c7178ef920324ab46508f29220a49fc6408c7f18a231346188c2f1af64d3c6de926125a239e475c8e5b094e4e5c5a78e111cf603548f08d431ada4a1c7e4534fa44235ec9568ef9203232847a884931bee469c55f8c51189a30c4617934f1cf22ee485892671a8644f47e489a30a2634fc73087fb1f5e3f0c6c6873f248e33729a7d2211af6395c9568e2f1df240646508f51092637dc794910518a231346188c2f1cb64e5c5a78e11199a39ec57e934f24ce350c6b687fb1d2e3f22885d271226334d497850199bee469c55f8dd31c9a393c6408c7f18a231346188c2f0c9a33848838f1f24c22ee48588e5b272e43048f08b4f1c22451c8a292471a8635b466690191b2a44c4710510f9cae3cac71751079c9e19346708f53a6e63c7c72d90c0a743488477c92c9234e320463f8ca11ea21b9c7185153a41a02d41268ded26c13fc689d840d224d3d662c78d6d1f49499e70791a7157e478472d8e792156499c932919ea157383c14790aaa69f37dc8d38abf1c9e42c467080d5194142c60ca9238a1570c348cf4d4ba44236f477c927f234e2afc6408c7f15de2254681828b182637cc00a8f6d16f232946978bb9228a4dcc094813911fa372c8208eb917ba371a652ce4f19c239e46508e5b182b03548f05373a34e2afc6408c7f26e53f5e1458de38d02389a722c7fb0d463c8a9b9cbb926e14ab671791a7157e395c32f8c8118fe31446278c4d1b3a4ab49b980f70caa3914910865501ee395c77c8f29234e441419f8de31b323f5c7d88afd098238d47134e459c96294c7228e5f134604ec6f08ea321d21f6c60a8f1b194a3fe2956d2211cae38bc77c927f234e254432f8c99190231fc88192ad1b4611642688df71d724b445de8d4b17b63e2c7a08f8d17aa372c3e78dc71936412438a8cf09a97395c79552ad9c5e395c32f8f29234e320463f8c51189a30c461792ad244219547178e570cbe3ca46408c7f1a9636645298e4b112a47f4882927f067e2bf47eb8fb109820d7c07290ab1bce42c46f08e6521ce3c8c7b68c35187e4d3c6288c4d1af63d646a78d431f4a3f3c7f8884b22a54d3e93891d126be3ae2956d0611a7e40443db835f0c3616e429689a31cbe36645298e4b18b647f47eb8ffb24e235ec7ac8d4f1f9e31cc6c18fb09ff7488493f91a7190231fc6dd91d11d72130c7ff8ffb1ac630e29cbd2731ba9469e9108c8118fe39b477c515398da19828e8cbdb1a6a47427ebd22124fe320463f8db30d22209c9388eb91a6a2f6c8b44d4b9c5e3ca472b8de3067e4412652c7811d7d4a364c9928ca6e7383c07b8c4f189a30c46179061199a1f6c8ed8fbf1e363fe46ea8d8d0d4636f49368df724723cd473c93451cb6475a76dcf6d187e3dc26f1cc51189a378c72f4c979ace1d3c78a536f8f6a3e9265bcec5196d492e925924496a3315472b9104a35b395474f865ea64b33c48deccd91dea46f2750cf111cb649da729ce6f1e5238bc62b8e52a44339bc9108e2f1d423ca273bce0f23b9363e58c8e0f9c1e363a737ce6f1c6e403473b91ad26492d3e5a78b4b15de2d448914cef9d8a32dc6778ec5118232da677c7c523b13bf66e88e13270d43fe87f83fc9f23103499e53959cb64e5466e4c6f9eea16e265dc33f0ab24cf40e38cbaa3372e148cd8dbe9747381c73e8ce0a213269c7804eed9bb2440c8c8cc551e0144d66a19066a6772ee48d78e4d1aba35ac71091a308424cea98acde72629414e0b2886f20a5479e186828f23cd4a2e5f2928aa02b2f945f99174a61f15f499c8dc918fa4c3a8f4cdc91a6e371c99c84b71ddd403e89d887d1ffd38c62f98a4d1b7a38c496450a19bae449a6fecbdf178220646fe8ed706da43ec7c551c39bee254475c8bdf1032470c5de8caf1f16372c8828dc71ca62fcc0f39168987735ac9384e9d816a2d32718d2f31f3a38c46e352a997823d349549146a47f34a455f8bb91e5e44347048a5d25223d3492f535592e64d52748cd5d1d21484e69192129d572dc47555393910239b289fc6d9227d3f9e55b8eb8a55f35a495753339aca4ccc5698ee912063bea743c00d1c3538be7178c811d0e3a34391844d1cea)) (q (ReplayFast.packedGroup 6 0x4ce29bbcbb91a5e469c55f8c8118fe32d48a18dcb02724ddc6e34c698e223e4a608c4a722094c566278c4d262a3042943cd8d03b24a1a89ed13d18d23c7c7a8864c98d348846348e2f1cae197c887910310aa44f46f28ef91e52393c6188c2f1cb64e5c5a78e11199a0a2c9288d8d03b23d4467093731faa4412943d3731cf1443e72b8e2f1e5631a489e8e571c5e3ca488284c3221e32646188c2f1ea233c43268ead1e3e396c9cb8b4f1c2233347a28f57104e1344943833f1ee230fc6ef4f45a44230c472d9397169e30bc7088e7b19fe08246668ec51a7a379477c91a705e2216c5ca8c8118fe176c7a18f4506a6230c15d8fd70516330c6e38e351be63ac46e5834d002a1b647148c9b0a12031c0b28f7726864b14785513da44231a48878e571c5e3be48d3885b09b2197c64c900d190231fc6288c4f186230bc89e8da310aa134431d91031bee30649a28c551c962f8c5bf81e723123d747568ed51cfa193478f8e5b272e2d3c7088ccd1cf62dd406a847b23c22a5c38a8fd71986371c1f18eb11b963a4c36c80c7262205949a18d9b1d162b347de53459c5e395c8828f28a313488470781e717c63be48d382f109b2320463f8c31185e34f429585db239611ec7a188ab16ea33e49388aef1cf641848ed87b724da35b498c4b7f97c6469c17884d9193230c46178ea719423ab43268d3d0a562cd45bf847b23922dd49a291889833395c7178f29220a48846d98e571df2469c32f8c99190231fc62a84a71c9649c45f18c18a27b4884634910f1cae38bc77c8f29234e32646408c7f1e5644145f1913d1b66209c2538c1924e144f67178e571e52441463484c3227a395c7178f29220a3cac634910f1ff648847078e2f1cae197c89e91031e562f44794910518d2443c77c91a7157e320463f8c31185e4a1c7ff8f711b7a30fc6fb8fad067e269c8308ccd1c760d7c8ed837b272e35c472d8fb51e3e0e14326926d1cfa4d648588ead193639e408c8e309f5b443c6188c2f1bbe418471d835f06f635c47d64ffb9ff63e1c61f889505163c8c7eb4f8798d23dc41a68e351fad3fee9108e0f1c5e395c32f91031df2469c5268c31185e418466687b70c3614b48ed8fff272e36f472d8f1f0c9a39f46508ead1482124c2ed852b1ff63e1c96491e71cf1306669a916922162cd47224f239bba3db26a5ce351fad377e32a88951f62377c7b65287986230bc943513d9cae38bc794910518d230c4617913d104e352c9108c69227a3c8c0ec8d8d1cae38bc7949105104e3be47ea8c31185e30fc6fb93731cf2396c9cb8b4f1c2233343a18c191fad352e6a58e571c5e3ca488284c318d1352e7b89287869a26ec8598e95250d44f69108e571c5e3cac6408c7f1df231a479491051faa49c469a8be3221e469c64c8c31185e44f49108be31df2469c6408c7f189e313473e8ca11d5a29048e58db31156352c938513d8c9a3c7c72d9397169e38446668e7b1dbe45a42618895227a36cc71a8df3069a00541458eda9fab313c62684a71a9723f47fc863704d238ac7908fff18da39fa722cead1d4d49466278c4d24a137be63b8c4f189a163c6f74d739ad244a278dccff00223c6a720d2711f3f469c6408c7f14364bcc92f4dff81aa3a9a78dcd3712f6376a80cc74322514a1e32a833f1f6131a69108c691cae38bc93f8eb9221e3be4794865f1c9e4a1c882901922063c6c6de92ab1bfe33847cf8d9d0d22390278dce0f1c5e395c32f901922063ca494391051bee31a488791a7157e3c6c7918d8d03b21a8c6b98f1f1cf2193491c92651cfa3d448868ead252a331a6b9c69117a235ac6b94f1ba442395c7178f29250e4414634927f1d72443c7cf864d1e3e288c9108e2f1cae197c80c91031e524a1c882927f1d722f6c6fb8bbd18d2443c8d38951193240346298c4f186230bc72d93971ad630e45a78e1107c63ba46f98ccd1cf637b431b8015112a3b7c78d81411f023e2c8e58db5124a368c5a68ed49e3748846fb8bbd221e3be48d389511932320463f8c4f189a3d5c7538ead2516371c6e5844b1f1a368c78d8fbf1c8a3fe46c68d4a9f3f2f6c8d38e7d1ea232847568a411f3d40669108e571c5e3ca4943910524fe3ae45ed8bd118d2443c8d384d9193230c461790130c9a3c7c72d9397169e384473d8d6b144635cc76f901902823d5c753867d16ea3ab4295847aa033488463f8c811df24b446fb8bbd234e254464c8b951f16387433e8f56a027488463f8c811df24b446fb8bbd234e254473e8f511d5a19f49458f4124bd35ce6188c2f1cb64e5c61c8743169e38443db8e35199a4164260833f1ae23eda943ce571e5638ba9c3cc3f1ed93c8e07b8c4f189a30c46178fbf0c6e3cdc69f86551e4539069108c6924fe3ae477c8e4f189e31346de8dff2556338465080f70e8635ac7fc8e4122514aae6408c7f255537fe6278c4d03b2325c6ff8fc698d3488472b8e2f1df2320463f92711e564ab6910927f1d7237dc5de8ef9234e25446408c7f1a0a2f6c69a91d113524ab46348df7177a469c4a88c31185e34c43bd90491f0224dc19c8f51208219345ce8b5d268a4e1a634cdc71b964d3e344844b1f014ab64d48bdb177a469c4a88c8118fe32bc7a4925e999f371c3448dcaa15706548554c119fde30446674c679dce319c7d2510fa21e2f449568c51189a) (q (ReplayFast.packedGroup 6 0x49c43e48ead19e14a1e9438f56994b48847178e570cbe38748818ca518624c5472d9397169e30bc7088e7b227a3be48d3895117be37dc5de8f991c7e20647958bdf234e32646408c7f07ea47448e592710a621f247224f99a4422f7c72b8ef9234e320463f844b1e56372c1fa8dc71a7245a270ed22118624c5472d9397169e30bc7088e7b1df238745ef8ee09c3b488463f8c811df232945ca8de51c3a3e649108c31262a396c9cb8b4f185e38446668ca518fe32047178ef925a22e546f28e1d2312368c37e8ec9112a36dc89e8c53189e4c946088c9b220e04fc8728e011fe53b2644a8c9918a6313c8ef83e31bda3e646788ec9193546265de91a712a2395c7c58bdb1e553e667ab8c98a0271f3c64d4b51993214ac54b8cc31d62044c8f081610e3639129bbc9a91e5532969108e571c5e316c6db8c31262a396c9cb8b4f185e384473d8d03199a44f477c865f1932320463f8df7251649c465292211cae38bc62d8c31262a396c9cb8b4f185e384473d8ef919324ddc9108c7f1902395c7178ef9227a36dc9459271262a396c6d586250e3647845a88bdb1e552d469108c311cb64e5c5a78c2f1c2239ec67b8ccd112a37dc77c8c9918a6313c7708cf11d5a2d446d186fd193604fc7f981b31c6a477a5a8d221177a395c77c8f29234e2544178865f190231fc5a88f411c96372c5ea8bd72026371a9bbcf5717be3b82652d1030a620d6451b8f5723c22dd46b591df1dd200346a58ca5255634a49bb4d4b83b23c52809c8c31e853b8663f8c8125a237dc5de8d03234e25445ba867d273e3d0419c8dcb208234c46e35315a44244f472b8e2f1df249fc32f8c8118fe3c7c32693151d723d445ef8ee118b6328494592710a6218948094ee1a442395c717927f262a3ae478f864d1ea22f7c6fb8bbd1cfa44f477c91a712a2197c6408c7f18a6313c6268c111b7a4b4495591031cf2076477092211c5e395c32f927f262a3ae463f8c811df24b4488192ab1cf207646de8f1f0c9a3d4473e8c4f189a30c46178da31032264c7fb8ca1193618dc05a8f371a7e19547f64ee19c7e36d43e78c9b04da02d47fb8ee11699404e8099102a517395c71792ad1e55316e0a08f2a9823488472b8e2f24fe3ae47a88bdf1bee2ef477c91a712a2197c6408c7f1f16206433e8f2b1942440c943d2ad0a6249c271dcd3d17b6250c6d4c14122d1333e3bd8ccea2331ea48e85315a442383c6178c31262a33348ed8e5720c2205c78f864d1cfa39d489e8dab1c5e3be48d38a4d0cbe320463f8f51223236a464d8e3b2442383c88c8f1f0c9a3d446fb8c2f18624c5466691db20c2186c3ed90111cfa44f477c91a7157e320463f8c4f189a4a1c7178f2911fa30447af8fff18ee130c62d5287a4e24a1c7fb8dbd15c239e4695923f196a49b46e582531b8e4a2c7564e3ba20638ec2f98d4b24e2189438d87531d5a49b4745852b26b2259c7cc4e3ba442383c78f864d194239f46188c2f262a418440b91191b52326c7a88df7199a476c30d87a51c7644f47178ef91e52469c6408c7f092646242498e751b56469c5268c8118fe3e7c9798dc71b9621bc8878d8f1c1e124c6d591a7149a216c0b2886f1f2e48c454b93592685443e8878f96a31349c4608918902c249b49ac923f1cf24e846b3900e9a97383c2f98dab234e29346408c7f1f3e4bcc6e38dcb10de3e747cb93590a5649b44e18eaca21f14ac7564da9816a4d8288cd2211b1e383c72b8f1f0c9a3d446fb8c2f18624c5466691db1cfa39d489e8dab1c5e3be48d38a4d10b6197c6408c7f1b462154268863b2206328464d91192442383c72b8f1f0c9a39f431d8c9b09a23284717865f10aa440c6d18f511bee30bc6189315199a476c83085b91c7639d489e8dab1df23ca48d38a4d0d92320463f8c11231205844fc8d7b24da3a2c9ac923f12ce0a047ce8e791f3236f46b38a971f4e38246dc910d127a36a288cd2711f3e4bcc6e38dcb02ca21bc7cb92310a562a5c9ac8ead26873824888910d0346031c9a18e8aa31338bc7948c1106f6395c32f8ead1aea46247258c771af2446298ad2211cae3c7c3268e7d227a38bc77c865f15de4c546d1885509a218ec8818ca119363d449128f2aa62b4c546fb522596ea469c06a85b51bee39d46d582f109b2320463f8be31f9a11ec7568a970e2a371c6e5816510de489470791a710b605844fc8cc71d1644340639342a44b49c44559224a62b3c7c3268f5124422bbc5ba8e2f1cae197c98a91031a063c7c3268e7d227a3be479491a705e2320463f910f244222545778b751c5e395c32f93152206340c78f864d1cfa44f46d58ef91e52469c1788abf1b7630446a58dbd157a4b2473c90b126ee34546899153177234bc5ba8d03234e2afc5f190410272360c8a28d8d21564e1c7f651539c9631dc8a98c9b0be6499c0b08ead0022376a6a5ce2f1e52395c608910509863ffc6a5834ca21f49c499c8f1b1cf23ab48878e571c5e3ca462a9104a21f392c69a83f5254644144558afd1942060465d4fcd87ea33fc2958d3d1e854e1e00a8df32631304672b8c10a62b488478f864d1df237dc7a88895262a23f46c1822523be38d46f9834d002a4e1c7af531595de2dd46818c4f189a4a1c99c8e7915c24c547fb8c3f0c6e150c7158f391f994ce66408c7f24e234ac9bb81c31b96) (ReplayFast.packedGroup 6 0x1edc3d291eb1cf2358c64b8e85259a49c46de8ae11d722f0c9bb9189073e06d46508f911bc946268d389511f1646245ef8de4a517368c72b8f511bee39f471791a712a246249468c5b19362be46505339a4423d446fb8ef9190231fc6278c4d1f7e3fdc51b9271267239e4570928aa33f19642778477233d4a1694285429c47488472b8e2f24fe388c75c935f18624e5c5a78c2f1c2239ec5b68ccd1cfa469c3f0865f1bee3d44340938518624e5c5a78c2f1c2233343408e571c5e39ec32f8d9b23c227a46598ee91c6a240c9c1931516fd4e0e9108e571b3647846b48c31272e2d3c6178e11199a27a46c68e2f24fe388c75c8e7b0cbe3a0c60e87131e26328466193831d622adc43b9102a70b2d5c38992ed1b46282c6508c9b2206156409f9315270a389a711d22118624e5c5a78c2f1c2239ec5b68ccd1cae39f47178ef9234e254426c865f190231fc6278c4d178637dc7a88681036a2f7c5ab8ee11b1a366c88191e1262a27a46b48cb31dd2240c31b92f91f8e3ab46de801122ae3e346e3844b1b952dfe9ae91029b37175436f9202a5d32f749745107977e4dc289ec2a5227531be6378fa497a7488472b8e7d1c5e3be48d389510cbe320463f8da317a638bc7948e5718aa44125e9ce4b17b63e2c71f92d122062be464d87cf1bed38766bc8c77241d49765178fc69e77488477c91a712a22e546408c7f1e761dbc92e8de4969b22643488e7e976339dc6188c2f15de461473d4b5797762db48d387e116ad4c566529397196e1c4c65088c511824782652d2211cae38bc93f8ca51d7230c498a8e5b272e2d3c6178e11199a3ca4145935f176213445a687b71c6a37cc1a680151c3a395c62a91049c3b38748344b4da442395c717927f194a3ae49af8c31262a396c9cb8b4f185e38447eb8ccc9763395c7178f29176231548824bb1a44230c498a8e5b272e2d3c6178e11199a395c717927f194a3ae49af828b176235cc1f18ded0f6e41a45a6890b190231fc77c8bd324e2197c7258d351be6005471a834d1dd200346b48e7b227a36ac8d383e51ba6393464c84c31c3a368c42a9103220e0b2c7b08dcd1b7a366c6508ea71eae193473a8b7f25e6388c0d18dc71a4e3a2c6348dcaa20f48846fb8bd318624c5472d9397169e30bc7088e7b227a3be48838f5319423d449128c9a9ea7488477c8dd31c9a39f45d1864d1ea536066c091349b370f9407d88ab0f523e0c6e18d9b1dbd4d7e79482bb22092ec69108c31262a396c9cb8b4f185e384473d8e5723c233dc6408c7f1c5e3be45e992711a5a3334145927f194a3ae489e8dab1e52469c1398bb1187e22547eb8681220a0f8c7748e351be60f341a680151fd64d7c6c688551f3640146c484a321492ec69108c8118fe395c7178ef917a649c498a8e5b23c234b46189397169e30bc7088ccd051649fc6528eb9227a36ac79491a707ca197c5d88e571c5e3ca462a91049763392c69a91051216389c1f18ee91c6a37cc1e6834d002a130c70e8ffd10aa36f48028f9309463b7e6dc90a897a7395c7178f2b244238bc89e93151cae49fc6528eb917a63b7c5d88f29220a129c5e88c311cb64e5c5a78c2f1c2239ec6668c99051635ac48591f31c4e0f8c7748e351be600343da834d002a34342538c31272e2d3c6178e111cf6469c3d491cb250e058460a4d0d994234341fa8f569a1b19345d884a7234e1cc46e98e4d1c9e45a46868d151a4237dc5dc88e50a9233841c8913b1f4e388c6dc8e4297a748845e98e571c5e3ca4882927f194a3ae461893151cb64e5c5a78c2f1c22333444a84a70516477c71a8df3069a00549af4bd3a4422f4c5eb8e571c5e3ca48828dbb24fe329475c8c31262a396c9cb8b4f185e384473d8ec5227a469c26c865f19322e546d1885509a218ec8818df71d0248845e98bd71862396c9cb8b4f185e384473d8dab1df22d446188e5b272e2d3c6178e111cf6469c1788c991f9a3d125a8cb5102c203548f04b519bee30c49cb8b4f185e384473d91a710b6136464c900d190231fc7568f5d1daa33c45ba80d508f6478454b871500d2330c6e38e8b1d62372c14093109d033a9c7ab8e7519362dd45bf8d9108f605844fc8e81152e1c545a891e11d161dfc4b390911ce629e449e80c720753b7e72b8f29220a129c5e88c311cb64e5c5a78c2f1c2239ec66691a70cbe32641458d6b121644b41f18e351be60d3400a91f31dbe30c49cb8b4f185e38446668e571e5244146f68b4d094e39ec68191a70cbe32643e4816113f2440c8f08cf71bee03547538f571cea2dd45f183f525463a2c68a8d17208238a44b38c9a9c5330c49cb8b4f185e384473d8b75199a36ac8d3885b09b209cc44a88a3067238a464d85f31f1e11ec6cd8b51218e429276fcedf250e387469e88552546440c7ab8f459e8a33c2943cc31272e2d3c6178e11199a37b45a68e7b1b56469c07d8c99201a3b7c7568f5d1daa3a9c70e8da31f06366c14080d5112a42947458a8b23c1387644a935f9eda30fc9af4b4d98a6313c31d832901ce2d328f9c28b121635ac8968e3509821edc82c84a709a2189419f91f2994b395c7178f2b244232947178e570cbe38748818db7227a3be464c8c8118fe4a1c9108ca51c5e395c32f8e1d220630c498a8e5b272e2d3c6178e111cf644f477c91a71932320463f8e3b2232)))) (q (q (ReplayFast.packedGroup 6 0x39dc6178ca51c462ec45a58cbd199a395c7178f29220a242c8988ca1067e3d447958be31bc638d41f18cb721863f9c9368d8316ea340c9cb91a70e624e5427a887d1a4a4b548118d891b723b3c6548d090a924cda6f1cca51c46430c6c18c311cee30bc5d88b4b197a378c66650c39cae44c46508e2f1e52071c8824fe79c4632945d88d691b0630c473b8c2f169632f46668fe72442388c6c89131194a2ec45a38d8b1ede083c84490c31cae32845ad8b591b063d446188e77185e2d2c65e8ccd1cfa39d47178ef9234e2934178865f172a320463f8e3509823f548518ead26f6411c78d92710e363a4c60e8acd1f624a2c7458da3220614ac0868a151f2d3a4e9108e57226232846408c7f1c5e3be478d92710e36388c6c88ca517622d1c6c58f6f172a3d448d38e7d21463ab47ea8e3509823ba448183e31d2643ac6c18c311cee30bc5a58cbd199a2d2473a8f29149a197c6288c4f236e3a0c7458d8d252a40bc76c8e57067e441276ccfb12516368c881852b27113f9e340912a9e37388c8988ca51762395c7178f51234e0bc473e90a31d5a3f5471a84c1194230c473b8c2f169632f46668f290cbe3c6c88188c525160cfc882528ba44244c46508d8324fe3ec49458fe6a1474884774890307c6428c3db8de120ba38d46b48e57226232846c18c311cee30bc6528e2317622d2c65e8ccd1c5e3be432f8c8118fe31346a191db13863f0c9388ed9183a306c39f8acd1c9641a48aa92ad0986408a7ead2211c6a130477489030f6e37846b48e57226232846c18f51186239dc6178ca51c462ec45a58cbd199a39f47178ef924fe197c6408c7f1faa48846de8ee90c6e388c6c89131194a2ec45a38d8b1ede083c84490c31cae32845ad8b591ea232dc9cb8e5b1c5e3be48d382f10cbe2e546408c7f189e31346d3937b208e3e7c71a84c11dd21ed448187b720b235a48988ca11b0630c473b8c2f194a388c5d88b4b197a333438d8fa51aae35e47e18c1d18b53e7e9388f9f0386440c73c88c524b93f567568d4323b6270c7e19271183a3e7c6678fb11fce440a62dcd711f6d44c672b8e2f1e56383c9108c8118fe395c7178ef9226249c46528e23196e2ec406a926d1ad2360c6188e77185e2d2c65e8ccd1cfa3ca48828a23121644ac3db8de123b63ab469e92211c1e395c73e8ca51c4632dc7a891a7176203549368c8118fe38bc77c913124e23ca48828a231b0635a46188e77185e2d2c65e8ccd121644ac3db8de123b63ab45ad8b5924fe0bc442d865f2216316c379831f005a3ae47e68f432206210425b83591faa38246e387dd221a372c6fb93111935476e6288c4d1a8635ec0b08fc8a26332947118bb116b63d448d391311cae3cac717536f9dd24dba711ce2323b64ce49af8f511cb6488472b8e2f0cbe440c63f8c811df24b4479d8bdf1b66473c6188c2f1b0644a43db90611dc22bba9afd2211c1e4ce47178e570cbe476c8818e231cb639f477c927f234e0bc46188c2f1d724d7c5b58dbd239e4aa46c693690aba27b43ff8877169e384473c910d199a39ec9648cc7182627a477489031ea23c6c7568efb0e263282954cf512442395c717927f1d72388c72d865f23b6440c99c8b6b1b7a473c95482ad1bee4d7c73e91a70fc2314c6278c31185e2dc450592ed220e3df464d8ca11b0a360c03d8ff3225204fc83087b6a39f469c55f8d1f1ac639e42ae914696d737dc91091a7157e38bc72b865f23b6440c7118e5b16d639e42ae933918fe3be46409261228a04a46e58dc7239e3d425b5ce571c5e4ce432f91db220639f48d387e11ac64aa459882ad259a36346fb8f5116e2282c88392ed1efa328464d8d8500f64d8299ccbbb1bed476e8ed8bbb1bed476e91091db1c46396c93f8c31185e4ce475c8b6b1be6435c577871319423d440da8bdf15de2db48d3923521ca39e25b5cf512442395c5b58ca104d238bc93f93391d7234fc8ed8e7d1df2469c3f08c8118fe313c62681b522463fe4298927126ee48847178ef9190231fc6278c4d2312333c938853117a63fe2891cb7115f237dc9768c9a96d748847078b311cae38bc93f93391d7234fc8ed8e231cb63be48d387e118b60e7c8c492ab1cf24b345178f5116e21c4c1678f7d15de49b45b58b5f2245333e6408c7f199d4ce69108d3f23b6388c72d8ef9234e2afc6408c7f2672395c717935f1a7e358c9548b3113763a148838ca1156e3ffc43e8df6a67339e49b88d6b255209a499c8c4f189a2adc2988ff8a6733284883ce571c5e4d7c6188c2f0e262bbc6c19061220d4aa672b8e2f26be30c46178df31826435a883c7b7225134fe91091db1c46396c77c91a7157e320463f8d3f15c223f48838e789a7f37dc9108e571c5e49fc75c8bc31b7a476c7118e5b1df2469c55f8c8118fe34fc6d9937724e235ac3a78e791a5e4aa492391451a2233740948dcb1b8e2f7499c4d3fa44238bc93f8eb9178636f48c481b51ea14ce68d38c31185e04e490f90410f6e2db45779060a3b7383c9108e231cb6395c7178ef924fe320463f8c31185e36348ed8d8d1c46396c6188c2f267218dc7748d3f0d024b2c8f58e0f233d47ae73c8d8323314ce69108b6d1a06388c72d927f267247ac7118e5b1a062db499c8c4f189a4a2c6de8fc713921c4c65051eb9d722adc3898ca0a3b72bbc73d906123b6) (q (ReplayFast.packedGroup 6 0x3dcc92a80e51d4635ac6b190e90c6e3afc94e527fa44249fc75c93211b4649846294c99a4424c846d1927f1932383c6528cc5234e49b46db91c299333ae49308c52a34f48847078ca5254a4c846d18e571e621c8c2268ef9212a363466291a707ca32648068b95190231fc6278c4d26b248ac7fb92751ac6492440c92050e8649544c19271199e2fdc7544ff79c1e329484a93551989470e7379221194a4a949908da31cae3cc477c927f212a363462c8c57234e2e546408c7f1d72470c33e8993240a48ac7878f2ca5eb2cd497a5249a44236c4652927f212a36349528c4f189a3ae49248ae11fee150c79c9312a643488472b8ca51df249fc79892a518b2469c4a88b95190231fc9908c531d722f7c98b92211cae329493f932118a63ae493b8e5b1df23cc48d38b95250637da98bd22b262e4aac65290951b1a316462b8d63263600346f48ee921be2744893933d1e2d4c6e9108d63194a4a9472b8ef9234e25446a5931b1bed4aae93a92ab17823e2c6d99281220a4814729874324aa26a461d4c53a44239bc7078ca5254a49dc72d8e571df242546c68f31198a311c62c91a7172a314c6278df720a6329495290951b1a313c6268855250a48847078ca5254a21546fb8e571e621c8c2268ef9212a363466291a707ca32648068b95190231fc626923f24da39446b488f321a64bdc625920b1be648147ae8dbd11fa39249388db31a5634dc27b8fd2a50b49d45709284a0a739ac9ac91e724da49d47288d6911e60f8c77491931bda003466e8dcd1ec2365443e84f51b7a4b2475d92f31e5a414c6745321a64249847379221264232949528e571e623be493f90951b1a311c62c8c4518ae469c4a88b95190231fc75c8bdf1bee470c2ec8bbd240a1d0c7f687ad002a37b474a931d1d323dca930ce6f1c1e329493b8e5b212a363472b8cc518b237dc158840d19ba49846fb89790bb2329495290951b1a3cdc7158fef1fda30fc26b8f70a4c3003431b92612442329477c90951b1a469c55f8c8118fe313c6268fbf253a28dc6de8ae124e249d469390d0a4c339ac9ac91e724da49d46b48dcca50b4a147fb5321a442383c65292a524ee396c72b927f212a36347988cc51bee0ac42068cdd264248847378ca524ee396c72b8ef91e624a9462c91a712a22e5498b92831cd54c869248eb926b218ec9368f2d1ad223cc99092211c1e3294662909526b249b46b492a51df236346408c7f24c2388c9108ca51df249fc9528c8118fe36dc1128e412491388e93a8dcd1bae4c62990d1e724ea373400687a51dd244a49108db31bee329493b8e5b1cae3be493f8f31254a469c1f28951172a320463f928d24923ae42688225240a49c499092f31b862a4c6744ca5994a388c3268f1f1cb64e5c65b8c31169e30bc7088e7b26ba48846e98e4d1c4619348d38abf1c9e4e346708ca51e3e396c9cb8cb7177e4d946fb92471c4230c45a78c2f1c2239ec5ab8ccd0d0249fc64c873f266a488477c8c7f1c46193478f8e5b194a4e5c65b8e4f271a33849b28c81234e2afc5df937118622d3c6178e11199a1a0496587b71bc2476c71a84c11dd204cc48183e31bda46d482c8dd31c9a37dc9238e210e7e27a473d8b571b4632649b091710e363ed47418d711bde3e8299aceb90e2606d405b8f5719e24cd464d535d918247829c6cca51c46193478f8e5b272e32dc6188b4f185e384473d8b6d199a351c6b1938d1b4637dc9ae868116ae47849658d8d0f6e3ba46f9800d1bd632ec2b092cca71b3294711864d1e3e396c9cb8cb718622d3c6178e111cf64e3446091e0a6bb3294711864d1e3e396c9cb8cb718622d3c6178e11118239ea9c6d38d1862388c3268f1f1cb64e5c5a78c2f1c2239ec6668ca5196e38bc72b865f193237dc34092cb0f6e0f8c7748df31bda003465d936122e22d5c6c6935d259a2b848815171a2e204bc1978f56a2e3326c75382af19e132ee9108ca51c46193478f8e5b272e32dc6fb938d18622d3c6178e111cf649fc64c8eb91976395c7178ca51c46193478f8e5b272e32dc6b18c31169e30bc7088e7b16da351c7948c7f1b1a37ac8b88c55220932ee5ab8713036a3d5a77dca2f192d4e366188e230c9a3c7c72d9397169e30bc7088ccd1cae38bc794938d1df61a0465d91049df73294711864d1e3e396c9cb8cb718622d3c6178e111cf63bec6d18e571ac630c4711864d1e3e396c9cb8b4f185e38446668ec7001a240c6528cb71cf62db46a38e2f0cbe31fc6fb90e516ae38d46f98d8d26ba13041f792cd1bd6440c57c91609df723048f0538da442395c6b18c311c46193478f8e5b272e2d3c6178e11199a3b1c31b8ca5196e39ec717927f0cbe32646278c4d118247849c68e230c9a3c7c72d8ca5272e32dc6188b4f185e384473d8b6d118247846b18ccd1d8e240c2ac8d471b460a746098df70f6e37cc5ab90591b1a3bec6f58c631ae14e369c690c31cae388c3268f1f1cb632949cb8cb718622d3c6178e111cf623048f08d63199a3b1c31b8e2f0cbe313c626938d22064d745058b571bed430e8818de526ba43946788b5707c61dbc53f8ded1d72326c9b0c2ab26c1388e6528e23196e4e5c72d90c31fce378c6f98bb11cf2358c9178e771bed2ec67079221194a388c65b90c31fce49b47a88ef9234e320463f923f1bed39de7078d951862) (ReplayFast.packedGroup 6 0x113473a8cf10486193478f8e5b24ed485e6d982251cce3b9490b4cd798fe113473a8ea719ad33967358ce4a5cf12dc9734e6b98b239ac9208f10a5674acc64f92211e624bea90bc6e718b2315c90b4ce59cb63392959d2b31e6249ac84a8d8d181e30346fa8c09254e49546d181b51032264c8c28eb51e5a02d43a18fed214e1eb292ad2b31e624a9c5ef8df7177a4954915926b1df242546c68cc5181e31646fa8c0925020ce43e7844b1e5a44147298d0519d2485484a8bc517322e6c85e8361088248a2674d1ef1cb64a3c6748b7916e2461413692e1263933a626c930523f234c46745281a502396c93b5281a5663cc49538bdf1bee2ef492a922b1df24a3c4a88e3f1f1a36cc94083b31d6a4ae46b585311b064a5a704ccc517062e248868e0899cb329493a52299d960a4a92ad2a51bee495472d9276a31f0c8c7cb52559df24a3c4a88bbd25663cc484a8cc5254e2f7c33e925525663cc4953867d17be3be49478951231e2ef46d88c5924da23cc9148de11f12339292ad275051e065444291111f164a346b488f31b664a047968eb508b24952672cf8b253633949194f899ac64acc7988db7212a36346078c0d1b664a046b98eb51dd24a5c00683550e364dd496692111f114ace9598df6a4db4254662935924d94ace9598c7f089a39d493b8e5b1e3e19346788242a37746ec66252b59a56450a959d2b3256a3c4472d9276a5674a949598ec31d3e03dc72385311cce3af475052b39d863a7c6db90951b1a4acc6218d6325b24b3400687a5166243547908fd11d6a4d046d98a891da6399a9a0cfd11d6a206484a8d8d1d3e4acc96c92cd001a3d6c6218ec317be2ef470b934112a236dc6a38c571c7e32bc6da87cf1b96449463e89b71fd22eb41d48c409fa34a946db8ec32566310c6b18e9f25b242546c692cd001a1e9459890d51e423af47338ed31b663d6c79b8bdf177a385c9a0895118fe11347e88c7f089a42546c68da3132620648e3925a9fa33f4471f8caf1de636d43e78dcb1e4a09b46234ed39dd2351c62b9127243e1a148328fe918fa35dc7d38ed31f494ace5de92b3240e396c93b52b39e22396c93b4ec397be2ef474f8e172682254484a8d8d16f23b0c6de914925b24a3473392b324963af478892751e5a396c9938ca510323c3c75a4ec3981e303480b8bdf177a4d044a88e9f1dd23b0c92280f704da368c0789125251a1f3c71f8db3076644a46b58e66a48b49145de8e9f1c2e3af473392bb1b96112c75191d30a853a8e74f8e172576372c5f38dcf1aee3a8c61f8db7212a36347618fc524b235dc01d92df22c949667e0925921ce39ba92ccd6b17be4d044a88c7f089a39d401d92591f4a36cc71f88191d4e090c3268f1f24753f1684a8d8d1f8a14c494482430c9a3c7c72d9276a48b3c4472d9276a4972de45ef8bbd1d3e385c9a0924b22421edc5bc8bdf177a3a7c70b9341212a303c6fa8c0924ea4c9c92281b51cb646147888b551d7a29747338c4920e1492e925932724e9492e63f844d1cea06d440c8b95249531264c1915195a635ca959cbdf177a3a7c70b93411b464c9c93a5125977a31fc2268f2d1e4a3f44779528998fe113473a9288a57735ac84a8d8d18fa474c02c8543000e4aec89287c91af64aca95dcd6b198a42546c68c0f181a3f041ac9277214e49b472d83d526aa30f473c5289a5123a9a903cc7f089a39d478f8e790c9a481c95d51d3981e30346194fd19fa2474a623cc47189245427e8cbdf1d3e385c9a089511b6e3f4465792431b962fcc65f524398b2315c88592429fa3316462b8fd0a2a326dc6d052b5a56a49028fccd0523f1485690a8cc4a42f349c90b4e47a12a36347234ce79a6a442a90acb8b170a44e295cd1a31e3e3a3495c5233a466441497a8e52a43b14ac7cb4f09836a3e2a922d095198a44548f7900b08ee4912903cf311d3e385c90391d2a42f3f4c7808d351c9532966629115194a41ba8c7d18f1d1a38dc80682430c9a3c7a89cd10d1c1149e670b8881100e49e28d6ce6f1bd242546c691ad1fda37dc27a8cf3227139be6078c0d203533ce0cf80a3190546b66078c0d1e6e405a7aac9bb1c563c8431b8f551cfd483e6bb8c79241d49f672b927d2359395672b8e55235a40ac6798f029c1f395c8d651e79c1e479a9acce0f26b140a672b9028a3bb383c8ee4e6b9cd639ba653ce57194e395432f8e9f242e3c245db8f0303ce487469c91691156399c70b8be71b96050464f88811e022a8c2fa8db3242a339c8a88e890e2a41242ef8d6b187238d46f98ccb000e2cc472692191c0d48ce72b9232a4db383c9364d8f9cae1c8c7448c5d22053ae672b8f08a4433ae4910518da31a4882838cd8f20e130ce72b8c32a02f395c80b50a79cae429a886ce0f2219320e72b8c82a04b395c81250279cae409a835ce5720d5406e72b901a96ab363c5aa50639cae418a990ce571ca944466c791109df33be49104e8d9cae3a3263fce5719cd32066628b831b7d2e5695d864ca3a72f7c8e9534ba4423c0c9a58e6ca593488477c92c91d72493c7334c45a4423be493a928f1cb632928ddd1bb212a331404c8dbe994b42546628a5d1b7d4d56707909526aa331272bce57194a3cc49538ca5212a363472b8f31254a311c6228b95190231fc9908da3193236cc93f8db7103219f4902922b0e86))) (q (ReplayFast.packedGroup 6 0x39d48008e0717463bd48068ea7103232bc87d83231dda36ac1ac806902c2440c7058f5d0b12043490e50bd9c9a478a776cd6d1aee3e940038f390f6a3ba489d840d224d3ade0948eb6993b4a9464e519ba54a466a8ded2a5237938be7768e2e97474a945d15379a54a4de2763d2a51d8d4d26952934899b34a9466c532da54a4cb26eccdd91c5d42ce95290b29ea34a947a85103a20638ba73ed2a51cf941a69529068a1c34a948705011a54a4042725ce4b1c5d32869528ca0a0c34a948304b99a54a2f345e391951ea13bd69528ef49c7b4a9471e5179a54a367c225926b17be4a3c2268e751b7a3b947c0865b219232d45d18e4d23c542de6a390b7185645e2674ce4d23c53abe7038e4d1d5d4c369868ef89ca745bc83352818d223a7a796cf03104e3a7a768cef91dae34ac62b91431da23e027c9c97b1f2546166ee8fd6a4ab15647134c7f825231fa7bace2f1e06367c947844d20024a9c6908d371a6a3d747258a5318f63dd2953d0831f562a4c8bb5393a7263be2604c8ab242d384e7098fd2a61738bc947844d1e0640041ac816122063d741478353261537d69078e6ca4d74a94947844d1cea33c48de52fb8b123e0270cc0a1143634d47e94d499a923862788cc391d3d3b9677c86e90cca39b271bcf0314463a7a668c2d9187a33447fe4e198f4a3864746cc271856419a652cc391c063ff2971ce352045379e5ed8d351f023eac87b809a99cf4a949aa8bb9251e113473a8e7d0c9a3c7c72d90c521923df49328b6f1901315e4d49216a2db432c8b64c59a54a4a3c2268e751cfa193478f8e5b23c131fe5ed8eb6a6ab4a94947844d1cea39f43268f1f1cb613bc622c477190149d6952928f089a39d473e864d1e3e396c6ea51ad9e0649b60e38e9e9d6b0aec74f4ce58bea39b2920d2a5251e113473a8e7d0c9a3c7c72d911520163bc430f87131c2946ee952928f089a39d473e864d1e3e396c6ea4eeb861a4992709cd35242d37469528dd11c264de477552239f162f6c90b52158282485a9c9c807272546766db8ef901464d2a8c8ccdb232145668ac8e2e99b738bc66d9158a42f38bc7818c172002392a947cf03231a383a8ebd11520da475c6634f3197062e2464051c1a38238ba6eacdd5196d38267808cdb2641335e9108f3319b64c8272ece5d1ba93bf63ce81b3184a3fd2926d2a51dea493477e52c797e239b477c52cfa54a1edc1f190651c66308c614906099033ac466151e79cb644546634cc59baa478465b835926de4c62915d22b196e3f64679ce4d1c424c640988ee90f6a39fa915cf1f1cb647ba735ce5b222a331a606cf03094e3a7a641cd1517e6450a732cd0319ee420a93bc2991aee35b41ac8c66982f3c0c62a8e9e9de34a94781918d1c1e113473a919b1d89327e6df8b4ea2b340048ac8e9ea4e72adc9394d9f98fa3c1c77c4b7d9c06389a5f4cbe925e63c0c70751a3978e2f342af525fa4fa2fae5f48beb24bd32ae32a8caaa3fb31e40cf8f5ea5674acc8fe8e672346383a75cce2f18aa392c75c8cdb2001353e73f8fa50a16353c9a85139970e2e3489c4d07898641ac63c819f1ff9402657e833f21c54af65c692bca41737dc6b4920a9d6f365c6db8eb6a6f72fa49bd51bf97d246fa657cbbd1b6e32ba978cd3503ce4bc27edcbb91fb54c666b493189c2b3854804515d9a0e45728bbcb7d22ed45be615916e984b30946cf4da597963692882d2b3193e441274fd2b31d3e4412799cc9f0cbd400674f865e9eab0c5c7aa520f900e483a70ec58f1c3948d65df92349b0335246c04f599af23d627a0cbbd1e8148f6063923ca5db2dc497651cd97ca4732913c981244d300e2088c02a4c711dc93151c597ba4712909cbb924254c065bb9300a5bb201c96e51d99d8a4762939d2a50e3622049398c7705b23ffc30d89bb20d23c8464a5273a54a35b438d888124e6400470e8f32992b17d473f5001910209340f89001192a39fa939c881154617d48008e2d1cfd37569398dd4985330a46158ef0a3234c848c88eb89b834c8432f8dcf1d3d32ce6108d69196617646fb4cb399661edc1f18ee9120637049528c211852305c8304dc19b82309c85352af9b6e4aba959cf291c5f38bc952d2a52566396c93b52a59cca4a92607c5e322a139be5988f211f49425669581c3196939967328d691bee42546c68e6f181e396c93b4e6f90aa482c7378a6713ea320a607cc0f181a39ac9158cf3212a479c6624cf39cf233cc80d522b9cd6425466291e7212a36346078c0d1cf24b3483187a49ccb42546c68e652456320472d8e6b259e39e496392cd19ae00347748e091b063cc474f8e171ac63be494783e5212a36348c99129242e3372704ce09233a48549114c819cca48546629115190246ec837924119ca4b1c9118eb4a45748ac9368e6aa457396c8dd922b19ca330474f52cfa12a33141478195222139966078c0d1cca299c4fa8c832035399642a8e6f1cca4b3c8d68cc524ea46b462293551cf1311672d9276a4eb41bc88a8e5b24ea3cc474f8ef9188a31fc62c8c571b66178c1128cd71cce339c7808e4aa59f4b3c6f392e2a4eb46b493a8ca51cb64d548ceccc5233a3a3471b900d0486193478f52e39bee42546c692e2a43f357490f52cf869a3d7c7ff8c7905b2409a622ccc5251e311496751ad90aa360c8d64c7f98fe) (q (ReplayFast.packedGroup 6 0x3ace2a08eb320724d1c5cb847714ba363469184211e063be49878ed72442400492991031b7a2ee486650399e063be4759930f1dae48848009253220636f45dc90391b1a297423b8765172e2bc46b590a119b239b281ccf031df24c3c76b92212002494c8818dbd20723a7c6068d2918b233943da8ee91b0635ca81ccf031df24c3c76b9221181a400492991031b7636f49358b770cd6208c2a08d2f251e11347a68e2517ca1aa45f99039249a40346b5903319ea33f462c8f5d06b235ec7d287b51dd23c42819cef117063c0c947844d1cea39f43268f1f1cb64454805926b16ee40e470a8c0d200240cc81b903522ee43e485f8d051c9635e463b8c6f251e113473a8e7d0c9a3c7c72d8dab06b22d848eb4c6f9c3a31bc6d18d9908f5433677c8d6b214233647364ce586b23be493b8ce51cfd4e96781928f089a39d473e864d1e3e396c77c91d71d3e4e94947844d1cea39f43268f1f1cb6475c1ac8c0d0bea39fc98587b4a74b39b463c92770f6a38ac9d2530b9dd2370a81ccd0319f640cc81c91771a3933ce1ac8c0d1e0621546794cd9981a49ac5bb8f03251e113473a8e7d0c9a3c7c72d8dd519b2478442a900d261633ce7aa8fff15463a7a759ca5f0a8234bc781928f089a39d473e864d1e3e396c8008ef90afa484c98191031c0a297423b8b9b172e3acc65a8d9f1e0e371c8f18dd523c233cc5c1926b1a663bbc8bd90cd1a0a485a679cdc9062e0d64947844d1cea39f43268e3719e5332642a920a9d6711dc52e8b811df215f46958dc91d6615f47818ef91a56372468f847714ba2ee4947844d1cea39f43268f1f1cb649ac6cf8d77053242849108bdf08963e046d98cc49d6739b475990b7862e4a3c2268e751cfa193478f8e5b1c9a388471b8131216e1ed47748dd52632478285bd28f089a39d473e864d1e3e396c73f835923ad428614c8d77251e113473a8e7d0c9a3c7c72d8c0d198938165dc8ef924d615f48a39145239a04a46cf8dc6a60749ac8c68a97051e4c0a7eecbb91df249ac40c92151dae488a6e1cd6b187142ee6b38c3ca6a341746f093509bcf49ac2da857d1df2379c6cf8dc71a662f946048f7f242d379e6fb934b981249ac781934b24422f7c9a78a5f1f6e485a9a5d2c718f22fc4935921703ce34d46048be322ea150484a8ce91e063be452f934f2696488474f8d630576360c84891289f07449c848ce35069a4e929a7cbbd269d4e9615d84c31ff93ede5f18fb69c2721f47fe4ce9a51e113473a8ba319d1345e6bf896d22e5463e947844d1cea39f43268f1f1cb6463a75bcf031b3e49ac8008ef90afa2f7c2258eb722f237243448f81013643dc7bd91031a2e384c9d28d9d1b3e15f477c91791b923dec9358bdf08961a247c0809b21ee43d452f86e121223e0c6f39216a123367c778926b17be112c2be8ef922f237243448f810dc24a3c2268e751cfa193478f8e5b193e46348488a791b3a3dec04d90f721ea42ec52f8eb7235a370c5498fdd1ac635747024fdd94f23c0c800910324d64a3c2268e751cfa193478f8e5b222a402c7788bff15261c4490b8e9f1a6a45d47e983f5166a3f7470a91e3068a078c726903d174638846c6930d0af6428478a53a5a01a46f2709ce13251e113473a9241274a49ac5ef8d9f08961a247c08a5f251e113473a90b71d4e3bd46e88cc9180a301c0dc8d832332429c1f153a59746393466550b7a61a49ac781928f089a39d473e864d1e3e396c800848309ee3d746bf896d1f6e392c63d91730f4a4b348c7ca2f23c13ede69a92a783ce45d2709c6891c2549068068ef31dea49349bc8dd11c7a33245a5924103724c346b18cb71a960a2c0068ee923313e0e5e28f8324d61c4490b8d3522ea3f4c9538b3519ea3f727bacd3507ea45d268bc44b0d122a4c6f392169c0b33846644dc39e06367c344926b17be3e0404d90f71f0643ec52f86e1251e11348008de71b863eac70290551c9636ac68b8d3708da1fcc7ba8f5d1c163c941af8a530c0e360c7db4f7ba4d62f7c7818d9f089615f477c91791b921a247c0809b21ee297c3708d6f251e113473a8e7d0c9a3c7c72d8ef1231a3dec935867d1b3e15f477c91791b921a245ef844b1f02026c87b8f8321f60c8c52f86e1178a2a5c8c792a71a6a485a7bdcc9f212229e436c8f7b15261c448bb92171d3e34d48ba8e191fa636641fa81e7166a36ac92691d71d4e40346b48ad3235a382c7ae85171afe350c7db90b70981463e7028b9717fe3e127c1cd05242d45e66cf926b17be3adc947844d1cea45e47728ba31c9a478a8bccd6b22f24a3c2268e751cfa193478f8e5b222a402c7788f831b3e49ac5ef8eb7250235dc6cf8d6b217a3e948c7900d254a4e927c1d0f1249a475c7988ea702b2385290ecef1231a044c90e50f19aee38dc9148fa51f4e220c6d591bd1b3e49ac5ba8bdf251e113473a8ef1201a3a9c70588190b6a32bc3708a5f0136422c83a90f11f060a04765865ca45338dc3da8ee91b0644a290ec099212142f66b5928f089a39d43da80071dd23ce46658e4d17464cf4206913aa31f49ac5ef928f089a3c0c8008dab0a6218943a991031eba382c2c4867d1e8214ac08690fb231d4a067819280a2f338dc8bc8d9f24d62f7c75b90bd1ada35dc781871b1f4a1ed47748c391d3d42f685e926b17be3c0c6cf928f089a) (ReplayFast.packedGroup 6 0x3b748ba8db316fa25cc4608e6522ee2a4c2d78ca90092424c3f98ecb1fc6157a5becc791df24bfc947844d1cea242c5be8ea7265a42447524fc19e0640047258d351d3e31e477c92ff251e113473a8e7d0c9a3c7c72d926b1ba2403475382bb156e3d7c1a6861b1c6a345c7ae8b35209a33e48a891d6a373367c7838bed237247a46998dad1f82379c6d691bd1772482c6818d2f24d62dd476e928f089a39d48068ea71eba228c222898b1a56482c6978e049f83262c85c8f031fba4884947844d1cea39f43268f1f1cb644548058ef1249a385480683451eba3f04905926b18123edc90b4fc19d4e2e0477c92ff251e113473a8e7d0c9a3c7c72d91151e5a2adc2228b4b069a38ac71a863722a23f047fc8cc71b5e078c6c6903ca18b4ad42be8f031df23724800910324163bc48c69081218a49ac5bb8f031fba48849638c791ade4d2c9058bb91a5e4a3c2268e752002351c939834d0c3638d460b8e9f1c960aec5078d051c4e3b745d490b522420a2c3a18ea71ba1431677c926b231a367c5f686a92371381655b8f2d170242e40b78ef925fe4a3c2268e751cfa193478f8e5b222a2d2c1a68e2b1c6a18dc8a88fc11ff2331c6c68daf1cca40f42d7917696970b647ff4e918d6a3a425becab70ab22df47af504da0ee41e47a185831b4a401a939cc791e063be497f8e9f0576130c7fe52b58afa3be46e48d2b24162ee49358ef1231a4ad484a914713162fb48408be51a662e6c83f4fdda4162ee4947844d1cea39f43268f1f1cb63be49358ef1231a15f45ef8fdd0cb643ec86492731b924ad484a898b17da34cc82686a9193e4202939cfdd0cb643249058ef1231a49cc5778b4b1c0a3f7432d927315de43146818b4b1c6e35ac864926b17be482c778918d2106301c6028e37172e3cbc6628ce51866001a662d28f089a39d473e864d1e3e396c8f05083a10233ec841928f089a39d473e864d1e3e396c5778b4b1de246348408a5d173638dc6b58b971df215f468a907f1b8e35dc662508394ba2e5c370865b2192484c8bb920b1a5e4a3c2268e751cfa193478f8e5b210634846624e05a4ca381484050c59772482c681926b17be34bc5ba8edd16963bc48c681b5218a11dc2779080a18b43248628bb916a63df2939cfdd0cb643249358bdf24162ee469792731a062dd476e9179036a4d545a98ce6a2f337448068e37251e113473a93091d4e32e406a8c58a4e737448068e37172e49ac5ef920b17724a3c2268e751cfa193478f8e5b1df215f493993091d4e48548bc8dd1251e113473a920b24d62f7c8068e3724e64c2475392151fba196c8649213177239f43268f1f1cb63be45f78e6d1bfa3be45f78e6d1ba24034947844d1cea39f43268f1f1cb63cc471b8b972426482c88a926b1de2463435484b721023d7479787c92456331a6fed07f1a2a320c6fe898b2406297485b91e2a2f3371c8bc8d2924ea475a5a9c603228932e671b8b9724eb33943da8ee9263249d27eed26b17be482c947844d1cea3be42be8fdd19723f749358bdf17723be42be8b53258e04a42258ed11f023e346e48db3036a35dc5c94b5396b6482c8c68bed1fba2d4c2be8f031df2315c6e48b971b6646345f68f0724d62f7c947844d242e3a7c5ea85f520fe12dc6b58c391dd21ed47d38e7f1af614c48fb4cb9a49a40347539273197249ac5ef920b1772463462b9223269e485c5f68d3920fe24dc5a94cb9a35a3724984cddd1d6549ce778928f089a39d473e864d1e3e396c88a900b1e6238545dc8ef924d62dc40da93550c1a49cc5ef9308a4e71f5c7be4ddda51e113477c926b0afa34846bd8d771eba371c25b907e97274a3c2268e751d663a9c77a8e071c9a478a759cd6b172e14c47d287b51dd249d43a1912896a749ac5ef920b242e34e48ba520ba41638dc2a08f031df22d4c9108ed714be3f74759928f089a39d473e864d1e3e396c88a900117263cbc775926509de440c6c68cc7251e113473a91bd1d4e4a3c2268e751cfa193478f8e5b1baa2b4c65980f7263237747f64b93a51e113473a8e7d0c9a3c7c72d8eb324052e5e77c8317053239b2672cf0319ca3a7a5a9d20b272630345a9520ba51e113473a8e7d0c9a3c7c72d8eb30a822ee495a898b24052d4e947844d1cea39f43268f1f1cb63acc2a08b531e5e480a5a9d28f089a39d473e864d1e3e396c7598b531316480a5a9cb5324163c0c8008b971726440c7598aed0a822ee4947844d1cea39f43268f1f1cb6450495a8d1f190236c61ac926b16e23be49168da3055e36c4947844d1cea49cc75391bc9b63483c7364b539d664a3c2268e751cfa193478f8e5b222a331a905cf0320022e5c5c991031d66482a6fac6a31ba933ce1ac8ef910aa33cc6fa520ba51e113473a8e7d0c9a3c7c72d8dbf23fe32dc42a86a324152e4e947844d1cea39f43268f1f1cb63acc64f854117723be49358ef1231a494c7759147228a2e4c68a812916a52e5e75985411e064a3c2268e751cfa193478f8e5b20023be45cb8eb326aa3c0c30c8541177236c465c898b256a3a7c77c903918e231e47364b97a206494c7758c80a56b3be42be8dc9261e4ad281ccf03251e113473a8e7d0c9a3c7c6c690012206396c7358cf31ba931c6781928f089a39d473e864d1e3e40048818e5b1cd633943da8ee91c563ff46388e511ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc48c6857d1b5a1c5447c8a971b8e42046bb92dd1dd60c3495e85b91b5635ac7d252b59df24314929920b193e49ac778918d0afa372495a8d2b06da350487e8d0121020c3489f8b4716ea43b45d288f91bce4db46c88f6e974b431477c92530afa372464f92b51a560c34876926b168e4324058836d21fa482c5d2934b1b221b6478c8f6ea27f43147788c9f241646346809081061a3be492992b502de15f46e4928f089a39d473e864d1e3e396c88a900b24d638541a2913f249a4034947844d218a3be49298c9f256a4324778920b231a340484091e91eba39d473e864d1e3e396c88a900b1c2a0d14186816f0afa37249358d4325a61c5447c8bed257a4d2c6c452d39df243149298c9f256a482c935918d25a64934806928f089a431477c9253193e4ad48648ef124164634680908123d23d746a18e751cfa193478f8e5b222a402c70a8345061a02c40b7857d1b924d2c6c491f4a27f475c0f180a1227e4af46cf8bed11f2337a5d2cef924d6463496950eda19202c446a90ed24d633dc0508f9b257a2e9447c8f94a5a7367c66f8bec9b1344fc7538dab1b123cb45698d6925a63f0a8f4c30d016215f477c8dc924a649ac29591e912f647d46cf4d019df243149298c9f256a43242be8dc924164a3c2268e751cfa193478f8e5b24d646345bb8a97051e4c0483e8d1b1a0233d467d8eef23ae2bbc9268dc717da40346b78c7926963d747538d7f13863cb45698d471ad244a43db8ee920ce240c615915d1f86418c476818b183e4b3a862cc9f1e06400477c9103218a3be476b8fdca18b488486291bd274a482c781900122064a7c6798d6b201a3bfc67d8c0d172e49ac5bb928f089a39d473e864d1e3e396c7d285b920ee41f46c684771eaa3752862d30f218941de77c926b0afa36b435492dd1b8d4e969058f032002440c94f8cf3172e49346b5900d274a30345cb926b16ee4a3c2268ef90afa297467a930120fa3d743548d7b1b8e3e9463c8d170b7133ce947844d1cea39f43268f1f1cb649ac1ac87c919e61f24298907724d64a3c2268a5d01aa4c048fb507786b23162679d24d23ae403452e93011eb94a7e78190012206482c64f928f089a39d473e864d1e3e3be4778918d21024a7c6de930f1dae48846798ef1193e4a3c2268e751cfa193478f8e5b222a402c83b8ef1193e482c8c6908109de3034781928f089a39d473e864d1ad649cc6d88ce50fae1ed485c8ee9268e3f6472691271c4215ec74f5273a51e113473a8e7d0c9a3c7c4608e5b222a331a83bce150f8a4e92679ccf320ee49cc77980d51cd549ce7818ef9261e3b5c9108c0d1b7a15f493990771e063be49878ed724422fbc736920b251e113473a8e7d0c9a3c7c72d91bd1baa403442a8d6b1dfe46e2939cdc71aee35ac7d287b51c5649ca94fcef1193e482c8c6908113163c0c800910317724a3c2268e751cfa193478f8fdd218a4884606929f17ce13bc8a2836d1a8223046b58db123cd2f9e5f38f031fba48847788c9f24164634840928f19e63bcc8de8d6b181a4a3c2268e751df249ac2be900d1d4e2adc984920f17ca371a83bcf031df24c3c76b922119e636f44c5920b20ee41e464f928f089a39d473e864d1e3e396c88a900b200249ac778918d249a38546b591d7201a0d14797897303c605bc8498bfb1e0e2fb46ea88551c3a482c83c928f20f63bca70ed1b91c3a35ec7258f5d166a33e49bd4effa0ee41e4947844d1df249ac2be8d7b1aee3d746e3801119fe4dea779c44d1cea36ac29887c911fe3a9c7798f5d1c164cb467c893d1a523cbc4b98efe9eab30349c98f031df221549078e9f1cda2a8c7aa8ffe99e730349c9928f089a39d473e864d1e3e396c6b68dd50d4633ca5f3d29f1de2327c905918d210249ac5f380d5197332e462c529f9e063f749108c0d1de2327c905918d21024a3c2268e751cfa193478f8e5b222a402c9268e15201a35ac94f8d6b1e0649348068fdd244230349c9920b1df249ac2be8531156e2d2c55b85311ad630349074b4b9cda371c5f28ddd1f4a1ed47158b4aa53f3a9c94f8d9f26fe0d147818fdd24424a3c2268e751cfa193478f8e5b1b461f7442a8f251baa2774673842526214dfe907835902b2475a94fcd6b1e06493480691e31fba48846069393241641e4947844d1cea39f43268f1f1cb63be4935857d1cda371c5f28ddd20f63e948dc87b51b4621547748dd5253e2dc49bf8ef726d92f9e4c58bb916e20abc277936d1dee451283dd24d201a4a3c2268e751cfa193478f8e5b24d636ac1ac87c923ae3d7467c92e6a37330349c98f031f4a1ed47158fff15463a7a64fd28f089a39d473e864d1e3e396c5c18c9ea18b49ac8628be3242d431695a836d219215f47818ef91b9240048818fdd2442482c935918d218a46e45c088d521da34ac7818ef92002440c7ee922125fe482c83d928f089a39d473e864d1e3e396c88a900b1de22f9c963934b18f2364460b914b220234dc4c588d502de421c8648d2b24162ee4697926b1a062dd467f8edd1a3a45dc5498339046e415c5d28ca8a203493470a8ea71e5a2adc7af834d1c6a4544663897303c633e418a8f9a982f3c0c80091031fba305c9a592c713160db4880816f210e34ac78192212002440c905907520e62ee4697926b1de23a7c7258d051a6a3f045778b7507ea) (q (ReplayFast.packedGroup 6 0x332c9869229193d41fe83f8d39242d41fe7818ef917de39b42be8e5f1b924004862910319964c34783926b17be4a3c226907f096e485c8ba83f503ce49348fb900d217637746b3930d16623c8471b8fa49cbf3c1c5de926b17be463472f8f03200243148818ccb261a310c7838bbd24d62f7c905928f089a3be48c6857d185a3c0c80090c52206332c5de920b1df246342be8eb71b5a3be49358bef1a6612dc73690f71e064004862910319964c34905928f089a39d49358d1f1a5a349c8c78fc7259a00349208f5d088a094c9968ea71f6e485a87bcf071e063be45f78e6d24d634cc04d90f719964004862910317be4a3c2268e751f563f4c6dc8701242e3a7c8ba8fb707ea49348068ea703be15bc5078d631c1646b428b90bd1d093ade6e38bed1d6e4d2c68a8d1f1a5a349c8c78dad261a49ac5ef928f089a3c0c80092cd001a1e947749241254e45cc68b8d7d1eba392c17f9174985b30b46e38bed1d6e4d2c68a8d1f1a2634b4693918f259a00343d28ee924824a9c68b8f5d209a2cd40088e4b15de352272fcf8b269e485c5f68d3922ea24dc6164d499afa3522616cd3320fd4a9e947844d1cea3c0c800926b18f63a7c7258a0f22ea4cf41fa92a69f8f332c7819001218a440c8c78f03200243148818ccb261a49ac5ef92cd0f4a37a482e8de113a23f1c1238c2d242e4a3c226926b22ea36641fa8e5f263e4932920d00d24823b1c6e850bd9e72408a665d20b19d14b1e5de8bdf06723e02734cb97251e113473a8db3242a39a47d24f079e064004862910324164a3c2268e751df215f46de8f07258e1a246e48d77199636cc90a8d6b21e238f47538531217a3e92665c57d1e063be478386891b924b1c6de9001218a440c6659229193d332e783857d1e063be43448dc91b7a4004862910321024052878cd6b1aee4a3c2268e75210233947d285311d4e3bd49268dd126f238344608c13196e3ba40068d4a993f36745de8eb71a3e327c947844d1cea39f43268f1f1cb644548058ef11c6e33948788e1502b2475a914d2c7177a3adc68f9228a02b38dc9638bbd1d6e347c6bb928f089a39d47d285311d4e43c49265081a4164a3c2268e75237a42f47534f079b7a3c0c80090c52206482c947844d1cea3be4935918d0afa3c1c5f6877b1b92420490b90151e063a7c2fa928f089a39d46d98ccb1d4e14c48428e7e99973bd47038e4d1995405680a83f5166a4934674900d1d4e359c7ae92811af639ba842c00719d23ce485d4e6fa51e113473a924d19d23a9c85d85311cdd4a9e753924ca3ef14c43e491f6a10346345f6926b242a485c0f39014a18b4634862858908222fb2862d26b177a2f7c77c857d218a1c546e39081242a3adc68a92a7242d42065de926b0cfa43148c6871517da3bc464f8a972102112c5ef8f410dc2421436c90fb14f24154191908f0afa3be46e3907520e643d40898f9d01422c044d28f7b242e42345eb85af27323b2c32e508d9b72248a87acbbd24d619f47788c9f231a431454b908117be1c545f68f410cb6112c370809b210a1b6487d8a7920aa36e419190f50afa3be46e3852b24164a3c2268e751cfa193478f8e5b222a46f48068ea71eba35fc6748cc71aca270c8468eb71a22343c76e8f650afa3c0c77c926b218a1c546e3918d17da3bc464f8a9721021b6433e8bdf1e8243ec2258a7920aa14ac947844d1eba482c67491e31c9a39d473e864d1b1a4ccc4e18ee525023bb2999cdc915263a7c710857b26653d96451926b0cfa2ef47b28f9d02ee3f7c62b8a7d1d6d3d960778219126542369058ce91df215f46d98c571b923b9485e8fcea10b421453c8c9f251e113473a8e7d0c9a3c7c72d9115201649ac7788bab16ea38541a28b63043d4316935867d20ea41cc5de8bdf2416327c947844d1cea39f43268f1f1cb644548058ef1231a43145f68f4108961b84842908d242e3d946c6921d26c62eac5bb8b752102493470a91d714f22e7c67491e3043e39345b38b1b247a38848c98ecb15a646540f38ea6a6c7327c8c68ef11eca4d8c935867d17be43145f68f410dc248746c692170afa3be46e38bbd24164a3c2268e751cfa193478f8e5b24a63adc68a8d1f22ea36640f383f5166a49348eb8ce9201a3a9c7ae8d7f1386350c8dd83851f5e06a41cc8de11bd23f2c6448f60a4a749ac33e8bdf242e41d45eb847a9ecb485c935867d17be46348628bed1e8243ec191865b0afa3be46e3907520e62ef464f8ef11f0a1b6443790811d962ddc2af8f6517ae344c75b50c5a4d62f7c83f8d39242d482e7818ef924d646345dc920b218a494c981836d21924e2c95e92b52726303477c90c524a6482c64f928f089a39d473e864d1e3e396c9358ef1231a15f486480b120fa432495e8ef9218a494c905926b231a3bbc862830d131602c495e92b52726303477c9253258e47d436c8c791b563e146d190571b464ad49638d77272630346da8fff13763c846b58fa4a0af415c6dc8e7f0f6a38ac7af4eef97da3bbc69c9216a0fb42045bb828f20fa4c0468d8cf519f63bbc8eb924d1ad6371c5f6900d18f235dc7ae81611f4a1ed47158f5f1ffa368c35a927b1f094e2e87d922117be19f47a08f8b17da485c5ea938aa6073be486292532416327c778918d1dd64c0c84052bda56a4e4c6068ef9218a494c9058c9f24d6) (ReplayFast.packedGroup 6 0x3e9c2fa889920d635bc7295137913231b413891370cc230dc8b3906aa12f35ac61c8e35069a0f8c72c9097141e28dc006836b09863ff47ff8c3710aa281c3ee8c97225e427433085f5113244da84eca232139315e73a8ead18ae113467c9197264140567568cff18af38f473a8ead089a34f49908bc71e8547f61f28e6ca42b25447364f83949a39b271ec2f11cd9384e42d8e6c98b313647364ef181f639b2706cabf1cd937463988e6c9eeb237c7364f2d84e639b2926c7e11cdb39b46fb52558d02495289ecee9001a1edc6bb913d054a394a655cd2d0142044c7cd5185a30a32aa862cee926794df65df937c9acb35948624f0997862f7c7844c459a562efc7ce8ba11889307e60f8c211fd54d2e7108ba325ff11dc9a34dc79b96371a70cc44d1cea2e8a6cfcd9f08f5485e7368abf1c2e399c84a8dca9b3f18ac40151b39cfa193277ccc7d1b9d495e736895124ad2fae5f58ef8a4bf497c77c4f299e52370426c91a29e531c8c794857d236632c299dcef91a3e4cea97ed2fd1df149c69388ef8a5374a6c77c4f1d9e3a3be26e3cdc71df146868d08ef89b93372477c4d938132364a69bc659268d44f6332913a9ab7356c89e4f939a6e3e4a7cecd2b177e451a8fac6d923ea23e47ce519d8d5242be69990ae981b28bc9ba50ff92961054065914f21fe45328b1d1631ff940766a3901c98bf2dc462f53939846308414b4ba19742451a935cd6d02c23e925d0cba12285338e1528ce2a18b0b2c78a4ce996e221dc62f4bf58bea0c5c73f4f2f9cda2afc79750319cda2afc5dc8d2914ba40c45fa91469aeb35840988fa69eb33d6438d81611ae941966118c1f20c93c0e6b1933d081a44ea80bcc05180e405a715ce091d3d4a3e947919125e24aca905c6911c123a7a9a3ce6d157e4d1a9becd23045e4df2736ce6d1c56482a736cef91cda3c0c905d20b19d13c0e78190c5244249ac9c98c0d1bae3a7a715d26b1ace3c0c86292212726303463e8d771d3e38ac7818e9f24d643149108c791ace4e4c6068c6d18ea3ff41a68e35224d38ae7d387b50b7238ac683526b8afa3c0c77c8dc924d64314910920b19d23be4736919d1e063a7c15d8dd79ac630f46eb8c3899a3358c63b8cd0a4d7482c6748f031d3e3c0c8629221233a49ac6d98d632122360c894509198f24242652c4c3194949ae9358d9f17c6485a6cfcf031b3e386497f8d6326964a3c2268e75249a3a9c862922118f23a7c796919d09863ff41a68e3518714bfe97f926b1eea485a8b1ce2b22c538669058ce8a5ff3c0c6cf920b251e113473a8e7d20021f7c97f91031c3237446b18ce11ad238326e8cf031b3e1f7c80092ff220638649a58f03218a4884905928f089a39d46e88ea71de246746744ef19de2316478190c524423cb463c91511dd238d4006834d1c2644ea70ccd2d1c32485a6e8cf03218a488463c920b1ba238f48ce8f82a5ff3c0c862922118f23be497f92151ba247f47c1ce9f12160aec7c151fda416358c71e5215a42a3c0c86292211b3e4d2c947844d1cea3a9c55b8f2d1de247f41a68e3518ad48569058d6319d1315e6c191289de3482c67450c59df249ac2be8bdf218a297c7788d9f18ae3c0c800926b1de2367c5ef90c514be4854657867d2206112c5de8f811b7a206480a4c579b92315c9a752159de235ac6bb8f031b3e482c8008db3242a36f42c49103172e39a46728ef5249a374471e93791c1a304c774800d1a96230465b5215a42a36cc7788d771e06367c22590c514be2ef49358bdf20023e349cf81b51726440a5cbcb97242a4202778d0c514be2ef49358bdf1e06400477c8ef10afa371c86e84b71a76328c3bd8c5720a1328e6e48ca3237a4a3c2268e7522fe3a9c9408531172e3be4736920b209e001c6748f392175328e881867d194610443e790512096387c90b908b08822f5c7659194a09f2e5c781904f1cfd45fe2be8ef91b8e437469d926b096e431452f8bbd17be3bc440c9215148238fc3e7921722fe45ac7bf8ad90a6e42243668ecb237e157c67c8b71197143762be8f031df2371c73690c514be2ef49358bdf20023bc486e8dbd08222fcc5fa877b220637248b68dbd251e11347818db3242a47dc865920b1ad6001c6748f39187945b68b688191c7e1f3c90b81e722fe2b6429b8ecb232945b68628a5f177a49ac5ef916d1c7e06d471b91bd251e113473a900d1d4e3d746bd8eb2a1bb15f477c8dc720a249ac8628a5f251a15f47818ef91b8e39b45ef920b20023bc486e857d1df2315c6e48d6b19d215f477c8c571b922e5c947844d237a40347ae8d7b1cd2001c79c8c3ca1bb440c33e8715242e34e45eb904b1c3e422c2208ecb232945b6947844d23ee3c0c6da87cf1d3e17d48b687b521ba3d6c8de8e75201a3a9c79289b715f2269c6128da0a2db38dc73f50cb9cfe413e2fa8e9ea0a334c48628a5f177a49ac5ef8f8b1f02485c6828d39258e4144827917f0f3e0ce486552c79a0a2f7c5de8f8b258e101c49b916ca18b3c0c8008ef90afa43148818f071996327c6d9921518ae37246ee930d21e1377673691bd0afa3be462b8dc91ace4c349358bdf201a377473480071e7230f264fcc9f0afa3c0c77c907f231a2fb472f8dc9200243148818ccb261a40568409014993f4634781907f17da15f477c8dc71cbe372480090c52206))) (q (ReplayFast.packedGroup 6 0x36b46bf93511f86161c7e44b6d904e38aa806ccc1033e028c5f58e0ea5470fd49514dd19b0635cc857c2bb1c5547fe0cf80a320d54bfe43b922ca22741b48898e4d25fe47fa610c1c71c554cbe6b78d471ad635dc7294d2f9a5e33849974c2398463084240536f9af64dba9b6cf2f24062ddc67a90309f274acc90b80291df13e0e15d9126a42b088c48993229b7f36fc65b4cdd9cf2484c66e4f2d97b637945de8d0323a226a45ae8f8106724102731cd3513521dec7e94dff9bfe398a655cf2d19554df6706937c9e1348547844c459c1a31128facf8323e92e867068ba0a3fb47f47c952c7a42a4b1a926d24d26d9317e9268c5e9cdb42bc7364d939b2639b29a7d215269d484e70692129907383464152e9a5d239b284ace0d21294b9e7068eeaa3f347e473652a3a54639b297ad2f51cd9446688c8e6ca5e34bc473651d1a3a239b29cfd215273d38ee71d8e6ca16338348584e3d9c7a4b9a755cc591d55442e8858e6ca51b48549464fdb9c1a3f6a9c4cf8327114bb692692eca60f38349834fa99ba23ea2949d2931cd9455e62c9156a60b31649825235a46a39b27a0d2151e81489e9138e6ca4cb3834932521ba43639b2601cc031cd948b6926922ca5e74bcc7365269a4d239b2931d2631cd94a5694a8e6ca473383491c5291a52239b28b4d1691cd947168e28e6c9dab3b548064f5d9eba403265ace0d19693d367068f4c99e333c47314f579eae398a792cf2520193a9e7538e62973331645cc51c998b24722824d0491cd941068208e6c995b38346564f49a42a3d22657d215195d371662c8dc49bf738346fd4e579cae06b28a3ce0d228d451670691449fa747f47e951439c1a450a8a0ce0d228146be62c8292a32b31648ca4e1398b2200a7a1ce3d1e853e6e7968f9a9f2f3e0c7cb4f639c7a3d8a7c7ce131f1d3e3690a8f8c9f1748547c54cb198b211ea7c0d2151f0138fe90a8e3e9eeb3dd410f4f7da49a3df25cdce0d1cda37945ce8b9b228a451c09c9292991b48547068e6d1bca2ee46978d051f02070419c9143208234545ae91689b3f398c55b88551eae1c4c65b52e38bea4b8c5bd4c8b9c1a42048584c3f987e2edc63e8bef18f2321c6458df72322335c5de8e2b1b3e363c6468aef196248547318c8d1b3e363c7158df718f2464466b8bbd176e112c7a085891b4619f42bb86fd1f0233c47ab8c9b1b6626a419f85a905564acc77e8e351b8532c66e58cb1235e44bc7268f511c0e193478f8e5b19ca2db47318da30aee1dbc8c28f5696db2db4706864d15fa2254145934d1f062f1c5e48c3f1dd237cc3da80151fd6363491b8f851b564a6c6b58c66a69b4d348cc933b19c12db665b8b6d170e46c495f8ee9202d2e1e9268b8716aa27b466a5185996e071c8c24c8d9cda367c7158c792322335c6458c87191a31f461f8a0f213648546cf8d8f1bee31e48c88cd7177a2fbc5db8bd725f639b490a919117ae2f647158a0f1b3e363c6fb8c7919ae2ef46458c87191a2fbc63e8bb725ea442c33e8f411f16372c94d8cb114462dec9a4918b0f6e3ba47568e5b20ba37843da8f1f1a9e19343128ca0a5f73d443268f1f1cb6462c97d509ba3a24acc6b58a2316f61edc1f18ee91c6a37cc82d8e59213637b484f8133001a1ed41f78015184a30dc6338fa7184e31cc636850b20c23d9c61091371d763c54090911f1f4618947bc8d831ed93b2e90a8c591bee19f47a08dcb19622f1c5e69194a5f74c84991844b25f5367e90a8c792322335c6fb8bef18fa2edc93b92b313524d3c6e58cb1170e2e346408e5b1e3e19346cf8e6d242a38346fb8c792322335c5de8c8b190e2fbc63e8bb71fca372c70b8cb11d3e4d248c58e5b1e3e19347a892f51d5a4dbc959811d1a563e040e091429b3f3cd490a8c591ea2358c63c8cd71bee321c5f78c7d176e4acc947934f1942372c70b8cb11d3e2f1c5e68a0f1d564cf4774800d2272367a93bce2b1916321c507936f14462dec3db8ee90f6a49dc6a28c36a25f31645e68bc7225d42ce7318e6d19e242cc7ab4d9f9a9632da9b7ca231b8635ac3e4936e9fcb48545de844b12263e027d7c9030f6a3ebc6ab8c6696d32da4877914e96d32da45678fe49f9b39b438d8161194242ce71d8eaca1b71ed400390db215a3d3c61490b2a33b39b46dd92171df200a48ce50079c1a34ac6fb8bb9174236ec73e864d1e3e396c80393491f99401e736919d24053f366e08e0f18fa485a67dce75193611342f98d8ea22333dc67d911097f348547c58bf91c7d2d2671e8c5919fe2dd45a48d3d166a2f8c2958fcd1006401c6cf8a151d9643cc6d24d3b9c7a34546898f4299d34934674500da01a398a86ec223264542066058885244147b67368d2f178247b277acd5d1bf14c8e99190009d37383474d4eaf9cda36f491092c9215e373a731ce631dea3aba5c9ce0d22824514695937922060ebc2ef91a09827440c9bcce67200133965c38dbe9cd34bac55b8ffe9f3b38342ae8f9c972f26a48c853239c2e2ebe77c8dcaa5ff381c3268d631aba338497f8e20a65f2f149974b4fa6423c7c72d8cec9de339b490a8ef10282442c69081e71d8a2d3c33e8be3175e2dd47c58e151b7a319c6d59322a34731648d14e8f91323a3a6d4ce6d17b61ea46d4509d9aee0a647d2512f96ea0fd4401516781aa41ba61bcd6b1a8e) (q (ReplayFast.packedGroup 6 0x46447b88cd7171e396c88c8b8f1cb646448c58e0f1bca3dc491b914919ae38ec715936f1d5a33c288cd18b22312e3e78f8f510c9936765de8d2b023a450c0e08f809ee33dc478f8f510c993a3e3b98d751ac21d846a68e8e9ee346447b892b3222e3d6471584c31bca367472d8b8f23162bbc64b90491c6a370a824c34d000e3ff45db8c7924be37042fa8d391cfe370c8248a0f187e497c0ef8ced1c1e370460582230052363c66b92b316f63ba471a87b5069a2fd47349096a0933ba482490971b1e383406c8eeb2405325e7268f712566325c7038f5119c13dc672691911c56381c7b88c791ea2497c3268f1f215e396c7c98ce1201a375a7b8ce2b05763dc27c9cde5212a34ac5dc8d351b76462c70793211f264c8c5d08be120922e6c9014f719c56283c7b88df31b06389a7b8ce4d232238ac4558d350986381c4dd8ffd1ee236f480683dd1b1e1b9c7e98d2b1ea2338265ac91319694b7674d812926452e3e72d8b8f19e236b47158a231b8635ac8c892dd213a36a46d591d8a5bb36b48c88d8f25ba39346c78e2b1446370c77487b51ad6379464b8e071af63d443268ce11fb6388444c8fa71f9e36f488b8161216246c491b4b8f9ad636745c78f511c9a325c703864d19c23c7c63a52dd9d5a176c8964da98f92427263ad1911c56396c511911518ea3f0c5ea8cd71b52445c8c887a91c561edc7748e3525ba1ed41a6925f0bea2a8c7d38e7f1ffe35ec6d58ead202a33fc7a1902b1c7a230c6c7835922ce367a6d4cd8318d531d68c88e2b14461ea463a8e2b144630e48c88da91a423ba471a87b5191a30fc885916498eb335c88b8c750f6e4b7492f85f515463bc263acd8318d532368c88da91a7234845ed8e2b24be37042fa8dc51f4e36f46464b8f9c9a38ac8c88ea7192e2e8c5c78e2b187e35dc88591730f6e16e45118fa718ea360c8954b8f971e497a778cee91c6a1ed41a68fa71ffa34845db9168a25f44bc6534b8f9c9a39f43268f1f192e2e8c5118e5b2316383c6e08d3919e23164653921b1f86363c66b914915463ff41a68e351871442e8c88dbd222e0a6466b8d8f17822f6c7e185771f154766756912d99fe082469e8f4298d744a4635912ca4ef46cc88a51859a5229747a64fc99ac6283c99f51e3992e4a3a8d9d1b31cb540a672e8cb6a27b310c89e90289c9b39348f151b3a3663c7a859cae125b248828fac11323e933965e18df719e2112c5ef81b51f19345e9bc8f1d0ace440a78ac567090a41aa5e4c58917913d065ef867d1e813f367b492dc9e932f8c69c8715209147d65f480a12646286c8fa4c6797be3d4293ecd3525453b5633e929b17be3e2a7c2c713196d48de9908cd7246e363a609d3232205495e4c99257251a0ecc94d8c129c7f264c92b4e099e6648848818e6725e6373a64bcc97215e4034715901b9b86375c3db8b919c6a0d346834f27921216e47d28fa711063c9a64bccd7192e2e446b3911923212e468c88b91192e383c70b93212036335c7e18bdb1c1238ec88c924f1baa2f0c1cf8e3f1f162fe46da93231b96316420890bb0ade17d46f28d8f16620f547b587cf1e4226dc7c28ed49723325c707901b19ae396c78f864d1cfa2e448c88e091c763ab488c924f1af649f45988de91e421434633527d9cfa335c71d8ead192e383c70493212036493c85d927d187e3d244b68d8f246e37da7a4cd7b22e617dc2dc8c66a2332f6c9908fc325664a3c6f28bbd246e4d3c88c8f492645319e7c28c671f9a3e8a5c8d19119ae325c9908e5b1e3e193473e8e0f1c1238ec7568b911bca2ef491b8d8f25b23c545988d171e4237047c292b322323d261cf8f489723335c5ed8c9726423f0c40c8c59264632bc6fb4beb8ace12145f54d178f4a30fc68b8ead1c76464264bcc971722339472d8f1f1ea219325c8d01b196e1c4c30f8b90992f335c80d8dc5172244e430f8cb6a037406c89c91912642335c7e18bdb192e206462c9323195e37da64bce0f1c124c846c38d9d1bca48dc6c7911925b207649598d67192e2cc47908f852165406e6c38cd71b3a406c66b8fc9230a49dc77391d9230a4d248ee8d871ace442c6c78b8f10322f7c5988f21232238ac0f38ef123452e3e78a8159171d406e6f2901b1c1e4c848a68d67249e48dc6c781d9192e2cc479091911c1242cc7c2cd7b0f92319a91bcfc30aee3fac5ed91909fd72ef47a08f8b17931044991514d9bca2ef47e192b323222f6c88c91818aee4a6c7c551199c1e385c9908de5177a3f0c682911917b638ec9a793231b961dec9748f81067239545ce918107fa453280dd01b1e3e3d44326501b9cb6462a6fccc07180a358c6fc8ecd20353b9e374866517d549de95992f12321442e6b38fc31a962cc479c8f2122161e9493b8d17269a4642885d027232238ac88592f50bea348475687c91dcd4d3697a8eaca30b20645ef8fc3264246147e18c59232146169918caf1bed3f2666b8fc310322dd42da8dc526a64c8262ccd3922154d4e5ef8df7177a32bc7c5932318b24d4a7e1c14123214d4678f8e5a9eb3129c715509d9dd21ed471a909d204e2fd47155117900e220492f4b8d971a383c60592e698ef001c11e8d790b1e31dc7ac91169aff35ec0b08c671c552d2638a91c49bc33ae46f08e7d1ea22d2426192f317c60fd48978ead215232c46e08d431386) (ReplayFast.packedGroup 6 0x2adc42a8ea719423d5c756864d166a3c7c72d8f2916e23752794cc7d22ae3ca27accf591d7235b46bf8359213a37426bfcd7f1c563d643da8ee91b8535fe7268d8f1c56130c8c88eb91ada3d648068df71c0e2e046bf8e8b1c9a3ae48068d6d1afe363c7158f591bee381c5c0834d0c3642b479c8fcd24be17d485d8e8f1cfe1c6c650864d19c23f6c7104e8b9ffa3ffc5db8c791b46497c2fa8e7f0e3601a47538ca11eae39d4756864d1d1614ac59a8f1f1962472472d8c8116e22e349c48dd519c2363431d93750ade0f547b5909f22653ae67ac8e2b1d720d3471a8dc29d7339345c08eb91eae46445f18e2b098632843268f1f1cb64454753901b1b1e3d648068e071ffe3ff46d1885518f2497c2fa8ca5217615bc59883d51ed63c844c68e7e994b338465287c91d5a2cd48e491ef198e32dc5b88659246932968068f5919493ae680d8d8f1eb2403455b8eb91eb2406c6c78531201a26ec7908e7f1d2a2adc7158c731b063ec275ccfff098638aa80dd01b1c553f3682f8fcca037393480d91dd1eb240346fb8e0717023ae4261921b170a2e2478f8e5b1c5a393490d8f1f1cb6130c75c901b1c0e2e046d68ce11746328469e8c949c5b3d5c6788f5119c23f6c5c68e211ac222643b98e2d1cea36ac3a986251d163ab48968e1523ae480c3d18a5d19ea34a47cd4e2d9c5a2d343b087b52012436a6d6cdf7171a33ee67d91d69a7b18946d58ead23ae34f46d68b3519f23d0a90dc4c31d72406c6fb8b810c9a3cd473e8ca11ea232545dc8dab0c4a3ab469e8dad166a486c69d92dd18ad406e7ac900d203638aa896d12d1b5b3d648068dad178e230c6e08c3f1aee458a64acb81194232547a84e2da01a38ac92f84c3187e35dc7fe8e2d1f4932569059279194b38ac6b58ca5187231e4774925f0f6a3252709cbc7179a384a93cd19124f2363c8068cd71b7a2f7c33e8bd71f162ef46fb5279a4f20a6418b925e9dcf49e49278ee71c1d35be93c8d6b1a8e35bc61f8c8520ca3a348304bd7a01a335c5eb8bbd1bed2f5e6de8bd71e9236f48068cd70cfa2f7c7c6919526424c8c2258df6a32b403466b867d178e2f348ca519b9c0e39325c1cb891cfa19325c4cb891e3e396a5c4cb891706480a5c2cb851e3e396a762d19b1d8949e693c93491c9a49e48068cd725662e5c707932117d64c849598d351bed2fae6f28beb17464b646c78c67244d49e66fb92792642383c8068cd72566341496c8d8f244e2f6c8c84d059c9a4acc93c8e0f201a335c5cb8b811c0e2fac6708ca1201a335c63393211a6a403466b8bbd1c1e385c5cb8dbd1f163e049a791911e0236d43e783392646372c68291d1193634c49748c8f1caa269c7968b9d21fe30845078e632046347c73c5227a01a335c5de8b971b7a2e047c5934f23221dbc99192e9244e230c0658d0f1cc5319e5ed91909cf338d48934d35a01a335c5cb8dbd17be4d3c8c893231a6a34c496392e897d7485c6ce8bdd1df149e68068cd7256649e46c78beb1bee39e472d918a9cf32e5c78f8e790c9a319c6ce52799bee4acc6de900d19ae2e5c5de92791e3e193497e8f50a4f3396c67652fd97be19f47c54b698ede3e2a687cbdb23a2343c5de8f8b1f0219f419c8f2d16d24a4a806cdbd201a4bf493c911725662f2c8068be91cf234ac6de8df71772451c6c692fd1b1e42c466e8b811e3e19346508b6d24f2465c6b48d4315a6270c8f8921e979746446c78bc71796401c69a8f1f1cf219346958e7d1d5a25ec7b18bd71fa5401e72d918a97d349e472d8ceca4f3393497e8d8f201a36f47038e0f24f22fa46f2900723fa3d4467051fda5664b9c6569202a00f2fa472d8f1f1ea219325f4ce4d1c1e49e4959932125fa363c8068dbd1702381c5f48dc1264630fc64290071bee425473c8ba319c2396c65091fd170232848578d472566363c5f48dc1187e35bc99091f51702328485792b31b1e2bbc92a85590d022dd43db83e31dd2240c715920d20da0cfc6b48de0a3eb47d483691511ad2350c3db8ee9203e41946159060a3fb3ab4295897b23fa3e5c696886f20da4abc64d51f5a3ea364c64051fd8a5625ec8fe8bff1f2d48369908d8f23ea364c6404cfb9b26480a803cc3f24f24bf46c7900d1b7a368c2f990071b1e4acc5f48ef919f5401e80390af2419401e72692b31936401c5d14cfb9c9a093484f8ded0c36416c6c78a0b1b462e047038df7184a425473c8ba319c2396c67d8ca10d6a4bac3038f671d3a3752975c24d1bda3fd405a8dd4a5fb4bf49758e0e97032e0478f864d1cfa3dc48c88e2b23c62f8c73c8fc31ee24a3c6b58e2b144646440f38b811e3e193488b8f311ee24a3c6b58e2b1c6a360c6354f31869a3cc4848925f154632946538fff1b462e627e1ccd71f86206471d8bc11d5a3e2c6db8dbd210204746c7936f25653cc65118dc2a25f44e465b4b819ee2396c88a900b170244bc8c58b851e62329c70a8df71ad64d4c0ac91d706b2329491b5353970235ac72d8f711bee462c6538e2b141e288c6528b7b213a48da6e2d11520163cc45c281591c2944be7b88b750b6a44bc66b8fc31b8a20649a9932097174274894512f970235ac7158f711d7232945f1912e994b42bc715911719492e067b892b325e24642836d115198e41b45c08eb0970b2e145c59202999337546fa8cc89ee3)))) (q (q (ReplayFast.packedGroup 6 0x456496c8e2e96bb39d43408d6315de39f432690171cba3ba465b933f0e263a9a698cbbd1a06399c8ac8bdb1f020ce422591a11a6234e48208b5d22d1478680b8ee9257d33be73a8e7d0c9a397467791e0970739d45c14ec59d8a39d673a8b8197021132793c7a51ace356c85d8f2699af3cbc7c99238981b13bc23b8c8099f737545b88a0b25fe33ea5a4cd39169141968328e8d20c52e065c08c0d19ae30846508f570c9a2f7c78f8e5b1792381c5c08c211942193478f8d631cb6303466b8f571dce37dc8c58e2b1c1e283c5118e17224e338c79c8dd71b961edc774800720d63d0400692c7265e363c77d87c91a892f265e492b29843381c7738c212566482c6b38f0319c6001c71592c71f92375c38d86250f6e41ac6a2932e9843381c7738c43181a335c6fb8d6318423fac72d8f1f0c9a3d445ef8d3326422f1c5e68eab22723ba46f9800d227630f42c09025187e40745bc9305223a19f46a58d8ea273358c8948743227232da7f5cc211c0e358c7f58e071ac6303466b8b971dce37dc774800d25d230f47a890250c9a2fbc5a79323269e2f6c8c84feb987238aa703cc0d19ae381c5ed91909c0f39347038b811fd62eac79a8d9d256638ac5c08bab0c9a328479a8c0d241649e48408d8f0a6235ac84e8dc2a4f32e045d5864d1942482c7158e7d24f2303466b8df7251a326c5bd85a9134e337444c87731ac242a481190e303e23e9c8568d771d1e40927f5cf5719e23d443268ce11e3e396c7f58e4d1b3a4acc78f8d6b1842396c6068cd71bee48549098e21243e4b8c6c790b11fca1c6c8eb4fe59bee303466b8d9d256630846b5921f25c6363c7f283e3056248545de92e71e02368c44c8f8d24be404a973cc0d19ae48546fb8c211ad6487c9718d8f25ce38d42608ee90f6a1edc62e91911e022f545a68f0d190235bc6018dc09fd733b49904fe5a42a2ef47f28f811fd64c8c0e08c83238a1a648a2525f8b52269c85452e38a6242726cecc0d19ae37dc5cb8d9c96f7308472d92791c56283c4d385a917924acc6b58b7b25c61edc774925f0f6a35dc9638c370e3618946a24bc99a66462c9904bab9c9a37dc5d583391b063c7c72d8c0d19ae2ef47038b8123164c8469992b31792363c5c58ca119c248547268f1f1ad637dc19c81391cb6303466b8bbd2286484c7c08d291c4236cc8eb921f06b242725e4cbc9273d2eae5d58f1f1cb644548058b89170a2d8c7268d831bee303466b8bbd1c0e2e046818b5b208247b47098d3119c24c8472a8ca11a663b2c9598b8b1b1d2d8e70a8b631bee303466b8bbd17564a4c78f8e5b2212393478f8e5b23164c845b28b5f181a335c6fb8e0717023e3c8068bbd196a43745d0500d99c22e8c6508c9b181a335c78f8e5b23164c845af900d1c1e385c6c18c21193a389c1f18e351cb213047b68e5b23164c845af8d831bee303466b8bbd0f8a33a48eb8d8f118a2be47718f009edb375405a84591bee2ef47b68c351dfa3dd46ca8a790cc224e46e5510999022f148fc91909a67303466b8df7172e4d3c6999322971730846b5853117153bf66da91091df93db622c8f6c975739346c18f1f1cb644548058b89170a303466b8df71c0e2e045d58b7916ea2ddc5b8918b1c2a3754640932116c62d7c5b292b71cb6462c9908df7171a3cbc6c791d70d4632cc7ac8f46a56f33845d18ca1201a32747c78c9b08b24ada7c7cbbd13261f3c7c78ba71ee940365078f009eb3283c78052c79c5639fc7d285f51aee497a79cd2791e7238d46fb92c71ac63fc2963ce4d0c9a487c7108c0d19ae37dc7038ce1242604747158dc325653c0e79c8e351e0637da974cc0d19ae2e5c6fb8bdf269e34cc991918b264134ce6068cd7172e37dc6988d3325d21dec9639190a35f45448364f9394ba3202606ce2b181a283c7c991af1cb63c7c3268f51170232846068e2b09863d64959900d1c6a3ff41a692f3241a3ffa7fed19117c6303471584c3201a38d41a68ffd1ffe31e46d184d11b824c1489c8b71196d483655b8d8e9f27360c71351af9c9a38ac50791af181a130c7ac92b31bee381c5c091d72316383c7c9920d21224db46708ca11cd20d3471a8d831c4d3e4e726918b1c1e30348c88e2b1eb24acc8068e071ea23e4c90b8ce11bae497a9b6d18b264242549b69322a12340346eb8d6324be424461c52179c9a3d445c08f57181a38ac2618f59201a37dc7038c7d187e485c7fe8ce1069a38d47e451af9c9a46bc7a8864d1e3e396c7568c0d269a363c71584c31eb24acc8068df71c0e303c71a834d1ffa3ffc63c84d124be375c67084f9195a3e746df51afa3222f8c606934d1b1e3d6495992f31d5a38ac261900d181e38d4848834d1b823ffc5e38bcd1b4613448d78b71225d37d63068f7c9d5b30349a68d8f1c563d64959900d170232847ab864d25e63c7c72d8ead2122462c6e04c0d857638aa9a6ce2b098640349a68ab71ffe0d3471a8eaca69b39349a68e2b098646448068e07170232847ab864d17c63c7c72d8d691d5a3ba471a9091120600341a6925f1ffe30346d18ce11bea2dc491a8d831b1a4be26facd691bea360c97c534d970238ac8c8934d098640348ab8e2b1e522eda8abd25f187e3ca47fe534d9b66209c753934d1ead3ca61a68e351d5b35a461c4bb79c56130c8c8900d17023ff47ff8bb71b46) (q (ReplayFast.packedGroup 6 0x397465b4dd59ad6477473e8b5d233633843268cf11baa260c753937d1e3e396a6eacd6b23ba39f48cd8ce10c9a3c7c72d8dd51c9a4df49268ea71b4606d4505812f1e4a3a446b591051e6615ec8818531169a1ed47748d83225540a673e864d16e240a29b2d1dd1cfa466c6708e5b1baa39349be8ea7243e38d41a6936525da3c946fa8b7117be06d491a4df5a4421ad403d8ffea49b2dc45dc924d19023c4c23b8df51d894df66ea82af0c3e2dc49268ec51e263202726ce7d233633843268dd51c4239349be8c80a353301c60291a91b664de48f291a8a6f34de47eb90630f6d4de65778c07180a37dc88892bf20c61eda8f2cdb3180e30148f290630f6d331e62a8f00a22349dc5ae8ba31cfa193478f8e5b2222331c65b51a9a3524de46fb51a9a35244546fb8c07180a2d748f091b3257e418c3db51e1a3c22bbc6818cf0a54748847538bdf10322f045fc8f8b16eb088c8d05379912a2bbc73e8b5d1a5e4de48ef8c05180e418c3db5379a6f2399c5d1828b1772308474f8cf116ea4a8c8fc8d151a7204e48d08e9b228231fc8818d8d2442215475a84c31be144566028c07222a4afc83187b6a22b37dc73e864d1e3e396c88a8aef16ba2e8c8888cc7196d41be06a906f1f09331e6638d5d222634dc7105111977239f43268f1f1cb64454888906f23de46145b99031234146ce6b58aef1cfa34bc5d19277177233c45ba92a3198e47e468a8cb7027245048d98a5d20dd340e5ba8d031cfa2d746978ba324ee2ee46b58cc7196e46cc888906f206234a48c28a5d208e41149a392951706446c68e4cc7a3ba3c4c8138cc696bb46a45ae534b977a3b5273ace7d0c9a3c7c72d8dc581aa371293bce7524ed46ce73a91b323dd39367268e7526954ace7268f1d2566088c70c4ba39cea2e8c7264b83970645ea7aecb811eb933c673a8cf09cfb39d473e51a99cea46a2792cb811e493a9e73a8ea69d8b3b145c18e149c433884726502d9d8a2e0c816502797063b14460902696bb39d45ae8c4319de36cc6f68e7519de36cc6b38f9b1b7a4b24374874f249e19948ac814124d63a9c6728743225241ac3db4ce59cea39f43268e5d196e33c46728f491cad3e6e6d991dd1f362f445e48eb11ace338c3a18d7b22521edc774800d217635946a2932f20d53ac6758800d2616330a5e4cdb3179137b67338d471ac637b46de92c91a2e308474f8141141e30e475387b707c637fc72c8dbd1b9236d46478de518463d248308c851e3937b673a8d631b92399c9bc8db318423a7c61c8dd70f6e0f8c7748e351b9637b4006834d259a44ec683922102823a9c82d8d4b1b56440c7a08df6a0b739d45c08d8d20b639f43268e5d196e37dc6788c2510fa13d49768f411e4a440c57c89a71fe932166428e8c991f2e0422587cf1b963c94647925ea04f1f1470a4dff9bee33c45de939e9d6339d45c18ec51d4e35947ab8dff1d613e6e73a8db31cfa19347cd902726a239d47538d2524de39d47538d471ace310c6bb8f2720ca31ec8708d651b863d5a937d1591c2e49bc6e74f9b9b662f226e1cdff1b893c9e3db8dc31e4d349685d800d1dd24c647ab80d51b8933be73a8b5d23ba39f43268cef1b7a4b246a38d631a4a1d3c927926b1b7a3e6c97e8bbd1bed34967338c2117b63a7c5078e5d1a2e2da465b8d2518861edc9388e751c9a2e0c7628ee9001a0f8c72c87b71a2e4b2473e864d1e3e396c5ed8dbd18fa32446498e1b1e3a3d3c6c682cb1a722d248308f5722d247146018de51856230c6408bbd1a624d6c44985af23023e2c70a914f16be1844877903ea4e3321c9384d259b0631aa677ce7519de39d45c18ec523ba349497a898314463a9c6618d431aca3d5c06a8eb09a8739d45c18ec523ba39f43268e5d196e187c3898e14a5eb2e0473a8b831d8a34945e88d4723ba359c6218ce319e24bd47ae8d431af63d5c7538dff02b23852677ce6719de3ad49108c211d3e071c7538bdb1786316440c91a1195e37da5e1ce7519e1321e6438c8520c92da65e18b689a2f4de468b910317de1214938526ba002440a7cdce7519e133be73a8d631cfa193478f8e5b1b92399c9bc8c211d3e375c61c8dcb0f6e3ba471a800d069a4b34683922117b633bc6a5910319e23d046fb4dab9cea33c2677ce751cfa193472e8cb717862fe43b79103145e33ba758c1591c29330e5e8906ca1c343840064d7b9af618947d287b521c33ba46e190e09a4b34945118b0b1985349673a8b831d8a47746b38bc9204e3a9c692800d1dd2360c8944d259aca3d5c6ff81591c29330e7808e4aa04f39d47268b831d8a2f246b38ce319e237dc6a391dd1cfa193462187431e0644a400387b71dd2003496690bb227635946a58d8d1b2a3d5c8138dd91b263c7c7108cc31cb6349475885af1b563e6c6858cf71f5238526d5cb811b56046493550279af2409c63d9064979339d45c18ec523ba39f43268e5d196e2f246b38ce31bee351c6218f03000e44f46a3800d0f4a3ba46e1915121c239fc6bc86251a8a394a89ed2cd217644ec206933f1dd204cc89e8d571f4a1c6c2988fa297933a9c389861f1c2941b6870800c9eaf39d473e864d1eae41b2935cfa51af63d726a1cd7b1a8649ac72985b89eaf3c7c72d4ca19af649aa73fcfa51cfe35dc6bc906b0bea4382610ce6722b12d766fc8b5ca5b3) (ReplayFast.packedGroup 6 0x3f2470b8c8f07c52ebe5d78e16a20747048818dd71e652f6e5e889a917b64d3c5b48c3d001a3ba47e4906c987b358c9668c3d145e372c70b926a96d326045b4519b9bee39f48cd8ba324ee405c774906ea337466c6708cf11afa3c547258bdf1bf236f46b190010e864a347808f25038e31ac22c89a70f6e38d482c84c11dc63dcc0c08d70a0033ccc66090009bf33a9c6fc8f33198245625efcf151c9635f465b8bdf1e6633048004f159cfa193478f8e5b1afa358c6a38f150f6e1e9483490191d4e37147ab82cb1ca210346e65069a3ba32dc8348e7d0c9a3c7c72d8d7d205232dc0178c431ac6351c62a802f1886358c6a38f7d204e36348d787b71dd231ec743906a98ab42cc62a910319f6282c97f915119021edc54b91ff18f63aba834d0691d4d406601790189e2b310c5ae8f1518f641ac5f88e2f25e6410a5efcbbb1b7a2d745ef81b51f1a112c96c92f3208535f68ee8d7d1d4e41a465b8d651cea3d5a6b2cd631aca0b2c479800d166237a479b8ceb183d41a630f87131d8937e65ae8df90ef61a248214d7d9ac62d746dd8d7d20d21d0c89d87431ac6310c6a3802f22521edc774800d1a9631ec7048cd120d544ee7258f330bc613448948ee91c6a00341a6913b10fa3ffa834cd7d196e41a401791dd1cfa193478f8e5b1fe245bc46087c51d8941a67258f330bc63fc46eb90689afb39f43268f1f1cb635f47258bbd17be358c5ae8dbb1e063c047e48ee9001a4b3489d8d8d09ea3df46a58dd924ae260433e8f251f1a116477e4f7d977a477465b9029036a3df4916860d19023c4c7624d7d805e358c6218d471fe245bc813874322523ba40068c3d20d631ee63d8d7d20c9409e8ee9027196d45be6ad916f20be00bc6218d631eae46bc6c08ee9001a4b3461e8a2f20d63da463d8d7d22e5315662a8f009baf358c15d8dd71f062e447f84f83941e3e0a7f8cd630f6e1e947f84d5b9ab60ac4862800c9bf32f7c5de881915123e2a837cd631bf241ba6e3c567090a371a821cbcf19b6410a5aecb5d235237246788d2f1cfa466c6708dbd1cce39f43268f1f1cb6466c6708df71ad636f45dc8cd71eae23cc6898df31ae631ac0548dd52209399e73391cd1bed34be67891dd1cfa2d746e4919b19c246a46de8d2f196e40a45df8e7d0c9a3c7c72d8c0d1cba451c8a28ea71a3e348c6ca8e21267e2efc60691471a22347c8a29265249a3204931801f20814cfe158933f0f6e38cc1f151cd9cfa193478f8e5b2426335c7108f571aba23cc6898df318d63a7a689cbb91b1a1a8c8a3914524ca344c0948c81239a49a46094e339c663964614939320c1410609c90409d9b39444798df39dd237cc7668903002a307a6e4d1a91bee37245ae8ba3180e30146de8e7d0c9a484c7108ef520c61eda6e4cdf71b922bbc6038c0522224afc83187b69b9337246038c0523be418c3db4dc9a4ee35ac6038c0520de418c3db4dd597be36cc4c18f8b10323a9a837c68115de4afc99f906f1d4d46a65ae8e7d2352466c6708dd519e2372473e8b5d2336338463b8ced1b66260c51182251d4e441470b8bc117be20647c58bf91b6d33b66fb8e7d0c9a31dc78f8e5b1ad6361c5ae919b19c233b473e864d1e3e396c70b8d6b26321edc1f18ee91c661ed47478ee90f6a39f43268f1f1cb635e47d293471c9a43047ab8359198e440a9a3cbb9268e4df47108d751b953a3e8348e8f1b1a39348608f5711e632847d783591eba1c6c6ec8e3b1d4d3a3e5dc934726fa38847478dcaa63339f43268f1f1cb64c6477c8e4d1ead33b66768f5711e64c647748df31d9a240c3da8015253232847ae8c1f1b1a39f43268f1f1cb62d748cd8ce124724a547998c812206302c9324dc99cce37246d98eb524da4a8a6e4ce7d0c9a3c7c72d8dc91cce361c694922125361edc1f18ee91be63b347198e59120600546fb8bb919da3d5c6b488f31992307c9358d8d1fb62e4c7108d9502520ac46148dcb20c20b647a7529ba6323d5c6768df69a5339f43268f1f1cb6399c5e08d291eae35a447993191dd237cc7668903002a307c6c686a3172649ac94d939f184230045a491a09a532f046948f931e9a2dd48a34f9392e63e4a60fcc1f234a4042676ce4d19d936de1118bae98ef31dc5118e9e98ef37dc63b8e5b1cfa193478f4c779b0e39f45ae919b19c234bc63b8d6b1c9a3d5c47993191dd2240c3da90c1253249aa63bcc771cfa19349a38e211b6e35ac158921f07c63ba448187b51bf62ee46c58f2f19164c1c6408d9502722ddc94a915b23f23d746a68e2f0f923e926fdcf5711e632847ae92951902262c6fd9265253248548814c77a44248e673e864d16ba466c67093471c4248e490f8ee90f6a0f8c7198e350f6e31dc6648ca120d23f34747906aa4733d5c676cced177234a479792391e9a32049488d931c4a2fb4335529986b21a8c94c4ef99c2e2ee473e864d268e4df47108dcb05623be4728822324723d5a726cf2f1f25375673e8b5d233633843268cb7177e37547338f1f1cb639346d98eb5244237945ef81b51e122fe45ba4de5981a2fbc6f24e4d9cfa19346ea8f1f1cce2d746788df726cb396c9b28d5d1c992fbe5df937d23422fbc1118f1d24ca2dbc6404f1d9e3a4acc5ee9147228a04e4949537d8252244c8a24dd59baa37da72ec7130c3e3b1265bce7d0c9a))) (q (ReplayFast.packedGroup 4 0x4745d79220988b311465b4ba1a3362e846fb4e5b9cfa193478f8e5b1eae477406a81591d892ebe01481c3175d3d5e7ab8d8719912ee65dc8b5d1a5639f43269213228e38846c68f1f1aba0ac472d8cd71d9a3d5a5d0cb5d177234ac6788ba116ba42540148baf22b12e865d08cda988b2d7473e864d188a3c7c72d4cdb96ba336c5e79159233a40b2603cc07180a39f432692131c424cac83187b6a33737dc8cd8ba319e2405c5ae92f11d4e358c6218d471b762f8c85991051f921edc8ff8c871c1144168828cc11d3d2f8e6de92f11d4e2f8c4d491d1177a4d3c9a58f811f16385c49b8e6d1b8d405e80b90291aca3d5c5ae92f11d4e356c88192f11d4e3c0c26087431ac636ec4d491d1177a38fc76a8d991e4a02d422c91c1038e269c7b951c1a382352c0ec8bbaa207440c3a18d6301ee352c0ec800d1e6e3ba47f685d92679440e8818d9316ba477473e864d1e3e388472d8c810b5e224c6558d0b19ee3ea4762534b9b7626a49a54bbb801a3cdc7f65029a3ba39f43269029196e2eec78f8e5b16ba4bc47538bd120da32dc5ae92f11d4e409c5ed8f56a0db41b43e288c11d8941b67ab906d259a3634517910314164bfc62f8c8111462f148fc506d801a3ba47e4906ca02f2d74577901724fa3ba46d9936a9c2f47049358a0f038e) (q (ReplayFast.packedGroup 2 0x2e8465b919b177237da5d0cba116ba466c6788dbd023a13e45d7926b24423a7c75a92f099e32e848cd8b5d1bee33c46038f56996f466c5ae8cb7188a36f45d78eb51b2e39f43268df719e23c7c9b252f1898633c49788ea7156e49547018ffe9eaf4bc47534c45988a466a65bd19b16ba32dc622919a996f) (ReplayFast.packedGroup 1 0x5ae919b17422ebc74f811d24423ad465b84f924d621546de8a0f09863ffc1a68e351c4e1d0c72d8ea69743)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000040182045000000000040440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000040182045000000000040440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,114,156,158,162,169,175,176,186,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b102,b117,b121]) rfl
