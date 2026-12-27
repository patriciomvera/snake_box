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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 463107498759)) (leaf 140204713140347)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 141303956299993)) (leaf 4489727))) (.fork (.fork (.fork (leaf 4407763) (leaf 127008962797667)) (leaf 52822711)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 70927023824991)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1247918824308831417896466317432)) (leaf 55401045)) (.fork (.fork (leaf 4243837) (leaf 58384737)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4489723) (leaf 4358523)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 130303739076653) (leaf 841863304062557166928214392852)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 56335047)) (leaf 4538821)) (.fork (.fork (leaf 4440533) (leaf 4366867)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 4506029) (leaf 70927023743041)) (leaf 114912455172233)) (.fork (.fork (leaf 443643552467) (leaf 931005867666333557036501762104)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1143923699357457876775989264462)) (leaf 136905372803303)) (.fork (.fork (leaf 100617059377319) (leaf 135804250415303)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 140204444672215)) (leaf 53332689952847)) (.fork (leaf 11545476112387) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 767577834835439091427274178582)) (leaf 70926889525345)) (.fork (.fork (leaf 40132468775) (leaf 822053844696854088489839919116)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 467537224469) (leaf 141303419314385)) (leaf 443509318355)) (.fork (.fork (leaf 53330676293663) (leaf 4571567)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 911196409186092210184164016176)) (leaf 68726792233005)) (.fork (.fork (leaf 469013799703) (leaf 62125695688749)) (leaf 56351433))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 911196409186092210183895384112)) (leaf 127005875314855)) (.fork (leaf 4407711) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 440556167885)) (leaf 51129237069845)) (.fork (.fork (leaf 107211712913411) (leaf 123708011454617)) (leaf 54680061))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 466060649233)) (leaf 4588001)) (.fork (.fork (leaf 57613155) (leaf 585)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 42951385169)) (leaf 464718308107)) (.fork (.fork (leaf 40133852274697) (leaf 120406926254107)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 400822870753) (leaf 4292897)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4243757)) (leaf 4276533)) (.fork (.fork (leaf 4571585) (leaf 42334217674757)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 135805324288227)) (leaf 70926620958785)) (.fork (.fork (leaf 70926889607261) (leaf 110512261243017)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 116008879808643)) (leaf 4309361)) (.fork (.fork (leaf 623) (leaf 4505991)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 55450203) (leaf 134702859460661)) (leaf 4473241)) (.fork (leaf 95117218521101) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 125906229502117)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 140202833862871) (leaf 136904835915945)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 653673446877058986332691415044)) (leaf 425253479199)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 458677773053)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 945862961526514563876414799934)) (leaf 4407731)) (.fork (.fork (leaf 4522423) (leaf 69827109511223)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 66528037642341)) (leaf 56892171)) (.fork (leaf 132506789388457) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 87421577519247)) (leaf 35738356211759)) (.fork (.fork (leaf 136901614280873) (leaf 4424089)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1188499817268455151218130681952)) (leaf 127008023060679)) (.fork (.fork (leaf 51353703) (leaf 132507057823917)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 119311039013063)) (leaf 99517413531813)) (.fork (.fork (leaf 461496689413) (leaf 46173003905)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4325659) (leaf 56154801)) (leaf 85214231765019)) (.fork (leaf 53331750035473) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 38521659407)) (leaf 54532587)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1109271653573455062323789299776)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4243787) (leaf 51133264076869)) (leaf 87421443301511)) (.fork (.fork (leaf 4342091) (leaf 4276581)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 4407683)) (leaf 98)) (.fork (.fork (leaf 464852542219) (leaf 737863646672391243276268879882)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 48453926946) (leaf 123709622460617)) (leaf 4571537)) (.fork (leaf 55073325) (leaf 13745036271623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132506252353743)) (leaf 4506001)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4292989)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 95118829920301)) (leaf 105015105675311)) (.fork (.fork (leaf 4276565) (leaf 118207768879239)) (leaf 8246941245443)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 70926889607277)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 453979579121) (leaf 125908377215173)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 50419701) (leaf 4588003)) (leaf 123709622509769)) (.fork (leaf 70927023825015) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4456911)) (leaf 4391263)) (.fork (.fork (leaf 135805190037703) (leaf 135804116164807)) (leaf 4358451))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 55974555)) (leaf 123705863954577)) (.fork (.fork (leaf 53332690018391) (leaf 1262776220732490710621275799678)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 475188568873)) (leaf 53778831)) (.fork (.fork (leaf 4391295) (leaf 643)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1257824460501553204927940493436)) (leaf 99513654485013)) (.fork (leaf 70927023611969) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 53328528777233)) (leaf 458812007165)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 62126769446957)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4374811)) (leaf 58006419)) (.fork (.fork (leaf 66526426865689) (leaf 119311441666201)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 141304358969585)) (leaf 96217938911367)) (.fork (.fork (leaf 4210971) (leaf 1010224360840251973481320742936)) (leaf 4506063))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4522495)) (leaf 140204578889919)) (.fork (leaf 76425118900227) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 139104933028021)) (leaf 4309265)) (.fork (.fork (leaf 56548065) (leaf 4563499)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 55531042054213)) (leaf 4522491)) (.fork (.fork (leaf 136904298930329) (leaf 52631811)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 123708011454623)) (leaf 48934106603603)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 47380054034)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4440523) (leaf 4374835)) (leaf 4325755)) (.fork (leaf 56908557) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440469)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4506083) (leaf 92919001325703)) (leaf 4505997))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4440541)) (leaf 4260193)) (.fork (.fork (leaf 134706081079523) (leaf 4292941)) (leaf 57730333745161)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4972590)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 53330676293661) (leaf 88521357615247)) (leaf 51533949))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 139103322218709)) (leaf 1188499817268446144018875940960)) (.fork (leaf 437334549187) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54628696190)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4424177) (leaf 85221748859011)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4473305)) (leaf 120407194820635)) (.fork (.fork (leaf 122609976598687) (leaf 33538661785629)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4456935)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 55528894341157) (leaf 99509896421429)) (leaf 4538755))) (.fork (.fork (.fork (leaf 43756789853) (leaf 5218508)) (leaf 990414901474535384244131266576)) (.fork (leaf 655) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 950815326183454880137596502112)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 49108821) (leaf 4538831)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 478275953455)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4325729) (leaf 1105924)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 460154348287)) (leaf 135804250415255)) (.fork (.fork (leaf 113811198697607) (leaf 53331750412305)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 123710025179345)) (leaf 101717107974313)) (.fork (leaf 62127843385361) (leaf 4260175))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 47782756376)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4276601) (leaf 990414902064898750246649167888)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4563499) (leaf 26)) (leaf 4210999)) (.fork (.fork (leaf 29138736029701) (leaf 95115071037483)) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 56695539)) (leaf 124808194449539)) (.fork (.fork (leaf 127008828317795) (leaf 58384705)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4374827) (leaf 14844950634499)) (leaf 4358453)) (.fork (leaf 4424105) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 792339658304644129070137147424)) (leaf 4555201)) (.fork (.fork (leaf 122) (leaf 4440571)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 137997233135739)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 58384725) (leaf 52480950366)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 226)) (leaf 4522421)) (.fork (.fork (leaf 51407077454) (leaf 4342101)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 50064736314)) (leaf 469282267927)) (.fork (.fork (leaf 96210556149775) (leaf 4473257)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 113810124955783)) (leaf 100615985488007)) (.fork (.fork (leaf 4587973) (leaf 140204578889967)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 16084238292916330507)) (leaf 4342049)) (.fork (.fork (leaf 58022805) (leaf 7129)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 136905775440055)) (leaf 645)) (.fork (.fork (leaf 4334095) (leaf 119311441272983)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 76424849481731)) (leaf 1030033819615609697566438064160)) (.fork (leaf 53332287348809) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 84122371432583)) (leaf 48933703852101)) (.fork (.fork (leaf 4407791) (leaf 469148033815)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4555263) (leaf 141303956250849)) (leaf 53331750412361)) (.fork (.fork (leaf 57105189) (leaf 141303419248833)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 131404458745903)) (leaf 139100905971885)) (.fork (.fork (leaf 141304224751841) (leaf 68726792429613)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 57285435) (leaf 131403384938543)) (leaf 105015105904687)) (.fork (leaf 141303956250817) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 66528440148023)) (leaf 69826572574767)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 577)) (leaf 4301323))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 881482221023039860632889884708)) (leaf 4260177)) (.fork (.fork (leaf 53332555767837) (leaf 138003542139035)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 53614971)) (leaf 54876693)) (.fork (.fork (leaf 68725718556701) (leaf 29139004465157)) (leaf 55024167))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 123705863954585)) (leaf 841863303177095435342177665044)) (.fork (leaf 101716972740661) (leaf 437737251523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(monoC true 5 5 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 51272843340)) (leaf 6425)) (.fork (.fork (leaf 49796268086) (leaf 767577834835439091427274276902)) (leaf 671))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 100617327796375)) (leaf 57730333810761)) (.fork (.fork (leaf 50601672770) (leaf 713101823203226734181224775704)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 134702322327605)) (leaf 132507192074449)) (.fork (.fork (leaf 92918464454791) (leaf 35736342732825)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 42145980485) (leaf 40266702889)) (leaf 140200686117039)) (.fork (leaf 4489693) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 96210421866511)) (leaf 397601252055)) (.fork (.fork (leaf 4227361) (leaf 4571575)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 42817151055) (leaf 39058595863)) (leaf 4292939)) (.fork (.fork (leaf 53823291506) (leaf 871577492225609516479219892256)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66527500738633)) (leaf 569)) (.fork (.fork (leaf 647) (leaf 22541666164741)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 55630449)) (leaf 64328209031237)) (.fork (leaf 458543538941) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(limitC h false)⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 141304224751857)) (leaf 141302345244833)) (.fork (.fork (leaf 44964896879) (leaf 673482905652448238364382052364)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 4571533) (leaf 53331750363153)) (leaf 4407783)) (.fork (.fork (leaf 57729796874249) (leaf 4260113)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 48933703852041)) (leaf 4301323)) (.fork (.fork (leaf 42686259806) (leaf 113810124972175)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4456857) (leaf 45099130993)) (leaf 136905372803301)) (.fork (leaf 1188499817268455153417153937504) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4505987)) (leaf 72019286728707)) (.fork (.fork (leaf 54663675) (leaf 48319692832)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1049828770395719859609753681960)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 120406926319643) (leaf 4407779)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4424137)) (leaf 4440531)) (.fork (.fork (leaf 64328477483107) (leaf 137997098901595)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1218209169838954549289179250796)) (leaf 4260105)) (.fork (leaf 935920755438411884356153589818) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 58384657)) (leaf 4325725)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 43435608825863)) (leaf 56138415))) (.fork (.fork (.fork (leaf 452503003883) (leaf 1158785629216065251710269030484)) (leaf 4588031)) (.fork (.fork (leaf 95115071037453) (leaf 633)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 50467438656)) (leaf 434515632827)) (.fork (.fork (leaf 4571573) (leaf 69825364418639)) (leaf 57269049))) (.fork (.fork (.fork (leaf 51809779796) (leaf 55237185)) (leaf 4342043)) (.fork (leaf 128108608643271) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 62127843418185)) (leaf 35737953558581)) (.fork (.fork (leaf 55614063) (leaf 1124114240803434059977488121926)) (leaf 4227357))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 43891023967)) (leaf 136904298930377)) (.fork (.fork (leaf 96214716899371) (leaf 85218258296859)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4465183)) (leaf 57645927)) (.fork (.fork (leaf 4473239) (leaf 140202699514015)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4522453)) (leaf 47601309)) (.fork (leaf 70926621089897) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 822053845287203942044074016780)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 136905372803241) (leaf 16084304263614980227)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4522393)) (leaf 4587989)) (.fork (.fork (leaf 35737416622125) (leaf 1129071441495734758279226654792)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 70926084087873)) (leaf 4407759)) (.fork (.fork (leaf 4473321) (leaf 106115557138605)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 70926621089889)) (leaf 135804116164759)) (.fork (leaf 128107132035209) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4440499)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4407755)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4292893) (leaf 451026428647)) (leaf 4358525)) (.fork (.fork (leaf 4374813) (leaf 47832447000599)) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 68725987057749)) (leaf 128104447402121)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 125909316690019)) (leaf 172))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 107212249784323)) (leaf 49930502200)) (.fork (leaf 4227429) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 24740957921293)) (leaf 48934106505241)) (.fork (.fork (leaf 4227337) (leaf 53328528744465)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 47961801) (leaf 53385567)) (leaf 123710025179297)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4489631)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 432904823479)) (leaf 141304358772929)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 53332287234073)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 52642485)) (leaf 62128917192777)) (.fork (leaf 4227405) (leaf 405521064685))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 55810695)) (leaf 123709622493385)) (.fork (.fork (leaf 67626206978075) (leaf 827006209981051255601953849414)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4276597) (leaf 51132727140421)) (leaf 46843117578)) (.fork (.fork (leaf 439213826761) (leaf 53975463)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 43433863553039)) (leaf 4587977)) (.fork (.fork (leaf 106113677861009) (leaf 4506057)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 140202833862863)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4211023) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 901291679798411096616602468428)) (leaf 4424149)) (.fork (.fork (leaf 139105067245789) (leaf 127005338443943)) (leaf 4260129))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 48934106603545)) (leaf 35737953542169)) (.fork (.fork (leaf 69823216672815) (leaf 54499815)) (leaf 399212061403)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 679)) (leaf 127008023044231)) (.fork (.fork (leaf 44535388905489) (leaf 4268551)) (leaf 55827081))) (.fork (.fork (.fork (leaf 54352341) (leaf 1143928535577249675704961974350)) (leaf 111610833232003)) (.fork (leaf 100617059360903) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 132506252353681)) (leaf 51138609226)) (.fork (.fork (leaf 130303739125805) (leaf 1247920940039705221737177874552)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4227409) (leaf 139105067032699)) (leaf 436126442177)) (.fork (.fork (leaf 4325697) (leaf 140204577906811)) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4211043)) (leaf 134702322458677)) (.fork (.fork (leaf 137997233119323) (leaf 141304224768237)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4342099) (leaf 4538849)) (leaf 96218475782191)) (.fork (leaf 130) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC false 10 20 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4342033)) (leaf 4243835)) (.fork (.fork (leaf 58384741) (leaf 72019286745091)) (leaf 4210991))) (.fork (.fork (.fork (leaf 4391291) (leaf 54712833)) (leaf 35736342749201)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 18143619751945)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 58384719)) (leaf 24740152582149)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 72018481422339)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4374829) (leaf 124807791796355)) (leaf 122608365592731)) (.fork (.fork (leaf 4588027) (leaf 4555257)) (leaf 51714195))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 5014111)) (leaf 52883652708)) (.fork (.fork (leaf 69827243728991) (leaf 53332287348821)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 85214097530899)) (leaf 439079592649)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 127005338427527)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62127843434569)) (leaf 457066963705)) (.fork (.fork (leaf 58203051) (leaf 66528037642313)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4489633)) (leaf 134705544077493)) (.fork (leaf 96218744217647) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 26 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1178595087880760525202285363292)) (leaf 85214231748619)) (.fork (.fork (leaf 138003407790235) (leaf 141303419347177)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1025081454921766890906921844766)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4276569)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 467671458581)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4473303)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 57072417)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 29140078338053)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4571571)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1109252612881106658073752371264)) (leaf 114908697059469)) (.fork (.fork (leaf 22541129293829) (leaf 4227381)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 66524816023605)) (leaf 46732801122309)) (.fork (.fork (leaf 4473267) (leaf 464584073995)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4489713)) (leaf 250)) (.fork (leaf 583) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4227453)) (leaf 138003407855771)) (.fork (.fork (leaf 4391269) (leaf 625)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 601) (leaf 100615985504407)) (leaf 128106595147973)) (.fork (.fork (leaf 411561599739) (leaf 437468783299)) (leaf 950815326183454877938036244544)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 452637237995)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 53025075)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53332690001999)) (leaf 461765157637)) (.fork (leaf 631) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 141304358985967)) (leaf 68727329169461)) (.fork (.fork (leaf 53565813) (leaf 457335431929)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 455724622579) (leaf 861672761804897222335639683100)) (leaf 4325661)) (.fork (.fork (leaf 127007083520135) (leaf 106115288703129)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 118210990497927)) (leaf 68725718556749)) (.fork (.fork (leaf 70925010313297) (leaf 57629541)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 53286355050)) (leaf 1109271653573455062324326301760)) (.fork (leaf 119307280507029) (leaf 48990863402))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 57252663)) (leaf 4440461)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 461630923525)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 931005867666333557035696324664)) (leaf 53554823278)) (.fork (.fork (leaf 68727060930605) (leaf 56515293)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 62129722662957)) (leaf 58186665)) (.fork (.fork (leaf 106115691372719) (leaf 69823216607263)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 44531361898505)) (leaf 114912858284231)) (.fork (leaf 105015642808479) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 99513654517813)) (leaf 114912858284177)) (.fork (.fork (leaf 4489697) (leaf 64328745918563)) (leaf 4268551))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4473337)) (leaf 454248047345)) (.fork (.fork (leaf 4506093) (leaf 55531042086981)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4342045)) (leaf 4227413)) (.fork (.fork (leaf 99515801968661) (leaf 132506252353737)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4211019)) (leaf 452368769771)) (.fork (leaf 141303419248849) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4260217)) (leaf 101716973494325)) (.fork (.fork (leaf 95111044505613) (leaf 51675545682)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4555259)) (leaf 66526426865737)) (.fork (.fork (leaf 140204578660475) (leaf 4292877)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 124808731320451)) (leaf 4571527)) (.fork (.fork (leaf 42334217707533) (leaf 4440501)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 85222151577731)) (leaf 4358529)) (.fork (leaf 52212482138) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 403910255337)) (leaf 635)) (.fork (.fork (leaf 118208171532423) (leaf 70927023808609)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 414648984323) (leaf 101717107974297)) (leaf 53332555767885)) (.fork (.fork (leaf 4489725) (leaf 70926889590881)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4571565)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 132506789404841) (leaf 66524279119897)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 61027123585067)) (leaf 4596271)) (.fork (leaf 85214097530891) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4334095)) (leaf 101716973658265)) (.fork (.fork (leaf 70926889525313) (leaf 4292891)) (leaf 4473301))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128107668971721)) (leaf 4440573)) (.fork (.fork (leaf 141304358969569) (leaf 51129505521691)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 136905775325399)) (leaf 54303183)) (.fork (.fork (leaf 4227437) (leaf 26940249612297)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1163730740281207899548793618518)) (leaf 96214716899343)) (.fork (leaf 18143888236565) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 472235418401)) (leaf 80814775779332)) (.fork (.fork (leaf 4374801) (leaf 52271319)) (leaf 58384669))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 990405230067978467210733617168)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4432411) (leaf 56924943)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 13745036271621)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4530727) (leaf 4374849)) (leaf 58384727))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 119311307448473)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 55417431)) (leaf 105015105871919)) (.fork (.fork (leaf 4538769) (leaf 53221707)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 92919001391241)) (leaf 45501833335)) (.fork (.fork (leaf 14844279480323) (leaf 1228113899115955198962762645616)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4407687)) (leaf 66526426767385)) (.fork (.fork (leaf 4358513) (leaf 12644987756547)) (leaf 4243739))) (.fork (.fork (.fork (leaf 435992208065) (leaf 109411541508227)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727597867061) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 132506789404873)) (leaf 4538783)) (.fork (.fork (leaf 88521357598865) (leaf 69826975031351)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 53598585) (leaf 52451565)) (leaf 45631544647683)) (.fork (.fork (leaf 128106594902153) (leaf 980510172086854270676569718796)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 455858856691)) (leaf 4497955)) (.fork (.fork (leaf 136905641205941) (leaf 4465183)) (leaf 47415999))) (.fork (.fork (.fork (leaf 4407775) (leaf 66524279136309)) (leaf 55056939)) (.fork (leaf 53959077) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC false 3 6 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 119311039013061)) (leaf 139105067245805)) (.fork (.fork (leaf 44535523156041) (leaf 53331750395921)) (leaf 53582199))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 7147429601283)) (leaf 639)) (.fork (.fork (leaf 45636067449) (leaf 1188490447982663666200514658400)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4292961)) (leaf 50796579)) (.fork (.fork (leaf 4489679) (leaf 58039191)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 443375084243)) (leaf 653)) (.fork (leaf 4473335) (leaf 18143619719177))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 54893079)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 58384665) (leaf 55040553)) (leaf 55433817))) (.fork (.fork (.fork (leaf 54696447) (leaf 841863304062557166928214507588)) (leaf 110512261111943)) (.fork (.fork (leaf 47111585806) (leaf 4506065)) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 29139004497941)) (leaf 98416693764227)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 130304812884013)) (leaf 5021748))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 46574649350)) (leaf 911196409186092209084383756336)) (.fork (leaf 58384761) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 13 4 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4456929)) (leaf 55530505150469)) (.fork (.fork (leaf 4571561) (leaf 4358445)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 50198970428) (leaf 72019286777859)) (leaf 57088803)) (.fork (.fork (leaf 44) (leaf 135805726941411)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4243797)) (leaf 615)) (.fork (.fork (leaf 47834058006599) (leaf 4587987)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4325757) (leaf 802244385921482852506127581188)) (leaf 141304224555201)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 58384767)) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 54319569)) (leaf 455456154355)) (.fork (.fork (leaf 53017886822) (leaf 96211495673871)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4538837) (leaf 132506789388489)) (leaf 4530727)) (.fork (.fork (leaf 4235779) (leaf 53332287348761)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4571553)) (leaf 70926620696633)) (.fork (.fork (leaf 141304358985951) (leaf 43433863536647)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4489645)) (leaf 653673446877058986333161201670)) (.fork (leaf 140204578824383) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 53188935)) (leaf 136905372803273)) (.fork (.fork (leaf 57056031) (leaf 141304224686305)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 136904298930391)) (leaf 136905775440087)) (.fork (.fork (leaf 131403384741935) (leaf 99517815234611)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 48933972287513)) (leaf 5014110)) (.fork (.fork (leaf 4227457) (leaf 1208304440598833875863278780520)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4407727) (leaf 66526963769429)) (leaf 66526426882133)) (.fork (leaf 123709622509721) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 827006209981051255601953849358)) (leaf 56531679)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 99509359386645)) (leaf 49682331))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 48722395174)) (leaf 58384685)) (.fork (.fork (leaf 99509359501333) (leaf 109410601984131)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4555249)) (leaf 132505178546321)) (.fork (.fork (leaf 575) (leaf 4309347)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4571523) (leaf 67626072694811)) (leaf 95115071070253)) (.fork (leaf 83022322917507) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4440549)) (leaf 51132727140365)) (.fork (.fork (leaf 55531042021381) (leaf 1178586625400023222798062420060)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 52828443) (leaf 42280214599)) (leaf 56171187)) (.fork (.fork (leaf 51132995575877) (leaf 66528305913909)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 69825498701903)) (leaf 122606352326811)) (.fork (.fork (leaf 53205321) (leaf 4260209)) (leaf 4260225))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4374837)) (leaf 4358463)) (.fork (leaf 110511187435657) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4260121)) (leaf 4342093)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 649)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 762606125262424593148619816980)) (leaf 4440557)) (.fork (.fork (leaf 641) (leaf 657)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 53689057392)) (leaf 99509627953173)) (.fork (.fork (leaf 53795217) (leaf 53332555702301)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1084509830141125496230477217846)) (leaf 42336097181701)) (.fork (leaf 136901614297269) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4587991)) (leaf 473846227747)) (.fork (.fork (leaf 4489613) (leaf 2163392811492445440261135065858036871672676356)) (leaf 5218380))) (.fork (.fork (.fork (leaf 54139323) (leaf 127004935774343)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 56187573) (leaf 140200551833759)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 119307817394313)) (leaf 141304358985975)) (.fork (.fork (leaf 70927023349823) (leaf 443777786579)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 56367819) (leaf 35738356146207)) (leaf 55958169)) (.fork (leaf 931005867408065628105368862776) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 59930430972003)) (leaf 4227373)) (.fork (.fork (leaf 123709085573265) (leaf 46734412161093)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4227393) (leaf 58384753)) (leaf 629)) (.fork (.fork (leaf 464449839883) (leaf 4456849)) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4489709)) (leaf 70926889607285)) (.fork (.fork (leaf 48051224604) (leaf 836910939368709853920291733522)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 450892194535) (leaf 87421577420827)) (leaf 599)) (.fork (leaf 4497955) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 95119232573485)) (leaf 593)) (.fork (.fork (leaf 4292987) (leaf 454113813233)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4391293)) (leaf 123710025179351)) (.fork (.fork (leaf 4522451) (leaf 4538845)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 128108474425541)) (leaf 35736342732817)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 5021876)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4588005) (leaf 4276489)) (leaf 66527500640329)) (.fork (leaf 118208171548823) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 1242968575345848894931856703606)) (leaf 437603017411)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 15971647750865510403)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129856716879)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4211071) (leaf 136904835899561)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 96210421899279)) (leaf 40134925950981)) (.fork (.fork (leaf 457201197817) (leaf 53762445)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 50976825) (leaf 127007486189767)) (leaf 131407143362735)) (.fork (leaf 16079734143533146123) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 141303419363537)) (leaf 665)) (.fork (.fork (leaf 18143082831881) (leaf 53332287299657)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 673) (leaf 140200686117023)) (leaf 69827243532351)) (.fork (.fork (leaf 4407767) (leaf 4309321)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 85218258280459)) (leaf 53331750395977)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4366867)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904835670185)) (leaf 70927023743073)) (.fork (leaf 4538777) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 51132995575837)) (leaf 4424161)) (.fork (.fork (leaf 7194383321030331514884) (leaf 56875785)) (leaf 4407803))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 1148880900271092483464258715728)) (leaf 51944013910)) (.fork (.fork (leaf 4456905) (leaf 4489665)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 123709622395033)) (leaf 58384717)) (.fork (.fork (leaf 140203907735727) (leaf 54843921)) (leaf 4325717))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4243741)) (leaf 4555235)) (.fork (leaf 46734143692805) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 41743278143)) (leaf 4432411)) (.fork (.fork (leaf 134702591025205) (leaf 48338679)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4506095) (leaf 53332555735117)) (leaf 87420906365063)) (.fork (.fork (leaf 53008689) (leaf 57432909)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 394513867473) (leaf 53328528793617)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 105014032031895) (leaf 141304358904033)) (leaf 4506089))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 35736342749209)) (leaf 4407799)) (.fork (leaf 1228113899115946189564484649072) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 43354087511)) (leaf 80823433846787)) (.fork (.fork (leaf 123709622493337) (leaf 139104664461493)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4506097) (leaf 140203773255855)) (leaf 4260161)) (.fork (.fork (leaf 4588017) (leaf 473711993635)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 1084492905179650891422031331382)) (leaf 132507192058031)) (.fork (.fork (leaf 57662313) (leaf 140203907735783)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 53926305) (leaf 438945358537)) (leaf 4456953)) (.fork (leaf 473577759523) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 7 15 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1010224359954776731096469012504)) (leaf 69827243729007)) (.fork (.fork (leaf 96210421899303) (leaf 58219437)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4522401) (leaf 140204578824415)) (leaf 140202833862815)) (.fork (.fork (leaf 113809185431687) (leaf 123709085573321)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 96216999387271)) (leaf 54494462076)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4555261)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 4587983) (leaf 62127843434573)) (leaf 53942691)) (.fork (leaf 58399683) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4211027)) (leaf 4309317)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1049843277800703140339202981928)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 119311441764563)) (leaf 53330676293649)) (.fork (.fork (leaf 58384693) (leaf 50042823)) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4292929)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4243795) (leaf 1158785629363652716749034913876)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4424185) (leaf 79724190736521)) (leaf 53332287332425)) (.fork (leaf 4555177) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35866818b271a09357e68182d9060d35766818863060d356e68182f31a0935662718d029aaf03b46814d5595ca340a6a9c7511a0535461bc8d029a9f23ec6814d4d8e6616dc3068841056226c40c6894913d6352e26180889a27344c0ad4d4991b60c526a3cd05123610ac4b5871b1a8b00546a1c3f70b2133e667c862106a934be4568d0317f62fdc6834d2d87b631346258c471a5a2184574863b172634743b88d2f0ab934fe68d85bf159e035431d8b1319fd35064e9874f0ba234dc32184cd1a8233e46568d35071613841aa83e90c42141c16f81631a7d35061a2843706a934fe2c282469a6f268c6568d369a7b0b5442f8c9b193e26aa69dc2a1048d34e64d18d37944a091a69accf5168a309461182c3038e1e8c67d4d33979a34cc5e38d2d05ed34ce6348ae89a6333c44ce8b39179e2f34036846b13f61574574889d089e34be50d848c9a5b0f6c430863b162631ac14b8d249a57228446b4d298d1a190c266843706a9349e53286d305f534965498d2517122e2c4fd855d01321402692ccf1133a045c44e809913f62e3c2ae4d239a36348c2df8acf0c7603546844d239a3616fc06a8bc505ed348639c8d1b84a6347e48e82971526347468f8b8b171e346a68fcd1f063e209c48e8399052e2ba404c8c490ab9347e08b8501133a33c45c489fb188631142ae8ae90dfe0e644134d1d971a2e4468dcb3919e227ec68cc89d1339345e1a284370999345667c824d019a25244d8884116662b8c2e88d1508ce1a8428b87af10ba054c18a8cad048e0d5431082df1956058c22185851145345667c84e107d234340b182df0c420d52689c4c907b604dc4238b3d0cc203cc53d810d130934464e9874f0ba2342c32184cd086e0d52685c9a30d1a28944518d0a9a1f12342ae4d0d834a141c38385851a17110c65482469a1333fc6358b130aba0a5c04c4d07853201ba682ca8f1a01340e37d8d019086129a67fcc6905ee2f0c5744cfd897e308442c4cfb897e332c42c4cf9957633de51f8cf5968a0efa679c0e514d6256c20a8b6899e31e4c32d4cef878e178a676c93f0bc533ae2d485e299d307242f14ce7948a178a672c6b50bc5338e16385e299c3214c2f14cdf896e178a66ec6270bc5336e11e85e299b310ec2f14cd78082178a66acafd0bc5334e3af85e299a309fc2f14ccf8bc60c2c1024ccd8bc625f41024ccb8bc610041024cc98ffe1bb2663c0670dd9331659886ec998718b44424cc18492221265fc047110932f6583888499771d9c4424cb9871a221265bc911110932d618c88849967223c4424cb182122212657c7d7110932b644282f909e132ae4428aed09e132a6442890109e1329e2f1822301fd32962f1841301fd328e2f1801b01fd32862f18b6501fd327e442888b07f9327644284f907f9326e442810507f93266442898307f9325e55686ec992b10e43764c938dda00fc1834c918dda2bec1834c8f8dda1d741834c8d8dda0e041834c8b8dda24241834c898dda09f41834c878dda203c1834c858dda02041834c838b0603fa640c1a301fd31fe34580fe98fb0a7c07f4c7b906203fa63cc49701fd31de05080fe98eb2a6407f4c738e0a03fa638c0ff15c225e2637c0ff06ea25e2636c0ff0ab225e2635c0ff13ee25e2634c0ff0ca625e2633c0ff11220ff2632c0ff09f60ff2631c0ff02160ff2630c0ff13160ff262fc3fd0b7a03fa62ec3fd03ba03fa62dc3fd14b203fa62cc3fd0d8a03fa62bc11507f931564cd83fc98a72d9c1fe4c518f8a0ff2627c3e707f931361fe89ed0001312e1fe8261000131261fe845f0001311e1fe8063000131161fe87810001310e1fe83a9000131062978204987f05241024c3d8486081261dc43f040930e65808204986f1d8c1024c3587120812619c087040930c61888204985f22241024c2d89ee0812615c20516fa178a614c2050fba178a613c3f50409309610282fd0bc5308e1028af50bc5308610289050bc5307e2508306983b02b41834c1b954a0c1a60cc717060d305e1998306982b22cc1834c138baa13c2608c1ef09e1303e53984f0981b1b842784c0b85ea13c2604c87709e1301e27886591109301613684f0980708140b38978980308144f3897897ff0814323897897fb081412e897897f72d641834bf9835a0c1a5fbca29060d2fd6349830697e72a841834bf18e1e0c1a5f7c32d060d2fb618380830dd92fae378830697d30c1c18686ec97cf0c1c2f386ec97cb0c1c10586ec97c70c1c5bc86ec97c30c1c07a86ec97bf039c4bc4bdd8fee25e25edc46112f12f66595897897af1e144bc4bd5875625e25e9c979015603fa5e8c71512f12f3e4bc88af01fd2f364bc812901fd2f2e4bc860901fd2f264bc842301fd2f1e4bc8b4d01fd2f164bc83cb01fd2f0e4bc894301fd2f064bc85b101fd2efe4bc855b00012ef64bc817300012eee4bc89f900012ee64bc865700012ede18383910dd92ed60c98306976728441834bb18cfa0c1a5d7c28b060d2eb640e83069757120c1834ba9800202444bc4ba780021bdc4bc4ba580020c6c4bc4ba3953600025d0c70900012e7e0128000973b1e940004b9b878200025ccc93b00012e5e00089c507f92e56000862307f92e4e000890707f92e460008a0307f92e3e000866d07f92e36000847507f92e2e000807f07f92e260008a8307f9) (q (ReplayFast.packedGroup 6 0x3c4e5fd8b9d173235745f58f13140e37dc52084570d113c560db80cd129222e438e85930f5e0634167808915122bcc7524f1397f62f1c5ce8b991aba2e2c5f58477140e0d1c52089f308ae1ff43444f119c3e0d52787c86b11ad3c3608d88d69d733ae41aa4f0b8b26145a784c8cf113227646804ea59b4237644a38ea49e0f23344034f058f5e3b2a781ce6b1a3e343c43c4f0185d62b7277fc7ef10653bf626686429cc7398c53d4efb9b8e272277cc8cd0c7d343e6cf8d0e9def38dc3f04ea399f21b3c7514ef595b60dbc5964ef3883e0cba681cdeb1a05380670081429a0b2b8c5994d038912208468181691a093bc65b58eef864a3bb60d28ead9d5a33e416f4eeb97f637b40dc888d1dd335ec32e4ee786de0992772c6a102a6145c771c7af10b93b8626483db06823afe75f86a69dbf008c0224edd819a25244d8884116662b8c1f487cb09c2011423386a11466145c0c68ecf8f5e3b3a76dc7af1db3119c76bc6a10a2d3b5602c8ed39d121d22768c9490ba226c43a7884108ce2ccc3508a3311f2145c0c689610f5e0114767c2cf08ba0222766cd3912c20112765c2cf01113b2621b8cf701913b1e53488e69d8b283c4468d9f1b760c0a761c5cb0f153b0657f8db10ec13afe039898502f6224c2ed84e49d7b13940bd80729d77107c0d34eb9999a12fc68bc9d319ea345c3214eb78d5e39ba633cc67193e32941064dab9b5636bc64a4eb5824229ba759cd4304e53ac642380f30cc22cf2757c8a30ba13ab60b189d29d57069c754c41f07d53a9e23e831316fd3a960468b2d1d1f3a3c40b4ea38c86274a750ccab062a07c4317881b1cdd3a7e74c85f313093a7609084429d37383c2824e998dca348657782750f3212ac6904e97967227ea74ac4c31d2726c44a44e918b96081a721ce511c853a3e466836e9c87276468088991bde325c11b89c716de36647214e8d9c6e1f3a745c46d11193a261fb89e29d0f151c0af4e8580b2324c0fa4e839b3e0802740ccad048d39fe1598e7d930a0854449896c9cdf39bc5c489fb0a02348c2908847167a19840798a7b021a261273dcc2908f139de3a785d1134620cc3f78ad316be14a473b88591c32387c358868d097e141c66683e909c20e2a73cc9a117ce0c8a73bcccb199e12fc1c58cf509c20d141f484370a0e1334321868c9ceb368465583eb0f9e0dac56d88f10c4a365c62c8c5d192939ce02c88d698a3178462883029ce32fec6aa8ad704c539be678899d022e348c2908847167a19840798a7b021a2612736ce2715d139ae56785bf0a4239a64238985167a04343308a7b01e5399e621855c9ccb18ec43082f69cc704344c24e319c622e12730cd9f1b7607541814e5f9ca2278a72ec40502f227f272dce0f144e1b7458d4d0f9b8225d268ecb931a1e3472726cdef02c2393272cc6af12e9395e4ec8d009cab311c6258d249ca7148c2e581be9ca30fdc5c24e4f911a36f4726c1b912c5392e6e3848f1052223436f8587008939264e48dcf0191391e0af85470cbd391620f84ac9c87258c2d28c949c8318dc6804e3f94d2101271ec5cb0be138ee44c8d009c730dbc71bc8cd048138d607d8241119a177a719c7491c630fdc00a4e2f8812151c0054e2d970a33fe1fb8b6e9a5b34b467f4e2b8092206c2238315188e312c69281f1052e34fc2908847167a19840798a7b021a2612714cacf0c75389e58982969a4307c44dd81df1a41389625f835519ea388e1a284369c43386442c4e1f85860d1421b84cd0c86274a70ec5290d6212fa70dc24d019a25244d8884116662b8c2e8868d1a6e141c1f484e108ce1a8428b87af10ba054c18a4e19968a1e8a67accf5038d33de67b80c09a37035468d4d1f93be347a70bc793146d340615a8d009c2b02e45584e138e420cea708c8bd0a35383e09789b49c1b185411a4e0b885e00da704cb570f69381e1ec894c9c0b16ec0ec4e0394ae1b02700c2d510bd37fe26280d29bfb2b2439a4dfb86ae23826fcc53b02a937de225804c9beb2c343b54df38726245a6f8c577032937be509867e9bdb0a4440f4deb890e02526f4c1131329379e2fb82209bcb103c00b4de396c21efa6f0c3e312a9377e53286d29bbb0b9c4384ddb89aa037a6ecc5c31a09375e0f18d049bab297c6824dd38d9634126e8c2db1a09373e4348d049b9b1e4c33a4dcb8f260a0a6e4c79308f5371e68284a50dd9325e64b8d049b8b18446824dc3846234126e0c42b1a0936fe0198d049b7b2d4c6824dbb8f6234126dcc3d71a0936de4a58d049b6b16e46824db3863a34126d8cd05112a340a6d7cd0509fa340a6d6cd05021e340a6d5cd051322340a6d4cd05043e340a6d3cd050816340a6d2cd050f7a340a6d1cd0507c2340a6d0cd0510a21bb26cfcd0509621bb26cec793011d366e3798d049b331e4c5ad4d978f26153c1fe4d958fd2340a6c9c4531a05364602a8d029b1f2c5c6814d8d8ee6340a6c5c39b1a0536266818039060d2fee5fd8d029b0f340c3db83069b0b2b2c6814d8391c6340a6c0c53d1a0535fe0ab8d029afb276c6814d7b889a340a6bccd050f82340a6bbcd0507ca340a6bac9571a0535ce68185c91a0935c66818a671a0935be68186d51a0935b668188731a0935ae68284d71a0535a668180e11a09359e6818ad91a09359668187431a09358e68183671a09) (ReplayFast.packedGroup 6 0x11ba78fc3551d2b274c79fc4371df93c4e232811a9e6313747488a7e9dbf333425f835513a61ac43f78f2f8a523c965af8ad29dcb119c7724f098fde274a5ccc22f1366183c47583630e7e37745cd8b991aba3c247928f2f1dbe27646808f311132381456b886f11ba291c7898bed183a306477a85d11e7e3a8c46b8eed049a19ec5e38b8d1d720e2c74a8ddb171218bc0f88eed10362f1c75c838b17f63a7c7378eb71cd63c7c7818289188e347c1fc87e110f20dac56d8b750a563cec383844313a60d543218e1f099a168c57c8ca91e713a5618a8c47189a32ac72a8ae903e2110c14b8ee11cde1c1c589881b0f96150c024804510f223bc79d8e9501113cfe346850707d22f1c47583630e7e376c5c48d3703e20c5474f8c6d0c5e12041c5881b1e52138478f8e6b1666119c5198d1f15c6063443c87cb04be011279ec94909853cee1f487cb09c20114233825f1466063279cc355086e0d1467a84bf1b8e32bc6ea89c91c2a3cd60d58e8a9deb2f1c475873f03e23a7c636848107163cae6828f289e47360c3cd4ef99a6e387c1aa4f29849a19ec7708b8d1e5218bc223881b1a9a3be2794c315188e313472a8e6f15d20a5c40d8b130092150c6a688789df339ac768cd1f10f13b7e798886f1de23bb477789d91a02226446e80cd129226c47978d5d17322e6c307822f1e123c945e389b30e7e3cc47898e0515ae2fb460e8c191dbe3b4475c8d0a9dbf0e2c76e82f10a0e1c1c134868d08863a8c6d088d713a60d5432184cd086e0d1467a84bf1baa3b7c3d782cf0112251c77c8f2908ba0a14791818c9df3011401184e108ce1a8451988b9031a0a1454486dd00ea02347398ef9102d3c8e2c988b89dbf3bc477782f104d206dc28b871d0d420a142338f291dbe1382768ced101993cbe6ae8b991736183c1178f0917f63cbc43782630c9a154c1a382c511fa19c45f58c1d18093cde0748f3382f20ffa798c22f13663cc2797cb99045e3cbc60e8f331ce219341a388fd18093cce7768f2f183230745f68f331aba2e645cd860f045e3c247928bc713661cfc6ee8ddb1e6e23747918e051e560c546238c991936327464f8cab03e2110c4e9835518da39bc383838b1a82206c23380490e6616dc7738d371d46190c46b84cd086e0d1467a84bf1dea26c40968949050a130c36e80890c1601d479a84629e6f22644ec8d009e6b148c72288f49deb371c4208a33166606345718ec11bae1f2c315804509b6289c1a589c89dcf1ccc2db860d01661e341bb85d112c22b8c0228b3310820ac44d8812d031a25241428ec109863b9a795ceef178e23ac1b1873f1bb62e24317881b18da0e2c0f88e6f1d6e39ac78f8d1f10f23704687800305d624b42b880b11552366c4f2818d008a28cc0118f1589c2119a78fc9b112923a7c7378eb71cd6120468f844710f2343c39984c307f216dc044836b025a226c142814d0ae213fa652cdfd18cd3cbe79788dd113227646804f2f8c1e3c244d98f129e6703344a489b110822ccc47c8a6f1aba2e645cd860f045e3c247928bc71e6632ac1aa8f2f183a274c221812110661fbc5698b5f0a523294738866b0b46387c3588d37097e17446668f1e994b3bb46ae8b991736183c1178f091e4a3ccc79780cd129226c44208b3319563074221870718322fb464f8c9d193632645e389b30e7e37746ed89d91a02226446e8f231c0a329469b8ea31d72235c1c58d411e2a2b8c23382850f9628cc36e8045031a20247608f2b0a4534461fb87489e3f2b8c1c54ca5993e326c64c80cd129226c44208b3311f217444b0874f008a119c3508a330a2e22e40c687af050a3b041678ee78482022456d8b3f1dcd3cbe30789b313b23cbc7894f2597f6307c3688beb04c619c441585529e673c245fd822f0c1e2e646ae8f331ce219342a98347058a23f43388beb183a3012799cf09178e08bc4d9860f0e7e37746ed8f3311ba3c4c5f68c1d18323c8c7028f25019a25244d88841166623e45378ca5199a3ae425f835513a633d41a284371e3e03344a488b90d4234442334f1f850a3c7c06689491362210459988f91a16258278fc0451e3e21ac3f78833134604842e884430e9e119c3508a330a2e06343d782cf01122a2459f8ec11dea090278fc8d70dba235c6538ca5194603344a489b1101204e4256884906d62b6c21e8259002639cc68884670d4228cc28b818d0f5e3b041678cb30112216c6574f2587163c9475188d71e2a0a1478f80451e6a3bb446b8809019a25244d88f2908861c1c1f484e108ce28cc0c68f3719ea0d1421b83549e6f12fc6e38e5b144e375c7934f35899a190c4e94f33913227646804f3193b23c8c797cd0111ba2262796c52919f712cc358893919f53cae722843c9e5320241aa8437068a33d425f8dc71cb6289c6ea8f2782be2724175872c9e4b03344a489b110822ccc5718d0b0ba13bd60168ef49e472fec5e38b9b173a2e645c582630c9a154c1a382c513e6015c5108f219bee1ff278fceef1dda03344a489b110822ccc57180230f961384383846708861a845198517031a1ebc167808900ea3a965448ea49e3b283c78dceb71e053c661fb8aa29b5720246e38e5b144e18fc56d84330c4a14ac4e48dab1e2f31646cc4f159de23bbc77682f104d203344a488b90d42119c27083e900461c1c0228f150885))) (q (ReplayFast.packedGroup 6 0x2ccc7e180c71f593f0e5e3838b15c6174469c8643099a10dc1aa4fc1850a04b445c884112922ccc26180891f820d4c7d64fc1978e31b41c58ae30ba2274c69c8643099a10dc1aa4fbd8b463ef42d18bc718da0e2c77c85d115c62ccc4208fba9f7b0c54317881b1f793efe5d88bfb1aba2fac23b88110ace0d1c55e88fd00122a5c5e38c2703e2168c7888bc718da0e2c74f8f55090221e47158d9f1b821ccc7d48e0f1d36046c7058e150b5e25041818b8509b62dbc7df868d0a0e17443e58d37008a0c543178289111a325c53086de9f7f2b8c599884113620f5440a4fbd83e23c6c1fc836b113639bc75b8f111d3e120471587330b6e2f1c636838b1a1617445718b33108226c40968949050a130c7d980889f7726c47dcce9f090238ac39983d510293eb62b884fe9f6f325c7da4f6d995e2fec6e38dd513923ed47b64fb39eaa21e45c4814d0ae213fa7d7ceeb130a04341d98d21042939265fd834519ee0b0c67a8e489e6b07c45f68c6d17123a7c7aa848110f238ac6cf8dc11e6a119c3508faf098602247d98fab1f6e32b44e781d5147a0c54181862f07f2206c1b58e6f11363eb27dbcea31d3e12047158733178e31b41c5881507aa26c44208b3315c634e42e84fb39d3e12047158733050a22e41ea88149c93386425f8ccb1b8e21647248def03723eca724cdc71d163d0470a8e489f6b37bc7d9c64112c53ec664c8c9b0ff13ebe6368f3508ce1a8428b8b5110293eb62b884fe9e6b3a7c5e3838b17f63d842708d410b460fa418a8af90a0e18bc3468f5f10360a247518f1b11ae2e1426d89e3048e137c16589d308b234a470a8f3506893eae7d288d69f532f1c636838b1d3e120471587331eaa21e46e085a31e2230146038fa90b463d8423386a111720f5440a4fa9850a3e9c26180891f52235c7cf8b33108226c41ea88149f53367c03a860b102a0c0c1ea87e107fe26c456d8a6910821d940748b3315c6174469b8d39139e3cc4032818b1b913e9e2d18f6108ce1a8428b8b5110293e9603a8f589f473d8c266864313a53e866ff8b809f3f168c7b188f914de089c051886b1f3e333425f835513a61ac402e85291f393e7e1c58ae30ba23c264d18f0910653e765af80d69f3703347cd8337085220527cdc2cf011201d440a82850e3a2d427b8c6951ee22d527cccc05184e1d4c332820e9f2f172c1084f958d42119c2708d0d07d13e4e2b9888c9f232d4440a4f8f8e3a22e43d78f8d8d42217423381531a820c527b8c1110add3b165e38eb90716145c350846709c20fa42838f5f1f0a09a40db871d050a164c7518e0517f6235c36e8ec506ca063412389d306aa34a473b8f7106893b165e38f8504d206dc38e82850dba3ae41c585170d42119c27083e90a0e3d7c7778bfb008a091c4e983551a5239dc1a28cf5097e371c7938e5b144e36a46e7825913c6057c064836b09b60bac2568b8500163c6c5078f411bde1b7c28e8ec5197226f2798cd9f139e28f40ea8f310ff13d666cf86dd0c163d6402c4f6999ea0d1421b8841166623e45378227014601747048e0301ae21ac5af87ef0a521ca441986b1134638642e888590e9e119c4008a331ed206327b9cd370ba13e2e346850717da03344a489b110822ccc5fd8bc718da0e2c5718edd1c3617443e5804511de21e468f8e6b141e3c747c58d9f0dba182c7ac8f729f173e2c5fd8f1d1b3e15344d18a251066380c6858d951812091c2e789cf147a07541aa89d314fe1fbc1fc8b8510d60dac26d8437095a14d45b7834519ee26f40a882c319ea0324099851d13ba384470c84bf076e21646e38d830dbe3d027c5c8d7182a342a78ecd771b763c72772cee506293e26346850707d22f1c45c86a108ce1384636838a9f0f1a3428383e9178e0b3c3d785170d42119c2708c6d07153e160758ef107d20e2c2838eb90d193e0e708884e9f031a8445c82849d2b33dc74a83549dfb3bf44e94f7f964a29842cc4f7d9cba1b7a76ac5cf1da93dee4c288930bb53de606484bf19ea1ca27bbc071086a2cea7baccf506893dce707860b00b13cd667a8f35097d3b564e7885b1daa019278ec65d11193dc667a84bf1b8e375c7b8863f13c62b6c26d852b170a272441a81ab01923c747a04f7185960162793cdc7144e3c9c72d4f6f8d42145c0668b5110293db670a8e8a9ed70d4c0324f698d2a192c2b780c90222292c5aa4f678b460b0c1a280cd178e3d9c610881516a2145c35084670e9e17444d188331e5e0e2c2708f1f07d13d9e2d180cd178e3d8423386a10a2e2d4440a4f2f999e21641aa89d312721fbc2598f2e9ecb14a442c893909653d8e2d182c3068a10dc1aa4f1f8a0e3c7c3464f619e221a3428383e90e9e13842e8838b13463b7c4194ead91de011274cc5f31d3134860fb8d209ddf3bbc0114cf999f21b3a686cead1a193bc677882f09ddb3bb43834f5f9d5a16127aec5cb06bd3d6e1cf8f599cbe0c0a7abc9e51551352e3a483f704e53cee3e58f3b008a26c447789491a953d56126867b1dc22e3468f85431cd6206c3178315189a39b472a4cfb8b4633ea7a9cad316be0d527a8c0030a8e1f7a7a7c3151e9b18bc40d4f0d9c2a289c7864f4b87ee18aa7a4c92d1e8f151c0014f4593ca1c6a765c7af0a9a3b2a7a1ce090f6630e41194f41911a07342364f39939e019270fc4ad083e) (q (ReplayFast.packedGroup 6 0x136c5b783f906d612b40678e55052e34fc2908847167a19840798d5517622fec1318bc718da0e2c74f84811c561ccc2db860d01661e341bb824d0cf635746a084670d42327464d8dfb0e6626144498fb712da22347c3814508622fac10a80211226237c6d18815055e0f5463c88b911820a127c3c88d193a326c6fd8e8b0cba0b4c2638d7b042a244c46f8da3055e02c44f28c79008a23044b082851a6e22e474a89491f0e0322762c84102593e2e1268a0f051239bc3178c4706293da65fd898511263edc4b68ee90429342e35087330b6e0fac5b7836b09b612b43a48523050a04b445c8a3312920f54261808904ca27ac0c6886f10293ba6774888c9dd73bac4c28893076625b410a4f7190de3ca47734f8789861d140444f8583e239bc2548ddb06c623ac0f88f1b170a136c5b783f906d62dd4067889b15f23ebc75b8f5510f237047ca8ddb06c623ac0f88f1b07f20dac0d38eb718da2be47d78b8509b62dbc3f08adb0a5619bc5ba80cf113639bc6aa8bb117f619ac1318e051732377c4068a350ace2f1c7aa88791b821cfc6ae8b891f0a376c1b188eb03e23c6c1fc836b1d6e31b457c8faf170a136c5b787e115b614ac3378b75019e226c7378d5517622fec33582631c0a3d5443c8dc1171230ac7b64f85984e00241a3817d054e3e140108e7103822fac5f0868f17f63edc7b6888d1d1633847c3865c9f0b07c478d8b8509b62dbc3f08adb0a560fe41b5866f16ea033c0d3889b18da3adc7aa88791b823e127cac1f11cde311c5e38b89130a04342b88fb71a4213fc44681310862309c10a820f0c6612d46608753195e301c6024f9b85de1a3a7c4c3470012309a7c3c4c710713b564d185d09f0b3ebc0f88e6f1c0a37ec5d88bfb1aba2e244c2810d0ae23edc7b68d21111a3a2c32e82d31af619a410a801d0c662fac6738be10d1d3db66238bfb0ae23edc4c284ff111a043432e8d211af608543198cc119a232bc6648f6c9dd310c47744fb591be085271dc6371c753d9e0a28bea9f7f37bc530896297332e6431b8d011132291c46785ab11ba08bc4d9860f1bba23ac1b1873f173a376c5d88d5517f62f1c6ae8fbf173218dc6808899148e16ac46e822f1366183c6ee88eb06c61cfc6ed8bb11aaa2fec7b38fb5183630cc131864d068e23f46024fb583e203345e38fb5178e3e1413481b7019a2ec46aa8bfb0cd62be4540897707f6098c76a8f871f123a8c75c838b1f36235c60a8f950a2e2d4440a4f899c062f1c7c28269019a1a3428383e91f1230547b887af0a2e1a84233874f1a1617427b8c2cf011227c440a8b510a2e1a842c984670caa1d3c7b084e10f9638641c58045199e0d9442c818d0b5e3dc27c4c68d0a0e0fa45e380cd129226c47c48f8504d206dc19b842910293e2616780891f1227c41428075102a235c5a885170d42119c3a784e10f960e2c4e98045199a333c1b284bf1ed20d527c3c0cd129226c45e38f871d720e2c74a8f8b178e3ae41c58e951f0a09a40db833700622fb41678a530f5e145c350846709c235041f4831502a63b1460a8d0c9f1702247c58c151f3234544e94f9990822ccc5718e03178e34341f487cb09c2119c4008a331f3219ec7078e0317f62f1c47785890a9a117443c856f0192063468f8d8f159e39ac2df8a0f0a42367c78e8847167a19840798c050ea612d41078c270e761adc7a08e790f36325c6f78e0b1afa0c0c73f8b8509b62dbc2e981bb12c53e660228365031a1a54325856f019226b45aa81111f313e2e4a48bc71d720e2c7518e051f0a09a40db8bed11ae3e2c4e98f8f050a1b747c885170d42164c23384e107d2141c7af8f2706ca06340c58247139e216c3fc8ed31ce53c9e28b86a108ce13841f485071dde235c5f680451a520d1467a84bf1e4e36a47ac4f8b9d2a2fb47628b5110293e1e5e380cd129226c44208b3317f61a3428383e91f0e02247c482851f160d94636838b15c6138470d85d108ce28cc0c6818b13d621e468f8e6b141e3c747988d389dab35545d88bfb0cd6098c4bb8bed019a2f1c636838b1de209a40db8337102a2d4421485170e3a0b3c3508593050a022423384e107d23bbc2838eed0d1a3a8c76a80750b662cfc46b8045182a0d94221818d1b42376454489d306aa39dc2d78e791c16023474784629dab141c3468ea31ebe34345f68c15048e3b5446b4fb58b463d8423386a10a2e2d4440a4f67976235745fd860f173218dc6808899119e2fac2b38f669f7f31b41c58fbf1f6a2ec46aa8bfb183630cc131864d068e23f46024fb597d620443388567157a0b147d1855f0aa6098c70280dd05ca30c40f88e9f1eaa120443c8e2b1b823ed431783151932326c64f8d371dce17447954fb59d3e2fec40d82891e363a2c5c28c9709b62dbc7d78fb49f7f3efc79a8c151f7a2f1c636838b1e6a3054724862f062a32ac2218fbb10822ccc57185d1195a228c7af82469c9335545d88bfb0cd6098c7028af903e23a7c2408e2b0e6616dc7aa88791b822fb45e38c6d07162e2440d82891d6e39bc78d83f90fc22e141b58adb09b6226c2958b6f1c923c7c1f484e108ce1a847e0881b1d6e3c6c1fc836b18da39bc74f828915f2274c5f68f5510f237043f08adb0a5635545d88bfb0cd6098c7028b8509b62dbc724889b090238ac5c48fb30112130c4a489b11082) (ReplayFast.packedGroup 6 0x7c474f84811c561ccc2db836311d63d5443c8dc11b3e376c4ba83f906d623c477a84a91b2e34dc2e88ae31666210409686a505093bd61b181f111d63d5443c8dc11bb6367c4ba83f906d619bc2568b991dea3c747c28fa318523a7c2408e2b0e6616dc5e38c6d07161cfc6ef8bb11aaa2fec63d8c991936327464f8d371f7217441318ae313de2ccc55e8841166a04b451a82851bf623042918ced19a131ee0f88f5510f237046cf897500060bac4968b8509b62dbc1fc836b0cde033c44d88f11f461a3428385a305863a7c7c584811c5631b45d88d5517120c546cb862f10362f1c1c58bfb130a04342b88d2109fe31ec4208b3315c617443e589a310663d5c13189ef157a157c4058faf18523edc4e9888d0fde2b4c7748fb5042a368c31982af01620d546688e1113ca380c5af813d008a1ca406486051b163c8a7abc7cb01ba0b940228f3b1ead3bd67c281f117123c7477a85fd0836269475b86af0582206c4fd862f0a020c546918c991936327464f8521108e2cf433080f31ee2394a77acf1d1f0a2f1c636838b03e23a7c2408e2b0e6616dc1b188eb1eaa21e46e08d9f1bb625d41fc836b11e23bd42d184a90d4a365c142812d10822ccc5718ef90ba13bd61b181f111d63d5443c8dc11bb6367c4ba83f906d612b47c285a3178e31b41c58e9f090238ac39985b71dea22946418f871936327430d8285025a3be468a4f8791d607c47aa88791bb631b463e83631b82367c4ba800305d624b463b82af1b362aa474f8f8b07f20dac44d88f11f0a168c2408e2b178e0e2c39f8bb11aaa2fec5c483151b2e18bc27f881b18f63ebc420855f16662af457189ef0ba23d8478882631346119c3468a250d4228cc283818d0f960d9402288ef0112130c4a488b9050a031c1234ef586c607c44758f5510f237046ed8d9f12ea0fe41b5800305d624b45c284db16de033c1d0889b11e23e142d18e9f1f162f1c636838b090238ac5cc873f1bbe2ec46aa8bfb130a3edc4468ef502ee157c1be8347157a0b1447e8009069e27bc2348c2704c628d47028f870b463c443468507178e3d8423381f111d63d5443c8dc11d3e12047158c6d07161cfc6ed8b89062a365c3178571103613fc0868d211f522b5c4378c7b108228cc599818d15c6366c79d80b09f5323ac7aa88790ae204c461585a31e221a342838bc71ec20d8c6e08c6d07161cfc5ce8ddb17823ea43cf846512823eec4208b3310022b8c3e5804513ca2aa41578923074e368c703856f1f6a296c4684ef597f60d8c0f888eb1eaa21e46e08ddb1b3e25d45c284db16de31b47db8e9f1f163ba444683f906d6000c175892d0fc22b6c29589190c4a10cc337859f16ea12b4067889b11e23e142d184811c561ccc2db8bc707161cfc5ce8ddf176235545c58ef51bf63b9c0f88f5510f237046cf897507f20dac5c284db16de1f8456d852b0cde2dd4067889b11e2168c74f84811c562f1c636838b1c0a3e1c7028bfb18da3edc0f88e9f1f163ba44c28bc70716120471587330b6e1834059878d06ee29bc11380a313a601741b083151b2e18bc2b8881b021a348410a863306aa0f7c7ca81f11d3e3e2c7db888d17f63a2c32e8f6d098e30ac09e8cfb11920322773c2630c9a27bc2a98347157a0b144f980090aca015c6138c2b02623a2c1e48c35128219a46cc8ee71936327477c87fd19a217444168dc715c62fb45998c9510821e9c0968d0a9dcf31b44c281f11eaa21e45c483151b2e3db43178571103613fc0868d211f6a08546d18633055e02c466089e51582285c0b581c29deb07c474f8f8b06c623ac7aa88791b82376c6cf8975170a136c5b78fb7111a0fe41b587e115b614ac3378b75019e226c4788f850b4612047158bc718da0e2c5cc873f173a377c5d88d5517f628d43c78b35068e2af447e800913de309c1318c2b0262381474583c912823ea44378f6d1932326c64f8ef90ba23bd47734f718b463be2729ce9f1f16120471587330b6e23ac7aa88791b822f1c636838b049a19ec5cc873f1bb6377c5d88d5517f617445718b33108204b41428fb904c627bc55e8b350abe28d47b48dfb1ca608427dcce9f090238ac5e38c6d071617445718b33108226c47028f711f713c7644c89d91a01345642085d11a093e661aa8b5f048e2b4c686c7ef054131ee39985b7136204b44a48285098605340444d0b8a460a127c3cc991936327c77c85d115c62ccc4208fbb1ee32b5c7b84f6d83e23a7c7c58c6d17120c546cb862f10363db27c2c1f11d3e3e2c1b188eb1eaa21e46e084811c5631b45cc873f1bb6377c5d88d5517f63574406866b0ace2be44ec8a3504c634046fd88991f0a30cc6188beb028a3a2c0dc8f870bfa269475b881b0c5e0c5464c8c9b193a35042338d0b1f6d3e1e0dc81f11eaa21e46e08d9f12ea2e1426d8b6f1f6d3e165cc8ddf1762203451a8af90ace19ac1b181f111d63d5443c8dc11b3e093433d873f1bb63e1440d862f062a395414b8d3f0a42211c59e866101e63bac7c385fd12ea0fe45c2800306d6136c17580cf16de24b47b48c7518f637ac46f8da3055d3e1e636824d0cf6395414b8d3f0a42211c59e866101e63bac6a08467193a326c64c8d5517622fec1318dfb1eaa21e46e08e9f090238ac7c389a50582342c7b44f879eaa21e46e08d9f12ea000c175892d170a)))) (q (q (ReplayFast.packedGroup 6 0x2f1c2e88ae318da0e2a729cabd0eea124a7abce5104e53ca64468bf51bbe37ec5798a3511ae11a44a082c506fa3a2a7b5c1d51ed53ae64e986431d721332775c85d02a53ebe20f80ce9d73333c75c4be39f0a145c0668b510cd62ec473888149f6b366c4f5871a9d733ae4610885906aa38646ccc43705860d12750cce519a13c964d1883313a60d5479287ee9ed3141c7af82469e27235c60c8f1298f72e0474a8e4f9b1e03227aacd93170134fe6ef8bb1147639c451a89ef0ce62cd27c2c3631bb623ac7c28de5091e34fc317831503e23a7c7c5888d1eaa21e47278049016a20a45ec8aab178e31b41c5873f173a377c5d88bfb1aba34ec44c89d91a0134ee65687330b6e1834059878d06ee29bc69d89d30fde367c6dd8b6f09b62e141818e0b12ea1d243e78adb0c4a10cc64b8c9b1932312c3598c7b1b76367c5b784db170a25d435989d30606382c62587cf15b618942198c97195a32ac2b384ef040625dc7b48ea11a6e0d547518643099a10dc67b8d991836110c4518f5f048d36665f5834d1d36235c11680c91b16259422188a31ebe091a7b4c97709de159c4e98c971b76367c62587cf16de2b6c26d84330c4a2e1418189751c161acc7508d3706aa3a8c32184cd086e0d1467a84bf1ed2325c6cf8bed1b3232527b4cbeb069a3a6c46b8cc71b32325263dcf63099a21ac3218d370ba225847508ae3008a1dd45998abd10822a5c4d8812d12920f5426180890c1623bc46b8265167e20541428c190ff61412727c88d192e393a750c7330ba22b8c599884113620f5440a8d9909262fb464a4d3f903607c474f8f551d6e3e2c43c888d1a1e36ec64b8b8509b62dbc0dc89629f0b3e145f8889913b234027c2c1f11f0a3a8469f4d3b9a76089a750cc4318963a827c2cc45189a3a867a78e6e9a7f07c45c48d3f0d5e27ec2808d230a42211c59e866101e63adc40d862f062a3a841608de71f0a3c7420d8bc718da0e2c74f84811c561ccc2db860d01661e341bb89d317323c7464d8c991f160d8c4758f5510f23704126867b0e7e376c6ef8bb11aaa2fec4c2889312da085463d8d4108ce1a8428b87331b82367c5e3838b1bbe203457c8a351ed204ec05f8b6f09b62e14181881507aa2d444d884c310820224599860b15c6235c7da85d098f73d8c2668c7b0c8634dc2e8896115c62ccc42089b11292130c0448be304c627bc55e8b350abe28d47b48dfb15722dbc02284db11de1d241324be39d3e12047158733178e31b41c585d115c62ccc42089b107aa1b4440a4c7b8e6616dc30680b30f1a0ddc5378f990b460b0c39485291ec61ac44e9873f1ee233ec2e88961097e2b8c6e38b33108226c44a483d50986022463d813b102931ee5cc8f1d067a05bc6e08d9f06c62e746ed8ddf1762357451a8c7b0f1e2cd44018b6f068e2af452084db0c0615e43e8829b170a08a41818be31c16182c4d78e9b11ae03244358d7d15a21fbc50a88331aca04844b284429a7f34fc7d7836303e223ac7aa88791b82376c6cf897507f20dac47884a91b2d3ebe69f8fae9d5b14a425986b1127233f27ccc9d3195a3e641134d3f97323c740f88e55052e34fc2908847167a1984079836311d63d5443c8dc11bb6367c4ba83ff14d203a400182eb125a2e1426d8b6f07f20dac0678f851d3e3e2c2408e2b049a19ec636873f17623ab46a084670d42145c5e3838b0e6616dc30680b30f1a0ddc6e08ddf101a2be451a8eeb1bf604ec05f8ab91ed237ac489881511be2d446d184c3055e02244f28fb1008a182c4b08fb511ad3ab67b881f11caa0a5c69f8521108e2cf433080f3193632641b188eb1eaa21e46e08ddb1b3e25d41ff8a6901d2000c175892d170a136c5b783f906d6033c7c28bc718da0e2c74f84811c561ccc2db860d01661e341bb8b990e7e377c5d885d112c22b8c59988411362252426180891d5a3a7c2408e2b178e31b41c585d115c62ccc42089b11292130c04487330b6e1834059878d06ee25847c58f5510f2093433d8bb11aaa2fec59a8469157a0b144f7837d04c63bac7b48deb1226237c77a8da3008a02c41b28f289d5b28d46fd8ab91d5a09927dacea31a6d3ebe5cc8f1d062a18bc40d836303e223ac7aa88791b82376c6cf897507f20dac4788d9700060bac4968b8509b62dbc3f08adb102e167c5ba87ad019e069c44d8f851bf23a7c7c584811c561ccc2db860d178e31b41c5873f1bbe2ec46aa8bfb1712261408685711a4213fc7d7855f06fa2be455e82c513de11a41318a3502762ae47da82e51f461a342838f571ca53ed62d1857100060bac496838b0e6616dc30680b30f1a0ddc7da89b110822ccc5718f110d1a141c3e580451dea02247d384c29f6b168c2b8800305d624b44a484c301120d4c77a804512c23c4469c4faf9be637046cf8bfb1f5e3edc7748fb5042a368c6d28633016238446608ac1195e0744603802d0e8a04ac04681c31912339a63dcf1d1bf2377c5d88bfb178e2e2c51a878f166a11a41a38abd058a27cc1ee89ef06fa3ba47df80451ce2225c4338df704cd394e5718b3305623ca40c68d9b01613bd64f288ef1551339e673868e9f0b07c45c48f851f463c7477a85fd0836269475b8a3d0d5e0b0440d89fb0c5e140469c83151a46326464d8c9d193e14844238b3d0cc2394c0794ef59f0a3e8c5e38c6d0716) (q (ReplayFast.packedGroup 6 0x3a8c7dd81f1173223ac1b18ddb1bbe357478e8a351bf62054738886f0042070409d8045031a2fac46b828504be366c0a286dd1e36283c6cf8e8b1e823854064822d1eba0c0a78dcf1b00060bac4968f449e133e1439f8fa701120b3c3d785170d42119c5e3868d0a0e0fa42708c6d07153e9e7c280cd1f4e3c2475c89a310662764680889917e23ddc5cc8ddf1e5e20345d88a351bf635545fd866b04c634dc6388c6f06c61cfc6ed8edf1a2a0fe41ff836b14d223c40748d971ed634e27bbcfa7134620cc7bb8f2e9f1f2764680889917e238145e389491f46159c751838b1de209a40db83371bbe2ec45fd8d5d13a63e3c7c68643102a133401081c102763a045f588d7050a331c5f08daa9f2b0fdc4b94f099732377c5e38f85019a3c247d1880d17622764680889917e228d46aa8bfb0cd6098c7518f9507163bc413481b7066e3eec0f888eb06c6376c6ae8d29008a23bc7938f590da23d9c40a8f8d141d3d664ec8d011732377c5e38f85019a3e8c4068bb111322fc451a8dfb1aaa2fec335826315f2159c751838b1de209a40db833706c61cfc5ce8ddb1aba3d6450789d30c8613347408f8d102a070476d4f5993b234046cf8dfb11322fc4751894917f63d6444689d91a02367c44c8ea317f62f1c6a08f611d2a345c70c88591eda04c446b8e8b1e82182c70a80c906061f845c2800307fe2b6c26d82eb14d21d944f187df01d20e7c07d8b2d198a374c6e44f5988ce1a8428b88b916a2205401081c102762fac46b8285028a182c36e8e8b060638547ae4edb91ae331c7ad4f8d96a210a47c685169ebb081c7ae87769a5325244d8884116662b8c77787cb09c2141c23386a10a2e22e46944d4987163bc413481b7066e00c435e89d51a9221746a08eda9eb7367c46b860b144e3d6a793ce6f1e36000c175892d1e4d345e66584bf1a2e0d527b6cf6d11193c267c280cd12922f1c1c58fa717320d8c5ce8ddb1bbe2ec46aa8bfb0d1a3c2428383e909c2119c350851711722d447ac8fa71e4a14a47c280cd178e0e2c346850707d2138423386a10a2e2d444a488b9136228cc7ca884116662b8c3e5804511de2e641b1873f1bb6377c5d88e0513b2205468086d110de22640c68bf11e622fc47d388ef17320d8c39f8ddb1bbe2ec44068a351bf604ec1428d1507fe29a40748e7e9e63168c7cf8cfb05861ac439484bf1bae3cc46fd8af3146a235c4018c1908ca290414d8e9b1e263c3470583cd019203ec0038e911a293cc66eb88ef1b363ea468a83f90fc20ffc1b58adb14d2040412080e91a720e1c032853119493d66131864d13de154c3358347157a0b147b189f3166a015c43589d9102a340444c8bf1146a070409d88d7050a39cc4168bed1f4939ce5c58f209e4f15c477a4f9190560df2744ce8912e539fe79c8d389a172fd44468a0f1e353db609889411d15339e20f83a09ecf2be42b38c3118663d9c7454f95978e0e2c7ca8ce71f453e567c280cd17322e745d88d5517f61a3428383e909c2119c350851716a23e547c280cd0d1a141c1f484e108ce1a8428b8b5115ae20527cac2630aa60b1402b88151a7e28ec5f384929e2b27ac477818d008a28cc7778f149edf35042338f6e9d0312fc67a8345086e0d52772ceef0f96138477285071ebe3a027bec1b91f6d3dfe5308def192e2c947be8f7e9eaf37bc64b8595014e0bbc2e98b1b1dcf3a1c0054f87855e3ee66a18b6e9f7731b47d38f8506c61cfc6ed8fbb1f463ee47d38d551762376c1b188eb17323e145e3838b1f0e3eec7518ef104d206dc6cf80cd1292377c5fd880d0cd6098c7028ee7129226c45e3838b11de27ac0228eef09c2119c3508a330a2e06345a8886f10293b9e4ec8d0111322fc451a8dfb1dce1c7445c8b510d42205423381c109c2235c777860b008a0c0c7ab8f7e9dcf276468088991c0a25244d8884116662f1c1c58ae31dce011477787cb09c2141c23386a10a2e34a27dcc089059e1ebc28b86a108ce350479d4edf929226c475c868d0a0e27ac47780450f961d3c23386a11466145c0c68b5110de2052797c5a31e5e308476f4f779d721a3428383e901d609a40db83371f4e268c41989d30fde28946668f85019a2e641b1873f1bb6377c5d88d5517f6203433582631ce203741b28637097e340467a8899068a2fc451a8dfb0f3e2ae47bb818d06aa10dc43588d71f720224167842910293dde2c98be29a532d4440a86d1038204ec46b82851eeb3eac66389d3097e3dd46944e619cc2091a79cc1d51e713b9e6fd8c9714c23b9c687841b1f7e2dbc20284db14d216444fe8aa918fe3dda773ca61192e2e1400184db05d62dbc4968fbf18fa2aa27ddcd371e753ea60ea8d389a2b343c51e8d389f0f339c7d18f85019a1a3428383e909c2119c350851716a23e1c5f8889913b234027c3cb991a7e205279dcc6918d606e47db83eb16de0dac26d88f1170a365c3578d0e9e4719941844ce79de209a40db83371f0a03345cc83630e7e376c6ef8bb11aaa2fec406866b04c639c41b286371a0222645f88a351bf61e7c55c8ce71d462f8c46b86a10b26119c0c684e107d2141c7af8fb901120b3c21488149f73367c4f5860b06060ffc53480e900ca20545a882470e3a273c1424ce7819a1a3428383e909c2119c350851716a220527d3cf85019a25244d888411666) (ReplayFast.packedGroup 6 0x1a8423384e11dde011433d8ddb06c623ac0f889851dc23e1439f8eb701120b3c3d785170d42119c6a08ddb06c63cea770cee110f131ee4468a0f1cde39ac68f887918f615c4554892d05d6000c7b4cd9f1cd6347c43c83031a1e32ec7b44c7b9c060da412f8c7b03193ade5e38f85019a25244d8838b1bb62e7439f836311d607c47848f1d1f460c144148bd9091e37946aa8eb7178e3e14066894913622104599838b15c62ec46ed8b9d0e7e0d8c47581f11e1202d478e8fa309de3a8c5ec848f1bca325c7158eef0f96138477684670d42145c5a8881509262fb460c8c1d11ae3c7c22183451b42251c67a84bf0356375436f87cf00162b6c1758919102e14ac0af808d13920e7c5448af3142d38ae6ed836311d607c478489850cf620a40228e2b1e1220a402289d91a023e146ed8b9d0e7e0d8c47581f1155602d478e8fa312ee159c7518bd91bca377c74f4e2b9dc221e275bc88d141e39bc7358eb71a3e21e46cf89751c56000c175892d1f7534ee1b58b75195d3efe64189309f7715c45544e2b9c0627ac3a28c7b1e293a7e4778c971b3e2f1c1c58e9f090238ac5d88bfb1aba22647dd84db01c616445c28aa9060625d46318e0b0c16106c35786b311ae3efc3e78d3b15b6365c3128c59192a2fb45f5834d0a093eee5b781b91f4d3c760668949136221045998bc707162b8c2e8868d0a0e0fa43e584e108ce1a8428b87af059e022441480451f52392c5078e6b1a3e3c9c43c4ea1992e127449781ec9c97367c4148045091e37944468c9706060fe45c2836b09b619bc5b78e4b1f4e3a8436f4f099e122fc444c89d91a013c266368f0917323c740f888eb1f7621e468f8e6b1f0a03341b1873f1bb6377c5d88d5517f62f1c6ae838b1de209a40db83371a7e3a8c7d18985101a19ac51a826301ba1b447b783151a5235545d88bfb0cd6098c06e8bc707163bc413481b7066e00c468f8e6b1aba294c0a98a0f1eea3d9a694c089102a3e3433d8a0f1ece3b8469480449a7f3c247c280cd17322e746ef8bb11aaa2fec5e38b8b0d1a141c1f484e108ce1a8428b8b51102a1b4460f82630c9a27bc2a98347157a0b144f98b3500ae28d4416813b1e413c266368f089a1306f455b4f0997323c740f888eb1f7621e468f8acf0b7e14844238b3d0cc203cc7358f85019a0d8c39f8ddb1bbe2ec46aa8bfb178e35741c58ef104d206dc19b8f091a123a8c7d18985101a19ac2b38af9146a098c69f8ee9129226c44208b33178e0e2c5718ee51f1e0112774c67b141e224c774896d042a367c5f18d3f1aaa2ec45fd8bc71f0a03341c58d091f4619ac1318b991bbe203451a8af91d463c2478e81f111d63eec43c8d1f1cd60d8c6ed8d29008a3e3c7ac8a0f0a9a223474a8d171e22032470c8d8310b204c432e4be3858202244ba82cf07f21ebc214836b0e3a20540d381c10276008446b828517d61b743528be107661a3a69fcbb1173234247d18ddf101a28d469f879f15722f8a684cf85019a25244d8884116662f1c1c58ae30d1a141c3e58d09008a17441b188eb1f7621e468f81f11c361cfc1f484e108ce1a8428b87af059e02247d48b511172367c7358a0f1e4a14a47848b991e3a376c6ef8bb11aaa2fec18183ff14d203a440a8edd111a11a440682c50b463e7c67d837d0d6204c47b684bf1e523b6a76eca351bf6070409d82851dba21bc131866b0b463e7c35888d71f56331c25f4edd819a25244d8884116662b8c2e8868d0a0e0fa427084670d42145c3d782cf01123b7479c8d389a133e140668bc707161a3428383e909c2119c350851716a22e6469f88149e132e644758fbb10f2377c5d88d5517f63c247d1880d0cd628d41318d0917622e647848fa31bbe203451a8d3f0f3e2ae45f14d099f0a03345e3838b130a3a8c0f883630e7e376c7ba80891a5201147c78d089eeb2f1c1c58ef104d206dc19b8031059e294c3d785170d42119c2708d411dde0c5402281531a1319ec770cd9f1bde325c68f8b8b17123b8444985430bb613940bd80730d4e0d041ed88611a1223a40dc850112c627ec5b786af1ca225d25f1cea311ae2f1c7c280cd07163e8c7788269036e0cdc1b1873f1bb62f8c350846709c20fa4283881516a210a438e82cf050a3dd40444f0986c62f1c1c58ddb1b3e3e140668949136221045998ae30ba21cfc346850707d2138423386a10a2e1ebc16780891f520c0c5c284db16de0fe41b5889b11e2268c5128d371bde325c5c48247147a31a463581b91b2e258c1a984a918e613fa7d3cdef192e258c21a85d29f7707c47c288eb06c61cfc6ed8bb11aaa2fec5e38d5d1f763e9c04482cf0f5e145c35084671e123ae47d1838b1a8219ac77884e1062a098c1348eef036e164c19b803114a6054c7458f850e7e3e9c04482cf0f5e145c35084671e123ae46a08315178e0e2c7788269036e0cdc0188a5302a6164c2708eef1aaa2ec45fd8fa30cd6098c7dd81f111d60d8c6ed8bf117ea342c44c888d0006340450782eb0c6e39bc4968e7110de01140c689e50ae2366c1574e8b9e3a3a2c06e82e5008a06347b3825f1b36283c78d4e8b9e123e1439f8fa701120b3c3d785170d42119c5e38eb90716138468b8f111c32216474a8d41062a3bc413481b7066e00c4529815308521c742c98d5517622fec7d1866b04c63bbc57c8567101a))) (q (ReplayFast.packedGroup 6 0x37fc53b850b170139fe5da8e7e9fef37bc03782b70cb93f166cd8fc49feb347431d8f8f068207c26d5cccd0b463ce47888daa9fe732b47c14ff19bd6237a7f7cdeb0a713fb66ef8495064e1b8a7f5cf9914de23e4599884113622524066824d0cf6224c4c24fe996de325c1d281611f9539666cf8de9052a396267fccff12e53ade7f28eb704993f9e21482ce9f4726dc5f78fa29ccf15bc4d8880110813a5e6cb841f11e13ca637f831f0a023ca45c78b8b1d2d3ca67338f289a1321ec48184711a113f960188b97866e33d60db8f1f84d23bc677880eb07d23c7c1a28cf50a0e2e5c3464e999d3226127f1c3e909c13f863c68fdf81663f763068d498b6e3c9e3998d199a3212047934d3783223d367a68d371c9235225cbce4907153d3675c8d369a33012440d84471a3139be737881b0c5e313418a4d2383e231146914e6f83e231147374d199f760c52625cc4b1e9a3462625cc4b0629389e0f88c431a473ca42908d229a3307c46218e6e99e334646784fab9fb63eac31d4fdb9fb6389c5cb8b8b1fb13f6e5c98fd715d13f6659c8d249faf3f5c7ec80ff145a0ff27eccfd912f2251407f4fd98002293c1fe4fd79fae3f6400086b907f93f664bc83cf01fd3f5e07f81b307f93f566f5833d14293f4e70983009a3b395414b8c4d18961dc45898a1b1a3a2ba27e8cc471e52348c29081f09f9f363c194859a9f9b382c5534fcb9bde1b7a7e4cc9d19363f1e6fc861a9f8b37fc64f8c9902d6374c4864fad917e1abc7d4cde91b3e377c7d4896a9f87383c6ef86dd017a016479886e29f67377c00a89e30dc60c9c02c4fc18dea0fc2724cc2518463db27dece151071346e68d82f69e6b316c62e868e9dc332ac6568ee108853cae6f182ae9d1f361c0988bef04e13c0e62383150c5e206c6f181f114323c0a73bc4650a093c365f78d871282119445082711f233e442484d21821a3482789ce131ae635ac5a04c679bfa25fc6334e7f97f6355c43782629e633b1c10d4dab9c360e2a68ac83f1b4e2aa276fcc170f5627442fd4f2f9bca014a7bbcc0317fa30642eb85809e8b2c4c3414be386de2f8a7aecabd10222faa7a0c9e51226128a78dc8f9166539c642089b09a1733dc21b83549d933b241aa4e93819a21047494e958e9e119c35085170f5e21746678b95062a054c0f8867b1cde206c31780cd129226c44208b3315c60e2c6998e9513093a2e6fc8c9b193a0d0a79ccc23184a33ea735cde91cd53eae5e28f8f026e211c59e866101e629ec08689849a6f1a3428383e901d609a40db833700621af44ea88db10ba0c543d78d370a2e1744350874f08cd3ca608b8501133a27ec5c48cf09db7384c49285271eb53db67888f9f9a2e388276ec82b08d13c9631782889d2b224c7acc3410bb63af675e86a697c737d45968c530c9d3e3e1ed886105ed3cfe1aa8f3f1a6d3ba660b842102353d9e635872509521d540cd8d249eeb325c6f789629a533d7c63688a3024217445128643099a26144498e238cf609340668949136221045998ae3071634d669a8e2306a93dbe47c8b33108226c44c289491126033469fc24d0cf53eee6238e6f03e13a7e64b8def02c229c2680ca71111933f603b8d6d126533d66678ccd058633d470c8cfc9e4f3a644c24ed18a8e1022730c84d1d353ea671889749cd7246c6874e4b80d6257c3474d0797f637bc5f78d830a22341a7adc4eb1b5229f27d1cdef1b0e267c6c0865c9f1b367c4ba8e311a4d3aa675484ac9dcb31ec7198d269747378c5d183509ed337fc64f8c991d822cec783cf0704813c2644c8e569e3b31b478e8f09016a2f647c2873f173a2ec45e3838b1de209a40db83371ed23c245ce8f8517b202d478e8bc707163bc413481b7066e03345d88ee51c363e347d184ef1eb53b9678488291bb62e7439f836311d63e140f88de5091e2f6405a8f1d1dca01140668e4b1f4613bc5e3838b03e22ec47ad8b510a2e1a8423384e107d2141c7af8e6b141e22347d484db170a3982735ce6b1e4e3b42725c829008a25244d8884116662f1c1c58ae30ba2392c5078e6b1a3e3c9c43c4f6981120b3c3d784290a2e1a8423384e107d2141c3468fa309de3d6a715ca0f11193c5616187289f5330a45b781811d023342725cfa91c953b960668949136221045998bc707162b8c6aa8eef0f963b94270850708ce1a347af86a11f46145c18287af059e022478a8c290a0e3d7c6cf8e2b16de06046688e811ed1393e0ea893714fd3da64468a0f1cde39ac7b48d1f000621e41758571125a2aa278acc291b3e38ac0c08b6f13a6190c2668cd106aa10dc67b8e81111a283c7358d1f10f23c544f58e4e9c57136c5c2830303aa091a7adc815183e124a740cc970dbe05d44b14f1d98da2f1c7c280cd129226c44208b3307162b8c78e89d31e122e7439f8bd910523bc413481b7066e00c475b80891c36190c2668e811f4613bc77280451d463e3405a83631bb62ec440a849317da306446b8af31eb5393e70187451c9e2e02770c2471ebe228a63dcc991936099275bc2cf14a61ebc0a98517062a1a846a084669e3b3e145e3838b1de209a4784882917b2123c6f281f111d60d8c39f8b9d1bb6355478e8fa3060a3adc04482cf0f5e145c350859308ce13841f48eef008a31ec7848829178e0e2c7c2873f1d6e022416787af0a2e) (q (ReplayFast.packedGroup 6 0x39066fc86c89d4737e44334f8b9b420232730cdf50ff133de70780589a73376c4a84f3f9bb6171a694cddf03e93ce66158b489fef361c7fb4d0b9942381450b4ce797a615c46de84a9037219047be892319ce0faa7e5cc971f953a3e6f78e8e9fd72fec1314fb79b7a3eda7d8cdf51f6131ee6fa8c7a9d0337bc7404d0f9bd2343a697cdef1a5d3b066ff8ec09eb7384c7ad4e359bc634526cecc611b3939ee6c48e7a99fb384c67e4d2d9bfe25ec6b985e49cf3383c73c4e4d992e393270ccdbd1ef93f5e7eb846a9b5737fc5fe8c0107de35642f25001992e36f47e54ef99df240042e88dab05093e66707839e9caf37e45638a0d04761b22699c1f118da350423386a10a2e274c6568c47195634cc7938df51cae22647cc8ef91c32174413b8dab15c60a145999001108220544d883d49c333f747938e191cae1c9444c85491bbe326c64e84ef1df217446d58ae31666210415889b107aa205460c884d1a5a32ac0a784431fc20ddc53781211c32383c4e98cad1c162b0c1238e35144a3fac3218d0b09993fae7078e15054a17ec56180c89a5b3a6c6968e0d0ff638144cc8285031a148c7ff84ad176e107c3ec8a789a670e2c4c28bfd180634cc1a086a700e605ec27285db1fd63dbc449852914de19ec79c824d09de03345a88815183221340cf81f3088634a41234d2d9c1e382464d8c9d0bf63a6c70a8e0d0ff60a140ac85231c3e0ed270ccbf31132395a77cce0f12ee332c77c8e1910b234b479f8d3918322134191846519ed34e674c8f2703e232b469c89771cc203347c58d2d19963be470c88591d46383c6368d4108ce1a84720881511320f545f984650e4a22e467d8c151dc133de44c8e569cc331b46a084670d42145c5a888151e7e34b47078c19109a17ec5f988991cad3cfe6968ccb1df2386442c8c6d1a82119c35085170e96395c44c8bf31e7e03345a888151832398279fce991e4e38544e98f3f19ee332c6148ef91c32216435b80c91b9e25046568d39130a3a8c7078dc71c1231b46a0846703e209347c5867b1a02224c3e785db119a1394295817b00e61a9c1a08f8f1d3a2fb460c89c9102a26647b383d49d3b3c9c6658ef91c32216472b872511322fcc3a58d2d195a34e47518e0f18da350423386a11d3633ec42688b907aa20527b3c18d146626c2696c14f1dc140063fd8bf31186383c4bb8cad18323a6c08d8247029e385477085d11956053c2218ac31c1630644618e0f12ee220c2778c6d1c6a0e2c5ff8bfd180629740e9819e9c6b3f847ee8e0903e2274c64f8c9906ee2b8c5378b33024234a41588a250bb63a8c32184e5099a05ec685807301921a9c6e78dc306823e3c0c689990fea38d47604dab9a9231b46a084670d4207c4623812d117221044a48b33019a2b8c1268985071619ec4498f599eb234ca7c7cf271a32235c72b8899199631b46238d330716347431d8f8f13a636ac7cc84ef2002346469683db0992056c2278c6d188e34cc1c58e571132235c6d58f9909de2fcc6ef8f671a3a18ec7c78d4108ce1a847dd8c9b193a119474e8f271a3236ac46b8c6d188e34cc1c58d4108ce1a8428b8d2b1a32235c72b88991a5a0f6c264815b089e31b46238d33071636ac7cc84ef1a3a18ec7c78ddf1ece15246a084670d42326c64e8bb510de3ffc04484c3129226c445c884116662b8c2e88eb71bf626fc1428159118212b420f87d91bb61b8a75bc8d71832124c5b98ee09a5720541ea8b511362130c42080891666053c5718ee10ba13a7674e8815176a306443785051a563ffc6fd89bf1c2a250404484c31d6e252450788b91a020a14202815902f228e4460500190b2386416183451e7e17445718b33108226c44a483d5098620540448bb510de3ffa74ecf271a32235c44c8c6d188e34cc1c58f990406350423386a10a2e32ac1ea8b511362130c420808916662b8c2e88ee11abe36544b48c1512c934062a48dc7111a06e46804cfb91ae15246e38c9b193a14146958dfb118638544a08285111a05640dc88c11d5234027b8c8ab1fe53e667f08f271a322fcc614837714de3e642948cad1956168c7b88cfb1e2217442328ae3166621044d8894907aa130c40a8089183221341238e9b144a053c74e4dab9fc235247938e571132235c5f98ddf1a5a0f6c264815b089e3d9c2a48c291b8e31b46238d3307160ddc5378f990a523eec64d8c991bea03dc6d58f271a3a0f6c26485430a92377c696815b089e3d9c8008879199631b46238d3307160fec7df8d1d0c763e3c3358e7f07f603dc6fa8ddf1a5a0f6c264815b089e3d9c2a48ccb1b8e31b46238d3307163eec64d8c99152a376c371801508120fdc2a38749001609947d8854d1c1603247fe8d8510b23f3c70c8f111c36283c44681b91c2a34027dfc81507aa26c44208b3315c6174477c8e1910b2376c07b8df51bbe326c64c86e3002a0fdc3a482651f6215347058ffc9b573dc467d8dab0ba211945078ae3166621044d8812d07aa20547df8e0b0ede1b8c71987f89f7f235c60c8c9b193a141469589bf1c2a250435b8285019205642a688c12006002c32f8fbf1a01400e2a386a8a00303dc6fa8ddf193632641cb88ef0dc638cc1324fff983229dc42684929ffb03246c28d8f06523f3c61a83b69ff7378c371801508120fdc2a385910cbe2aa463f89309ff3) (ReplayFast.packedGroup 6 0x1b42ae89fb0ee241e26cecd5b119a20646ce5193976e23342198f16a323356c33c8d9ca31f2edc11b8f169b9b37c464c8dcc9b9337c464c8dc89b9737c464c8dca9ce7300c739518d97da0aac41e518b9af219940ae82569f17301c2a386771f15462660388cd102e3e2a8c3cc07031e3e2a8c2c1070bda1e744255183801e08e40f051818fa6259c39e845499e714cc3c18cf30aa134de4c282151a6e1bd43ed4d21930a348410a4fc1930a34dc7e04d099a1207c28bfc1f106820f6a8bec1f10a4216fa8bdc2f710f21b1c2a14d1f85ee21e44308d1ea2f30bdc363815a9f3b0d547ce88d69b3336641aa4fe38886011445189609ddb110c1c58eed1fc53a6622180451dda1f2a757ceaf08853ad675a84429fbf0e2c2b78fdf15c601a2777c38b008a3bbc2704eeb8716141c7f14d059a0a0e2a785cfe106ee0e2a6a4c18d050a3524519812c9fbb3f74158818c9e3f063478f8f0a99eb33d438e82849d8b0a147628d48972f0c5440a8b9708523baa7f2c31501123f9452981529e4b0c544468f251d313b8e18a8ee302a53c5678a80c89de33bc432a856ea2ef20042b74fe7902a02245cb8fe6a2eb20540448d1916a2130a8b9c81516a20332793cf2707aa205279ec0891e7a3462686c9d31a1a091a67cc9d311ae33e43214eff9dfe274a8b8c9d300ba028a8b7ca25048d3d7e7af8246a2db011428387caa2d701144d189609f271b6c1bd4f4d9e9a3e4a602c82b15ce30125f5c82b0ce22faa8b4c82b08fd459e4158490a2cb20ac02b516390562cba8b0c6650ea630126bac665082235d28afc66504f145763328b22a2b7199437351598cca1e228abc66501154556332898e9e7305e40928f3899a305e44858cd0995f05e42f78caea2a705e45c1515182f21de28a7c5470e6205428a6c547043232ba64ac547028232525cac54715222e526cbc54710ea365a8a5c547023d45262a3869ea28f151c5bd51458a8e0e8a6d9c3f7012636ca8a1c3f7077545061fb82aca27f0fdc4ac513d87ee0b3289dc0ef132e35d289cc0ef03062faa5e8c0ef12522f427f5c0ef06da3faa89bc0ef15d544d6077826a984f2abc4c08c26a2672abc2fc8d74a2632abc5038bea9cf72abc2b68e7aa25f2abc2c5512d955e0a6a895caaf0ead44a62f5828d1b65449e2f588cb192941362f587ed209944962f5848b1729448e2f581e71b2d44862f588c6a23f17ac52a511d8bd62c8288dc41f00523ce288cc41f0cde334288bc41f0a6a054288ac41f07424132889c41f11362e52888c41f0b3d443e20f8224a21b107c0ed510b883e0402884c41f14d9441e20f87ac9dc31cbc1a78ee0a20b1cbc47e8c04a2071cbc1548bd0a2031cbc1ee50ff8e5e27ca87ec72f10fd43ee3978578a1f319cc2018c26a1ef19cc00c8d74a1eb19cc34d8bd0a1e719cc1408e7aa1e319cc4f78feaa1df19cc44350ed8ce60bfa875c6730ee943a63398170a1cf21e416b835ca1cb21e42648542a1c721e45678d1e9e8b2ba43aa844f03353ca657487551e8a3ca2870c8cd140a334286fc8cd002632ba86ec8cd151636ca86dc8cd0c4a325286cc8cd0e8e365a86bc8cd1231435646684f4a1a723340f450d1919a1d92867c2c91dc143365c38ee0a197243c73d50c9941239ea863c1871cf543164098e7aa1871f8c73d50c18206309a85fc20f184d42f62f48c26a1772d8c6ba50b986fe35d285bc56717d542d60b68feaa167154c7f550b191e63faa857c64d1fd542b63358feaa15728ac5e850a983622f42853c58d17a142963008f38a147143479c50a193523ce284fc18119a142761c18cd0a13715a466850998196054284bc989195d42562428db2a127271c64a509188b64132847cb1d2099423602d904ca117025c5ca50898db2365a843cb1f106542161138a6ea10725240665081931a176a83fc4c902b541f60e784baa0f703e43334cf18afa33c283cca1b19e3123467850779c423c427c3cddf0e92136c00a85490bb13ece7078fb29dcb37d47724fa59bd23e927b4ce091ed13a163318ddf1c1e1b7405e8e849deb378c77a4ff99b1e3fe27becde31b6236a47be86411f0d3f3e7098fce9dd3383c7744edf9c1e3b7a7dacde31f693d566ff8f54a0eb37fc00250739c061362838ce0f163541be7078776a0db383c22c506b9c1201c2834ce09076937e66fc8342a0cf37e429150659bf22302831ce0305d141866ef8a78a0bf377c371505d9bbe25aa82dcbed13e941666fd81faa0af2edc2ba50559bf601e2829cde508a141466f28b14a09f380c0d4504d97a6248a825cde50b8937ae6f589d6a09337ac12750479bd618ca822ce130b35410e6ff856aa083384c440503f9bfe243281ecdff030940ee6ff8386a07338243cb50379c1224c281acde3094540ce6f180b0a06338242cc502f9c122cea816cdf508c540ae6fa8264a05337d403250279bc61c6a812cdf50c9d2e565ca84fea047384c5a050219bd6065a80fce150e25407670a849ea037384c37450199c2603ea80bce030dad40567048b54a027378c1a850119c1208ca807ce090c254036704842ca01737fc10450099c260eda803ce130f3540166fc84ca9c37383c08d4ffd9c1e17ea73fce090f653efe70480349d6f37ec2ee4d2b9bea1a7274ece0f11413e3e60389649a03377c51a4ee19856234267dcdfb12dd))))) (q (q (q (ReplayFast.packedGroup 6 0x38845f684d31ec6364c86192871a8e3d7c30f8eed248a053c67c8adf1c2a32c41828d412516380c7aa8d591672370c80d87df000e07fc8a28c90a5173bac3468efd14ee471c7128bed09a63d8c6c990c3250e370c775868d17da3bf47b18a771a8e3bb4922814f19f2471c71284d31b26430c9438e151b3230847108cb1060a13bc6a090190fbe001c0ff8e87228a34ec56f906f1bf6124c5d98b3919221c647aa5289947a466a648cc91191a356c6b1912918ca478474b87910f423cd26a3cca91ebd4a1e775868d1dfa471c71292871d9233146a3528797da3bac776868d1b2a3bf47b18ec911aa473a6a3c7ab19f132c6775868d1dfa3d8c5f68e0b1962491477651c79dd61a3477e8f6317da33246638eed19f2053c9224cb593c63bac3468efd1ec62fb46bc8cd9196a427c8e38eed03e6473c70588d520de22a476452819aee36f46db92851a6e2fbc7c1c43123594a167a68f7aa283324c6e0891b1a4e00546a192111b82246c6498d27002a39448ce8cb11c7a15848a08b7721ae3e3416087d91e12269420d8a3d0bfa4a147c192811962337466a8cc720620da44778fcca503471451192811bbe329c6cd80431a8d4a06834853f24fd3e0e6e08e51233a32c489f8d4322223e0c66591c5144608b430592831c6a0e3c9404f83993a391464d906719323704728919d1f2a45046888d431f0632c48a0910d19223234636911919b2331c6918db307a64454651806116523f327c1ccb12222370471a9027205636c4636838f22323e0c66a8cc71fa63f32942cdc11ca246746588d3aa4ff31b488c5283a2224a0c6cd83d324fe405a941cf2b158a4a0663f91c1214549fe39b91149a4735841fb82e301b5389e7e88e271a46436293ed0191d123e6293dd17d21c62a5468d52798dba33da93bce1524ea33e436e9070a4eb25041158f9ea4e73cf47388c6d1a0949c6718919c9a9b45f468d4d199a9a3462937cac1237d49b63b481c51432370493583b324d9496e6258f4f1f56496c9278e6f1cda3f649378e631d6149be8be8f851a3549b66878da307f23ebc7f8526b8d5e370450c91a11e923caa934d17f1a3d497692e8d0ea4cf3d4c77f52339b2648ca932c8ef04be498e7b38f3ca4c31be4806525f9e0615c492ed11307f1496e7148e631d6245f292ccf49204d42068408ebd1ccb45fc7325257983242da92aced7210645cc0088f66a4a7370c62852519b863962927cb8d1722493659c91949e1731b4785524b93a2473a924caf9183e1d042bf90c31ada46c2923c6d11cf549166ca91cea48721bc920cbb5092548fe7388ec51e4e08ec79e523da23611bc81b523b817a418291cc42121853ab62d18eaca46f45bc75a52359ebe45b2919d0751eaa13a46fe52319cc63ac2917d083243148b657c85a3226e387478a802b1b16432a915cee31a3a48245ae8bc722f548a68968456a44f3bfc912d1f51ea5488e8bf8bc71a3d48866018bfd240245ca90fcbfd17fe40443f3900ea43b300c5fe8c190b01486e5e3917d1a3548661268f4f0cf63afe75f91f8a42f3c3c6cc8f299e52389290ac67b1d7d481e75e8ee3240d484e72880150e4a417a908cc6118c63caa907cc251846483678a8f791e53332c710520ba4162f345e38c6904b619047948f4d240a3992905d20916ba2f345e38c6902c245ec7944c499e5231243aa8771033531266228c491a4948267e08d08a40f19ec7bd52059d7e45fa901cdbb234148060cf8be9144147fe4d29066a3fb36ec16082b323f746847168f74a3f32f1c7fa51f7a2fe399270bcbcf179a3f5c1378e16a3eb309461185a31e5947ce5e68bc722fe31ac6348fd91cca39b27fdce0913ca3fea678c06d0aba27ec574875505ae23943f28cf09c2f2ce40368e169a8f378c6a34f8d9bd23e327bfce091efd3cee6f48dbb1e753a966038cc51d4941e6036855d13f62ba42279078a3e301b42ae89fb0eaa01446784f419bc636dc7a051ef9b0e37bc218865c9eaf383c7ab4f6b8af637d47b54e5b998e396a7c7cd5f105600347c751ed974a20ac0259056a3d7357c3328b711f1d47a66b086650fe61df277dcc2902f22afc77d505b8a8e0dcc82d51e79ac203bc4f4877ca3cb2f8407781f915e1478e6b08aaf0c921df28f0c5eb14c6036a8efc41f09a2036a8eecd610e5e017c3be51db9abe19cc3e88f8ea3b330a4466852b1df5475e466855720b54756466886d01b5474e6af82131f1d47466af83ed1f1d473e6af82031f1d4736614834b1df5472e61480c31df54726614872d1df5471e47b905aa38b1d3482d4d1584b6378c41285711a293f3e6c28fce9db713044938eda9eef21345d98f769c9f367c6f4857b1c9d3a866f788e91d41470e70886aca383384415f51bf9c22070a8decdf3193607428ddcc9b1be629328dccdf1130d3c866018f20a36f2ff47028952a36b37b405d51b39b0e37bc40251b19b0e37bc03751af9b0e37bc23651ad9b0e37bc13851ab9b0e37bc32e51a998c6378429b51a79bde325c2e951a59bde325c53851a39c1a1062651ce0719461b0a8d0cd9f1bd225d2741cde91d05467e6cf8de914fd31466f48d9f18a146766f48d9f0605466e6f48d9f0bc146667028ca10525329e6508e05104537de64e8df7194e0bb26fecdfd177e2bda78bcbb70a8e186478b5197976e17ac09a8f16a32b) (q (ReplayFast.packedGroup 6 0x3d4c7018fbb1a3a47e48bf8e6520fe31b463b8c7318f24abc5d692cf25da45fc83f92af1a3a399440692b117e23c22967c5a31ec63bf47b98d051ce2420c1268e2b0c8223a487292a11a9e2d1c05292cf1fbe3c547028d3d1b7e43c441b8b351f2e4ac45fc91a7074a3c3a97bd0831ce237042338ed71c0614b421e8ec31de640cc69e8b1125ed4ac65d68bc5178631346238d0117324ac2976d2ed1dfa36649788d171c424bcc75e92ff25da392475c8efd25e2366468b8e2125e63af47bd867b049a420c7388d0519424bb47248eb91dfa4bc46cc8d171c424bcc75e8f7b0cf609348418e711a0a3d8c57c92b725f63c2297fc16125094bf660c8e9aa5f72fbc97cc131235d4bde78283c522ed4bd677e8d991a2e38847b18af91b023fdc5f78f08a5e73bf47b18af91d7235042338d1d1cca4b7c2a4816125e636047fb8bef1e114bce6a78ed71f763d34715824d210639c475f92ab25b245ca978d2ed1dfa3ae49668d4108ce3b5c7b18fbb1a3a4bbc75e8e6525be48140b08e2b22e60932968cd3d22ed4bbe0b09284a59b4b345f78f08a59b3bf475c92cd25de3f046848b5d1a82119c76b8f6315f2347430291b11ad6360496f8ebd1ef619ec126825b22f64b648b952ef8a924aaa966cefd1ec62be475c8e491a3a34147389083049a19ec7bd8ebd22fe399412d90e51b02353c8d88c31215a2ed479352058da24b9a650c54925554b7e68e917f04b64392976d2ed25be38146508fbb1a3a31cc12d8c7902c248147b9874f08ce3b5c94f92971ea6380c7dd8ebf1a0a19ec7a68bff1a6a48649159225153a2d1c0528a811e0a45dc9078fbf1a7a22b405492cd1e1d48167389083049a19ec715920521063eec90c929f252e3d4c7b98e03153a2d1c05292731fbe34f40548f0125de25dc9628ec90ede4a7c94b8c9b19324b1c8158e0b09ce3c247938f0f17de22b496852ef8b464b1478a52ed8a924a82975c4d31b26430a974cbef1e114b9e6a78bb5215936be60f90c29b5b327c64c800b0f9e325471b8dad1b5e40fa972cd6b21594b367808427258d4b7e7b9874f08ce3b5c7018c9f19324b7c12690831ce231b4639825b18f234149158123168e4a949669176a5c7333c66692e1a5b6366296fcf730cf63afc73890830cf63dcc68e8c7304b631e49679204a5b74b6c7124ebf98da3afc68252dd9ef23c5496dcc211c414b665da8ad721594b5e5f789b7235d4b5630283c925a7388470e52d198323ff2902d20521c94b3e7dd921918da380c64f8c9902462d1c9528fdf259b3b04965cd3d1de610f2964d2a11dfa3d8c57c8bf71fee46c41158f6ca58f326c64c902d0a824092962cc9b19321dbc4d7902ca5873064960c7fb1d354afe39f864520f14af679b919ca577168c30283c91e594ae67128ec9106a373c11691d90bbe406295bcf730c0a0f247b652b58cf63414749ce93049934c668088eb174234c2959cebd22fd4ac65d09078a55f313472a8c4723e33d145c68b91172647c267fcdbf13821c347e98cff19214ab67af8eaea55732b491a52a99e02376c63d52a79d7a420c69f8f7aa54b35042338fbb1fba3d9c917d22f1a094a8e3f89078a5434a7c656916f22d54a7e7dd8f1b1e1639c4917529d993e32646eb9042a3bf35848ef529b97464a6606c826ea52f42146568d0ca52b0b048cd4cb598d631a486c529399523aba658d20916ba2f345e38c6b18d23f648bd8e6ca50f345c34652419c921a325edcbdb24814a363a0860521854a2e80d8c911ba638ac78f8ee2a3772ce46fa91bb06be3a4494551bba0de20246e18a3d25120fe47489107222e001c8dd52919b86466a76dceeb0d1a351c7768bed1dfa3d8c0f9928f1b22473c2778bb31db61b449484edb9dd61a346a38eed17da3bf47b181f3251e36448e7814f19f236646108e211ebe2b7c46a8ec90c3e382c76d87411dde0cac5c68fc11a122d746ed873f01b24a3276dcbb31dd6351c77681f30d1a3bf47b184ef17da3b6c5d98eeb1a8e3bb40f9868d1dfa3d8c2778bed1b22473c19a84929db738946638493109a33e28ddcedb23754a2e6e19288a51b370c8ce8e9106be001c8378f5b10fa0da48bd8c48a51f3bf47b1897717da38947b68cc71e1233e45f9884d029e39da8e3ceeb1a8e3bb43468efd1ec60c142778bed14ee471c71284d31b26491494784d314ee355c92185151ea94a3e947928d17664a42946ceeb0d1a3bf453b91c71c4a134c7b18305251a4a2c6d48eeb0d1a3bf46cc8a77238e38946108e2117da134c7b18d9321864a1c7af861f1c2a32c47018f5b0fbe3d1c944528d9eaa354c59c928b1b523bac3468efd1b3229dc8e38e25184238845f684d31ec6364c86192871a8e3d7c30f8eed248a053c67c8adf1c2a32c46fa928d00161f7c64892931e9a18147778edb147a4a241fc8e51220e445c65a880923754a4e53b8eeb0d1a3bf48e38e251b323084710928d1ef63af48bf8d1f00d63bac3468efd1b3229dc8e38e25184238845f684d31ec6364c86192871a8e3d7c30f8eed248a053c67c8adf1c2a42847038ebd19621f7c7ad892d251636c46d48a8109de0da477784af2022124c6f28baf1cca312448d8c7f1e554a4619a8492a51f2efc5dc9074a51b4a2c6d48eeb14ee3d7c6588f47251132462ca91a6a5173bac3468efd1b3229dc8e38e251842) (ReplayFast.packedGroup 6 0x15249964be5a65a4c8c9768f731dfa4b347b18d991a2e2be471085492556075c0688be51ad63a3c7844be5a5b242b471d8be525f14cb69918bc7265a31b499b9323178e4cb4976933118da3414126867b25664cd49398bc31caa31347a28dfb1c0604ec9678ec4a67339c479353379a0a39c479352cf9936327464c8c7918ea4b3a99ac8b525d94ace83f8f7b25654cce7639070a6632f1c8418e7118da3412997cc9b1932376c815532da6464bb47b98eb91dfa35047b184671dae4cb49558a2f03ae034497292af20fe45fc75e8f7b0cf648ac9918f731dfa3d8c976932d2556075c06892e5255e41fc8bf8def1bf6380c98e904b255204fa915cf0504994b9657c8bf5175a4b948d8532d9ee64c8c9968f731d7235042338ed71dfa3d8c99192ed1bf6380c9808b5d193e32648418e7113ca31cc63c922b18ea31e463990831ce23dcc75c8d4108ce3b5c9768dfb1c064c045ae8c9b193a4cbc9918bc5178633fa997d2af21ce10748bb8d3d0152400c8328f81047645ca915cf05255227340548d3d22ee4cac95790e7127a48ac7b3532d849a19ec7bd8ebd22fe2794993532b9ee63ae46a084671dae4bb470192d122e54ca66ab8f66a64f3bf47b18af91b322f0c68e8c4d1caa41fc8728f451a9e36045fa8bad215a46c47fb8c311f3d4c8e99193271a3a39949778ebca64f4c045ae93231a3a399475e92ed253e4a5c7a992f115f24c9c12d854922f64a846c081d723622fbc7845327a6022d749918d1d259a4bd412d917aa64b3bf47248dfb1c06326c64f8c9903820af451d8cf925564c3c93992a9139a1f7c7608fdd065224f47648fdf1b7e0e9421390251eb640641b789c11b9e4382965c42720494c8e9808b5d22f23474732932325963dcc3a784671dae380c97692af262e45ca991c24d0cf63dec75e4fa596223e9298bcc7518f2420c7b9874f08ce3b5c6fd8c9b193a326415e813b262e3c12965d2af1d7234747328ebd1ef619ec1268d4108ce4bb470192d11d7235042338ed71a3a399475e8f7b0cf645cc12652d198ea31e48418ed71bf6326c64e8c99057a04ec78293179f024b3e83282bb1a22376c81552eda5da4b3c98b9321262e2f1c9808b5d259e4a7c94b8f531c0641fc8bf8ebd18da4bc47bd8d4115f219ec233824d1dae420c7388d051ee64b44980931718da2f1c8418e711a0a3dcc77e8d4108ce31e46398b5d1c064b2c8418e7126024c5c83f8c6d1a82119c76b929f252e3d4c8bf8ebd25e231e46398b5d1c06327c64c89e521ce229c20e8f6722ee34f43888e3724554b2e9558a9d0bfe0f1438590e71ece45dc76492cb1f894b4678292d113ca439c6ed8d8126122fbc78452d1a5da4c0498b907f18da2f1c6828f731a8231e4639917f16ba4b3c6f78e0325564c7482590e713862d1c78c92d0a6432f1c94f92971ea634749578bf5175a4ac4406878f10062cd47b192f122563bf475e917f263e43944f292a1257646c48d78d6b21e2037456b8f89026238ea98fd12b178e353c6c090f123623fdc6188c26a6133bf46cc91b11fee4c2298ecefd253e4a5c7a98ebd25e22be498e8d2f19f237045889304a63b35dc6c18ec9263726bc98ccb1125fd4c3693a91b0a4573b0470292e722e54c5e68e8e651d7a4c5c96792ed26024a7c94b8f531a3a399475e92f116ba45e495790831ce2376c5408e031936326491592cf25da4c0494f92971ea634747328ebd25e22be45ae9179255e420c7388ddb17ea380c64d8c991ee63ae477e8d4108ce3b5c985917b13ca4aac95b91b11b063b246398c79261a366c97b8fc4a61b3d9c2ff8a431e0a45dc4d78d3d261a40b2915c74f1d7e119c33d8ed7261e31b46398d0517fe2f345e78bfd1a6a4c4467f922b1e0a27949508fbf1c2a1444456920f1e1e3714213902d09ba03a4761915326294c5e126867b1ef54c5681993139b624062988cbcf179a23ac3f8826ea61f392475c8d04a61b3c04054530b9d7235042338ed71dfa36646ed8bf5253e4a5c7a98ebd25e22be46c082e11fee46c478293099c4249d468b8cf90056182c7648dc325fd4c067e08d08a60f341473852cfa59e3af4983930099ff191439f826ea2a3454451c5301849a19ec7bd5307a53e4a5c7a992cf1d7a4bc45408e031a3a420c738930721064a7c94b92ed1ea64b3c75e92f1101a380c6268c471ee63ae46a0928508ce3b5c98092af1bb633fc5e18bc525622fe467c8dbb1e3a41e432293051e0933fe7b98fc11a122d7475c8efd210634744748cff25554c1e3a78ebf260e3d345ff8bc717fa39249048b5d18ee31cc63c864111d245ec9508b47014a3efc8bb920f1c2a34f46df88371f2e469a983d0831ce231b468253058c164bfa951c8eb254533fe3208cff22f636fc0528ec899ff3f046848b5d1a82119c7388e031a3a327c64c8c7718e631e4320917b02462d1c0528f6722ee3b2469e8dd3106e1c447cb8e371d8233fc66b91a699ff33fc87053038dba419a980cf731f8234245ae8eb91a82119c77e8e711c06327c64c8c7718e631e432088e921ce4aac0918b47014a3d9c8bb8ec91a7a36fc6e98cff106e1c447cb8e3721c2469c66b8ec0994316bc21089ad24194bfe64d8c99257a40b2979c7fb1c354bc694f92971ec6489477e8f7b1ee619ec12690831ce234146668ccf1d594b3e94f929725da))) (q (ReplayFast.packedGroup 6 0x4c5c68c5121a546439298bcd5710de42b2967cdd3028e454c80c5309a5de4c8c94f92971a3a412c9578c6d1cca3af47a992ed25e22a049848d1d1cca3af494f92971ea64bc497792ed18da412c957874f08ce3b5c991930116ba4b3c51d82bd254227948bd8d811ef619ec12690831e0a4c5c738845d1a0a3d9c5e68bcf22414b3e68e8e651d7a4a7c94b8f5325e22a0413d880d25da31b45d7904b26464c045ae933122f62794950921f1a0a39c4841824d0cf63dea984d309254228ec99b8d051ce2420c126867b1ef54cd62a58fa0a6632fd46c0932517732eec5dc9012a5a33704953533797fe2ff48084ebf9f763d34715824d21063afc73852eda61e4b347bd504ba6022d748bc52ef9a3a3dcc75c92ef20962f0c5e292ed266e4abc9688641266235042338ed722e54cc6126867b1ef63af48bf92a321c94b467b98eb91a82119c76b8fbb1c5645cc12653379ee63ae46a084671dae4acc33d917304994bb6976904b25de4cdc9578a3b255623a497692ef20964cdc9578a3b25560af47b98eb91a82119c76b8efd1ec63eec68e8e2b250a093475e90831e0a45fc96889e508ba43947b3886f25cd4cde7b98efd1ec64c045ae92b31e9a23a432092ab21ce2f966a792d8a5db412c5e28bc325de3dcc77e8f63101a4bb45d68be51ee63bf47b1880d26022d7499b92d91a9e4cc432090e725622fc478453319e9a4acc9588bf11e114cde7b98efd1ec6203495588e91e9a4acc9588bf11e112f9671d8bf11a022e645d0826ea5db412c9778f731d7235042338ed71dfa3d8c9808b5d255e4acc33d8f4d049a23a432092ab21ce353c96c9172a5d3469c7169294a0974bbc7b98eb91a82119c76b932326022d7468e904b255639948bc8ebd255e3dec942867b0c8209348bd92e9147645ca974cf731d7a3dec33d824d1d7235042338ed722e64ba47b98eb91a82119c76b8ebd1ef619ec1268efd1ec60b847828baf210620349928be525d94a9e30592bda57a3ec2974cbf11e114c966808ba725452f967b1830504f62eec5df8bb9202635b46c28ec90c963d9c2a5900aa5db3dcc77e8f6304f620346808ddb0fe223ac5d3826f17762ee46dd92ff202626bc6c28ec8a547313462392a2a0974bbc984512184f6354c4758ba304dd4c2668e88e91cca4a1475e52ef9ee63ae46a084671dae3bf47b18a8115f236649918c9b193a37bc63c8c7525de4aac95b930925f639fc80692e51bf61704957907f256645fc33d824d21063e0483281bf2242412c98e9172a6134bbc9558f731d7235042338ed726022d7468e8e6522f23af49578f7b0cf609349848a3b22e54c267b98d1d1cca3af47bd867b049a420c9808b5d1dfa3d8c57c92b717ea46c46c0917b1af634dc6bb8d9925ea3b248d78a811d72350423393231cfe40546ed8c411c42345c4768f6705824c247e2531da1063dcc75c8d4108ce3b5c77e8f6325b212bc6ab8f051ece27ac98e52fb81ba2b5c68b8e3b25f63882984cef723414bbe7b98eb91a82119c76b8efd1ec62be46cc932326022d744f292ef264e45fc75e8f7b0cf6093498490e726424abc5fa92f51d9245cc7b98eb91a82119c76b92eca5df27949808b5d1a3a39948bc917b26164aba984cf73264e45fc75e8f7b0cf609345e28bc31d7235042338ed71dfa3d8c57c827b1b324c045ae8c4d188e353c6c08ba31bb64c2c67880d91e0a4c246c08f731dfa3d8c57c8d99240a345c7108ff717de3c22984ce3b17de4bd4984854d1d914bb696882bd1d954c2e7b98efd1b323d8c57c8bf525ea3b2475e8f7b0cf6093475c8d4108ce3b5c1708ecb26154c168378e5f25294bd66c18ff7236238840158d16a6473eec9918bc725ea4c149768e9398da058474952eda60a4bd497692ef1d794bb6976932325ea4c147b985492556034475c8d4108ce3b5c77e8f631f764b7c0b092e71c5645cc1265305a6462f1c9828be51e323af25f2cbe5260a4bd49918bc725da37ec7018fbb1a3a45fc83f8c6d18e631e46828e7121060934715864121ca4c949508a2f168e49cc7ef92a9015234f278ccc6d265b34147bd92cd9ce24cac33d52f98e9e119c76b90831ce24c3c9508a3b22e54c966a78bc71a0a39c45e18e55189a3d145d68efd1ec642b470293251e4d2f9698292f526462f1c7dd8c6d11d23a4e6828e931c554cae841824ca60b4bd49918bc325da37ec701930116ba313464f8c991caa3dcc75c8efd1a823d8c2338ed7260a4bd49958ebd11d24a12995d2f526462f0c7dd8c4d1caa45fc83f88e91e8a38ac995824ca60b4aac51780d1260a3af47bd92850cf609348418f051ce231cc63c8641255227340548d3d22ee1ea45218b471d923d9c8738dd31e8a40fc5d68d5b21594c1697680d1145e3ae46a084671dae3bf47b192f526462f0c7018fbb1a3a313472a917f20fe3d145d6879f215a33e46a790e50c8238ac6ed824d1e0a370498252f5a5ea4c8c5e38be518da34147388f26a5eb4bd4126867b26462f1c5f28c6d1a0a4bb497c92cd25424cb46fd861d1d8a3c647bd8ebc9e33380c64d8c9d25be31cc63c8c75168e41947ef82bb1e3234f297ad323178e2f9497692f9259a4a840eb874f08ce3b5c94f92971ea6420c7388d05199a333c7568af925ea35ac97491b0a5eb4b648b952cd97ca4cb4966930f25ea39c495392dea5f3) (q (ReplayFast.packedGroup 6 0x3dcc75c8d4108ce3b5c7bd867b22e609329afcfb11b314d767cb931b83724692940cf731dfa3d8c57c8d9924ea4bd4940931b1d914d6e1b48ec8a6b3369c7e55357982a053c74d4fb1893a161c96d530b975e3dcc7bd867b049a420c75c8d4108ce3b5c77e8f63101a4c2478492c905c23c149859285037246940058f011bb6182c7d853519b763f2c0058f47233a382c4d78e9b1ffa3b2461b9350a61b2fdc98653559ee63bf47b18af91b322c9449292851d922fd497a53538d6e4d463d58f9ea69f3dcc77e8f6312ee32b46558ffd269b053c95653139ee63bf47b1880d17f2376c68089771b324c2478485ab1c363a6c93a8e0b079a4a147648e191b7a0da45b78d431f2a4c4c813534b8d4a419a9a3cbaf1ee63dec33d824d21063ae46a084671dae3bf47b1880d193632747848bf125924d1c680813b057a376c7c08f0511de31ec47a8e4526931a940ac9064a68f2fc47b98f7b0cf609348418efd1ec62be475c8d4108ce4c2464d8c9d1bba291c46788dd1f021b7483381bf14723e5c763900120e24a145f68d87178346ac6b490b6a5932fc46fd88091a0223747c04e93938245da5f3cd1d1d7a399296fcdbb1f954cf630588ef25fd4c26984933d25be058475f4c41a2ee4c8e39d8cfc999b3dec33d824d210639c46828ccd199e4b4a99cc8971f01388e7bd867b049a420c7388d05199a333c71152dfa67a4b7c75e92ed26121524950933d25be3af499c874f08ce3b5c7bd867b22e60932977cdc325dd4d1606e8c1721854ce699c933d25be3af494f92971ea64b549788a8115f24d1499192d915ae35cc6b5900d1a5e46cc8d88f0f18822f9c6cc928d1e514b7e99e934526722f1c9849323253e4a5c7dd92df18da15247498d051b0239c49648f271a9e4b645e08f63115a3c3a964d2a1259233e299ecf7326124d1467c8efd1b323d8c57c933d1c762fcc9a3930d1d7235042338ed71f7605847159173049946d62d784211f3d4c366c0930ca68f4d147b98cf9267a38ec5f98efd1ec62be46cc933926124b7c2a481611d7a4aac94292b71a5e4bec8d78d6d1ad604c48568e2117d248e468b533da67a3af47b98efd1ec62be49a28cf926724c242a4816125564a1496c8d6b1a5d4cf67b98efd1ec64ce498492df0a92353c96c92aaa68b4ce49a2933d26122f1c991929f252e3eec63685491d263414738934726722f1c99e8c6d1a0a39c49a28fbb26123a4c6c08d4f178a2f0c9918c9f193209ec5d18ddb04de2ec406c90ad24e63814273860b257a3ec46d38da906de38dc793904310de4a929a3cf631dfa4a847a992bb1e4e2f066c08d4f17822b5c5da90b11fd643c48959347155e165a9a3c0b70892215c98891b31cfe40348098c410c3a4d1c5b691b4a68f381c5ff828ea68b4cf498492df1d7a4d1499c933d26124b7c75e81611d7e4a7c94b8f530a924bb495092d525e22be496c8d6b23622fbc78453458e9e119c76b8f7b0cf645cc126534398da48ba96acbc71ef619ec12690831ce2341466692d4a67b4cf47b98efd1ec64ce49a18d4f25b238ec75c8d4108ce3b5c57c93091f7605849a29309267205847b98efd1ec64d0c6a7933d25b23ae46a084671dae3eec95b8e2b22e609329a2d3111c5645cc1265343a67a3dcc75c8d4108ce3b5c77e8f6315022be46cc933926124c8c96f8ebd1ef619ec1268161250a4adc97d900d22e64d0657c92d91ae635ac8d891b317ce310499fd28d1f3d4cf69848549255531d63688d16a6734ce49848c7502c23afa99dcd8b2089388e2d7842125a5487e05381ab074a4b72890c4e71b764c8263ad3391a3a399475e92ed18ea4a8494f92971ea64bc457c930926022d74890921f1e114486636825b22f6360489091b117ee3c3c7118f7aa2434a7c94b83c9115a181490b521f9a3a4c045ae930904b645ec6c08c6d2672399475e92ed18ea4a8494f92971ea64bc45408af90e9e119c76b932317de47bc7fb91b10a2218147bd8d37241a19ec6dc824d210639c4682921f22e637ec2578f0526431dbc95352d5999e4b5263ac54926114b8e971932c977345fc872522f8e9e119c7dd8ec51f0248ba97cc17722561c7c80a8e7f0df21d047c45339a6022d7468e93391cca45ec7b98ebd1dfa3d8c57c930925f2058494292b71b0246c45f78f08a5f34c242a492aaa607326c64e80bd26054c465f78d8123614ce612d9308a5df26bc95e5331a4ea33e2984d30926622f1c9778c6d1a0a4ce2998d2ef2646347482592af266231b44748e651d7a4bb4950931125f2093433d8f7aa6234a7c94b8f5325e22a0499b8d0526214cce9998a38a62339c4841824d0cf63dea998d2ef20964abc9808b5d1a3a4cc46368e651d7a4c4497789e525f2093433d8f7aa62345ec7bd867b049a420c73893111a094cc69778ebf20964abc991930116ba4a7c94b8d1d1cca3af47a992ed25e2203413d93311a3a399475e92f1150231b499189e52542487c6828e712106093433d8f7aa66345ec6c09331174a2ee49515309a5de34749848bc717862f146368d051ce2420c126867b25663dec9578ebd22fe31d432092a321c931d69848bc725de31b46828e712106093433d8f7b1d7a45fc95992af18ea31e45e28bc31a3a326c64e8ebf264237ec51d813b057a3b149399065057634448908bb513ca4a8477e8f63265e) (ReplayFast.packedGroup 6 0x4c9c76493311ece3f144e68f01265e33fc8ba52a99c5606e48d28cff00164aa48ba4e1f99f202fc7c081590d4a41940df8e4508de40dc70f935d1c553b3e95190e49c3f2f9c9558f731dfa3d8c57c8d9925ea4d6c99353319ec6355c8568e0505ca40c471289fd198e373c77d536da38a3c245f392ab1ee63ae46a084671dae3bf47b1880d26124c5c9b6933126da47147848be725563dcc9848e1f1d9e387c7018f731dfa3d8c5f39317178a2f0c9558eb91a82119c76b827b26022d746268c4720fe4acc8bf867b1d7a09348418f670fea097c22e8ec921ce3c146a78d85261633c2767d2af17e23b3c9c2935d1d153b3e77e8f63262e3ae46a084671dae20347dd8f4d1c564acc12692af26fa420c15e8ecf1ecd4cc667c9331256619ec7a681b9049a4694841931300163d9c782845d25514cc695781c126fd4e1677e8f63262e203475c8d4108ce4abc9be813b057a3e046a4845d1e793a2e1af81bf1ee63ae436e8e5b1d16277484e4e1fa6da3c2470f8bf1255e4acc9c28f4c9c3f4db47b98efd1ec62f9c98b91c52556203475c8d4108ce4c2470f935d270a1584957937d206e04ec818853f02b242744cc8d489c3f2f9c9558f731dfa3d8c4068eb91a82119c9848fbb193632747a68e2b25660934957937d210604ec7c086dd02b21a9470f90669eff2f9c9558f731dfa3d8c9848dbd20023dfc5b78e051a8642b463f8d5b2069387e70f9036a6db3dcc77e8f6317ce4c5c5da91c51e124aac57c8eb91a82119c6cc930917de4db4940933125ea345c71292af1d92388409d81c11b9e04c47fb8cf9235e35ac66390ad1c0a4764403863f206249dc3fa8d48a38b3c245f38f731d7235042338ed71dfa3d8c4068dfb26fe4acc33d824d22e62f9c6fd936d1ee63bf47b1880d1e124dfc9598f4d261206e48d2800b1e2e4d74296867b049a420c64b8bfb25563ae46a084671dae327c64c8cab176a4c5c7b391c517ce3dcc77e8f63101a3c246fd937f256619ec12690831d72350423393171ece2ed49b68f4d178a2f0c9558ed704f64c045ae8c4d188e2bcc9648f05270a380c12f87f521ce3b246a78d8519e1471667c931318322fcc782845d1d8238144cc90ad238a35c46d68be1216d33c65d180d919e14e165f392b30cf609348418f731d7235042338efd1ec64c5c7b39309260206e48d28b6f1a864d7429692ab16ba327c64c8ec11c0a2664973909d21ce36f45f38bb500f61584027852d25563dcc77e8f63261232b46658d1705de14fc36890a3207242b46538d5b1f8a4e0a98bcbb5262d4e0e7a0903527030e3c8e0537fa55e2fc49be536d9e122f9c7b98eb91a82119c76b8efd1ec620345f7937d256619ec126917326633dcc77e8f6315f236647848bef25ea3b245f392ab26022d745da92811a2e38840988ff7235e35dc6b58d81215a439c702836926624ae67128cc725714a065da8f0917de2fec57c86d1183e42b46b88d6b216e05148d5537da5624aba5f3d2ab1ee63bf468e8be71cca3af49be935f250a4da4784537d9ee634747328ebd1ef619ec1268eb91a82119c76b937d22e54dce5138a9f25b54da670a8f731dfa3d8c57c8d9917de4bd48d78ec902620cac710537d9ee64df467c8d1d1cca3af47bd867b049a420c75c8d4108ce3b5c77e8d991ec64c2478493131e0a03dc9b48bf31ee634747328ebd1ef619ec1268efd1ec62be46cc930116ba4c349b9928122f54da6942935d09ba4da42a6845d1d923d9c7b6936d0d6e3e7a9b4cddb18f54df643e8d1d1cca3af49848f0926fa3c247b98d1d1cca3af47bd867b049a3bf47b18af91b324c045ae8bef25ea3b249b48f731dfa3c245f78f6315f2366497a8ec910fa34747328ebd26124c045ae937f1ee63bf47848bef1ec62be46cc92f51d9237146ed9374a6ff45ec6c08ff7235647bc7108ded26ee34da9bed28526ba0d7c9bd8c9320e23e6445291a500163b446ed8feca6f71c940dc906126f338bc8d25369a6d20da48bd537785de14fc09e923ca6eb21f46ef87251ff53db660c8f731dfa3d8c4bb8cad19562fcc7af8eaf13a236348e78ffd1d3a257423290c31ed94dce60c8f731d7235042338ed71dfa3d8c57c8d9924ea2fdc97a8ec90a9a3c149b8c84d269d4dbe4e892aca6db363c60c84d326d71eac86153699c06420c7b98eb91a82119c76b8efd1ec60c1457c8d9917de4c446c092f51fee3b2471087f50a9a345c7b38f051862354c9b3ca771ea94d961939060a6c733a481b53139ee633e47848bf318323bf47b18977195a32ac426934f1ebe3abc0a781f31cee473c6168f6c9f633c247b98eb91a82119c76b8efd1ec625dc6568cab21063c147c087fb1ebe4d5c757535591de0e5c772535191aa4ab29a3d30326c302f40df8e3d20c12f9e5f3936125562f9c7b98efd1ec62be46cc930116ba34749a38e6522f24abc9a8935519f24c347d89284a6a34abc7b98f7b0cf6093475c8d4108ce3b5c77e8f6312ee2be46cc930926a24c2c957535199f230649868bf903824a141708f051bb64d429a3cf7325562f9c7bd867b049a3ae46a084671dae3bf47b1897726022d7468e8c9b195a3264655917922f64abc9a38e1526aa33e460c8bf903823ff49a78e0b1bb63c147af88ef205a3abc1b789d11d920cac15290e0a68f2ebc7b9934719f230640e09312a6c3)))) (q (q (ReplayFast.packedGroup 6 0x47147b98eb91a82119c76b8efd1ec62a046cc8c9f19323f1476490731a2e38947108dd7207e380c4f58f43095e3c12745ca3b255d4dde8e28f731dfa3d8c57c8bef256e46c2986cf731dfa3d8c4bb8d99195a32ac35591b517e6306470d8ffd08ca3d7c7108eaf1a2e302c3a090c2a6632374680536da38a3dcc77e8f6315f24adc8d750738e82307c5a590729d9f3b3c6cc50739b16430a964cc190da24dae6c5936aa6533af45dc4f6d9ee63bf46cc93531ed92f9e768909a99e31c9429f9061206e38f42b04c75976a2fcc57c9275236246bc6b58131215a31d471052b1a55e2fe40e092b0a5374abc15e937e9eff2f145e18d1d20fe439495192aea6d32fbc97a51c5a5563dcc75c8d4108ce3b5c77e8d991f763c248e28e1526be4da4715824d22e64dcc67c8f6d1d9e3b228e2d2ab1ee63ae46a084671dae4c247dd91c51efe45cc1268725253638ac0dc91a500163b4467891c526123dcc75c8d4108ce3b5c7bf9173049a3eec94d8e2b17ce06e48d2800b1da24d741af85610f864ca47938f0925563bf47b1887d26f6324c5db90711f320bbc7f68787213a4b247b38d57215a381483491cb0a1e373c48d907299e333e46788ddb20bd3b3e19582a525b54dce9b98d98a5374ca47018f731d7235042338ed71efe45cc126867b1ef63af48bf8f271e122f9c5e28bc325563bf47b18af904f6366468e8bef25ea3b242a687f506d245d47b390e51aae360494d5329a38a2f9c7b98eb91a82119c76b8f7f22e6093433d8f7b0e4a3c9c78492ab1dfa3d8c9848fbb265247145f38f731d7235042338ed71efe45cc126867b1ef63af4392917f1e4e4aac77e8f6326123eec68e8c9f193221f476792ab238a21f47b98eb91a82119c76b8f7f22e609345f38efd1ec64c247dd8d5726da37fc95591c510fa2f9c7b987251e123bf47b18af91b324c245f792f51d924cc45db906116ee086c71e90d71d8e15848188ca7198e08b47cc536d9c564d749bd8561176e4db48184ecf9ece3b3c8728d4f261a3c247b98efd1ec62be46cc93091fa23ac45f792f51b023b247fb91ab23de38846f693771cf94c36715935d26f614b45db936d1d814ca667c8bf319e24ca475e917f1bbe3dcc77e8f6315f2366468e92f5261a3b248728dc512363fea994ce2b26ba4dec2b08bb7206e40c429f8e05213a42b44cc932899e33c245f98f271ee63ae46a084671dae3bf47b18977195a32ac6fd827701ee3e048ba87fb26ae3d7c757536d9c0a42b27bfd1c517ce3dcc77e8f631b324c2498b8f7f19f24db46788e8b27123c245f98c191ee63bf47b18be7262e4aac75c8d4108ce34746fd827701ee3ec4126867b1ef63af48bf8ef917e63d8c4bb8f671f021fd43fd93869df33cf477c934f1c4a48143d5935aa7131c940dc91a500163b446ed905e99e33dcc77e8f631b322f9c7bf8cf926da306498b8bb5238a377c78492ab1d72350423393091a3a33c47b98efd1ec636645f38f7f19f24db47848bf3183247149558eb926123eec68e8dfb04ee03dc7d8824d0cf638ac7bd935d1d7a14b4027856122fe4e245f98c191ee63bf47b18be7262e4aac4bb8eb91a82119c68e8c9f19323d9c7c08ec10ff638144cc8e1b25ce38943d5938521c94e2679e8ef9269e389484e87ab240a14fc76490e520723f146534cf199e24d74296804f0ac240dc8188e0525ce42b46b98d5b271238147b98efd1ec6327c64c8999207e38946e990c30f563b229c4cf67194e420c126867b1ef63af48bf90e50e4a05646de8ffb1df20e5c79e535ba6b643929c3cec91d360f3470d53859f8a3b229b6cf0917e62be494092751a2e46bc0988e209eff3dcc77e8f6317ce4c5c8e28f0925564c2443e8f7f26da3dcc77e8f6317ce4c5c78492ab15f23ae46a084671b3234745f7928125ea345c7648e210fea0da47fb8f671b02420c90a90e4a6db3a2c9ae937b06be324c83888a5064e46940058ed11bb6417a7bfd2ab238a21f47b98efd1ec62f9c98b8bb51d72350423393091a3a3dfc95591c510fa2f9c5da8f091ee63bf47b18af91b324c245f7928125ea345c7128ec91c42331c6e78ff71ad642b4702936c9eff33c49ae937b0ac20d7c6499037206241c47bf8e0505de4b9c84e90e513324e12964c04324ef375c8e54e8b9c062f9c5e28bc325563dcc75c8d4108ce3b5c77e8f6304f63eec68e92851c563af4126917f21063d9c3fa825f08ba3b248728f051b0a353c94d5215849a48548bf5385a2fe3d9c75e930ba10634fe69f8f7a99e33dcc77e8f6317ce4c5c8e292ab1d72350423393091f76347464f8c99250a38ac75e824d22fe420c3928f671d9e3c1e87292e71c0a40c47838ec09d9f3dcc75c8c9f1932366c954ce1f0a5a158481f90371bae14fc84e4e1f9c7a376c82f536da0623bec4fe51c59e122f9c9558f731d7235042338ed71dfa3d8c40693091f76326c64e91c526da45cc793824d0cf64acc7bd92af26fe3af45f8917f1c3e3dcc75c8d4108ce3b5c9b69173049a19ec7bd8ebd22fe2f9c95992af178a2f0c9558d1d255233fc8ba88ef1d9d4aa65f38f731d7235042338ed726da45cc126867b25664abc8e28bc517864c247dd92a91ee63ae46a084671dae4db48b9824d0cf63dec75e917f1e122f9c95992af17e22eb477e8f631e4e47145e28bc325562be46cc930925ea) (q (ReplayFast.packedGroup 6 0x16747c09175017a418482f8c93176e0e5c73290e524ee4d2a97dce4512be419a9a5cd4f21594d967cc906f19264d929c3cefb1fea47147b99309270e4d740df8dfb1d7235042338ed7193632748b98f27049a19ec95992af0f3e2ae467c8f810dba4d2a9c3cf731d7235042338ed71fea4adc8b9824ca56f47147b98efd1ec62be46cc8fbb1a3a19ec7158f7b256e3af49c392fb1cc94e1e7b98efd1ec63eec68e867b1c563dec9598ebd255e4b947324efba38a3dcc77e8f6312ee36646568cab1df633e48da8bf3270e4c247fa929d1a924d740df8f731df633e48e28efd1b3246d47b18a811b7e4d647018e7f1c0a3fa45dd8f26a6b306fc26e8bf31ee63bf46cc91b51ec625dc9ac8d171776305c7fe934f1c164b1c79e5387a70e3b2290aced71a3a45cc90a935a9fd32fcc7b98efd1ec625dc6cc8eb91c4242742328dcf1c362fb48e54d499fea4a747b98eb91a82119c76b937722e60932965cf811e794d6e052935b21ca0ebc71f90009c03257c7e4529d9fea4a747b98eb91a82119c76b867b22e609325ddcbf31dfa3d8c4bb8eb91a82119c68b8ee91c1a1fec7c08acd0d4a3f229acc0071ee63bf47b189771b323ae4710909d08ca373c73c8e0b20314e1e7af8eaf182a27447fe4efb9fea47147b98eb91a82119c76b8efd1ec62a046cc93091a3a3bec8b98f27049a19ec7bd8ebd22fe4ddc9ae8e6509ba06fc2968725037246943e78b6f07d6350c9c38f731d7235042338ed722e6093433d8f7b1d7a45fc7938e71238a3bf47b18a811b324d645dd8f271dae326c64c8e031c0245d427392ca97773d0c8088e211c0e0bbc7e48bbb22354e1e764935b270e037493b8cc71c494d6e7938ed7014a1c2c4d390e522ea3d9c6de83971f69380668e8a9d0bfe38048724f9f9696292c7cf53779ee619ec7bd8ebd22fe471477e8f6315f236649848fd11d623eec68e8e2b17de4adc9b6931126ee10c46bb8d6b1cca39f487292fb0e4a0b0448d90ad176e3ea277dcff51ee63ae46a084671dae4a7433d9173049949de702836501ba3d9c93b8e24a6b3381406e8e931c492eee4e08bbb1f014a767b98efd1ec6203468e92b31ef64dfc75e8e64a70f3d0c73f8e211696345a7fad1c51ee63bf47b18d9926124c3467c8ff51d164e1c96c93171ae6356c6b58d4f253a37ec257861d26b23dcc75c8d4108ce326c64c8efb26b636fc7c08d491fd23cf4688842727094d6676490731a2e38947108cc714964d646638f731dfa3d8c1fd8eb91a82119c64f8c9926ba06fc296835f26063e646a48e0b1bae4114701903ea6b33dcc75c8d4108ce3b5c7dd8e2b26b209343058f04a53b4e1c8e28f731dfa3d8c96c8d4f1ad635cc56b8e8b261a33e47fa83fb15023ae46a084671b324c2494e9387238a3dcc77e8f6325b2353c6ad931715ae3a2c9868cf91fea382475c93091df636fc7e58fe900161f3c1f58f4b1da2435c392938b238a38247b98efd1ec62a046cc8c9f1932374c821903f2332380c6658e8ca717342c749911927163dcc75c8d4108ce3d9c9868cf909ce3cf47b98efd1ec613bc6568cab1a2e307c5ed81f31ebe3aba9c5d06119263d5a94ecec920e6345c7128e21198e292c7a18fbf1c061c2c44b8c3d2046382c94e935d26b14a7626e835f258e3e6494e8f3ca70b192c81253599ee63ae46a084671dae3eec68e8e2b250a093475e90831e0a45fc7c084e721ca0e5c7e1529d8cc63e02749ccc7177f373c8ec4efb9ee63ae46a084671f7634747159285049a3af4841917f1ece43947e28dc502d614b4761891b204d4e1e7458f73238a4c3467c8ff51d7235042338ed71a3a399475e8f7b250a19ec1269387095e448478253879ee634747328ebd1ef619ec12690831d164a148e2930d19f23fd475c8d4108ce3bf46cc8f6326124e1c7b98e8b1a3a399475e9285238a4c3467c8efd261236fc7e58f971df638143a08e25198e373c8e54efb9ee647149868cf91fea4c247458d1d1cca3af49428dbf1f962f4c0058ed11fd23d2c1f581b90e4a3bec7b98d1d1cca3af47bd867b049a420c73891c51d7235042338ed71dfa3d8c540830509de3664724930116ba198c2738f811e0a2efc7b38fc522f62a747a190111c42381c4c982ef1d253bee6ed905ea70f3b248398d171c4a388466393871c0a152c7b38dd71df6472c0a38f9726b24a729adcdbf1f96002c8019302a70f47145258f731a3a399475e8f7b0cf609348418e711dfa3d8c5408eb91a824c249808b5d1e863efc05287a91c0e45ec8bb9001071e06e43928ef9a22a0faa7d8cfc51a15456e8ad85549d273a4c88d4e019f8a3d9a5ddc99322ed2efe2ff8a7720224804696899317522efc6fe915b21553a367a18e209d1747147b98efd1b323d8c5f792b726da4ddc0988d6d1c42345c3a08dae9feb3dcc8e2930d19f23ae46a084671dfa3d8c984930116ba3fd496c8ad7262e356c6b58d4f26ee3a2c95990e70cf63d346de824d21063d9c74693889d1747147b98efd1ec62034745937e9feb3dcc7fa8ebd1ef619ec12690831ce2471475c8d4108ce3b5c77e8f6315021bac4068d9926124c045ae8c9b193a45e49578baf17e228ec6808ddd174e291c46e8f810dba4db4942935d037e3f248338e07159a0d6403a8e2122ee3c141e28cff202a2eec5df8c351c013a367468fcaa713) (ReplayFast.packedGroup 6 0x4234826802b1d0e15848518f1520de05fc81b4fe1a1ca353c7f0855f21e23814368886f1c3a4a946eb8cc723b22ddc6ed905e9fc336046a78bef1dee4a7c94b9225269631b46828e712106093433d8bb5178a2f0c2d18d8726123f44758931123563fdc8f78ded028a3d9473e8ccb0a7e0bbc70e86d1183e00ac87890b317d63c5442b8d5d027a09bc91e8e03174545464378d5721e13bde54f8a271d594c7e636929f252e3d4c97892250b46347475e917f176a200c5f78b35263e4394895878f269634147389083049a19ec94f92971ea6361c77b91ab1fee05147c486d1183e43c46b891309def2ed49a58fd11d62327c64c8d771ad6360c6bd90f11e2a39f4702886f06d208b49528ec11dee4a52996d1f926594bde636929f252e4d2c97b92f525da4a8470f8f0f26f6347443e934b1d7e2fbc636888309de2be4984930116ba1c948a8872510fa31b49a593091bb6417c3ec80151c8a3444981922f2492471472b824d0cf63dea8a8d17b1b0246ac8f78ded0396291c69b8f7b0cf609348418e711a0a2ffc6018ea3245e0b049a386dd2606321c8a8868ea5ef4d2c75f8c6d256a20349c392af1d7a4bb49508bef18da2be4406934b253e4a5c6558baf1782340460e8a47235e385497b8f0f25c630946118fe11d6a485c77f4fe198da3f840f88c4706ee3dbc7ac838aa6f72f1c99652b9925a38d2754ca9f144e4b4a72bc74f08ce3b5c72b9082a493326c64c92489c3f34d497152f5a6963afc5f78c6d15f24c2468e8ebd22fe39945da9317254a4bd4636934b1d7a47e46828e712106093433d9317254a45fc5f78af926124a7c94b8d1d25021c9490a8f0f10fa387c5f78af926123f447588d8123de39f46da82c11bb63aa482f4e1fa1ca4aa470f8a9f144e427297ad2a11dfa33e46cc92f51d924ae43689205215a43946ad816b1f8a376c6e2937aa5733bf457c8d9925ea3b2475e917f1a3a345c7108ff71aee35ac6c090ad21ca38140b592b8a6f73bec8134ea99c624682954cc6d193e32646cd825f25514856636934b1d7a47e46828e712106093433d917f26123f447588d1d1b3238946658e211fee360c6bd8d811d9239f487287f51226246c7e28e351df73b0c29652b5a6022d748bc92b3178e4ad29c3cd1d22fe399483f937ea6fb4abc5fa937ca67b370499e4ff5934a17f48388f3120bd3fb67488e5106be00547d98fed20e13cb62d1822b12823cb2983c74f08ce3b5c7dd91731e4e4864983528d983e4a3299fc5a317ee46c47fb822b1e593b963b78ee4a6db08ac4a08f88a49323bc81553419e122fdc57c8977235e072c70d531da52a38c483052b7a53e32b4655827701ee48bc8e287fb26ae48da745cf491a1d2f067848d87101a2be46808a47119e2f028e2c74f08ce3b5c7dd8f05243249ca72bce711a0a2ffc5e68bcf1806488472b85d704dd4cf6588933ca5ef3c245f78d872696326c64e880d15f234046ee8a47119e23748d5922f1ad2202436e90b720ce2fb49994f299b320f243028f28a6973dcc77e934b25ee3bcc67c91c51c2a4ddc7648e8b1c762fcc75c8d4108ce3b5c7b189771b3234746568cab22e6093433d8f7b1d7a39949c48d171c4211947af8eaf182a274474e53899b164d12779cd990356029c96d536f995a32ac9b78c151ebe3aba9b7cbf31ee63bf47b18977195a32ac9b78ffc9d173dcc77e934b25ee471494f92971ea63a2c7b181ab1de6487a745ccf9261a3c229bbcd990e1a1a4496d4ef3a0e6389297bcf731d7235042338ed725ee3bcc71d937722e60932779cef31d163c22779d1c51de612bc48f8dfb25ee3dcc75c8d4108ce3b5c77e8f631f7634747159285049a3af48418f0522fe399496c931725ce356c7b390e513d64e241cb89cd1e0231ea779cef31d163c22779d34b1c2a47147b98efd1ec62a0475c8d4108ce3eec68e8e2b250a093475e908322fe399473892d915ae4c5c6ad8d4f1cfe3efc7b390e51c06381c1a4938922ee10f41c78ef31a794bde97b92b7049a3dcc75c8d4108ce3b5c8b952f7a56e09348e28f731dfa3d8c9808b5d25ee28ec48f92af20fe45e498e92b2a5ef4d2c70a91c51ee63bf47b18af91b324c045ae92f71d7a4a149a09179255e2fd497a92491d92389441a936ca5ef4adc12690831ce24d2c70a91c51ee63bf47b18a811d7235042338d1d22fe399496c8ad7262e4b9c6ad8e7f1f7e3d9c8728e0706924e248bb838f25ed4db69b68cf8a6974d2c784531da2fe4b9c7a6931d21cd4cae33d8f8126554ac668e917f1cca41fc958536d98323dcc8e28efd1b3246d47b1897715f22fdc9b691b11c3635b461f933ea6832a0456b93411f7d4d2e7b98efd1b3247149a58ec91f3e3fd49c38efb1bf63ae46a084671dae3d8c1fd89772612326c6568c9d195645cc793824d26ee48547548f731d7235042338ed71fea45cc126867b1ef63af498491c5270e3bf49a58ec926ee48547938d991f3e3bec6fd8f63150234749ae937b1cca06fc6499277260640342e08f809d5333e45f987271f023d7c05e8eaf182a27446c68e9d208a38346bb90671d523f2a9a5cff5270e3bec6fd91c51ee63ae46a084671dae3bf47b193091a3a45cc793824d0cf64ddc7bd8dbf1d7a3f2c8bf800b1f2e3b44743900326963c9c6fd8ed726063e042929175084e4d929a5ccf90e4e))) (q (q (ReplayFast.packedGroup 6 0x3bd263acbcf1e3134f69a58c6d256a4abc70a937d2612326c64e8f09260e2fc49c381b9175e340475e91a51bba2e9c46e92ed179a002c91792a119fe400c0ac91c5167e419271ccbfd18060a72997cd691ace42da9bed34b26fa4c1a7d4c91b1f514c1e6369306a68323743fd8ea2a603244c88a53339cbe3e629bed34b1d7e4a7c94b8d1d1ea64df4999937d26963afc9808c19115a1aac9a05301a6023c22999c5a3244a4bc495d8ebd1cca2b5c63693331bf612bc8e28f09176a3af48bf929f252e3d4c9a58d1d193e3264996855f226e43c46b98d5b1aae353c96a92a521ca38746eb89eb265e38e481f533395ae4a7c94b8f5325e23af48bf92bb244a168c9998c6d15ae2ed49a58d1d193e32642af912b226e43c438f8d731ab6355c6a78fbf1cfe4a948728e070692380c7ef838f25aa34f470e87111bae38dc81f5333a65a3c22783c5191cfd4cb65da8bef236246bc6b68d6b02623fac8578f8925ab307c865530195f24df494f92971ea64d2c75f93091fa23ac468e8bef26022f1c96c93171a0e356c6b58d4f23623fdc8f792d50c0a483475e917f21ca31b46e28d05254a39c47e2816b210614b41268ec30cf640d44898e7ca6034d2c9be929f252e4c045ae8d1d1cca45e475e8e1f1e1e31b49968dfb14761874957922f156a4c0c0df8e3d1e0d4cb69a58d1d1cca3af49be8bcd18da4c045ae91791d7e2fbc4069325255e4cb49808b5d22f220349a58ebf17de31b468e8e651d7a2f3499292af110613bc7dd866309ce48bc8e28e5724323c62996cc6d1a3a399475e8a8111062be49a59309265a291c0e58f1917fe2ff46018fbf1d46385491793470dba4c0c6499332a65b34749a58ebf17de4c249808b5d235e46ac70a8d771b0245048bd52d19fe2368c7955325a6022d748bc8d1d26962ebc6809325174e23746ed8cff22f648bc8e2807525a12f365e68f18a6fb4a7c94b8f532696326c64e937d1bf64cb47b192f11dfa3af4950917f20fe31b463a8f09253e4a5c7a9932d1ec63bf495092f11d7a3474732934b1d7e3f849a58ebf265a3d8c77e92a11a3a4a7c94b8f5325e23af4732931f1dee31b48bf907f26fa37ec98492af253604ec8e2922f02b24bdc5e28bc325454bde87288ef206e197c780932e98eb3c3c4df81c1245e4abc55a815920ca06fc71e93091bb6417a958d12b21614cb6784934b26fa4cb40e089bf1d7e2fdc60c8af91bf64a7c94b8f5325623af497692a118ea2f1c97b91b1235e48540988ccc98eb4d2c9808b5d193632748bc92af18da48bc55a815920ca06fc71e8f06a5634d2c9be932d109a47144df8ebf101a37ec68e8e65256231b49178ab518ea4c5c9a58c6d254a326c64e815908ba419415d8d11265d31d69508efd18ea3662783d3091bb6417a996cf0926fa4a7c94b934b265a3af49768e1f25423c3c7838bc71e314cb69a58ebf15f220349be8dfb1a3a47e48bf8e6520fe4c5c636932d254a341497a92af253604ec8e2922f1ed24a8477e93271b3234649b4932f1d92352c1b74f938ede4712783cdfb26022d748bc8f07255e31b475e934b1d7e2fbc57c8d872612327c64e87251f264c045ae8d1d1aee36048bd891b2282417c54f8a2717cd3e4e8d591ef018a072c52381451ef634dc7c9867b1fda09347fa90831ce234145ff8c01180636d41608f8d190e323c8c09183230a41ec753931d20fa4c840ac86dd19e62c1434c83310c0d4c86917823b2642471298eca0b029606227c6cdfb26964c249a38f8d245e1dbc11d91c49feb29d450f809e9fdb173408e801ea283246c8a08fed1fea4682783d34b1bf64c2415e813b238a31b491792a982b231b464d8c9d0d4a41944248a391c8a435c763846f1cb6438454f903720d211746534d4b9c6e3f127b4cc6d26964c5c952930908ba05647b48e0525ca385481b8d4b265d4df694f92971ea64d2c75f8d1d26fa4aa47838f08a5534bc475e8e651e122ed494f92971ea63cb49128bf718324dec954817706fa157c8b38e1b1ffa11948828f8918161b4487952a9976a3cb42d18bf7267e46bc6b5813121623d943688ccb1c3948563688bb51ada35ac92390b0a6f73cb45fb8d87225644b499f91af1c3635a44e59130a50336048d54f07a6fa4d2c75f8d1d1e0e31b49a5928126f64d2c94f92971ea64a04976934b18da3afc5fb8977256a485495792b709de2be460c930926022d7468e93410e4a3854115812712824834954917b1b0246ac8f781cb1a6e4bdc74d8db917fa300c705829d176e4c72783d2a11dfa4bb46cc8ebd18ea3992954c72506d237146ed8ffaa42b4d2c75f8bf718322ebc5e0532d98da4cb2940c80d26963afc68e8ebd1cca4ac4636934b1d7a4c5c952917f12ee2be45fb8c19253e4a5c7a993091a3a327c64c934125021c9470a8127128248549068efd0fea4adc9548f06a5ef08ac4a08ccca6fb4a7c94b8f5326963afc68e937d25ee3c229becf6325e23bf47878ebd25423994784929f252e3d4c9788ebd22fe41fc98f937d1fc321f477b8c6d176a4bc475e917f0b464d2c9848d1d0e4a3f84392887d1dee4a7c94b9225269631b46828e712106093433d8bb526123f44846855f25524544952508d8e4a21f45f785a31d6242346bb8d831e2a0da448d9374a11b46c48d58ff723de37b47b28e7d199614fc17789131c3a) (ReplayFast.packedGroup 6 0x4adc8e28f0925c611cc9a187fb17e603dc60c8e0f1bf631b49508efd1ec625dc98b922f1d36386c952800b1c160f3478092c70c963b22917d37d25364d2c98480f708e64a849178cf90ff630645f98e1b1d3638541e68d3d1f9540866de8e191f723ed28cccad7176a30646ab9151248f42bc54b92471c354ade9a592b725da4a6c971929f252e3d4c978897723324a8491b8c191c1e37ec9be9309195a32ac7848bf3204206e474d8e15069a46948b7800b1d6a3b447a391471abe07cc8e78d6f216e2edc7b451999bf6466295bcd1d1d7a45fc95b90e51a3a3af47328bc3178a4a6295bcf09256e38246fa92e31c1e4a6c9be8e191fda002c8a38cfb256a324c078937d1c322dbc6a187cf21ae38dc005914920063d1c7cb929b0e4a36f494f92971ea64c246568cab1cd646744d28fcd1f923f1463f8acd1a163df471a8ead0eb2472a95bcf0925c62fcc9be8dbd1a3a3af47328bb51bea383c6fd8c6d25364d2c6568cab1c32002c3e78f47229238dc7f68f631dfa4a8495b8a9722a24a947e28fcd1f753fb69be8e190f9e38dc00591491e8e4b8c6de8d1d1d7a39946fa8e0f18da4a6c9a58cad19564c5c9528fc51f9a3eee48d919ca5c737ec636937d2536325c9a5929f252e3474971934b260e37ec636929b253e4a5c7a9934b1f763fb49788e1f09de220c78786631e124d0c72b92191e313fb67f68d1d1d7a45fc73290e517862f1494c52e3a38a139c2a080f7260e3c3c67c87251ec634d497192a11a0a3af48bf8e65262e2b5c95292e721ca38647008d19190a32346458dac9fdb3c246fd8c6d25364a7c94b8f5326963eec7f692f11c3e13bc4418f0f0cc64d0c72b92191e313fb694d92b501e2158c5db8c8b1fda37ec94f92971a3a3af48fc8e6515ae38047b18f0f0b464df470c8b6f227e350c0058f471f2e0fac3e781b91c1236f46fa8dfb25364a7c94b8f53192e4c246268cad23fa39ac8ce8d23134a24841168f150e164a0c6ad90f1215e14645d052839e56409c86e838f2506405c6eb8eaca48b30749224e019a3a399456b91f926fa38645b78d430016400c7cb87cf1b7a31b464b934b26123134540931725b24a946ad8f2b204e31fc489838f1c06348c7ef901121ba264c6eb93431c02427295ad37d25364c243928e1900163b446ed905c9fdb4df46de8df518da4a6c64b934b261234746268cad1fda3d8c7848d3525c64ad475e8c8b0ac603c473293170372386495287cf16de0fac7cb8d9b1c6e350c89f8fc51e56409c489825f1a464a8486e8cf91bae3bcc93f82ef25054ad6636934b1a3a3af4732929b1fda3d8c98b92a51b3625dc9be8dbd1bf64c2495a8cf91efe4a845b7825f1a86376c81352b5a6fa4a6c9848ef32002002c7688f4725693fb694f92971dfa3c3c43e92a097cf0e5c4778c7b09ba38f405e905e9a971d046c58b4b21e548de94f8cad1956053c91b5369a6c63f4a993cf6721054bd66c490b69ed34df494f92971ea64d2c70f8f0f194236fc94d8f690a824bd27b4ce0925364c2467d80bd1bb6417297ac9af233940865f9929f195a32ac70d8ffd0ff645bc9a18eb508e6053c8e24e23976642da94cc16525314c9664d8c9d1c1a1fec9a180bd20cd46667848bf3253e32b465580f704ee47149a187fb26ae48da9c3cdd32031336e82f8f3120dd34f66df8ec89eff36649be93091b7a40047408e1526be38849508cf918322fcc7bf52b5923639ac2fe905ca5374d2c825929b256a4abc51d9306a09741fc825917f178e3c6475e52b5a6964c1c9a58c6d256a4abc94d929f252e3d4c68e8baf1a7a20343c78b35226a168c91292f1016e3af48bf8e6515ae454487892a51ab6353c66d90e49a7b4a7c94b8f531a7a4bc475e93871e114dfe7e58e8126fd336e704929f252e3d4c9be8c9f193238643e78e3721ae3f1478a8ba11c063b0481f8cdb23312e867a18e7f16963e229bfc1ab1d5934f6277934b18da4ad49578baf25364a7c94b8f531e1234f45f8937f270e340475e8ba71742387c5e6826f264a2e74787921d1c45491e2d784211f114bde2d78f7f88ca386a6b1c741183e0a72953c075254d4a6e9a5929b18da4ad49578d63269631b495a92af25364c1c9be929f252e07047bf92f69ac74a846b18efd26fa070497b8ef319f1358e9a593069eff4d7c5928f0ea5374d2c63692b5255e4a6c94f92971ea64df468e8f09260e06e45d78d3d1ec64bc477e8ebd1cca4e1c4018b3522a24a9495092f11d7a45fc2d1937d2612327c64c8f7f1ac638144cc90f11c3a35cc60f92469ac73b042968f97234a43ee24e85871d5934f69a58c6d256a4abc9838baf1e122fc494f9297101a25dc9bf93871a023af42d58e1f179a4c947878c191c354a6e9a58e1518da4ad495792f718da4d2c94f9297253648946828e712106093433d92b5255e34747a992f11d7a39945d68bfb22fe3d8c77e92a10b4638549be93091fa23ac464f8c991e124c1c69e8bf103721e3c59a91a521f61f3c5b78e371a8645449528f7f1d8238144cc90f11c3a35c46ad8d631ad6353c60f903f21ca3d746d490351e8208fc0a28de120414a8e5e38f18a5ef37ec636937d26964c2464d8c9d260e06e40e0813b234a48bc00586a52006419c83286dd02b233e49505021a04239f27bfc25f1efd4a6e4068d3ca63f375c8ec4fe198fa)) (q (ReplayFast.packedGroup 6 0x35ec21890d1002a004443793fb277637ec9fe8f3d1b9a458c3518723239649fa8b1d0d71a16427c8ec8e15235a0df42af91631ede4fa469551fb837205848fd53fd81ee139c23993bf1d894fee6aa8bb305322b5c85890af22563e248d853f99dfe45aa9fbcf4f1742398c75853f584b636b29f9cddf01ee23bc7fd53f1a7e23e1464653f19e9e2e847318eb09cd339a48be53ef8d5e4f62892d1250f8e06fc6fb9064a7db307c6188492a7d70a1c80253e99c1646229eed0d518aa234c65293dca7cf307485b518197de46029f2cc3d1c414f8e5a78a5121bd4f865fe8c011c0627ac6968f66a7bf39f475852f398322fcc97953ad89ba1a04273860b275a062c73053dd9c6e1abc45f868122263dfc86f8dd9005a2a248c48ec1192622c469453dba1ea18f29ecc19919e60fe4753533197e204ec99853d7a49e3f629eacbc721e242bc2af936d23613c1e8788f06a3f70a543578dbb23f54f4e6cd926aa7a337348c4522998321fec24992291c354f3e60f9130a79b493c69253cba1824f263a092d4a757005471e8e511d0607549d54fd59bf6139c7ce8c19115a38e47ea9310a78f380c5a393ad11a645da9e2d26722d54f0e728801527754f0660c86ab1c354efe7b1916b1dfe3d4c7878f6518323cb44df87fb1d1e3e4470d53bd917e34a29ddc8bf20bd4ee60e28db51a914ede0a69064a0ef06644778e349fab45941be4f119b82367c7488ec32252467c819891523c13e261e486051f114eb626e90291ed64eae0169096a76b3d1c7278c51005a45329d9cf4f20f93a367248eb91a0a39c48418c4b1cde3d3c7d58e631d6245f45d08e29249e349474693b3190a33b47248eb91a0a39c48418f4f1f5638a49d98c85189639bc9278fd91c02438c06c9273269e3d3c7318eb11f564ed49d54e8d9c923ae46828e712106312c7378e29249e34947ec8f4f1cc63ac45d08fab1e12380474693ad190a3cec7928bef104a096c2b8934f060a220c2778af90eb612a47318eb1174235547d58e491e123ae46828e71210637a46e0926d0d5e3a2c9358e591a42497c7018d9b1ca210c48c08d7b1be63f7400a91ad17b200447d0905f1aca36547888dfb1c42480461c8c35186e3f5442a900522c215547904e8da69e2be47248eb91a0a39c48418f4f1cc63ac46258e6f1c52493c7ec8fab21c6036493988eb190a3a349a78af91bca05847928d8117de3fdc83b4e8d9d1a3c946c08bef24f63fdc83b4ced84b615c403584a91b8236b43578e59190e0fe475d911519da1a3a9dac1611d194ece7389083189639bc714924f275a3f629d8c4e720bd4ebe9398b2908e6328a9d6ce7121063e12821cdb72085319e9a78af91c4249d474750438ed23caa885cb771c6e1f64885904318ce40f29d5cf2524f6481468b4e8182c236ec74053a99b763142960d2c11f013b9e7739070a74f1fec73c4e4b8d4a392a754cc2518463aa2773cee7234d4e967da8f66a747227c41490f4a743137c67b4d238862348c8f7539f9ece366c795539d994a40ea9cdce031ce2119c1e285ff22ee3d9c9cccb09272f366c81953958d5e4682638c5711c323ee471a4c6f8e9e119c76b93931a0a31bc6388fd9249e4e44771867aa49f493c5c98e6ca72747cc75e8f7b1dc619ea9c8d38f178e31b4682538f9ef64e3675e91f697b731ac634924f1a493a366dd8c6b18d206e49278f751a4a002c3578f4725394e2e89a80b6a68302fc9a04ef991d23be47d353859a3231b4682535b9bb6480a94ecdbb25393dfe5a18f7ea69f3d8c77e4bbb9f124d6644b93589fd32d3c6288e91230d4d660b78ea2a53b4a749014d49a3424a761ad919a995f07540168caea01b049c8d6527785ba41747688dbd00163dd27acce1d00563c527b7d0ef1f423bf46ca868d1fc548c67a7923121c5485e75d868ea6eb1da47c6508d9f723caa8eacd6123a933ce0a682b922254c867348ba0a0fb38a4918d23122f94c7650c86af1a1d3a9e50c8d0ea0f72ce483c51859b36097c8135183839a3d928c0cd7b23dd3e361de8ff09e77286479d4e8b94323a2a723ce4720e13a2e2b886af1d1638d27facf63060a3e846c78ec89eff0d4c8894ba1a2fa346a7d4cdc11f514a0e8d58d238fce46b26d6c8251b823eb2927d24f1cd932367a78fab190a38a47318eb122f932169278c489a3339a490d4e018e9e119c76b8f2722e639c46368d0524363ac47a78e62a5cf3d3c7315209a4122d745e3917a9caf013c6d88d9b1a16472a95ac701255d4a7e3e787e11b7a3af494f92971ea64bc44bb92ed253637948008e151ffa382c91b91c5162246727f6cb110e8a4bfa7b4c97715f23c2493a8e1b069a072c99791ac9a7b182c58892bca58f4df47125247992641b28ccc8d5245f30748e7537d94ee4c2660f84d309254d2e1b290aca5374a6c392934b26124df46ed905e9c5f1c946dd876f1c9a38bc82f537da5364df410d8e3f1b76393295bc39720414b8e6d18ff0a6974d2c98392e31bf64df494d929f252e3d4c9a5930918324adc8e2854101ee11cc784934317e606e43fd922f1d7a4bb497892a112ee3a6c70d8e0b1c2a32848d28dbf00163d1c8ce522fa5364d2c95b91c51e124b8c23993430ff62fcc2a08c191bf631b49be93091a3a47e48bf8e65176a48bc56b9199254a40848728d4f21e2491a917d29b2696) (ReplayFast.packedGroup 6 0x36d46e18e7d241e10c4806538f871e405a74ac06b1f354bae60f92eaa307307c61691da9eb3168c7ac8f151996460a99fcc1917ee213499f8f2d06fa459c7fe53059b6a4c127c1cd7b1f05333e66e90da9fc322a47564fb79b7a35245888e511e8e2dbc4968fe11f6d397672e90689f4b37047d24eab9d561a3a9f8cf0927e2333c74a8d05179e1d3c2338ed727262f1c771867b271e3dec75e8bdb27c2321428f93851e9e420c7008bb327b20a546769223224a2e7406c8f050d5e4eac82f80f708e63ecc7c0819d244144969f88ccf1d2a34143a784671dae4e4c771867b1ef63af45e3938f179e2f6c9f08c8519da488c14a93d9270a3d3c8418e01176637942a48b9d01b23c143578fb324423e042399124a4432fbc6018bff0c3a48841ce8457220244ac9408a4703963a8a892c14d22494f6674a93f10e9e119c76b8ccf1a0a2f1c771867b271e2f3c9f08c8517b64e148fd8e2aa7c33c249f88ccf1d2a34145e7874f08ce3b5c9c98bc71dc619ec9c78f7b1d7a2f6c9c28f4f210638045d98b9d0e7e23ac78292230ae24f842b890831dae379435793d91f0204ec99893f724414f863578e8b27b24f847c086ef027645949104d239af6348a74ad3f11d2a39c48418c4b1cde3eac9098f089f573f649278f4f16723eac8408bc31a2641e2909d3f11ce2420c7a78c4b1cde4ecc9278d251716484c64293c51ce2420c9f893b31e9e312c737924f1a4a2e2c9098c8523f63c945f78b9b1bb6147c68c8f0b1c022ecc66580d91b0249cc35793ab195e2a549fd93af22c532be738908317424b9c75853c599da39a28b1c5a322c638749e290858a9203dc82f516397de361c5d98d5d183e1b4495890b3028a2faa909ce7121063e145d092e71d6131be6a1908e9cd339a4871502f89a648ca9f8d3f1205e420c6378e70a05f31a463593f11fb2493c7a7907c9d6738d4759902e9d1b36c479553f1a7e23c229c8c1ab1e1d4fc63a784671dae3b8c33d93f1210639c49c88b8b1d1a32146358c69249e34949c2921317de47ec71552139c021d3c2338ed71dc619ec9f890831ce24e445c58e8d190a31b46828f7b1d7a31ac634924f1a4a2f1c9c28bb31bb62e749098b9d1bb638043a784671dae3b8c33d93f1210639c49c88b8b1d1a32146358c69249e34946368d05270a2ecc06c8f050d5e47ec71591631f6642146fd861d1f02053489293bb002a086c7288caf1d0542163a784671dae3b8c9f890831ce24e146358c690cf64e449278d2517163a346428c6d1a0a486c8fd8e2b1c022ecc6ed8b9d01b23c143578f1b1d6236048b18fb3033a2ff45ff9085244213bc22b90eb23ea44ac28c917123de40447ea8e7d278e3a449dc5213a4d215c412d921304b615c42548bfd210639c478d90851a8a48948fa91711afe4fe48868e2b1f3a4eec3ec8f7f1a19484e78286af1cd649ac74592131b36380c6fd8f67244236ac7918b189f3b37ec27384731f3a3e044569228a21b15c412d8d7f03723edc6738c7100160fac5948ed1221a328c23993ba9a8b096c8418ed709de0c1491093e11bf6351468a5125895231ac6398c792249458e357854901ee4eec00a821b1ca232bc7414fb398062ff48418e711e364fe49128d3515f213bc910882d1bf62fb460c8f0f0c163a0c7488e5106be3ecc7cc8de51c2a4c42846c1b91f6e36f48464e8d8e9e119c76b8ee30cf64fc48418e7127223c246358c69249e3494254874f08ce3b5c771867b18da420c7388d051ef63af45e38c0317fe380435788eb24d215c450c8ea707f2444c6f9873f173a3c149ec8f8102762374720922121d61ee29fbd1350fd54fc69f88f08a5634ac48d553f1a7e231ac63493b3249e34949fb8bef23f63c929fbd3f11c023d3c9fb8e631d6245f46aa8c6b18d24ecc9278d250a3e4e147388d191e162ecc746868d22c62be407e84ef060a37a4357829523f63c949fe8f3d0bae0364871857104b63ea4935926d1d16497c7818c931b62366c6908e031be61f847288f471fba35ec2188d2321a2005443791ad1b9a4eec7d08fff1ff238546fd8d951a56382c8c48fe31d6a21f43918369210e472496e8f9ca7fb0a543578de915f2147c68c8f0b275e438c12d926d1d16497c69088ef06a635ec6918ecca75f0a543578af90a3e360454a90ad262e47bc7028fdd1a4211149dc87e107f23944889801527b935fe07b90771a8b35149dd5163a7e238047a793f71cc63ac48be8d5518d631a49d9924f1a4a147c9c28e711a323c2c6368e8d1ec6458c28f8f4f1a323c2c9c28e011afe34640b08ad521c6209470c8ce718e2002c1f58ed1221a4eec4dc84cf275d35fe7928d7f15aa438c2b8825b104a4fec267927327fa4eec3ec80151efe350c83b916f22d5458e357829523f63c948b18d551ce234645d98d81152a4fec7b782950d5e147c68c8f0b27fa442c8fd82950d5e3d8c28f854918e64fe49e28f651fee157c8a890f11fba38149f493c51eca04c43578e0f18324efc7868ec51c1633cc1fc8e82a7d33c3c3058e830fc20fe47289113002a4f72885d3bb0fb2005471e8e510ac2396474193b91b4e36a40ea8d211d9a47bc2af915121e23f74702910b08ba144c8178c7f22253dbe06c8f3ca2c7438c2b8825b1f5249ac9368e8b24be3c0c6498db11b3634847018df30fc20fe47488e511fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d47b98f7b0cf6093463d93131e12421c23390831f0208ec6788e711dfa36647a992f1110613bc5d48bc5174e2e9494d8de51b8645048bd9071271a4aac3fa89271c814bbe92f8ebd1a3a31d47b98f7b0cf6093463d93131e12421c23390831f0208ec6788efd1b323d4c97884ef15f22f145d2929b1bca502c7648dc325b645048bd90711e9a4e346c08e8f255638843fa8d1726fa3d9a7cecec926a250247af8eae98f7497c75e8f7b0cf6093484384671dae45ca678cbc51a3a33c48bd891b1b82497c75e8c751ef619ec1268f5325e22be484384671dae4a6c6f28f0922e61c94947905f1e6638fc00a91a11c3234441608f4d18f634dc5f78f051af610c498991ad1c2a4502678d25f1d7a31d47b98f7b0cf6093477e908708ce3b5c6788cf922e64c4c7ce8f051d921dbc9774cf1a0e2497c75e8c751ee63bf46cc8f7b1ea64bc457c929b1bca3d349c68d8125564dcc7848cf11c4230847478e25039a331c7648dc3045a373c93e5071a536379492f8ebd18ea3dcc77e8f531de64b7c00590031d0e3b4484384671dae3dec33d824d22423c146dd93fd2106366497883fb11062ea45d38725260641847c08c9304763e648388f571c1608b47068e211d923a8c24d8c39187a33f29accf811ac6345c9ac8e20a8233d7c7578c1d03e61a22772d29b1bca3b92a07d25f1d7a31d47bd867b049a421c2338ed710fa50369899172a817497c75e8f5325e231d49a88cad195650247af8eaea81336349fb54079b82139c69e4e419ece45dc9be82871a2e3904a02ca8d1c41500e6e1925f1d7a31d47b98f7b0cf609343b789af0a9a4af495584e71a1a33e2966d20f1ef634149665401a54a45bc9228eb4a2174a6c6268e55188e442a9ffc54b201d4efe0e08ffca217026c50e910aa7d34a6c6268e55188e15fc14c910ba2f247c295ad29b1a3a45fc732907f256a43927b7d29b1a3a45fc732907f091e4aba945cf731dfa366493a9370a6934d247c051bba53634748bf8e6520fe46ea777d29b1a3a45ec7e091bb90524aba6a0d0451ebe363475753f99a3a45fc9fc90e4a38f47e46828e712106093433d8f7a9ddb4a3c1778ec720dd4b6e6cc88a9106a4b6a6a3d28f1c7e4a6c6f28d4720be3c242848eed23494a3e94d8de504361c9482f4eed8356029c6684d47a53637943ec92f50372469297ac1ab014e49fa736d29b1bca1c9482f5229a53648a468e5351995a32ac9a852cf9b8a4b3c7e252e19b324a6c6f28e471c4a3084710936305de41ba9b1c9e31d0e3e5432f93631eb5391e6e78cc724f933c61778cf10a7e324c723903698db31b49708e6c9dd731b47758e6d250e4bd47b14f1b98da39b2766cecd1e353b6e6368edb16723bac3468efd1a8e3bb45f68f6303e64a3c6c891cf11aa3b246cc8c211c42053c67c88a91ebe2b7c30f8e0b238e35048dd8eef0e82430c3028dc325121f847488e511c4e001c5b78eb12516398a952cc6d2549439e636874f1dde49048b6529798da3bb27f1cfe31e353c3e7879296a44b489494b4fc19f82439a668cc6d19a1426e636909aa13f31b484f509d98da427288ccc6d2231438663690e0a2f33f048bc4fdf98da3f7a8b5cc6d1dd545ee7e0917a9ea73d4c94b4d0598da3412843cc6d1a813c0e68e8bc323ed497e68e8bc523ed4ff66368d4108ce3b5c8b94ca3a45619ea914c29923ed4dc660c9370a7234a5c7b193911d59487e94b8f53243e3c3c9bb8ec89b574a5c9a78f731ea63afc9788ebd27f12ee68868bb89a1b31b46a084671dae3c2498691729f3b31b46a084671dae3c247b69172a21b4a6c68e809b23ed4fe694d8d1d152a47da9c6cd1d2536067404d9285271949165b992449a8b29847854eff9e8e3bfa7f4cdc31ba23fa29e3cd811a3d4dae60b936a9f6b37947da53d9a7b240627eacdd1198a49f28f7c8c50d763d6a7ecd1f11fb145c643e8f98a74334a464993a0a3eb1fec67a516383ca3f2a9d7cd95182a25a49fdc14f239d32be3ea924aa78b22948d34d13880e35642a58d951f414f4686893d0a0f337048ce53359ab2004499a508181b23c1299acd8f134e4cd2909c76f2339393e6e18e4e9f571adc2328e9c996f3f4c65b9018a7ef07cc917510185ba209482f5221a34e106c8cd4fb38b6a371480c5195833a4c425c9c2950d5e3a0a68cc8250d9a4eea925cc151b1a492a979c9bf25e53c2e6df877b1f95342666390709dff1f7c80c4c859fb63212815ce291c023ac48be52b3a5664aba736ceeb1dfa1a32755cdbb1d56469a624d17d18d631a47148b91189239b48fd8d24a61f312c7378d25249e3d3c83e5273a5564a847248eb924e64c3c825929b1bca36ec6fd81b91eea002c801902b261e39c415e8f26a0574abc983923f109a4c0c67c4eb9a61e39c4841824d0cf64bb475e917f269e0fec75c8e4920964a6c6f28fd11d623bf468e8c9b193236ec6fd8e65037238bc7ba92af00161c047a38f0121ca4a74588902105824af481592a51cfa382c4d78e0316523b247ef8d8f1afa21948044eb59e363b549f88cab1d694a5e78d929727e23bfc76a4fc196ba3f046844f1b9e3639c48418f0b2433486468c4b9197222e3459c8b93232944966258e6f27ad45a68b4840ca7b346242ef5207978a481c8fb4e019cc63b8c71553859d3245b49f0cca91ebd40365f7921b1d62) (q (ReplayFast.packedGroup 6 0x3db47648d3d1c4211948a5856126ba1c9482f876f12364c4c63a824d26d1452e77e8d991da234f47108c211c4a373c7808c931a3a41f4707929b1bca3c5c8a58d631b9e347483e8e0f253637941b4854d00764c4c8e5824d26ba31d49b44d63a0624b146b19313000e454c126935d251e31d4715891b232d358e6e18c19269e25dc843846700764b1480c8e0b1d3626fc4268f3d02b23e028a5cf171b86452c80191451da2321c68e907d2536379464d8cad193a311c81b83690a9a249c989824d0cf63dec75e93f91cda38ac4ff81b925be419477c8b6f234644f434782c123514e1e9768d05264a3af47388e6d1cca420c3b7891b17b2093479e93f9109a3ffc7158cf11d364a946dd92df079a382c5b78ec91f2a1fd49c34ee78016197c96f93191a1a1c94773876f20be1f6400a8e451a22398470589af1d923db49928d631d7d3b9e98c8c1917e63bf46cc8d1d20fa4d3c707908708ce4a6c6f28e5b1ed226fc42691c51e7a3db463a8f811d923af40ac940d27f1358e93a8e9ca81b0da481b4d0d976e30645f98efd1b32347483e934f1c1e34348c987e1176e30645f98efd1b324d3c94d8c4d1caa311c9548f691ede070475e91f125da45e47b68a951d9250347e04d0d99463da472dcebf1c564c4c1264ca3a10e119c76b81c1109a328c95952a99dfa3afc9428f6d1d7a3b2495a940d935e50465889078a63330645f98efd1b32347483e934f210e119c76b8dfb1ed23afc71592851eda4dc41268ebd1d923c146e180f7135e153498c92b497532fcc843846726863e049b88f3ca6d338ac8cbcebd27f14c4e84384671dae4c4a69ecdc3253637946658d3d1a3a41f4707908708ce3b5c94d8de51f2e32448cb872520be1dbc48d8c751d7a4fe47159313049934f60278561000e34f465387f51ba64da269ed29b1bca14fc8345313a6263c1263ad08708ce3b5c7bd92850cf64a2c915537198ea4dc29c6d40319fe471292fcc9b193a497a63acc191dfa36649a789771c1e4d3473b8c751c4230b468b4c75995a32ac9fb92aca69b32b4655934ca4bf27746fc4cf19832326c64e92f31c364d0c70684651bf22774710530da61a4aaa9f3cd5f27cd500ea018bc522f233c4957925f1d7a347463a8f731ef619ec12690831ea64bc44bb908708ce3b5c94d8f0922e62fc49c68f810276376c3dd917b1b8234f492f8ebd18ea3dec33d824d210e119c76b9173178a45e467892af21064e347c0813b1ea64bc42778ba9174a32b465594109a7b3c1469e92bd19f2382c961538da4be3af463a8f731ef619ec126908708ce3b5c8b99403178a45e467892af253637949c692ab281a0af40e08f05255233e2a06d4030d4a327464d8d1d24be3af463a938d255605648328a391d8e0aec68881bf1d862f148bc8cf1255e3dcc7bd867b049a421c2338ed722e6420c77e8f5325e213bc5d2929b1bca376c3dd917b1b8249248c28f051ece50349be8e5b1c494e3692f8ebd18ea3dcc7bd867b049a421c2338ed722e6500c5e2917919e24abc77e8f5325e213bc5d48ba525364fa41d8938d1a1a358c9428cf91c4a3bcc0dc86dd198e3b9aa01cbc522f233c4957925f1d7a347463a8f731ef619ec1269083210e119c94d94031bb61eec8bd8dc1254e497c75e8c751ee63dec33d824d210e119c76b91731e122e2c94d8bc522f233c49578dfb1ea64bc45d28ba728061eec5c78de91bea34e48aa89e1043a25dc44184ef17522f245e790511e12358c5dd5051a55641445798cf926da4bca953cf81167e4a9c7ce540da4be3af463a8f7b0cf6093484384671dae5032a01d08708ce3b5c92f8ebd18ea3dec33d824d1e0a37ec7a992f109de2ea45d28cad195650448b94d419afa3502678d25f1d7a31d47b98f7b0cf609348418efd1b323d4c978888309de2ea45d38ba5210e119c76b8cf11bf6500c7828c7b281e4aac991866326b23c22991d25f1d7a31d484384671dae3dec33d824d28063c149898c7aa80733c492f8ebd18ea3dcc7bd867b049a139c07b8f9d99f234349554cf1a4be3af463a8f731ef619ec1268efd1b323d4c978908708ce3b5c6788f9d1e0a1dbca018ec92646388468b8d8b27fa497c75e8c751ee63bf46cc93231c42345c678908708ce3b5c7bd867b049a3e7478294031d921eac0158cf922424a129fed3fd1c06497c75e8d1d1ef619ec12690831ce23d4c97883fb178a421c23388ef08ba16248bd8f6722ee36147e790071c16219495e8db51a6d4ff6955907327f94c8e843846724be3af468e8c751ee63dec33d824d21064c8c7c08efd19e23b5c7ce8f0528063b243b78e031ce23d4c97883fb178a4a6c6f2934724be3af463a8f731dfa36647a992f107f625dc7cf938d257a382c3058cfd19f230ec73c5347a55623bc22e858922f63d9c8bb8d851c5e363c39d8f4d039a401a73cc7271cf14e3668e8bc51b7637049c6917aa647497c75e8c751ee63bf4678908708ce3b5c7bd867b049a3e7478294031d921dbc70190831ce236647a992f107f64a6c6f28c9b193a326455a905f0fb200547228d1120ca39840ac8acd06b2382c9558e2122ee3e7c9914f9d9f3a31ec92f8ebd18ea3dcc77e929b1bca4c4c9a393030dba324c51c8ec719ee08b4a058ec89f3b31ec92f8ebd18ea3dcc77e8f5325e232b46558f9d25de385492f8ebd1a3a) (ReplayFast.packedGroup 6 0x3bbe70590791e8e002c70c530da61a3c22885d10b1ddd4c369868ee71dfa366468e907d1c1e421c2338ed7236a3c9c8b9824d0cf63dec9598ebd23763dbc95a92ab1c56386464b935f00161f3c5b790031e2e450c7ca936f210e119c64d8c9d1bf602fc9a4536fa6de4ad46e08f03210e119c76b9173049a19ec95994031ee226bc67f9174a6df3b249a9936ea36b4c347738efd1b32347483e934f12ee421c2338ed7253637947939173049a19ec7bd8ebd236a4aac9a6930d1dce421c2338ed722e609348da92ab0cf63c9c3928bf31dfa366468e907d269e25dc57c929b1bca3f447588dc1123649d448d8dc10e4a4d3c4bb8efd1c1e421c2338ed7253637946568cab1c9a4d7c00587cf16de38fc9f98f472292435c6a189fd22ea3eec8c28d331f9a329c87083690a7e40e293ace2b24ea4b4448d8dc1210e119c94d8de51da23d1c82f8fbb1bf609dc70593a71f014b4649682d11f0639f41d982c112264b429a6d3f91c5636ec726935f00161f3c71f900321ae27f47179175269a34cc9568e2521c24d4c60b853f1d924b0483490370fea329a956d30d1dce421c2338ed722e609348da92ab1e4e1c945f9934f12ee3bf464d8c9d269a34cc7128c171ffa3a746fd894f1c1a4ab2960cbf31bf609dc9604e2fa536379407b8e2ea55b419c7c051b58cf63dec75e930d17e63bf46cc8d1d20fa4d3c4bb8cad195646d45dc92291b82246c7158e4d001638fc7a3928f1f7637ec7058ffd182a4ab25dccbb91a394c369838ee79dfa366468e8ee7261a4bb475e8f691d92396c77e8f691d923e1c773930d1b324a6c6f28c9b193a37ec4df86ab109a49cc9a191c51d7e02f43b78d8320be319c97d87d89cb7396c73252139b0646b27b4cf871dce4c349768ebd1dfa44348e2884d1b863e1c773930d25da3af460c8bf31dfa36649a7929b1a3a39945eb8bd91ed23afc726800b0f9e3d1c71b8fff238a26bc909510d9b864a6c6f289af0ede4bfc8ce87451e8e4fe40058ebf26ee4b7a7ffc4ef1832124c8bf930d1a3a32b46558fff03e64a947e290e5221a3d7c7f14f879dce4c349768ebd2096306477e8d99269e13bc707929b1a3a4d549578f6f256a002c3e78b6f175e070475f8dc11e2e399471b91431f2a325c5ec84931cb63b249bb8f711f8a26bc9528a772389396e60c8bf3269e25dc9648d171c42119435b8e1a9dcf306477e8d99269e25dc7738e5b1f0e3b9491d8f471e023db45f9934f12ee421c2338c9b1932370c4d7854d233a40945888dfb167e4ad474d8ebd0ff64cac7bd4f6d9d923db49a98cf0a4773b9472d8efd00164d547b68ec9135e48ea9aad2ed1d7a4c4a772cf871cb63b9c60c8bf3269e25dc77e929b1bca03dc772876f26aa15346938ec90fb23db472292ed264a3af474d93f91d723afa7c3ce5b1dce4d3c4bb8efd193632647058f871c16396c7738efd1b324d3c4bb8e0f1b3e421c2338c9b193232ac7a38f0117523db47648dc31d9e15346a4919d258a40943598b111bf62cfc95a8ebd1ef619ec126908320b63bf47b68ec91b8630645f98d99269e25dc94d8de51996373c710901908ca001c70d935d24ea4aa282dcf8120b64bcc64a9275192e4a125d4cf011e8e382c72d8ee71dfa36649a7897725da3af46789275079a3afc7648dbb0a9a46749628b1125693e1e005923b1d923db41e692ed25e63af49a18b3f262602f43b78f871cc14c4e7b792b51c323afa91dc7df0cbe1db494d8de51b863b3c2a690191b9e374c84d853f194e40e2678d04b20063b445f9929b1bca4bcc9a18b3f19e248ec0e092ae9cb73b9c77e8e0f2536379472d8c971b764d7c96f800b0f9e2dbc8a18f95262647145d48e0b15863dc47644ba9a6264714426929b1bca3bf472d935f25be002c8018c971dce30645f98d99269e25dc7078d9f19563a6c73b8e0d0ff638845d48ccb13ba416c7e483c319294c4e94d8de51dfa396c9af92df1c7e27f45b78f952286002c8a390031da21f3c6dd8c971dce30645f9934f12ee383c7b693131d92093433d8f7b1d7a3dc47058ca31c1e3b9c72d8c971b763bf49af929b1bca4b7c00587cf16de450c7ca8f6d1d923dc470590031da230645f98d99269e25dc843846726e2421c233929b1bca37ec4df884d24764b2a9b8d3711d3639dc79e8e0d0ff638847c0827724bd328e65190591d3650343fd8ba89ee33d1c6cf8cab23364a5435990db20b6332c6e7901b1ee2406282cd0d71c6e367c94d8de5256a41640ac86a506d23f147e490390f4e333c653540da536379491d92b502b2503272dcbf31dfa366468e907d269e25dc57c8e0f210e119c72d927525e6343460c8bf31eda360c8e291ad109a2b0c98c4d0d9d92370c7678d0d18ea4a2c75e8f3d1ede4fe47fd8f809a1b3bf47678dc325da4d0c75e8f6f27f23fee6ef8277017a246c1b48ffaa633072c74d4ee798322fcc77e8d99269e25dc94d8de5176e3b9c70a8ecf26be4bcc76493191a1a3db49768ebf26863af47b493f9109a2f9c8e24ee7976e30645f98efd1b324d3c4bb929b1bca326c64c8ee718322fcc9a789771dfa3d1c78b8e4901ee09dc6fd80f117524bcc3fd8e9b1c160f348ce8dc31d91392678b90031da22edc60c8bf31dfa366468e907d269e25dc2778e49253637949c38f171da22fcc77e8d991a3a41f4707929b1bca))) (q (ReplayFast.packedGroup 6 0x405c71a4d419e124a6c6f292df00163d1c68789a516de450c3e78c4d23fa47547cb81b9192e37046cf8cad1b3642346d98c7f071e375c8e090a321c14bc67a992f115f2350478c8e151a8e246c784929b1bca2fbc7c187251a6e0ecc1608e6b1f520fe47998c871d764a3c417868e9a833d4c9788af925da351c48d8dc11e124a6c6f28d4117de1f9c7cd8f83198e34dc16089131cd63d1c748892d1cae3caa7cdcd471e124a6c6f28bef0fce3e0c3928d3707660b047358fa90fc20fe464390e11d763e6a6a0d29b1bca351c7a992f1280e34fc48d8de31bbe4c1c94292df00163d1c83c8d4117a64a8c705822d259a414ca04910504a93e7e94d8de5195a33a49c090909a8f4a6c6f28d471f3e3b9c75e92ed26ca4a1489092df1a7e002c7a392091bb635025e6c9c10e6e428a6a0cf731dfa36646dd8f5325e20fec94d8de523fa46746a08d36a4133f24904940325313b9e6a394031a3a45fc7818bb921ca4aac7739121253247127cfcf9f25da4d9478c4f9f9d7a2ee49508ee71de63bf278cd28525eb4bd41f592bca6cb4a6c68e8299033a45ea6a3cd471ea64d949b98efd1ee63afc9fc8f191d794d9643e8ddb251e3b1c9b28d471a3a3e7c5e68ddb1a8e3d4c99483051a3a41f443e9403210e119c76b929b16063bb47b98efd10fa4c1c8438467253637949428f7b0cf60934841872520be3b4471e865f1b56182c1168d3f1d9245dc31c9069206e381402193429ddb3af478193f91dda4a64715860b24553bb6736928f1dda38f4763909d198e3e627cfd0e522fe3af45e68f731dfa3d4c9949307195a32ac705860b045a34fc76494091ebe3aba9b2cdab1c7a4d925e6cd4710fa3afc9fc8ebd2412376ca01929b1bca1c945e6905f253238f48e2860b1b55482668e92091a0a39c4841824d0cf63dea9b2cf09253637949b252959b6a4a526d5c35f1f3241bc66382ef21394ca668e92f11b564ca26a3c87d1bb6351a983d3071ee6421c2338ed722e6093433d8f7b1d7a3c0c9868cf928063e7c9838f73210e119c76b9173049a19ec7bd8ebd1dfa366468e907d269e0fec9868cf9253637947e88eb11882139c43e9175255648a45dc8e2b12364af48fe800b1cfa3d1c6a0907898834c1c7b9908708ce3b5c8b9824d0cf63dec75e8d1d20fa4c3467c8c4127f238ac6ed8d469f3f4acc8dd92b525564cf467f91749a83382c1168ec91f3e3502620d3071ee6421c2338ed722e6093433d8f7b1d7a347483e930d19f23bf4784929b1bca370448d91411a8e4dcc7159229255534fe84384671dae3c1469f530ba10e119c7b3930a9dcf4bb49558ee6a6cf134c9b352ed995a4bb272ad29b189a39546238c409e333aa478c52e1a6e637049704c419882123c54a8fc123e1310694d8d1d22f245ec34292aea2ef421c2338ed71ee63dec33d824d1e0a3bf476493511b06420c7388f5325e20fec8bb802718824cec68b4c419ea64bc41fd908708ce3b5c7b98efd1ef63664764867b1c4209340e690831e0a39c49a88c40a67700ac99d52ed9d9a4aac9764e1fa61a33e47878f731c3d35063858cad19563502666c2ef21c14b86116836925c14d0e7fc8f669dcf3af477352ff8b0e127493f52bda53637946dd81b91ee94c3698692bd25423dcc825929b1bca326c6268c9d1caa311c98392ff1bf6070442689bf23e247149a180bd0ede417c3ec8e4502b2419297fd30d1ee64c1c60c8f0917e64af4950904b1ea64a6c6f28d1d189a32b472a8c4725fe0d343fd8465268645bc75a8d5f199a500c94d8bfb17ae2f64898837108ae38ca666ce651d7a4bc46668bb7175e47c413b9361264933362778e3927ce362466652ffa61a3dcc9838c191e122fcc95e92a120964a6c68e8c4d195a395462392ff1d7a39945eb8bd922de3ad4717930d195a3dcc94d8d1d25fe3af47328bd722de3ad45ec930718323c245f992bd254237946ef92b5262637040058b6f1e8e350c91b8e9b152e43ac6ed8493230a2dcc9524e2fa3e238bc8e2935703e6394c54b4e2f8ede38ba91bcf731c1648dc7779078a5ff4c347b9930718323c245f992bd25423d4c97889771d36386c7059237079a47149668dc30a9a376c97f4fc99e062f3475e4e2fa49238bc773d3f91d7d38ce790829ca49303dc9248e331cd94af69868f7320963d4c94d92bd23764abc75e83b125e213bc9838c19175e38e478c4fed935e3fb2777cb1123894af67848e09261a3dcc7a9929b1bca34745f992bd1d7a47e47328bb924522f646e0891b1d7e4c1c77787250372393460c86ab24ee002c3e78b6f1c7e324c7a39003228e45246a1928f1f7639ac4d28ee721ae38dc9868f73260e4a6c68e8e6517b22f5c7a98e0f1bca32b46558df519f63f347e48fc51ffe31fc5668d0b1c6a3df4756875923b13b9e8e28473256e24ac4d79343254a38d4650838f1ffa3f7c8b38a431326471e19c900ea57b3d4c978897717e64c347b9929b1a3a4c1c60c86ab257a4c347b993070d5630647a992f112ee471c5f98cad1dce246c94f8e371dde5002773cdbb1ea64bc49868f731a3a4a8c5e68e4d22f6002c7a390031dce382c91b8f9323393b9e7b993070d5630644bb8bf328063a6c94c87fb264a47142399342a57b3afc14c819d115a45ec7fe92f31b82246c70592372686471423992bca8033ff46508fc52801) (q (ReplayFast.packedGroup 6 0x5648328b3f19fe47125dcccad261a311c67c8e1f1d7a2ee47668d1d22fe439495a8f731e06500c9fc80f7253247129fcd30d188e3c3c67c8f73253637946568e1f1d7a2ee476693f91d7e4d7c96f8e3f256a376c9474c479e124a6c6f28c471a8e4d3c95a910b1caa3af49428f1925da325c6dd92bd0372002c3e78b6f07d638fc7a3913d13fa4fa46a3934f256a3af472a9285257a002c7a387cf192e3c246638c950d664d6a9f4d0e105de14fc88d93e9058217f43598ef9192a46a425c903703424aaa9f4cd47269e4ad475e8e55250a4af40058f4726b54aae6ed919ca69f351c9a792ab1d7a4bb49f48f1925563af46a3934f25da4fa494292bd00163d1c3e78c971e1236ac6638c950d66376c6874dab9b5608b49558ebd1a8e4d3c97693e9250a4af43e7800b1e8e0fac0dc929b1bca4384177930105de36ac11693551a8e4aac75e934f25da4fa494292bd16de44fc8a18d430016451c7cb8e3f037237046408acd1d6e3d5c6448eab09da0b046a090a2a6034c0478485fd1bb6343a6d5d3551a8e4aac75e934f25da4fa494292bd0016451c8018e871e8e3e5c3e78dc11e12326c64e8dab23363adc4d285fd20da3f1c6638acd21c14d566a392ab1d7a4d3c97693e9250a4af40058f4718994aae9a78d4722fe46ec83f92ab25424abc9aa800b1e8e33fc8e28c4d8c16504267fcf03280633fa9a7cd47269e3dcc82592af189a3f2499e91c52806311c95f52e196de3e5480c534fa67a351c784929b1bca4d3c77e83fb1b324dcc9708c211c420bbc29f806b1a2e4b3c76492b31b16351c035853f05de0fe47a3911b0016384495e90871ede360c0158ebd2046401c2c78d3ea5674acc70581a11e72362c9838c1f00d60fec64f8c991ede360c0158ebd25d6430c8119045261638147088e031d823d2c8524f39a10e325c95e87cf07d632541e19300a5673bf49678ec91b3230847108d171a8e14fc1779373269e2be499e8dc11e124a548cd85fd1f3e4af48438f6f17de00ac75e8f831a6d4c069808f9f80d62dbc1f58e3f22863e7c88d52cfa60e3bf46cc8c211c42345c60f8d4700d614fc1778ccb26e64d3c3ad933d1b823c2494d8de5045a0da496792b31a8e01ac29f82ef1e124a6c6f2865f0ac227f47a38f971e724a548cd92bd1c22379c2fe9087209a3dbc6f08ebd1a6e10c468152b3a0723814653876d009e0e545878f471f2e3e5479c929523364af480c8e111bce17f48438d79209a3dbc8618de11d7a1e546818d3698433bf49b98dc11a8e3c246108e251b8e331c9598efd184238946638dc7269e2be499e8d471e124bc484392bd00161f3c7a38c950d66376c68752b39d9208b41b48dcf20321f7c2ef8f47192a1acc8cd50879a3a351c83e9403210e119c76b92851e9a38ac75e92b3049a3c0c67f8f04a5c33bf49b98d99269e2be499e8d1d1a8e41f47849403210e119c76b92e11d924a8c77e92e126e636646e0929b1bca32b478b8e2518423884177853f00d641a46cd825f206e48f42b082731d86450c9c150699dfa4dcc9708f471e2e38946cc8c211c420bbc834806b0a7e4a6c6f28395161e435c8a18f39100e470481b5069994e3bf49b98d991e2e38946108e2105de01ac29f8f4725c24a6c6f2906904e627f48a18f392382376c94d8de5195a343c75982c127014a8e00592bd2546332c71092f1250a3d347158ebd256609347818cff1e094bc66c181cd1d1d32566cf8d09a326436a951c65f0eda4a6c6f292a32135470665683a723820b046ed8d0e9e2f351c78b8e871e12367c6e38cc71a121e9c64a52a38a7e40dc834825f194d351e6a3891b1b823c2494d8de525464bc475e91f91a8e3c2494d8de51fa23ac43928f9b24522fbc95592a11a0a4d3c77e8e7115f23664841824d0cf6501c70a92db1f063b2473e8d8307660b044898e8f1cd638841fc8ce32229501e9788ebd1f3648a495592a1269e13bc77e8d47280e471494d8d1d1cca2f645eb8bd50e4a246c6e093071e1237948a08dfb258e4a6c6f28d471b824a849a78305280e4aac8e2872512364c1c6cf8c4d1ff24a946cd8c8f25564a849a78d47280e47149838cad1956382ca048f5f1fc5323e7dd87e11e8e3a44728892d06be0054795905d1226324c64791d520da42541778dd721c14b1e764822d1f761f847288e3721ae00547e2905d1a164a946498bbf258d4a8e43e9141251e2a7c5138cd09f374a6c9788ebd1a3a39945ec8bd51a8e246ca0393071f364a6c9788ebd1a3a39945ec8bd70e4a41f46a3891b280e37047848de52546347483e9307210e119c76b8e1525ea3afc7158f73049a4d3c77e8f0515020fec6cc92db1d9212bc385907326a233f48078d1727c94a8e95192df23fa06e400587cf16de38fc7cb92771e8e350c8a1913f1926343c83c89a5045a350485190e11cae42349c79026a5474a6c6f28d471b823c248a086631bf6501c983908708ce3b5c75f8e2b1ee609349a78efd21063c142778a811b323e04951908708ce380c38585ff1d923d9c11692cea5474a8c94d8de51a8e370478491411bf6308444b8e25201e292c764822d1f761f8471b90d71f623a4a951ce211a2e41cc9be8ec91ece08b40b592ce9f374aac9508ebf238a4d3c77e92bd25ea0c140058f4720f208b46a08ec91ff24a92851d29b1bca3e7c8518c7f0e6e) (ReplayFast.packedGroup 6 0x119c76b8ee30cf63dec75e8f6f891e3ea28ddcf632627075477e504b85963bf27f9cefd1f9b187c75651439e06340c2338ed71dc619ec7bd8ebd22fe41fc68286450e7e41ea95bcf031a06119c76b8ee30cf63dec75e917f20fe31a48f8cc6b23e234925f5c37d22ce157c7a98f2d1c762fbc6c38c171d3a0d346f08d5f1b222fac5ee90f2a21b0c8496b528f9b1a37828fecf03189639bc9d993cca4533ff460a8de0a293053c6f04ff99e0631ac63491229fc320d47f052a59c1e3d4c05393909df720a46a64fc58ae242327eecd5505324b629d8cf030a3e0a5412d8dc1189239647928e511e0a00549d853e19a6a4f82949d29327e134d69f88d35252537869f88f63177236dc7574d039ec6489478d4de7a2fa38a487188eb19094df6474892f23494de68bf90e527ad320e5e18fa89fa33f4481b8c8119064de482f4fd18cbe201c738ced11d7f3c0c65a8681277548d691a93f0a57b3d7c69a916a9d6b3c3c6598d3522d540163e381bf1bee419a892cf031e9e41f48924fdf98563ab47a94cab971a2e2c61283210532429a7d4d1f717af31ac63493cc995b47dc9eb4d1d95ae42c2927cebd22fe4394642924f10fa3494999d33318a14a6e94d8c8517423ac473e8fbb027a3d1c3ef8f5aa5373dec75e8e64a60f38a46424ec59ec6130477e53dfa7be45f28e2cf030656370c56f906d06be18fc7488c51196948fe6e18ebd22fe439481a8f47251149266b68c2d2359387e1528dcf1b8a0da465b4bb99ec632a477e4d059e063d8c9128f1b08ce3b5c9038fdaa7af31ac63493d69ee747dc5c852939b6e4a4c77e4c4799963d947a9530d9cbe3a0a6e5c09b25b133e661190731ec63c6a62fcbfd180616028f4cc6d25a7308c61292d2a77b1a049de51e1998e06ac7cc526797fe2ff480752a1a542499c764920f1e352f3e4378d571f414a5e9f88ca91d5e4a5c69a8db69b4f3d6c80c85271b4e4e727ebc4df21c2331c0d5906c97972d0c1a9914ea5f32f2c97c51419e1237048a04f0d9bde383c786502f984640ba6bfc6cd104a35fa846c641211948ce61192329f5b0a547d64e7797e6383c73b51999b1a07cc8cc4d2397de348a7ddcdc11f7541ee7eb907a97b72f3c5ed4d619ac247825decbbd23d147765de91dca3ab31948ea4df798be37da6fecc011bf945be9508cf922dd3bf69508efd22dd32ce67c868c9b6f3bf434653d597ee4f529b1c32b26c5391e41a8e469fab16d47ea4bc197ea2f027e1c6631f853ece6e88fb298e3190463853759b6e4dd2810c64120414bde5f992f69d4b37d4752534b9aae4d2a998cbaf2661485660f9214a71326b49c4534588424d12972c48f25c948e660b92389f072fbc7c15151976a4542749c8351d25482e6f7920aa49b3f6c926503f8c3e3d6a81acf0306560da46e289e50a7e31a46358ccb125a0c3c4e6876d0cbe1f7c81b9039194e366c8c28dd3206a313c80c838f075a329481f8cb31b96448c1224ff1905242b2971d2e32065318e6318c651fe14f868b593e1252d326e8b5868d1c4a3bf27d2ce0f1f494a8676a93f1a7e23c0e78192a10e4a326c9868c471e1e34d467c8f731a0a2ee4781891b1c3e3af4924923f238a3b147b188831b324c1c784929b1a3a32b47328bfb17ae3ea46558e070c7214fc7ef8e21050e05bc8028385119e4f9c8b78eb499573c249868c4719f23dcc65592bd1d7e2fbc94d8e1f1d7a34747328bd719363c3c69a8d0517723c0c48d9249247e47146e08e712106093433d8f6309de2be46cc93071bca3f4475882c11cfa3e0c9be930d188e33e47b98cab257a3afc7848f0f1a6a34147389083049a19ec7e88eb1058239f42188bef1ec62be47c1841b1bce2ee4781891b0eb64a6c6f281cd186a3b2468183691bc244545188e34a6fb38846658e2526fa00ac7ee8ec91f8a3bec8c24fa9a536311c70f8ebd1a3a39945ec8bd717aa326c9868f0f1a6a33e47b98d0517723c0c48d9249247e47146e08f63060a13bc9838de5195a39ac7d483f91e8e321c75d910f125a4614952937d1ff238947648ccb06d2468c8a48e34a5432ee4781891b193637049868c471e1e34d467c8f731a0a39c4841824d0cf63d8c1fd8e1f1d7a4a6c6f28fd11d624a849148ebf23fa4af473e800b16de38fc7a391471a864a3c7dd8cfb1c16443495b892b1d924a9471a8d7d1b1e269c1c7900910ca3f7a8a4cc7d0d1d32ae94d8c471c3e3af468e8e6517ae326c9868f0f1a6a33e47b98d0517723c0c48d9249247e47146e08f6309de4c1c7848de5195a32ac0058b6f07d63d1c8a48d4322863e547358fbb230a0b0420d8fcd254a4454767836926fa0e3c8138e251b62332c7f98fd29e072ee46e08c471c3e3af4781930d19f23dcc8258f0925363794656931323763dbc95787cf16de0fac71f8ecd1d7e4e346a192ff13fa325c7f688ef1f6e2c4477a82c1134a17f43598c7f1f3e325481c8cdd21c1326e9868c4719f23dcc8258e1f1d7a326c6568c9d20ca2ee46e08c471c3e3af49868cf91e1e3dcc7848c9b195a3274655891b017a39b413b8473254248a475f92bd0372002c3e792771e8e400c8a48e3721ae324c7358fbb134a3f347e393771f8a2b3463f8d0b21c23df48ec4e6d817a2ee448d8f09193632749478e6d1e661f647358e4523fd419698991bb255e1a940058ecd2006)))) (q (q (ReplayFast.packedGroup 6 0x359664e8dc51ec6340c2338de11dfa47ac6b28d951f6e3d9c6cd9129150e14b4003903b2082149c65251299b3e44a46328f1097d706e447491a4a3ab339c4dc8c709893398c7588d4c9f8f06647bf50fba1f63d4a9cdcf0327363f1c59c8d0308ce3b5c8b98f4f1cc63ac46a68f85189143768ea90dca3bf1aec77e4c459ec6216c77e4f919ea63cb46c192ff235a3e4474e4cff934e401a9fcc8ff22be360c8228d8d1bc14e6e781939b1f8e12a47b186af27f246ec2bd8e8307f233fc8dd8fc70d5e15ec74183f909523d8c2228f7f1df933fe67f85711efe3bf267fd3f119fe4fe48dd8fc70d5e15ec7418f470fbe3a441fc87e11b3e38ec5f78bd316722e346228f631b6e3d4c68292250b46477c9ef8beb1e064fe48dd8fc70d5e15ec7418e51002a0fe475d84a91a06119c76b8f5324b63f1c8dd86af0af63a0c1fc8e9106be3d8c6158fdf1dfa331c88884a906a63dfc26f824b222e41b441a91c2a4b73d9403582ef22e61a3c92d8c87191a139c9de4beb9e1e3cb497f8f151b862fac7ef813108ca3a3c6e38dcf02ee0df489590dd2206459c6ad91911762192c80c9041054a3354708916d1dc232ac9ea86351c3630246298eae97d73f1c7b18f531eca3bf41a981eb0c3e42629cdd39b1e49497650c925ca737340c2338ed722e53c9e7188b92a56315ec7414c539512462267fcf0327f246ec7e386af0af63a0c748835f1c762fbc7b18d0308ce3b5c6db8f530b4645cc7a793b31cc63ac46a68cff18a646ec7e386af0af63a0c7a3892d07f23ebc7a985a31aee36046c18d7b1cd23c5469085710e8a0ecc9714c5398a63c0c71d8f63188e04c47e38b391a06119c76b91731e9e398c7588d4d1aaa2ec46db93b319fe46ec357857b1d061f845f78f53256238147938f591e5a3a4c7874f279e063d8c6db8fc71672340c2338ed722e64ecc7a78e631d62353467f8c471c762fbc7fb88ff22be35540988bb1256238142af81771e4e46ec357857b1d061f846c38d5d1ea6168c9cd8f151d263c3c7868c151bc1314e7568e1d18a6496c8d88c8d17d63c3c17784e720de3f849cf4ecd82623b329efcf031a06119c76b8ee30cf636046bd93df21c5314e9f88f631b6e3d4c70a92bb1e5a45b47878af305de41ba9cdd3f11ec6311c68184671b6e43dc6bc8d8f1b1a3d9c7578a89199246229fccf031b0e2f4c7e38b391aba38ec68184671dae3d4c2d193f927363c547ac8d8318a6351c8ba8e5122e6463c7a78e631d6235346aa8f07188e4bc40bb855f11fe457c87b8d8d1bc13c1e2d18f531e2a360c7ac8e3b17de3f1c756939f19da49ec8d84c538b463d4c78a8d831eb2361c7e38b391aba2e3471d8d05244a36d46e08c5302ee157c47f939f2206457c6238d5521ee36346f04c539e06168c7a98f151b063d645f78d0308ce3b5c771867b1f0646c473e8eb124f54e7e2d18f531e2a38746c58fc716720df46f08c1b173a3e3a87bd0f720462b448ee4d479f8e1abc6ed91a0a7374e6c6f051759e063f1c59c8d0308ce3b5c8b991751e9e496c64693f501b239a29cdcf6327363c3c71d8d8717de3f1c35793f9193a370c62883f91ca200547a98f2d1a8e4e7c623846502622ce468184671dae30547868e9d1ada2a5c8ed87d522e94e7e7818ebb1f8e12a45e98b391c763d8c68184671ea6168c7568e1d00d6305c3478c8717c24e7c9148e9d1bf61fec77e861f222e314c0638d291f02420c7834bcd979a3d6c88d901b18f214fc6d88dd31e56418a9cfcd5d171a34149128703152e440c5d88f5c9a8f3d8c7a98d471e064fc471d87a727f2370c7e38c9d18a20fe475d8f6327363c3c9cf8f531e5a394400a8f47125a3ebc6cf8bef0952340c2338ed71b6e371c6239093026245cc8ba918f1e9e0a5494c837d22ce48a46fd859d20be15248b64d479d5a07ac77e52999cc63ac471d8bef1f8e3e0c8d78d211bca410c93d539f9e063d4c7968fc70d5e38ec5f78d8709522f4c59c8d5d171a340c2338ed71a0a48945f68c8919264e7c3478e0d1d3a1c0c54b8687220644dc5d88f5d028a46bc6f2848f1f5a45cc646539f9e06324c7e38d0308ce3b5c63b8fad22e63c1e92d8c8ca7373f1c64e8dc318a20fe475d86af09523d4c9cd8c89198e3a54756539b9fc23f1c64e8dc318a23a441af8f6320da137c77e53f99e06340c2338ed727f23ac473191731e9d4fe668184671dae45cc78193f11f8e2ce47b18d4d1aaa2ec48be8e0b1a06119c6db8f5327f24524787939b1f8e2ce45c69142a73732345c982951e8e3a44728892d06be00547428f271f024dd48b692bb0532149406c90e30ae237049cd8f0706ca096c9cf53f99a06119c76b91749fc33f847a9540391aa37829bac87d0a924eea947d28f2089410e1d990431b464dd295ac2a5177d41de2b8907699ff4fc4247829924f632148b685711afd47fe7238eac9f8f340c2338ed722e647f2801c5af1d3939d60528a4b1b1a41126d0cda11ce939b69448efca0cb3d4c38686911d5932767b18a511df939d63e78e7518c3318463290dc992b4a2472f906c9f3f3a4484c4c7f982a363474e902322be02727dbcd0308ce3d4c2d18d8d1b2a3c540b58f669fdb3c0c65a87cf1c314bfe4e88de0a3a744e48e9538d9e06340c2338ed71dc619ec7bd8ebd22fe43945eb4ecd982a3c32957cf031a06) (q (ReplayFast.packedGroup 6 0x38727a0d39b244a2b5c14c932c9ac31f6400a8faf1a86410a739cbef1ea64e6c42691491e5a48a29c8cdc3251136ce6df8c90a73b435471b939c9857500c9cd8f6318563c3c60c8fab152e34746f04c2b9fbe331c6158de0a7f338ac7344c2b9fbe4e6c60e8c2b27f2500c6d94c2b98564e6c6f081f31b1a500c60e91db0abe4bc48048f631ea62a5c7d593911e1e3bf46dd82cb1bb633f48ce4c35a33633f6748835f22e13eae5f98faaa7f3311ca0193f91672133c67e939b2806202c68e8de099fb33f461a8d8d1bc133f69cd8b390bae331ca018f63188e340c2338ed71dc636dc7a98d6d1aee36146be8de1183a476c8f58efd0a3217d458c85550596376c6288f471d2224b41af91711c2a4a9477b8cfd1e4a3804715916d0e76420c7588e691a4212bc7888e671ce61da46f281af1c6945c616584df20d9347660e8d1ca7f3384c7a992f11eb24fe2818c8a520d9402668184671dae40ac5eb4c35a08a30d48044db39ec63d4c6db870b22da3bdc285849b1c06331c623939b1a06119c76b8ee30cf63dec75e917f1b66438c9bc90e51cd245f47a78eb121063d9c4cc8ee1100e18fc81888e91c024bc42af8d1d0e7e3abc64283d122e140c67b18f531b6e1c2c8b68ef71c0640c443e873f190936ce6cf8f531dee331c6e08db3210647f44f28e8a9b67371c68184671ece375c4cc8ee11b36472c8e681b51b6631947a08d609dc3375c4cc91d89e1b3d8c623939b1b6e3d4c2d18c1908ca3c346f48f150d6e3a7404e915f1dc245b4789928f1bea311c2d18f531bd23c54770939b1832119435b8e9d013a457c8ae8a970e06389c8ac8c7f1bc1389e6238d052736306423285a31ea637a478a86b71d3a1c0c68184671dae3b8c33d8f7b1d7a3dcc9128bd322054a3e9478d0308ce3b5c771904f1c4e4e6c60c8c4708ca1adc74e8a971a06119c76b925b1e0a3d3c8fe8d2121f607146ed92031e8e002c47492de9c4f3c947008e2b20563c147588d21225a126c2858db5190a39a47b386cd1236461449681b51e8e389c0e28e6aa4b743ec9cd8f631a06119c6db850b1ece375c4cc8d1d1d5e33248ec87cf11d24b7a68ecd8d03e6476a947c6b7251d44b65c89142a09f420c79e8f4f224a4ecc8fe8f251a422e348a181c521f636ec6429163052a002c87bcf47240545665fd915927361cec6f08d8d23b6411487b8b731a9e413a832cd8d2253101c8ed4f1388ca1adc5688c7f1bc13b869cd8c191ec6311c23285a31ea637a478a86b71d3a02748af8a970e06371c68184671dae3b8c33d8f7b1d7a34149128ee127361aac62385a31ea637a478a86b71832119474e809d22be45648b38339152e1c0c5fd8ad71e2643dc6c68de09dc33dcc8818ab30df23b84568873b23ba378477e8d8d23b639d48228df1080e07cc5b98e03224a4de478290831b822c448dd8e671ece14c46eb8d9b205a44a426e4f139e262f5461e8fbea2b3357c6f04de99ec6311c9cd8c191e1a119468184671dae3b8c6db8de922b2385483282a51d3a3804715902b22da1c0c8968eb11cd22e449eb8d511766455468e8ba0a2b3311c9cd8c191e1a370c6f48d0308ce3b5c771867b1ef63af48bf907f1a0a4564623939b18323c346f491df1b9e311c6e18d652032471c8418f4f224a4ecc8fe8f251cd24ed4475800b1c9a32128acd3ff167244949bc8c831e0a059483d4f11a73639fc56b8d4ca2ab3414912811922a94ffe6e78c9d270a406480d88ab1c064ffc7888c4727362ecc60c8d0308ce3b5c68290831e0a399c42685d71cee1c0c54b809d21fe43ac8ac8d2b050e3c843444f119e4a31447a3800b25be31dc8d353ff9a06119c76b91fd1e0a03649c65385993a1f7c7a38ddb2339455604d91029acb370c68184671dae1f7c00385df1e8e3e5c7278e271d62380494e841b234d393e3ef8f471ec6393c77e51c7a736306468184671ec636dc701854d0c961dfc8b68f671cce16bc35592f70a9604448b391c6a3bf3d8c8ef4de9993a37a46b28dc51bc6373c7b18c47273630647868d0308ce3b5c6db91551b8a373c7b1874520321f7c7a392891df945568aa939b18323d8c6238d0308ce3b5c6db8e631c023d3c8418f05109a39dc8b38339270a380c1b4806102d645b47338f670b5e04449ff51559d6245f47148b911f6e3c94782884d1cee1c0c54b809d22ce43fc87591550672450c6428fbb1e8e1f7c80c836902d645b42d78e729f6f1904800800b0f9e3d1c6288e269ce745f471493d71a06119c8418e731ecd4e166e28dcf2032001c7cb87df1e8e469c20d919a9e1b04c478653ab9e064eaa903cf03240d4c3e781930ea7e34e149f8502b9e0640aa700cf031c014f8e78193e2a75b3c0c9d653b39e064eca9dacf0327694e4e78193929e773c0c79d52319e0648c2973cf0325cd32d67818cb49d333a649f851239e06448a74bcf031d2d2e5e7818b96a2db45b49f84ee39e063b8a84bcf03212d34ee7818d3aa1bf3c0c86f514d9e064532844cf0321113abe75793f09b2f3c0c6cb4fe59e063f9286ccf0321b13cfe7818c0317fa48045cb4f4f9e063d3a792cf031e4935967818c4708ca4e6c60c8d0308ce3b5c70a906519ae3a7404e8687226e3a3c792902b21064f5c6e78dc71bb62e746b24e73973a4e6c5d98b890a96160473988971f7e403c77d85ff1e7d) (ReplayFast.packedGroup 6 0x39cc63f85a31ec63d4c97f8f152786382c91290f91eca4e6c60c8d0308ce378477e8c0b0c3e43cc2698dc325123d1c3ef901b1eb6374c2a69262a6f744948418f0526f64e6c60c90ab17de489497f92291f56378487c8d9121e6257463f537ba3763c549e7d27117a14abe6828d0308ce3b5c771867b1ef63af48bf907f1672320c83d8bef1ea64e6c5d781c1255e18c49e78c1926f54f3e4018d00a4e3340c2338f532736168c6bc8dd31b9e3d9c70e84d321e53cf668184671dae370c5e88f051e7a47f49d98f81190a0cfc14a854924e2417a5e8cdc32786153480c80071c9e3fe263fd39b183242ac6f08d9123b542ae5e9855f1ec63d4c8558f0f1e5a4e6c68184671dae3b8c33d8f7b1d7a31fc7b98bef1a0a48946568bd1214e35745d993cf152e3d8c8558f0f1ce6340c2338ed718fe35347588e631e9e3c14771867b1ef63af47d4939b1ea63cb497990831f02157c7c18e7d0ed24fba9e7d2691b024f3c8d653c39ea60cac1528eac9f9b3d8c7e68efca15742ac7f08ec5278542ae68184671dae3b8c33d8f7b1d7a31fc7b9855f17de361c7a98d05244a168c78a8f591e5e360c9788f83136e311c65690ab1c3a35745de8d8b173635d29e1d3c31ec6340c2338ed71dc619ec7bd8ebd18fe3dcc2af8bef1b0e36dc9cd8d05244a45046c08fa3195a35347d48bd12156429c8818d5d176635447588bbd01b2398c73e8db518a242ec7a78f471af23c143ef93cf25023cbc0ce924ea283340c2338ed71dc619ec7bd8ebd18fe3dcc5f78d871ea64e6c68292250b4645045d791ff026226dc6238cad214e38746ae8c1f028a44c28ffd1ff1ec636dc85a93cb22da31fc2af8bef1a06119c76b8ee30cf63dec75e91ab1e5e35dc7d48c511e8e428477e524fa03215348b653cf97de361c9cd9225026205149e790c0a1431f7c7e651ff98fe340c2338ed71dc619ec7bd8ebd22fe347a8a0cf631b6e42d49e5916d18fe45025eac3691ea621f45ea91fea283340c2338ed71dc619ec7bd8ebd23ee49a4642887d0d9a45029e5cd0308ce3b5c771867b1ef63af463f8f730abe2fbc7a9939b1a0a489495d910d236246bc5e88d6d02624f2a85ad3c318fe340c2338ed71dc619ec7bd8ebd1bca35347d492691d6249b473e4f2f9ea6168c78a8f5924254f0e7b18db70abe348c8b68f531f063d648c08c7f0c7a340c2338ed71dc619ec7bd8ebd2786370c77e8f2f255e49a47e68f5118a13cbe5e98f2ea787157c8c08de51ec636dc691916d1ea63e0c7ac8c7f1a06119c76b8ee30cf63dec75e868523ee3ea46428dc318a20a5443e93c298ff157c7b18c7f216a460477e848f152a37947b18f531eb23cb47878db7257645b470a90a0a16b3d8c7a98c7f1eb23cb47878ec51b6e4aec8b68e1517de340c2338ed71dc619ec7bd90b51bca2a542478dc3249e3ab429f8efd238a2b7c30f923ea16b3d8c7a98f591e5a3c3c6db92bb22da385485a8efd1d8a36046bb93df1f9a1f7c7a38ddb20f14f7e9ef938d088a231403e919b07f23d1c7d787df1bd6369480d50b59ec63d4c7ac8f2d1e1e3b146db92bb22da384c70a939b176a1a5c42b855f1b0e340c2338ff71f7a307c3688c2d216a2ce489290831b8642bc6a78d57271a3d9c1b48dd320321f7c7a38e6ca15f34145e18f631a06119c76b8ee30cf63dec75e917f20fe4e6c5da90b520f63b146db90af216642c48ee91652266357c7578dd1198a3f5468184671dae3b8c33d8f7b1d7a380c1b48ba326f13f567ea93d91bf637c424950a19d8a340c2338ed71dc619ec7bd8f531b86493c75691c515be187c29f923f992648fc0358bd7190a4284254887d1da241827e6c3691ea6387c7e68f5aa2e33d8c68184671dae3b8c33d8f7b1d7a3d4c9bc8efd22e2340c2338ed71dc619ec7bd8ebd26f20da4762861f1eb644ec3ef51719d5a331c70f87df1d0e45c289dcf47272142d66ae8d55215e42d48ee8d7497ab0da47628f6310fa4d8c8378adf1df931fe54b855f17de3d8c6db8f530b463e0c7a0916d1e2631fc8d68e8f1bda311c7b28e1d18fe2f545ec8bc31b0e3d4c9cd85a318de3c546c592d523ce44ec6af8de0a2b34b548f3913a9c4f21f48a04c6f8a7e2f545ec848f152a340c2338ed71dc619ec6378eb11cc639f47a78db9193a420c09e832b2736307c68184671dae3b8c33d8f7b1d7a389c80d8f5b1af2374c1b4854d1cf63d9c9bc8f0503fa2a148ac4c6f9bca45f493d8e2906d232145eb85710a3e31bc68a4c7f97aa2f642478a951ea64e6c2d18d6d1aee360c78a8c7f0b463d8c7a98d831e2a35dc2478a951bca2fbc68184671dae4e6c6238dcf054a493c7878c1925e639cc2328e9d1c36382c6fd928f1d62398c7a790831e0a3e048e381592032457481b4c7f9d5a387460f8e7b03fa2a1463f917d24f638a46428ced17ad31fe1958d0308ce3b5c771867b1d62398c73e8c9d1e9e04f471390831a06119c76b8ee30cf63dec75e939b20363d6c6e983690a9a3d9c9bc91591e09389e59b8c6918d61f7c0038d97223e0714713515987de40ba713c445208d45768a989fca51f168c7a98d831e2a35dc8be927b1c520da46428bd7203234547618006a49f0a946e78d0308ce3b5c771867b1ef63b146638c6b18d2493c1b490190fbe3a2c6cb4f1397de3d4c9cd85a3236246bc90a8131188e))) (q (ReplayFast.packedGroup 6 0x3c146d9854d25c143ae7829124a4c715343fa9262a577489487c939b229237840f99182a2cf48948b385af084243e28b3d39b1a0a3dcc912916715ae2f4c87a5167a7363dcc682922522ce2ed45e990f4a2cf3dcc9128d0522ce4e8c9cd86ab18324aec87c92f70e0645546f28de10b463d4c70e8bf32156340c2338ed71dc619ec7bd8ebd21d63c346b68d7723b637c40f9840716e62ce489293792012420c7828f671bae27ac6cd92b7072e409c0da83af1c6e38fc81e8cd7200143ae9cd86ab183237848758c0d0925459e6f0939b0d56306491292bb21f24bdc8b383390d0e168c7a98e1d21d643a45f98f731a0a3efc37c889721ea3c845da85811fd630346b58f0ca5774e6c60c90f31b223782916d01919be4102855cf631ea64e6c9128bef215648b495d8f4106fa44dc9e492f91e5e3f847628f53245a4aec8558f731a06119c76b8ee30cf63dec75e939b1a0a48942d19137016e43c489b92f91ea648b495d90ab273648948a8922d064226dc05b92f91e5e3f847628f5325763f7c93086f9198e380c7df8dfb219e37ec7978fdf1b9e3f847628e0d20de278c7ca8dc32031433e8678e111eb61f7c7438f98a2a343e496a8d911bc143c687a8bb5053243c48a88d731a9e355496a9379224a370c70e90f92106331c6e78f6702d640643ef8e871f3241b46fd86dd26723efa9e4d1671e1e306435592f71ffa43e46f08c0b27913d067a9922d257642ac7b98d05244a44347a090f4a5f33cbc7f08ec51ea648b495d90ab1ee64e6c68292250b4638143a0891f15ae387487a8dcf1d26443419092f90bbe380c6e190189e5f34147b990ab244a3cbc5e990f49e5f3d4c91692bb1ee63cbc89b85a31e2a42ac68184671dae3b8c33d8f7b1d7a4e6c9128bb515ae0a648788d731a9e355496a93791672449487c8c2b1e0a31145888dc1233a32d43f0522d9ee63d8c6db8f5322da48b47a98f2d1ce548b6787922d1ec636dc8b693c327362ee45da90ab1ea6168c7628f5d22e235545ea8a9521e21b447188e1d0bbe373c6e1901897ab2ee48b88d551d8a3d8c6db916d27864e6c5da90ab17aa45c48558f631b6e45b45dc8f5d1b86420c6f48d551d8a4f0c9cd8bb51a06119c76b8ee30cf63dec75e917f2032001c2ef8e3121e237942478e47190a3b0c8724bd59e9e4ecc73489e51b8a3f345ea85df190a38c424790f0a45b3d649164e319ea64e6c2d18e050da23a4c70e4ec39d863fe44f285711bb638d28b8d0ab1ec636dc8b68bb91eba4f0c8928dc3210645c476293c327362ed468184671ea6168c54a8d4f22a243c47b386d11ba6387480c8cc71dc2177a7aecd0308ce3b5c771867b1ef63af49cd83690fea3d743fa854d06d2340c2338ed71bb638c49cd8d0308ce2a5406c915124c538c67348e311e9e1cfc7824e3186d23b1468184671dae3b8c33d8f7b1d7a45fc9c690e5190a370c8ce8e3126e93d76892937921062a548a88f66977342ac7b98d05244a2f4c87a4de9a1da43bc68184671ea64e6c2d18dd31b9e3d9c70e9363802235648174e479d8a3f847b18f5310fa391c77e8ead15be4d8c8374c7f98fe4e327b9cd0308ce3b5c771867b1ef63af45e18f72a45b4e6c9168c1d1bc148b65e98f2f0b463d8c7a98f151b6e45b48558d05244a43d4916939b176a3d8c7398f0f1fbe331c6e38c2b21562fbc6c38d0308ce3b5c6db8d9f1bd20d7c31f8e9117723bf475782cb147a357c7418f5d17c2449c8c982950ede3c148fe522d9ea64e6c9128c4721f21b449164be3a3122f8a89ad1351da63daa89ac2ef20dd4c1636e9304a61b2bcc2bd930d1f314b5e87690ef1f42169c6fe90749bd3331c7b18f531dee3bf416584df20d93cbe2d18f531e2a360c8558bef273634149128f2f25e246c44db90f921ea307c6c58bd921e539ce8558bef1a06119c76b8ee30cf63dec75e8f532736341491285a3183239cc3439167226e37a478a8f2f25e226dc87c8d8b218e1b447b990f49bd339cc3439137215634149128de916722e3496b8e730d0e37a459c9135171a32749cd8c1921563d4c68292250b462f4c87a8bd91d1e35b494790f31bf626fc4268e1d1b9e3cf2947cd0308ce3b5c59c8b8d1a0a489487a8bd927362ecc64e93c321d63d4c2d18d6d21e638746e78bd1251e3ac47318f4f1e0a175c2494e8f8d0e44dc7c190ab17de3d4c91291ad1d1e37b47b28c6f21f14b5e96b8f1321e944d65f790ab1aba4e6c60c8d8717663d745c68d05244a070489a848f0a0643d289ad137226a2fbc7c88d009bd34e6c60c90ab1bd247f48418c9d1a06119c76b93cf1e0a31fc06c938c9bd347f48418c9d27864e6c60c90ab17de340c2338ed71dc619ec7bd8ebd1ea6168c9e78f05229237a48fe8d0308ce3b5c855939b1832420c64e92af279e3c148a48e730d0e44dc7c18bef1dc619ec7bd8ebd1ea630a4756933f1ea630a475691fd2106340c2338ed71dc619ec7bd8ebd190632749e18f83215645fc9cd8d05244a1b4426990f51ece3e8c3fa929b1a3d4cfe8798d6d24924cfc6f68c6f195937a670e8de91b024dec9bc4f918c5246ba63fcc9d27864dee7e68ff9000d39ce9cd8c192156340c2338ed71ea6168c739937b1ce64e6c9798c1917de3d4c2d18c7f1fbe04c42328f911d3a386c78a8e0b1bf607046e78f3c98ff2e74855922521f2) (q (ReplayFast.packedGroup 6 0x420c9e18f531d5a459c54b8bf32736306485590fd1a06119c76b91d11e0a477c2a693c31eca37fc7b18f531d5a48cc7a98ead13ba15349e185df22a6435c4fe8ca720d548ce7ad861f1df943f67c089bf0ff63a6c89c80071aca3e5c6d94c9d9e4a36fc64e9384a1ff45b43558ee908421fec86590c51cf6378487f8457181a3c849005139a7863d8c89c8f5aa3a3168c7a98e1d1eca364c9cd84d31832452453b8de123a23e3c87e86ef246635646a98b3918fd3d962d18f631ea638747569167152e2fcc9cd8c191b6e34147b28421185a30c43d5916d1e2a37a470a8d0308ce3d8c705914924c6474c8558dc3000e35947cb8c909bd337a44268e9b0ff637840f991eb1632155479092009bd342ac64e8dc31bd2340c2338ed721063c147b38dd317a137a69c28f249ecb168c7a98e1d21964e6c8b38a9725e6168c7b18f531c3a3ab460c90ab1b6e34147b285a31ea64bfc78a8dc31a06119c6f485a31ea64bfc78a93c31c16340c233938521063d9c6e98ecb000e3e5c6484de99e4a35948418ecb1ba63d9a7b2d16d0d561d046f08d91181a431473d90ff08ae3c8490051d39eb644e630f8efca19736248b38a9717e64e6c60c8ffd1d3a37846af8d911e82432c86491eb0f920d3489c4f419abe30645f98ffd1e82105c4ae91d2a2cf3d8c6db8f530b46459c8b68f651bd24ffc705914925fe3c546df927121f63d42938cead270a168c7a992ff1e2a36fc87d939b1832420c9388ecb000e3e5c64853ffa7fe168c7b18f5321e6489487c8ec11e2a36dc8b3916d1bd243ec8c15385a3fa31447a3800b1d41460e95d9182a7ff48947b190f321f2168c7a98e1d1d823c546db916722da37a487d938527fd43ce8798d911bc143ce7b18f5318523ab42d18ec11e2a36dc8b3916d1bd243ec7b2939b1832340c23390f309a637848ed840703e6449493190831b6649c46df90fb16de3e5464e90189d833d945f9939b183248947608f631b6e459c8b68de921f6325c7b28bf3273630648558d0308ce3d4c91285a3194a3d8c6db916722da37a45f990ab1ea648942d18f0d1c0a3d4c9cd8c291b16134c756915f1ec636dc8b3916d1bd243ec8558d0308ce3b5c9cd8d771b0a35f4474903925be002c8278f6708ba097c9188f051a3a37828afcf651ec63d4c6148ead2736362c04e915f1bd236dc8b3916d1832340c2338ed720464114708872b1bc23bf48ed8d1d080e44948418f0503d6165451e8dbb1cce46ec29891371f4d3c3670e90f91e1a30ac6b68d771afa23a470290fb2736306468184671ec636dc96f800b0f9e3d1c82790eb23b23b846ea8f671d5e0c5c8ed4ca5994a387487c8f0d185635b46bb8d6b1afa23a496f800b0f9e3d1c82790eb1dc23d9c96b8b7300223abc59c8da09d833ff47d58de121f236448ed895d194936866ea8da0994b362c87950eb9a06119c76b8f631b6e4e6c6648efd1d5e28f48ed929d080e43aa81ccde91ec636dc8b3916d11d23d8c6db916722da37a487d939b18324b7c3e78e3f21aa38dc4fe903904a232946f08d0308ce4e6c8ed8df1080e3b049939124a09f420c82793b523f944de7cb90989bd3168c7a98de91e2a4bfc9cd90ab20122ce45f98c19226e35dc7868e1d1b1644a46f05137a1563c9468184671dae44dc78285a31ec63d4c6f48f1525fe4e6c8048ee31c5636dc8b3916d17e6306495b91bb0af636146be8e691a421da40e2919f1e8e24b477a52b79e1a387459c8f631b6e4e6c6c592b7195244a475752b79ec63bf27a0cbf318320d3474e51378b463d4c6f48f1525fe4e6c68e8de09bd342ac792908320122ce47b18db722ce45b47a993c31bd244dc8558f251a06119c76b8f41256e3d047b18db722ce45b49e190ab1a06119c76b8f25225a393c78251379d5a44dc85587df1e8e40246e18c9d18a144de6e18c9d2036187c77e4d659e4a340c2338ed7256f452495b4f419b863d8c855900916723c948418de91b6e459c8b693c31a06119c76b8ecb225a3c142a691df20313b2e9e18d0308ce3b5c70591491d9640627b2cf631b6e459c8b690ab1a06119c76b8f530b4638547b28fdf0d6e3c546e78f411c1645246e18f511e4a3c142a68d6520313d062d18f631ea63d9435b8f151fbe38546db916722da3d049c293fe9e833d942d18f631ea61adc78a8e151b6e459c8b690ab1a06119c76b918325764adc7924f519b86373c68184671dae4aec7e690190a9a3c147a7912523fa4ecc73488eb18a232147a3800b22c54ffe6fa8bf31e1a35dc8558f731a06119c76b8ee30cf63dec75e917f20fe341464e8fcd27fe41ec0b29378a70b3f7c5f98f0d1aee4e12896cdf517e63c346bb90ab1a06119c76b900920562ce48968c8527fe32747dd8f511f994ade7278f04a30732747ef8bf31e1a35dc6e790ab1a06119c76b8fcd2032153478293ff22494aee0038f9711d23c2a7b2ce151ec636dc8b3916d2156340c2338ed71ea64e6c91285a31eca43e461887ab1e2a4aec6f091831ec63bf430f8de121da43bc68184671dae382c60692b71e0a15348748f5aa56f370c68184671e9e44948fe8f251cc63ac47db8c511cd23d1c6a887df2466498c7ad5183a306101c5b98b39224a40248418f051b7e3d9c8ef8dd3256d43a60038e4f207b3e5c6d94e4f9c9e402295bcd0308ce3b5c59c91252012) (ReplayFast.packedGroup 6 0x450e77d8ced19093e3e9cd8f63080e3bf47c78adf1c1641ba7b2cf631ea6459c78785a31e2a30ac75690ab27f23d9456f8efc9ecb3d8c8b38f0f205e3d4c77b8e7521563dcc68184671dae31447a38e9100160d7c7b2906f2056450a9fccd0308ce3b5c7718dc11b764fe28a1caf310fa3c148a18c84a05f3d8c8254d4ba736168c7b18f531e2a30ac70e8ead22ce3c3c8558d0308ce3b5c7718db71a9645b477b902f21de39d459c80d92736168c7b18f531e2a30ac70e8e75167243b48b38f0f1b6e352c8b68ef71d5a340c2338ed726c6420c7b38f05188a2bcc22e91351df94d8e7b18f5322ce3c3c6db939b0b463c546158e1d1a9645b475690ab1e4a36ec8259384a1df39a47158f631dfa0b2c71650eda1da43bc9b1502f9cea2ce48178d051ee648946aa8bd321e940be7b18db72736168c7a98f15185638746a5916d21da43bc73a8b391d5a459c7878d0308ce376c5ce902f24ca500c68e873f1d5e3a946de8f6511d22dbc6a19065230a4c9a752cf6322ce3c3c6628f531dee42ac68184671dae40ac6428dc107a221f4999506587a24e12932cf631ea6459c7878db72736168c78a8c2b1c3a352c8b68ef71cea2ce460f8ead2156340c2338ed724ca4194681846724ca378c7b18f5322ce3c3c77b90ab1d4a3d3c7928dbd07a23eda832cefd1d5e41947058d651a06119c76b8dbd1eca23a49c28b6f21063c146a193a49acb3c947828af322693a9676b90831e0a3d9c5798ea49a97307c6a552ff9bf6124a73ac5a31ec63d4c78a8c2b22ce3c3c85590091ea63ab49528f631dfa0b2c716cdbb192238b49444c2b9a06119c76b8c4718563c0c7828f631dfa39d4781908325fe2cd470591671e1e331c8558d0308ce3b5c6db8f531aca3d8c77e8f6322ce3c3c9528e751c1636ec67e8ddb233935968048e0120563ac42bd89371d063a4467e835f1dee45b46b284df19ed33f66638cfc9e0742ac7928dbb18694bfe73a8e0b1ec6311c61591671e1e42ac68184671dae36dc9cd90ef25fe45b45258f03186a420c7828f111ec63bf47b191671e1e4a947818e751c16331c26f906d06be3a449444f11a01238048158b391d624cd48be8c51276a15ec7b38e91125a3bf41a993ad190a3c4470187a9014a399c9cc90e2992b137c64a4f039b763d8c6238db725fe45b452590ef1cea382c61591671e1e42ac68184671dae4e6c8048e0120563c9459c8eb121063c1499a917d1b823d9c87180a51e2232142738f029e2342ac68184671dae38047588f732736341491293a314763bec9c58f109e0715ec6638f030af638f49d58c5727593c0e3578e830fc20fe4748835f275a3e6466b8f0327b94bfe7b18c471856459c78790ab1a06119c76b92ff1b764024792930d1e094bfe7b18f5322ce3c3c77b8e751c16311c6158cc71a06119c76b8c351e0a2bcc99991e106be3a4497f4e75a73639d460e8de0a29321f468c4e759ec6311c73a91491b7630ac68184671dae449478291671e1e331c77e8c45254a137c836835f1d224a228a4d149273641946f051c99d0e472273ad14921564e6c8048b3920ca3782986cc45198e3d4c77b86af261945267b18c472156340c2338ed71dc636dc405914922da39d49d88dbb1c56370473453b19ec6311c4058db7229245b473a8b351856460e7b191671e1e42ac68184671dae3b8c61a8f0523064a948048e011c5640ac7588e691df64ec464251839ec6459c7878c45198e42ac68184671dae3b8c33d8f7b1d7a45fc8c1902b206243928c1cf6322ce3c3c6228c352106331c8558d0308ce3b5c9cd91831ec6459c7878c45198e4aec9c68c5119fa3bf28c1ce0126663ac48c14efba73642ac8048b391766340c2338ed71c023ac45f88a3b1df634045cc8d4c9acb3d8c8b38f0f1a06119c8c1939aa5773d8c8b38f0f188a331c818518389ce01d46428f811df64cc2818d4111e8e3a44005835f2062469a7dbce631cd23ac47db4e759b0a39d46f04c359ec6459c7878cc7215647f479292a5186945267b191671e1e331c7a98ef7229247f48c18c359dfa24dc1658c34a30742ac6dd8f24a293311c6158d0308ce3b5c78291491ec6459c7878c471856340c2338ed71e0a2bcc6228f531dee331c99991e106be3a4497f51499ec6459c7878c451ea63bdc66390ab1b764024357930ca5ff376c8ce53339ec6459c78790ab266640227b2cf5311d24dfa8b3cf532736168c60c9167152e3d9462392ff1ec63d94623846522ce2a5c5f9939b1832340c2338ed71b6e373c6e191491cee3a74355884d1c2a45b48c18f05135e153480c90ab2576393a8c1cf631b6e4e6c7b28c471832459c54b91491cee1aac8b6846517e63a7470a884d2156460c79252ff9e2a4bfc7d551499eca370c6e78f63188e42ac6db8e0b229238542d7916d1aca3b2c7e68f4f224a47f479293b31cd231447a3800b22c623ac6425149a292382c7b28dcf1ec6311c2329167152e2fcc9cd8c191b6e4bcc70d93c11bf6070479e916c9acb42ac95d8d649ecb459c54b8bf3273630647b18db71ea634142d18e1d1eca134c6c990ff0f564bfc86550ff9e2a43fc7a98ead215632748e893c31ea63ab48b38a9717e64e6c60c90ab1a06119c76b90831e0a15348ef90fd1bf62cfc7c087fb1d3644e4003903d1ac943f668184671dae474478291df0a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x46b27a2cf451a493fce4758c849a0b374c8fec64b20313ab68be8e2917ad4ba615992e8997332ec65c9112a6ff0b747e54c478c3e0cac7ad4c319d022be45f78d81152a42b461891b0a057354406e809b176242b27f0cdb9027a406a7d9cfb30e8a05ac6e64e9798d631a474b4d9798d631a46cb50db98ba316486d53338b2a4692855cfe51c553b1695e8efc9a07340c9f09199254130ae5c4917d1c524f5a7eccb3918d631a47ec5307a2fa152498351678d764af477e51819d022be48c04f638ae238d2740ce811ec6459c7878c2b1d8a42ac68184671dae3b8c33d8f7b1d7a45fc7a98dc326663f8481590e5188e002c320937e9fc330ac7b191671e1e3f8475691fd1a0a33f477e4ead9856370c7a98ead1fe64e6c2d18f631ea6387460f93b51bf63a0461590ab1a06119c76b8ee31b6e380c8048f531ee63ab2804d0091c563c9459c8e6921063c145d985d706d205ac8b68f670e82364c6ac8f55150a1bbc73d916527d93fce7f987df1e8e3dcc68253339ec6459c7878c2b1d8a3d4c9998f471d0e34148f08f731d594cce6158f6322ce3c3c7f08ec51ea64ccc75692251ec63d4c00593331d5a30ac6e187df1fe63a048b38f0f1fc23b148d3937f19de41bc1af8e9118a2467445b938ca44b3414748835f2449311e6348f4718a231ac6cb522585de41ba999cc2b1b863d8c8b38f0f1fc23b1466391fd2665341661590ab1b863d8c8b38f0f1d8a31448044f739ec6459c7878c2b1fc23b147168efca76b37ec61590ab1b863a047b191671e1e3f8468184671dae3b8c6db8f5309ce2bcc642916d276a3d8c8b38f0f1bea30ac8558dc31d023f847628f731a06119c76b8ee31a0a48946238cc71b9e30d48c19083166a3b749d183391f6e38ac7a18ceb20323a1c003906d1f2e4f127dbcc2b2156370c7408f6322ce3c3c7f08ec51cd23edc3a28e4f20314ed675693b51ec6459c7878c2b1fc242ac87453b59fe61d149c68e691c5636cc9da800a9e87340c233939b1c06192c7a1854b1ecd3a067b191671e1e30ac7f08ec521563a048048f031b86314467e8efc9e07168c7b18f531c3a3ab48558e8120122ce46a8939b1766340c2338f032106459c7878c2b1fc23b146db8fdf224a32f46288f470fbe3d6c80d8e031af2374c6e88f671dfa3abc2698b731f422b7c377906f22ca37ec9844cbd9b8630aa7efcc2b1b860d7c74890ab1d0240247b191671e1e30ac7628c509d033d8c8b38f0f18563f847a98e81185636fc7b191671e1e3f84762800b16de3a1c7ca8fdf198e373c836901b197a3bf27efcc2b1b7e2dbc7ca8ff31c06002c74383eb1ec6459c7878f0321063f847628e1321563dcc68184671b6e3d4c9cd85a31d5a3f7c70e8c1f224a406c6bc8dd31ba23d9c77e8eaf09a6354c56f8b7320de3e846fd84f3150a3c8c8978e7b1176165480f911b22aa381c8084e81a3fa36cc75651fd985636fc7b191671e1e3f847628ccb1b9e3bf48fe8f631dfa30ac8b38f0f198e36fc7f08ec5197a330c836835f1d22466a8fed01b0fbe177c7438fd6a24b3d8c615861f1df93fce7b191671e1e30ac7f08ec51fe63d4a781cf530b463c0c70e8f5318523ab47b18c2b21563c946df91671e1e44949d991fd1d8a23ac6428c511e8e002c7404ff3a0323d6c6e78ff299d730ac6df8f6322ce3c3c7f08ec51ea6002c3ef91a720323d6c6e78ceb1d5930ae7b191671e1e42ac6db8f532736168c78a8c2b1d5a387460f8d8b1cea2ce46a58519254a352c42b880b1cea2ce46ae85a31ea63c546158e1d1b164e6c60f8d891ee63d946c28d5125aa1d045a580a52192431480391591aea455437e9012a5ab39d459c8f6501b2352c7b191671e1e39d42d18f531e2a30ac70e8b390a323d9496a8db722da31146a88ed311d62f8c2b2939b1766362c60f8ead1a06119c76b8f0520aa19442bd8ef709a63e84377916510594a967a78f25254a40bc6dd8c511f6e4e14748916d06be1d045a58e7f218e37ec7c78de09da73d8c8b38f0f1cea168c7a98f151856387459c8d4b0a323d9496a8ead0652126c6ed8ef697c73d8c8b38f0f1cea168c7a98f151856387459c8d4b0a323d9496a8c451d5a2f8c194849b1bb63bda5f1cf631ea6459c78785a31e2a30ac70e8e751672352c28c8f6525aa3ab49cd80d91bb63bdc26985a31ea63c5473a8b391eca35446158e1d27362ecc6c58c1f1f421bbc8b28492988b420c59c8d0308ce3b5c7b18db7273637c42eb8011080e3c147b38eaf188a11746628dd917c53bde68184671dae3c146228f631ea63bdc8418f6708ba3bf456f835320de3b4c81452d59a06119c76b8f631b6e37ec73f916d15e603647824e7f9b164e6c60f8f730e822d2c05290c522aa39fa7b2d39b1cea2ce45d985a31ec63d4c78a8c2b1c3a362c60f8db71eca45b43a08b4b218e459496a8dfb173a124a96ace751ec63d4c2d18f1518563ab48b38f0f2156340c2338ed725aa45f47588e01205e4fe49528c511e8e3a44005835f234e33bc83752d5a1c638a46a58b351cea3d8c7a985a31e2a30ac75691671e1e4b549528efb19da321296ad0e31c52168c7b18f531e2a39d49cd8c2b1c3a1d0460f8d8b16964b548638d4b166a3ab48b38f0f22864e6c59c8bb31eae379468d8d551fd53d5e6de8b391ec636dc800800b1d0e3e3c7578cc51ead) (q (ReplayFast.packedGroup 6 0x49ec7318eb0999b1abc6254e8d9b523a32936cf09189649b45a18f5ea4db30945de8f251f0646049368cb31c2a4ecc62588bf1e4a33346128c4b2766379445f8f4f1e4a4bc47318d2b1d6249446e187e107f23d1c7d690d11d761f7c649868f09be34ec93d8fb31fd133368928c29005634ac92887e107f23aec666868ea4db30947848f8304562504892d1251b6d2ef6784930f1e9e312c7929219177a30945f78d211cc63ac461791b11bca49b493d4bbd984a3d3c7318eb11e4a2fbc8d58de51a42312c936927a985f3a040a28bef1aba361c6248bb1216e35540988c2f217e2ef485c8c0f22c134be6128e81261e3d3c6258d5d1e4a361c9d992191e122fbc6918d211f0a4a0c0988145189235545d88fdd053234bc85b90ad236230cc7c490bf231a2ef460790b89f0b3604734825b24d94a0e61292829e4b3e147925277904a49da887d10f1efe33cc8d14c97992e1d143e185711c3240846388f7d00161f3c1f58b291256405a7c2d3b323f6312a9d9d30f276632147c28f4f18914f3661291ab235e360c695916d07921814906530f96724c3a97fcd2b22d9407e07b868120514d068978ed719ea119c8b58bff18064d02695cec91b6d414e82985d71a55491e5e391f6984f33ec78d8b39252e0b2c6139247184e3c6c709901f184e3c8c6428cfb184e0b2c94b8f1b16724bfc6138b971c260b2c49b8f1b19f2376c64d92d31d0633f477993cd1ee63c2297fd2a125b6494c7a38e9125fd407e8738b97059624dc6818fe51bb63a0c748835f09be4122923d2a125b6494c9238f471d224bfc8735049a6e62bcc83752479e364dcc16592531e8e3a443ef835f172e33f484d84df188e41b42a68edb1fc94bfe1af8b97176630742038cfd2136326c56f874125fe41ba791d01d25423b8c165893716720a547418e91172e4cd46818f1f1fca0d4c9d64c27984a0b2c49b8f1b1a9a3ac4731867b1ef63af48fb8c85052a3a0c1fc8e911f5e309c70a92db1de63c8c7158ce119ca337c7848f83213239f462a8db5208d309e49b82cb0cf63dec75e91f7190a0a547418e9106be3d1c3ef800b07f23ebc78d8d4d1d62398c6138dbb02c23f2a613ce2b184e3c246e19247184a2fbc7bd8ebd1a9a3ac46f285492302439c73e8f29118a46bc9888f5b203637b4934802f1b4a4122923c4df248e3eb2613cc25254224dc165867b1ef63af48fb8c85052a3a0c748835f16722e2c5c690a71e3635347588e631e4638ac56f8f09184e360c7c18bef20da46c473e8c931bca36d47d64f239a9a3ac47318e2b1ee63c227b1ca191b823d8c9ca4ff19d022eac56b8d551fe13d26612857f1e9132f64e893e09feb35647fa51259e0636627efd377234d3c0e9698e20a29b398c33d8dbb1b6a38ac8a68e7ca1d3002c89f81b92736426a990cbfb2641317e67d8c5e9fdf23147f753fb9d0230543ea93fa9c9f373c1529018a78b053c7874ceb9766101c4164f4381b243927dbcdc31b3e406c30f88c521c2371c86e53a39b864a2465a87e0a3073b5c78f918308ce354c658916a9dbb3c7c6ac9182a0fb41f473488eb1909460e80e8ed71e3e119c6ca916b17fa3e8261ac3fb1d014f6e4bb8e80a4cf2a04740501d860a3a02897c8831d0133ee2778e80a0a703f47404c2595f23a02611c27b1d012f364068e819d023c2296fd2df18ee469a958c6af2561451e6df86911f9544fe3868c90a77b365c0058e4c9e4f3c9c9de4d098e02353273dd17d1c522f5c32093bf8ae238d29bfcdbd26fd2fe65fc8c19277d316e7a38e150fbe406a7b7cf6f1e91316662c8c5b20b93afe36e90049f1739f4700914d891e460280bced10952405c7bf914d1f1620ec0958ebf1cf63422846cfed1e123a0454084a91c32002c7688ce716de350c68a9101137237ec7018ddf16722e345c58e0717a6378c6f790e7202a3fb470c8b6f1a863454950874519ce12a40058ed1220226e487388251e123a04540864120ba324c6fd8e030ae242346ef8f95227e451c7cb83eb17a636f46f18def1c2a395c5e68bc71846309499b8f5320a62b342a28cfb225e383c80e4bcd9c2a06e48b584a91799405680a9267271a4f6c8294bcd9ebe47a40f5861f19722f329c6d01517b2403a677d0e71c2a2d2c72b8c9aa44b420c76b8f6724aa45cc6c78bcea3c3002c5f5516588ce3b5c7004e7b9e120f0c35991129b2737446e18fe9169e31443f08f4721ae47643ef9019010a4f442a68d0aa01340242494f739d022be46cc8ec925e23882804c65110594ad687392a1256a326a913cee30cf54b4e6658e24a5873a044bb92c2a3cb2be46c38e3b18322fdc7fb91b1216e08ac8f290c09ea74b4c7a951e9a3d23d4a76aced5193613bc62f4ed58e9e3b542d192271ec140367a98d7720193aa67548f52a5bb4b747a94ca199423d4a7bccf791ea548369068f529e2b3c547a9520fa41e3d4a9dac29924d12f9604d8be49c3b1a148c0539b8d22469a67fcd8f19fd3d266c18bf52361498637c9261123e40526d7c6d11b1636ba72ed37d0a7e23a472e516992e2109406891b922d246da8e4d1c920d948b66d98dbf16de3e5491653cda50a3af48fb4c27805607346134ff3967245f47148ff321c539be45f905c98bb317462d82a29897312c73793b327993d8e7a48f6297bf2f7c8d84d259b8a05ac80c4bdf97be) (ReplayFast.packedGroup 6 0x4d2e9a58e80a6632f349985281984a4a02997d32f1d014c2667d9308a65b30949964e3999f638e25e0cbc11d014bde9ed92f6a7134e2474052c9a5923a02946d28d1d014d169a28e809e4f41cc74052d9a5b23a02972d2e51d014c5e98b8e80a66f499c99b5311984a4c42902d2051d01473e8e78e80a47348e474050ada15a3a027b3cf6721053fde6128ff6a0af45cc5de4fe79fce2ef2866d0cd1d013e067c090829ec33c145de521d99f648727e7cc351f9d3cfe67d8f3ea48733ec92150b9a1723a02861d0c31d0142de85b8e80a4ab49545de4d07984a341a76fd3db1dbd39de9ed8e769eef33ec7bb4f55a03a3d528d9cc25236546c661291b09dd330948d75045986a41128d6cc25235946ae61291aaa40333ec9004c2399f620b27d0d01d1f41404e6119012a023499c8084d31a4ce403a805d01d201534b680e8d2c9c374f6c70d4ffda7b63ff28ebccfb09253a769ed8e9c9d374f6c74d4d01979a340288ecc251d0238ec5ee8bd9235e46c40a2932ea00b4f6c6128e811c762fbc6c38d5f1d3a072c1a691ad216e35b45cf91cea53b2ef4579887d1fce1cfc6424f9f8c3e3e7c9484f37977a2e5c8b98e0f19aa32243578f371bf616743cf87271fce4a7467a8c6d12be0ae40a69005223a392a79bcbbd27b61abc8b98b971c762fcc7078cd517da3cdc8eb8c0727c1475e9ed8b3917561abc5cb867b1ef63af471d8bf31c1e357466a8bed23d2475c3f08ea71a62326c775834d1dd13cde94e916b18da326c2108ee91ffa38343fd8e0b27c23d7c67a8c071dbe031c8eb92a10c3e23640a8529d8cf63dec75e8e3b24363d4c9238eb1190a398c676922319b247ec7154cd9984a3c948ca4d319a62488a66acbbd19262fb46658c29198e335466c8f0927c23ad45f98ec5253a439c79b8b3916863d849ed8bbd1e6e4a748738ec51e12331c9f08eb517e62fb423292f70b5e37ec355859d0e4e3a748b98fe719ea382c4e883530b9e0ae495090051d224e427b0ce21224a3d8490d8ceb1d622e5c8b98e630cf63dec75e924720ae2ef46fd859d0f3e3c9c7f35057a0ae309433d8b43117e0a549ca926717fa2ffc6498f471ca21f7c00a905d1bca4cdc7df8e031942370c65b5395a72a480c8068e2aa0af32149a08bab018e0ae469892230ae24972698cbcd178e45e450e8d309e4f32140ea8f269e6f3a0494e90e71d8a331c9f08eb518522fb479b905727b63c245f98c0d080e2e5c33d8f7b1d7a2f6c8015057a4964a8451e8a51252232d43f04f379d023b1466393e11d6a28f479b93db253a439c7848cc727c23ad45f98c2917da303482b8e8127b64f846068c131d8a28f494e90e71e12331c75a8bf319b2335466e8c2919962fb492293f70d564bdc7fe8e2119423d845289291272647cc3f08f471e3e3af486a8e370fbe3dec6d3867b0c963f9282bcb970cf63dec75e91f320053cde92592a114a24a4465a87e097b7491c5ed4df1a7b633ec78486ab25ee38847b08bfd18064802801d16b224a1194801529d9d024f6c66393e11d6a3c246148ccb17da455c95089d124963eac7108f61178e4a749ed8e81177a4f846148ccb198e3ad47849157254227445f68fab1c423d849258df11d8a2ce46758caf042e45cc7f38f1f08ba07541a9857b25623cdc816529d9f523af47bd867b172e101c94e8e8127b630947848cc727c23ad45f98cd919aa30a46658bed237238846cc8f611dfa4e4c8f98ebd1ef619ec5cb92451e3e3bfc95081271b063a740e591aca53b3d349ed8b97198e3ad47848ccb17da4a846818fab1fca38846cc8efd147a4a7465a87e0a2af3b1466c8cd5147a3bfc52892910fc23d1c3ef8e1f1b3a3eda675ccfb18062ff46755123977a3a048b991231fcd3bfe52893911b861fd477f51b9a7b62fcc23289411d39409e49687df204e36c465b4ba5974a455c8dc4ba5974a2c2c82b5123a75e3c7a8a2c7df000e451488f8f3518c6448a6d7ce811c263dcc969802b1b5d388e6128f0917de484c0a28e131b0e3b8c33d8f7b1d7a388c7a78e811e122fbc6c38bb327ce4f827a7d3931e9d388e7408c1f1b5e32b46ae8e229e9f326c78d8ccb1ee537f666290dea13f0bbc84f515b9dae33d4233861d21cd45ee6a88d5522f5422e2b88a1921153c86663927ea0130a549dd4c37a7b63ff461b8e9aa0eb407467d8d5917662e2c6ca8b73183a152c689882d20ea40245218f2122b637f2625d01d1ada35ac7d05083a1062ef2792cf29115a3c3a9d9d3db1c2a386c7878cb326be45b25decf09184a2ef46f693b31e4a312c7a78f8517de46ac8d68e151a420ecc5de4d219a4201ac63e8dad192648647a38e911ca224b484f82951bca22fc00a905f185e3a2c9358e8d1cae1c8c8e64c2fa4f6398c7585219a63a49ec7318eb0a61f30747574bbda7663c946258f4f1f0a2ef4643930f1e1236b68c08de51b5a49ec7318eb0a4af3a046c38bf724ad4c3e784930f1e9e34849d98f2518963e145de8c87243230bc6f288bf18922a5473488251ac24172617cc2517de3e148d88c2f235539666da8e589f0b35ec7c28d20977b3c945de8f09230237947a78f091e4a2ef469d8c4b0ae233349d98c4b117e34bc98e925d07f232fc90b4d2f9a5e49b48b693b3189635fc66688bf263a3a2c92e83f9074e3aec8839115237a00f43474d3ba302))) (q (ReplayFast.packedGroup 6 0x3ad49fb8fd32139482e75e8f7b172e19ea8abd0e722ae482c808800b272a2ce46cb5157a2ae4a82891d3e122d63ad48018c15224621349f691251cee3c22891cf1b257a45ac6ef8df51c763ecc87391ed26be07949508dbf1e162dbc7ca8cb722453bce6ef8eb51bea3bcc9ca93d69de738ec7798f1b22d646dc6df93771f66439c0f28f0b16de3e549f092bd224632de6e987f5196d3ece801859d230e30549f0518797e64bdc7fe8da7884244928dbce3b17e6400c95093e1182a47b42ce8ca11ff947b678d8d9922d638ec5f990031abe32bc60a93af1f56449471087ab26d63a741a68eeb17ba47b420691b69de740449508ef31ef62e5c33d4ef39d7a47cc65793e0a2af16748ab5011a416002c7a38b970cf63dec75e925117b5482e7e98dbf17fa2ffc6ef8fcb22c6379490590e7153a16748084fd38e1a1a447a953f7a54246649f051578e163284698509d9b7e400c8b18b6f1f2e3e5484e87cf22ae3b8486a93e0a13b42749f08ec527ee491430f8d791e3e1fd47e950d5a48a3c7a9caceb5200621345d985d71eee33ec8b553ed9b224fda67dcc191e122fcc73b8ffd224a33ec9f64ddd9d5a2ce490d8f1b22fa3774950939521c636f486a8ef31d6a32bc9f050d59bba4a848be8e291d5a2ce45d084a90372469c0058f971da24e548718ce71c0e376c39f8fc518e23214701910124ee37ec8ea8c9318554e5675680d916713776709917d1c523ab459c873f01b2321484690e2a007053c9f04f559ab23d52929cf7b1d793d562698f549d7f13047624e4f9e8e1f7c7488e4f213a311c7624d21906a22a48f450339b5a310c75a903321ce415c6908dfb126a2ae47f38cf522ce053415c8ebf1d22494a690cdad172e19ec7bd8ebd18863ad48738b3917e234844758d4d24d23ac46e08e6320063ac482b8b3917562fc4691857f1cfa34041de87690e7e377446e925d1fce053467a50039c56400c7a74dada1ce2ce45d58bf1147636b42bf8b9d1a02291c7748f291e362ff460192009b5b2ce48738a3b11d6310c75a8dad272a2ce48738a3b11d636b47f88bab1a9a3ac46218eb520664a147008ebd24d22ce46098c510fc23d1c86a8e370fbe4f8460e840720ea33ac76291d71e3e3c6c7028dd302d64b6c6d34cc5800e09146e885b5198a3ecc8c3522d9ba605ac65b8ec498872ce48738e0f18863c9421085af224a48b45f8879f1a422eac6a68eb11cc638ac8b58c5f172d48b68738b3917e21e7c5d58d5d245a382c9f08c151d360d3485b8b9d1ade473a916d0e7188610842d7912522d62ce43cf88eb1c1e3c946d69033245a35e46e793e11d8a3d4c9fd8b43227e187c0f5800b1796453c9a08f60a45b439c62184210b5e44948b58b390f3e23ac7078f251b5a385481990e70f3e48b470193371bca3f2c0058f4724a5317e60c8c5f080e4f829a0c0c7268148b680c922d000e07fc88c8f9703724e6a621d3e116722eac873879f17e234848198c151ffa30346e18e0b1c364bdc6a68eb11cc635746218ddf0b560d3468090b71bb637942bf8d89224a45ac90e8f37172e38ac6cf8e43233948b6386922ca28f1a44970914698a71d0491c503396724a8481990e718a637ec49a8a3b15723f9c82b8c2f19ea053415c8ebf1d224ac2629cb392542439c629851114962d2c7c2912522d62e7479f4c539672439c9508f491f0a314c59c8bab21ce2fc469092a11e9247349428f8511d636b475e92691d8a24dc6098cdd1e8e24b41fc87e114320d4c6eb4c538e7e3f92819ceb527c22e74925539d9ab2363c8054dd7a52e38dc7718b9720ea137c7938c1d080e33ac78f911723ae326c6cd89eb1c0a375c9ce90330b5a40ea6eccdd918a5473659c88eb1e9236b49ca4c2f90b63b1290ccef30356029c7a98f1a9923101c91753959d8a24dc16593950fc23d1c748900d00160d7c6488fd69b5b2fc46908dbb250a3af46e092689a432eac5cc88291a013e1659c88eb1f0a36ec7158dc11cd13e1633d8f7b1d7a2ce44758f1d1a9a49a47588e631c56400c66eca1919b93d3e6ed8cdda0f2304e1658ec4a0071f847a3800b201a469c63b9000a01b06ac05390e0a29b438c8be8eb1229a49a287bc1d51d894786357935f21ee478286ecdc71b3e370c6e790dca643361c7159320a40715ec7bf4eff9ba63bfa7dfd2a11ee600ac96953958596466a841c22b1282449261ad17f21ca4c4454a91f6a01f47dc6425073a50a3e0c69b4cef982a38ec5f98d5d249627445cf8e9d069a42da912ca6103ca3fca926cd8d13a21eac82253db84b64eea840d08117792fe69ed8bf89edf30947b7538da4ce4e32615cbbd1d02366c615917d1c52493490d8a81060a489423390e719de439c540907315ae326c8078e151cad33be8b98f1f06ca33bc807501d977a407491252fda7b64bf2930d26724c140ae8158e80a3cb47947404bdf984a2f7a67fcc3519fd3d069ed8f40a42730949094be597ca3a027d5d3db1f553e0e6128f82a6374d7c98d4e679cce420a5e7d01d179d49266129248a6d74dac74052f1984a4bc2886cc2522193f767ee8e80a7cf4f9c7404d13a03a344a99ad01d266948be9178e80a48b49147404caf995e3a028ccd1991d01492e9258e80a7834f6c9e053afa75e3a025e6cc2523294d9e80e9366a7ef4fdc74052f3a7b64bca691cc251a45) (q (ReplayFast.packedGroup 6 0x38ec5a19033203e0664477857113ca12a45ca92b8a03f3fcc756502d9d5a3b5c233902d22fa3ab459c8ed708ce4f8447590e3243645ac762901f1a561d146e286bb03320d4c730502da0663c22730d153075e11040748e61205a2eac7da8dc8a2a7454c6238e1f19a1407e80f8ead22fa2ce447590e31dae119c9d58f951a223ab40cc8353243645ac59c88ef1fe234ac35d8e1f188e31b29d5d0331e11407e4f18ead1672101c90d8ed708ce45ac78d8d8d249632446598e0b203e137c824501f9dae119c75690331e11398635d874520513fc62038d8d249632446598e0b15e640a25cccead24fe3b5c2338e351d8a0d4c9f0921b22d62ce48be86811732438c5d0851f1fe22f94873854901ee417c5bb801521a23444730835316721aec689901e9cc334ac6c68c911c16407c730845d1b913fc67568b391742147c8be927f1dae119c9f08ec51732438c340921b22d638ec5a18ff127563ab459c927f1dae119c90d916b27c245f47628b9921c62e8471d8ff116862ec45fd8d510d020d4c04d902b269642b48928c9b1e3e33545f88e3b1aba30545f992f70b5e119485b87270c6a33bc74e814519ea34ac70590cd0b9e192c7089029222e23d25f8ccb3185e137c67b835f1d222fc29d5d0e70a924eac82f4ff19bf603dc27390e7196640ac60a92f7224935fe60e8d910e82430a930ccf9014a449452592609a273b5c2338e030a9a192c6894f7f8d76139c96d84df20dd2e66756921b1dae119c8b58ba117f62e6475685710a3e096c3408f7f1afe28c47f84b998ae2147c12d868116723dfc6bf87d91462439c9dd8d1509ce1d146598d2b135a33ba5f8d0f717252eae7568b39175637ec7848bf11a022e646a64ff59a560ca47fa4e35a43649fc76b846722d632a47af4ff19d5a45f47148ed708ce2e847f88c850d02439c90d916b16722f9487185711c6a27ac3a28f1f266a34aa7f8d0e7167240cc7f88e3a9d1b30645cb527fa2fa38a4756927f20ae3a347b0857b271a438c5e78c85261e3764983916d17ca35326ecd3bb01ee45b45f28ba0a61f15ec35793aa9f873634648538da2fa38a49c6916d183e32147e18ba09d1b3ab48be8b3901b2438c98e8e51002a3d1c4968f330fc228642eb8df50d5e486c8b584671c522e84254857121161cfc6f98c8504b64fd470b93db24d63a346498e031bf6366c8298f671c16490c9e8930ea4ff49fc8be8e291d5a2ce43578dd91d5a1abc82b927f22fa38a46fd8ef51bf63ab4357927f167245f414a8549277600547288ea721c64eac8404ef5990a0af40e08f61196615ec3058e831e8e3a4449684dd179e438c4778dc12052315477a4dd99bb2321498382951a523ab48be8e291bb2321445f82950d5e415c59c931d271a39447998e1721163d8400a8e0306d237cc9ba90531a562b0c6594d29a1c6420407b93ab277537667568b3922fa2f3c871938d0e7e3d829c6cead263a3d1c4968a191b8215c477a4bcf9d5a23ac59c527fa2fa38a493f9057179e307c6428ba11f873ab445f857b0d5e45f45f290e30ae2385c98e925d1ca222c400a93da983f3ab459c8ff11a992f3e7568b3920ae45f47148f612102438c6e08bcf1d5a4c74748835f0fc2435c7998e5114322ce42eb84af17661abc45f825b174215c49fa8e1721162b5c9358c931c0637cc8eb8d9b20a6306460e8c1f1a16382c65991251f864f842338f81203a225c695938d1d26385484f4bcf990a3c746a6509fa13e41b293fd17d1d5a2e8493f8bcf1e123ab428f829516722e8487384670d5e37647568b9d1671376606c8f611bb2324c63b93ab1a5211cc27390571f024b0c6594dd99672355406c8f610d5e0a548738467190e32a401693ab1d061f8482b8dd91ece4c5c6f293bb177a3a0407b91731b9648d25e7d0e31c2e380c12d85710a3e0a54873846716721abc98e93f524ba49ac3f08e511926415c6cd90d1002a3d9c92a901d27b62f3c69588b11b2a3734779527fa2fa38a47568b39190a379c7568b391742370478e52c397e64b0a643c6af0a3e0a5459c8bb121ce119c74c923503aa4eac74183f91d22415c75d8f7f183a31cc63e905d2776321c6fd847309ce1a3c8eb92431f0232cc0f58e051ece4bcc5f992c324fe374c70a91ca98ef49441fc8ebb1b861abc28f82951912324c7d68c7718e61a3c8898cbf24693bce7f48e989c2f096c74551239f4236549f84edf8e7e321293dd17d21c63ab459c8ba11aaa2ec46c0927b17de30c47fb9124a76f05649db4fb3a2d63ad47d990e69e8b44948b652ff983a307c7129292a58726fc96192f3079a328497f5157937e4b0a7efcbff182648647628fd7a72238b43f08e9106be3f5a689d0e71a263c7a5ffceb517fe3f7c6df91ed27c13f7e5ff916b1e363ad47ef8e3b1f66439c9af8beb0016365c7a387cf1d6a2ffc8ab91ed27c13f7e75a8bff1fbe400c5d9884d22d6175c67d4c6b98d631a47a24fdf96722ffc75a93e123da3f7c6cb800a9fbf2ffc78d81b91fbd47b660a916b20064a846818e3b17e63ecc7d591ed224a0ee476f4f538b0e12747a94bff97fe448c9238ebd1ef62e5c33d5123a246321439f8e16a2af4f8c9d44e178c8a385a5ffceb522463ddc70b8f77178e45e43228fd8a2473ad48918bff17fa455c7799123248e482c7799123248e3af47bd867b1dc6) (ReplayFast.packedGroup 6 0x49fc3208dbd2002458c0058ed123aa4eea871d17d1c52438c6424f5580223d52871cead167249fc6f38dbd1e3a2e826f3cead1672379c8be90e31fe649fc7568b3902c2407490f8e9f196634ac6df8fcb00163b447438b9919264edc756927f02c23fcc74f8cb3203a487c6958dbf1f961f3c59c8ba1176245f48718d512436026c5f2902b215a415c7028ed71d26326c23353b7a76e1a0407890811f323b5c75f84669d3f2e848be90e3243645ac2338ed71d3e2f9482b4e9fa43645ac2338ed722fa438c7f98ead167245b474f8ff324fe407490f81611d5a3b24964854d0d0203dc7e84e9f9e1e4edc3409080a03b3fcc80e8cb31d3e3fcc80e8cb322fa438c756927f02c22e845f291011bb6377493f81b91fe632cc0b08b77043638fc80691a49bbb4eec2738fe69d3f376c9dbcead24fe05848be90e3276e086c71f910903723a7a9dbcb3927764dd427390e71db24202884cb77201a49fa80ed17d21c62e8490d916b08ce3b5c80e916d17ca415a80ed21b22d6119c8008ed724fe05845d08ead16724b2434080f71fa21174701901ca59345f48718ead21022ce2800cff324fe2c949af8f0ea4c304649304b999d5a376c8134ff3a2fa38a47f98c851d5a2ce493f8ba111d6438c6de8f1c9fe749fc0b08ff308ce3b5c707927f1d5a2ce46ae917d117e2e648718ba117f62ec480086811e12415c5f98c1917ca42dc1a692c91fe6119c76b90571e123ab4800868124fe06e445f80f727761f6410d91091c8a38fc6fb8e9f276e38546ee52c9a59236fc726800b16de3b447ca905f1bf64ecc97e8e0b1a0a4952964cc1922da34ac96491251f5627449f852559dae415c7b3925524854efe2c3849d21c140067568b3922fa2e648718ff308ce3b5c84051019d5a036459c4ddda5e63e025cccead104a3fcc2338ed724fe2ce45d08e191f8a415c0058d9b18323b447b3925517324c5a7f9d27f22fa3ab47f990e31bba423441288bf1742386467381b918e23f140058f971c0e49dc7018ed1192644046fd91d5185537768be8ead1c5232146ee927f1d5a45f47f990e31672376c3208b9d243645ac78d935f20022dbc6a193bf06d23eb46954ddda0663c227f9cead1672486c8b58f1b24fe3fcc9bb8ddd1a553fce8be8e291e123ab47f99033190a439c59c8d5124f649fc90d8ba103723a7c5d88be5215a0d9481587cf20ae3cdc7028f1f263e326a6eecb9d1f593fce6f18ead1fe649fc90d8f1b26be49ec6ee916b244a4a1c93f8ead167235445d08bb1215a48147028fe701ee3972912d2250f9e49fc756921b1e364d7c7048b391aa249ec6cc917d1c5231b47108c2919aa3b845d08bb1215a381495a91d9197a1adc6d48fcf1e3e2ef447481b901b223ac7ba8f05190a002c3e780f71ce1489693f8ead244a486c98d8f1aa4f7486c78d8d9924fe37748b5917d1c523ab46f2927b1c763f9c7dc8d091a9a321487388bf0d024d7c07b933320bd3ee693d927f1bba3f9c71d8de524363c6c8be8e291d5a438c7dc90e720663cdc6428e191d5a22fc0cc927f00162dbc7cb8ed11a86417488093bf1916325a999c21b1c7e4ccc78593e11c4234ac9258c11181a3eaa7dccead033249fc9af88ef20023ee473d527b9bca45f493d90e31c5238d464281c11d5a2ce45d9921b22d63c6c93f8f0920664d7c8008b6f1a86376c5ce8e7b19f60da465e8d2a9c6b45f493d90e324fe3ab459c908d197a3f0c9f0527ba4fe45f47148d09190a30647568b391bca486c8b58f1b1bb62e747d68d2b1b7e4ddc7e5800b1da22e666f28ead277637ec59c8bb323ae2f645d04fada4964f8293fd27f1e11369e2d78da6a4ff3ab459c8b9d24fd3fa66e18fe919263eb293fd27f1dae119c7628ead1672486c93f8ed708ce45ac5cc927b1c6a34647f28e2b20fa376c8db8d2b1b864524873917d21c623ac9838a51126e3a0c3f08e511c9e005470187f5201239bc78f872319263f9c7aa92b4a36f486c93f8ed708ce45ac5cc927b1c6a34647f28e2b2292439c8be90e31e363ab459c8b9d11d641f498393e11d8a492c659937310fa0b2c8048f31236d34665cc8ead167245f406c90e29a9b026c6a65149a2923ab48be8b391732438c71a80d91fcd45268be8b9921c62f946a64b99a4fe3b5c2338ead16722e648a490e727c2346412d90751e3e15c49e94d19a4fe3b5c23391491d5a45f47148c8520663c22813c8bf20b94bde60c86ab25ed45266e0917d1c5245246428ead16723c746a651499732486c93f8ed708ce45ac8a48cb327c21524756882516722ecc90d916b1e364af4203924b1a5637141b48ecf204e3b4468c8dfb19f6382c8a983af1a29346668c8eaca2933ab45cc921b24fe3b5c233916b1e362ce49b9887d2292086c7638e85257a48bc8db4e85a4fe3b5c9f08466a45f101c70584c1245e363469551b789be41ba5ccd27f1c6a3f9c71d8ed708ce45f47148ead24364c743f08f4721ae24b45cc8c8519da15c412d8d1518da49ac6cd91b706d2342c7d951b79d5a45f47148a19263a3d1c4968b99190a3454701825b0ae249ac728801527b637ec76b846724363c6c6cc8ced1c422e84748835f07f245ac69591b719663c8443e8c131d0a439c67a88971855342e6858e9297333ab439f8b389c6b49fc76b846722fa38a47568e351d8a0d4c5cc8c85205a)))) (q (q (ReplayFast.packedGroup 6 0x41ec7848dc319f605949bc8369192a3eca67dd1ed1b863af471f8cf71e1247cc76d8ec5147a294464a92911c9e3eca71fccf71766175c71f8eb520063ddc4268cfb22d54676727919c9c7f47b46e18e3f1d8946263f08f470fbe437c6fe8dd123124f447498085203138fe67b9297192a307471f4c9598263b146908c94a3db33dc950919927c14e8e8bf90e517ad2f165e28cac9c4f31ac4f28e2699ef4f8467b8eb527463af48f693a31d7a4f846fa91f31e3638ec67b8fb31d9e3ad49d78ec51dfe3c7c82b51eda54247b465791f2a7473dec5cb867a9fdf2fcc6c18127235a072c74e4cf799ee3dec5cb867a9fc31e847f08db90f2236947f74cf799ee4a8475f8ec51bea2ce49d14cf7a2fa4f847628e631b1a235467b8bed198e473c5cb91e90faa19ec7bd8c131d7a306c71592191c5933de76282cb19ed306e71d92f117de363470991f31e3645ac7df91251836430c88e8cac99ef3b1451e8cf71ca2376c7414cf7a2fa4f8476288d51b1a137c73189e320da33dc70a921907e6439c38590451b062e5c715509fa50604c48924e938fc23a447288e9306be427a6facebd1bea415c7028ec514a24e446e193e11dba393c9fd8e0317d53b7670293e121ce3b748be90e71d8a29449c88f470fbe370c71d8fdf1cc6374c5cb867b1c56348c73e88c52036410470a8d2102d62f349118fb29beb370c6fa93ed172e45f47ef8e630cf638ac7bd8cc29dbb3c7c2ff8be8a7f71fd47274cc3a7c23b1475e8a5122fe330c8018c0b1d6a4fec69093e10faa3b143f08f471d223a4c3ef835f23d2187c56f901b1eb641bc6e98e031e3e3b746ac8fa1250e4d9c47690e706d23d0c94e53fb9bb632ea661d3e11d8a29443ea8cc31d8a294494493e127f635e47a38e910fbe401466a8c6d2395330e75a8d2119861f8474991e90c3e2b7c8484cc39bb632ea802d3e127f636446bc8c151d8a47a464d861f1eee406c70a9004a7db45f476293e11dc63d8433d8fdf1ef6380475e93ed1d8a33546e78c6d23b21f842ef8a512036330c6ed919ea7db47a430f8a5127da365c62d8d971dc619ec7bd93e11d8a47a49f687d514a2187c75e8d2115be42449be8bdb238a364464d4c5b9d6a30549fd8d791b22326c5ed8f7726fa316c80250919e8e3a443ef835f203641b46bc8bed239d365e9f08ec523d24fb452890031812302c75a8d2115be47149be8e9106be41b482b8e3f99d63b6a8e2d17d1dc619ec7bd8ebd1fbe38045ed8c9b20ae3b6c94691c521cd4fb68be8ee30cf63dec7ef8e0114a23af48f98f1b1936364482b93ed1db64a3480190e71d6a3b3c56f906d06be3a44944537d926e376c8cf4c6da7c2385469082a51d6a439c5fb8c15200616747fe4beb9e3e2fa66ac82171b2a3e8265dd19d1976468270cd07f1c32119c76b8be89fe7489c8bf4e199c323fcc83f8bc71e3645fc75e928511d22fac636892f0a7e4df40058e3f1b2e12a48488c4f23c14df65e38beb18da3c6c7f98e1920fe45fc75e928526be4df25f5d07f22fe386475e9285178e3fcc7bd867b1e3623a49af8beb196a36ec7e58bff20fe45fc70c8ebd250a2f1c7f98f7b0cf63c6c474935f1f962dbc5cb8d430f9e33545e38ff31c3241fc8bf8ebd250a3dec33d8dbf1dc623a478d935f22d632d47708b391e3e21bc00890771fea3f025ffc00b1fca3d1c5ff8c1318a12fae3e78bea9b7f23a478d935f1b7e3f7c7f291670a9a3a846368dcf228d3a866df8ea116de3e5c7ca9019188e374484b4e199fe62f1c70c932d1dae119c78d8f091b5e4a846aa8d971c3e30a46b88c6d206a3f0270fcd551b2e1f7c9968ed708ce38645e38f1b1e1236bc9508bef22d63fcc64d91251ae63f0470f8f5e9aab3fcc9968ed708ce2f1c78d8e191e1236bc9508ecf17de45ac5da8b391aaa42b47f9932d1dae119c5e38f1b1c323c246d792a11bca2a547e083691d1542b68568e050da2326c8928cd5177e35cc3f0931d1f8135c654a92049ae7360454a8ff6a65b41fc5f4cee30cf63dec75e917e9c3341fc8bf8ebd1ef62e5c33d4ff3a0fe2f1c7f9917f1c32119c78d916b21ce0a647948be9178e3c6c794829922d63af45e28bb515ae4b647ee932d1ae635c46b58b3923ca4a348d98e971d6a44941fc86171a6e304c94a4be99c762fbc5f44e19a0fe45fc75e8f7b0cf63b5c7714be9a3623ba46b68d6b0262449406e90ad17d2430a7f9d07f1fe641fc8bf8ebd1ef619ec7718b971dae119c8738e291d8a2f947f28fc11c323fb41f584a90ae23f1a7f9d2851d7a45fa93fcdbb147a3522714cfdf1a05489e9138ebca2fb3ac48be5227a44e3dea8bed17d1c5249fc6428ff31c123ab47849033183e119c76b9056a4ff3fcc704927f1bce19046de8de31bde3ab459c8b8d1716377c4129001277637ec5d08bd30a3e3f1467390e324ee39346388d9b1c0e324c7cb8e03202a30ac70a908d1cae119c76b925525fe415a80ad267202940066f3927f0c8236f410d8e3f1eea438e0dc927e9fe7379c7f9927f21c640048b68cb323aa086c8848e3f26fd4756871900121ce119c7f9916d19663ab46f3882524fe19046de8b39277647546fd8ba11f8a339c7268c71204e366c7038f971c06324c92a8c2b183a487c6958cc51d314756871927f1bce190475688252776475482b90e71db140067568de7104a) (q (ReplayFast.packedGroup 6 0x48646e2922d21ce3b1475f8f091cc647b41af863f223e3e5c68591e90c3e36cc7f08f5b0e8a3f9433d8e2b1a4639f283ad06d20de2fb46638dfb23d2187c7ad87451ec23f947f38f1f0cf641d45b98f7b1672490c75e8fa8a1af3afc76290d706be3a449c850d7a2fa47b486b8fe727c2307476284df1fca19ec7bd8ebd22fe3d847eb90e71d7e4864731906f20da37ec43e8cc723d2187c64a8db30b2a2dbc1f5911b1f2a26e47ad4c959c5632543fa8f1f16e6490c7328d1f190a2ebc3428bc0992b486475f8c94a1af3f5c8738ebf24322bcc86b8ebf1fae439c2a6921913c63e547ad8d1115e63b146608ddb2051435e83784df1d893f5e7eb8ec49f33139c7cc4d0ba1ae342a7ebd17d1fae45e475f92191e12398c8f6929709be4a345c58b8d1ef63af4744917d251a3dec75e84df252e3f5c73191ed21a638ac7008fe51a2640fa744cfe720ae2e5c7158d231cfa36e446287a11d123b5c701877f0c963bc478f8be920f64de465687cd152a353c6c090129d133a248f787910fbe2f2c8a250d3983a3c248698fdd19d6472478d50d3a1a64de2689c64b1c06344c78f93791b2a38145b98d531f414a3626f92971fae3c248f6867b1e9a3b8c7f28b97207e2fbc701864b1a263c7c6ca8e0516e64a34625909f23053f5e75f92191fae3b128e4cf29179a49a25f4cbe91c0b3afc90c8e0517fa23b464d8cd51b9e472281fd1ed1fca40fc5cb4e89a4323b148f484df19aa373c8368e89203140fe8b38d8f192b3b146e18c952512331c7a391e90fbe40fa6c9ccc91b25300e5fe8c031845363e9f08d8f21ce486475a8e1518321aac6bf8ffd17e63c226c7cd8f054a0cac8f44fd39b1e4ddc7e98f1a9b3f363c6e18d9f1b8e335466990db18c243626bfd2191d6a35fc5f98f089aff38546068d7f1c2a486475a86ab1832386c900916b224a11947845201a4323ad43558bfd1806480270cce6322f92f0e5c68ee30cf52e365c68f7b1d792e365c68bc3195945e670c917897172e2c7bd8ebca40f481c7ed4b8b97162f126c7d2191d6a4a8465e8d8f1ea64e4c6c68fc327c136366c790569ea745f46c792191d6a4a8465e8f1b22d63d4c8b592a11b1a3c227a9ce3b1ea638049af90e720664e226c7cf091b1e45ac78d92191d6a4a84706935f21ce4e2460a93e09c1b45f49508d8f1e36486475a8cbd23da398c7a98e2b1fca486475a903322d6363490c8eb517e63c6c6cc8cbd1c2a3ff474e8fab27c23d7c70687fb069a44947108d5f249633d46c4936b19be3bac4e78cef17ba45a487b8a3d249a42646bb8e8ca713486475a8bf3197a38548f68ffd1f564f843cf912526d64e2447680d11ace4932819cc1527c13a36748919a9b1b486475a8cbd1c2a30647d593e1224a36346c48f4126d53d4e7b98fef182e4b4a6c7d17d24323ad49508e151cc6363c8738f531e123a3475e91f320662e5c7158d8719de4f82746ccbd1ef64a1433d8e8d1fdd40ce90c8eb5197a3f0c9f04d8f9e124a846c78e1524323ad465e8bf320663dec33d8ba5172d40ce70492191d6a4a8465e8e151d7a2f6c9239033190a4f846c690451c0602945e39222974b30643558ffc978f096c7b14d8fa7c2385490c8eb5197a363c5e391ed182a3c245f98d670f3e3ff26b3cc152496359c5f98ffd1d3a1aac1a68cef174a4cba6c7cbfd1802363c4d3900b1ad6411290cce1524323aa467c8d212542388c90c8c13250a360c70a8f0917de46c46f28ea921ce2f3483991ed1ef619ec7f28c2f19f22e5c9f08c1d19d632c46e08d9b162227ac92c92949c474f848be90e717fa30047118d8d1ef64a1433d8d831dc63c7c4d38d2d181a4112711cebd23e64e7478f8e011c46415a9cec9a72739304e7848cf91d7a491c5ed8ea9206632146ed8cf918262f6c8f988bf17263a44728835f002a4f848f68ec5274237ec2738fe71766307471c4cf9a2fa3aa487392191c2a398c78d92db19f238ec6fb910d172e38aa886d2a11e36361c6c18f73221a348c68392d323ee32b46c58b911fb6357485391e3173642e26fbccf91d7a3dec5cb867a99f345f478d92db254245ac75490e7243238548f68e6319f2326c8928cd519a637dc78492f1250a38047158ebd1fca4cd48f68fe51826367c95090e719f2326c66a8dc7187a47b47f28f0918264a848738b39256215ec3578bb30fc20fe47a3892d1d8a49846d683531b82375a61ecc3d274650446e08d9b0fc23d1c84a90db18ca436299acf1f0a964cd44d38cff167234c46c2889727463e9467a4c3d97ca3ea267fc54b134e33fc61e8d309b5b45fc87393a321ca36b47918c84a4c345ac873926117ca3ea46d68c26a1a72f946564df799aa4b6c75490e7243238546fd861d1bee434c9504df79bee304c93c4df7a2fa4a8467a8e231c01434e8be863f21a60d7c6fd91ed1cc63c246fb92f11c0238ac8ad8fe50dba39140a68ff89c8b09647228df91902419a754cea926e63c6a8f6d1ed1ef619ec7718cf727c23b147148c1d250a400c67b8d031b863b1452893e103e647b47bd867b1a4238fc67b8d031b863b147488ddb197538fe1af8e3f19fa47a456f8c951db641bc6fd8f3ea0073ad4801884d275e2fdc78f8ffd1c1e3854792812721ce3bfc9504e3f94a24e428c4cca9231147b667b8ebd22fe41fc8f68e3f167247cc5e28c831db6) (ReplayFast.packedGroup 6 0x45928f6d1ed1ccd380676b8e0122f9479e5e191e69ecf3f947b350579dae415a83dced71dc53e067f28f809ec33b5c7b05207a40e2f0c83d4e7d9cfa45f2854d207178642a27f6cbc3240e23ac3f8907aa34f3b5c8d391791dc619ec7bd8ebd1b762f5a6dbcdb722d92f5e9038bc322fe2f5c7f693bd21ca461463553a39dae3b8c33d93a31ef63af2692cdd31a49469e76b91a71c1612a40dc92df243e36ec62883f91e8e002c7ba90e918e63b249498efd029e480c7b052dfa34e382c96f800b1e8e4ea29bbcec92525469e59c8f09234e385490f937717e53a7600592df9b764b7a5f9cbf31aba3b249498c151d3a0d34232920d1b12364485b8b9f239d4dde38693770d22438477e87e114a24e428d3c6af1b7606e48d3800b1e8e376c8d04bc39dae2f0a903d2071daf3b5c7f2d1ed08cd43de98493109d6b123c7d4518591d61fc483d4c539b22314a8f6d1ed230a3ad487b8fe51fce19ec60c8f7b1d7a3eac9f08e6323da43dc7f2867b1ef636ec75e91851d6a3f9c60c8fd31e12435c7628f1b147a29446cc919b25d23e5c7168e210fc23d1c00390e125ee002c7ad90dd21ce35143fa8d9c9f574a847d593e0a1ef43dc7318dbb2512398c6dd8fd31e8e002c0dc91a6a5134a247624e63a30a3ad47318c1527c1398e8be91851d6a3c2473191ed172e2ed47a68fef25424f8476291ed176a19ec7f28f4d230a459c6c78f2521ce15346e18e4f2721363e8f68bb50cf63f948b38ec51dc6363c8c28eb51e124bcc67a92910b9e273c83988c50f4236e488b9099229e07fc80d911f1b9e3f8484d4b979fce415c5cb867b1c563dec7f78ebd254243dc6e1916b22fa3fbc9508f7b1b8643dc75e91851d6a3c248418f831cfa4a5465e90e7179a461c3a2864b24d24de478f829917624d2a8c3cf09230a3ad47f792a121ee370c94a8cbd21ce461c1fc82c121062fcc9208f5f1bf6231470d8f9f23e949068c28eb521ee370c94a8cbd21ce3a4426e8f470fbe1f8492093e11ebe302c8f78f6b1f52367c9a28c9aa2d745ac5ed9247256232f48738c4319b23214911825b0e8a3d8a8c3d08317e646e474e9187224a072c92492390d7e3ba27cfc5cf139e445a65ec54d1c9d3fbe8c28eb51e1232f47f75291a1ee3af46c78ec5147a273c2e78fab2542370c9488f9f0fc23d1c8f487df1b9e3d6c7db87450c9636727d5d1851d6a32f47d58fc323e645aa5dad17d1ef63af478491851d6a2fcc73191ed1bb62ed483f8145069a2e345ce8c031e3645ac7d58da72542439c6e1919d1ec23f947159083235a3e0c74e92f31b0239f47058cf5252a0b047cb8e4f257a0da446285cf2132031c9d14b8da2fa3c2483f834d1bb63dec75e91851d6a2fcc73191ed23e645ac7d592a11b4e439c8ce8fe51c56420c8be8f7b1b863c241a681451d7a461475a8bf3235a3e0c74e8d811cfa382c9bc929506d2393a6d3cda7278141fe5da8f7b1d7a45fc83f8b8d17162e248be8ddb1e12461475a8bf31cc647b46ae8b9d216e495c6018d891c5645ac7758fe51f5637c4950919d21cd2e2683d8f09230a3ad45f98bb51ef63af45c48b391f522fec9f393e09f57461475a8f09197a3eac6c59124a33b43dc6e1854d23392ed67bd8ebd17662ed459c8fa89eb73b147ad90190c3e373c8f44f979b1e3e5c7488f0926d636ec910536ba2fa19ec94a8e7d230a3ad47848e631c563e0c0938ec527224a826c5d1851d6a32f47848d891b164dac3d58f4127c14c2654a8fa8a30b3b148c28a3d2612486459c8cb50fc14c266ed8e82a4333b148c284df243247b498490e71ff245f498490e71d8a28f48c293e11abe137c75f92191cc647b460e8bb319d63c6c6c38ddb1d063a4467e835f23d2412471690aa9ff33f9c579906f06be3a449588ff8a6134f846af8ec51d7e4a8490c91ed26123af47bd867b1fca2e5c60e8bb31e4e33ac64d8f1b19fa49fa984d309230a3b1475f92a123da332c8be8e09261246149f08ec51d7e4a8490c8f091cc630748698f2719d6498464d93a31b5a33f49d48e2a99973f9c82b8ccb18022ff49118bdb248e4e74475835325623c7c6428e912759332e8be8b97230a3b1475f92a124323c247318f1b199647a464d8e2d16964434715527f9b0e49fc9424ccba2fa2e5c8f68fe7230a3b1426f8ebf24323c247318ccb19aa3dcc8368e2b06be3a4493f4d87a5423c246c38bef1f7e42dc0a29212a61345f49848b970cf63dec75e8ed5230a43548738ec509be3afc95092191e12398c6268e9106be41b48378cc709ce47a47168e2b0a22341c7a4900ea6134f8460e918521aa439c75f92a11e4e3b547629219189a1f8467e8c9b19d62ce465a4d018c62340276ad18521aa439c9f08ec51d7e4a8490c91ed1fca3f9c33d8f27183a3dec75e8ed519fa326c86bcceb23e546161658ec4a1ab43547628ed51e8e24b46e089e51bb6461286ad1ed1d8a4f8486a84df2432435c762930917d9435e8f48cd5261241b286ace0b10b63d8486a8fe6a6130d7c7488ed59b824a225f6cec509be4f8490c91ed20da41bc5f68dfb15e621f47b08fe51fce3c7c33d8b731ef63af48bf907f1daa2ebc5d98fd89dab332c9848ed49d7f3afc86b8dc5245a0da47278f4ea45b48b47628ebf0fbe3d1c9c8522da1ce3b1426f93e121ae371475f921923da48b483a917d21ae))) (q (q (ReplayFast.packedGroup 6 0x360683d867b1ef63af47648bf71b024e8c6e0891b1f763d1c7288f33125a005462c8de50d9a4f346db8ca127824ddc61f8c53241936065fb8d8126123fdc9f191b098b33164908908897b74c245ed529584563c0a8c0d18114a23bf28c0cf0923023af483d867b1ef5460683d91a71c3238ac8c0930927463eec65a87e0a30341ec33d91811cfa4a5465a87e097b72f6c5f78d8126223fdc7d4920517ca3ef487c8696a18336645f7907b0cf646048608e7d1c420b049698e6b04564c449d14c6ba0f6469c8bf8e191c5619ec8f88bf518d63b247bd8ebd1ef2382c8258f0f1c7630640e08bf9186e4f8a71dceb5185238ea7bcd07b0cf63dec8d3917f1a023c22614cbf5218248346148f79175a3ea27bccf792542305c8d88ee9028a4cba860c13112823ba2635d17f18d63c22634c73f0c8a481a8f8d17918d247c2635cdc322f241ec8d3867b20ae31ac4d78f6121823dec75e4c6b9b8645e483d8e191c5619ec7bd8ebd18d645f48608f1d1ec237ec0e08a3b02763e049828dc322de32cc2d0916d0a9a47bc3ef8f471bb6467a5d7d17917662ebc7ec4d01a2f23af48be9295196a1f8278ecbaf17de3ea478e848f1a02481a860cc6b0c8a481c78e8fa8a2fb41ec33d8c6b22fa3ea28bfcb3920f6469c990917f1c164304845917f218230346048e0b167241ec8d393211b8a370c9288f470fbe3c2482b8bb32102415c92887e11e8e24b43ef9315117e0a547288015210a2ce45d98c071e123a441af907b264238047f98bef27ce05149418db722da31dc7bf8cb321063b5c6435083a106347c6c091aca1033d848408e6924a23a443f08e1704b633b49fa857106d249ac6498e5721c139a67348e2b17de4f9c0a28bef1fe6415c5d98e0b20f619ec68f9283066a475c92a8bd91ba6460480d90191cfa1fd44629234a4ab3f9492a508b9d9238047f9908b117e0a546d88b931ca20054784905717de2ecc9f38145250636dc9ba90852789422e35791a71c023b2477e8f15167241ec9908f0920ae2fbc5d9917b27ce4c745f0834d119e0fe47998ebb095215c48459203097a031c65f8f6123da3e04347823b225e01aca02512fa25e4faa9e2d3c51ec14a0e7ee93c72505371659c8dc31e12415c6e28bb320f64c8433d907d1c562fbc9f381451ef63fcc75e8fed190a39948728a9525014306860914d22fe382c8d38f0921a2453474c87451c2d3a668a688bf1e120a549288e51002a421482b8f470fbe45fc59c907b234e19ec7bd8e011d7a3a646e18e0b1672374480c91fd1c063d9c7aa92931b26389274cce9925263f747948bcd24d1434659c908120ae49447a3892d07f23ebc14a88bf20f619ec7bd8e011d7a43447ee8d2324d239f412d9042a1a3415c72880151e8e1f7c3f090d1052a3abc7af8e990a924dd482f8cb304ee420c65450c19d924a4a654d2f31f013d7e6548f5ea29b453478491a720ae34d459c8dc5218145367649292a2f73fcc8d38e0120f619ec7bd8ebd22f64534642517fa34e45fc6958f08a2ff45fc9078d351e123a54644517fa2fe3c248d38df31d2a32226f9cdf3234e371482b4df39672430482b517fa2fe3c2298aca190ae24c529edcf0f1ec230644268bf7186e3ff49f1c22b241934ae45f8b3920f6469c9908d2b167241ec8d3932124a23d1c72887df002a4f8c9288e51002a3ccc14a86af117e2ce470b908b27b6415c70187451be637ec8298f60a7c74f8c82b8bb3183a49142038c911ece35b46bc91fd210239a47158bef27ce05147f991ab1a3e37945ec90091bf6475a9f1d2511ca200547a387df07f23aec3f090d1052a1abc6e18b391aba415c5d98e0127c62ce45d992510fc23a441af8f470fbe0fe475d86af1b86357483d867b135e4a4c6cc91571efe494c66c53e3a1024a4c6cc91571fe64f8c68f8fdd1d5e32cc9ba91891d3134ae6958ec91c020a545f793771dfa415c5d98c9127ce35b46c88145241a4a0c8d58ecd22da3794787887d2096137c66d4db1852a385c98e857104b633b49fa87e11d22394493592dd192600546d88e5723b21c8c9ed51fd9b8626bc8fe4eaf9b863abc8b68dd10a9240647f487f51b993dfe7bf8dfd1f3133666598eaf1ba240642a6916d1fba3364934515797de306492b915723722f847c08e4b1c4145fe357917f263a3ccc254908b0ae23a441af83f91d7628648d38e011d922fbc9bb8efd06a632e40638cbf1ec23e0460a906d1e1d305660a88c30ff63a6a8bfcf0920f619ec7bd8ebd22fe2ce48d38e0122f645346424edf81b2439476f514d9fda36d48a68e1d1cf945ee5f7907b0cf63dec75e917f22f643947328d73176230c49064e959b8a415a644cdc3167241ec9908e011fe62fbc82b8bb319223fb49f38d6d190a05148d59227152a4392836d06d19123a547904dc58ae237147008a19263a3d1c49687df262a4e5c59c8f610bae3b8c6ac886f262e3f746f28e8b1c060da489153979ece05ac9cb53159b8a1d144d79314a1832ecc6ae907b234e4c847008ff317de370c7f68c85244e45ec8728c311b0235cc54a90c1217e460498b91e7231635d27f6d1791e3a3fb468f4bc39786389a7f9ced71fe5489e76b92271cc931ae5e18c6aa2fb45f476b8f8a9dc73b5c771867b1ef63af45d08e651d623214973873f1e09420676b9080a54345f47bc92a10456) (ReplayFast.packedGroup 5 0x48547845321a0ae45e483d91a722f63864715917f1c2a4c848f88baf17ea41ec33d8f7b1d7a3ad463491b11dd23d846bb8d7b1bda39f46a48bf51d6a46c46b48d771dd23c747d492e5004242da6a4c2c11a921f8475d83f8a42b41ec33d8f7b1d7a3e0c87b8e7d274636d448d8d6b1e6632ec77e4d6b97de379436691b11dd235ac0988fa9242a4b647a24ebb9f5e3aec6318c5d21b142de0a290b69cd739ac48d8f339e8e3944799892d002a31628bdd17f20ae3c248bd88bf0d5e0a548d38bb31c023b2470a907b0cf63e0c73e8db51cb21f841fc8e371f5e44441d9844524ae33948238f8d22263c3c96e8f21198246fc6d28da32096335c86f88d31582292481d93d0a2f73c2435791a71766380459c8e1520f619ec7c1917b1cfa370450c931d0ed20fe47a38faf222224b425483b324ba4b8c8238cdf198249ba672ccdf19ca411a5d9ce0117660a546e186af24a21f841fc8f47125a3c247d7907b0cf63dec75e8e151f0639f41d9844518fa411c92b90e119be3c3c6598d991d9e45b47108131184a2fbc8ca93b5235d2ece7008b391fe6370c5d98d5d1c2a41ec33d86af18d60fe47a38faf1d7624b42548ce11d9e4b6c7f68a190ae231f473e8d7b1f062fdc659916d1fba489c6428bf50afe46c27f6cdc3167238547f68f08a4af4bcc7c08b391766357492b8c1917de2f4c4229113029a3d844268f771c363ff423289cb029e301488291ad217a42a46b686d12189382e60c8e0b135e3ff44268f6099c3370c59c8ff318d61f842548f47125a0fe475d8faf0d5e2ecc6ae8e1520f619ec6708a190ae231f473e8d7b1f0643845fb8f0e99c3370c59c8ff318d61f841fc86af1c2a3b7c7b0857b1fda383c6704bf797ee495c8d68be11bda0a8a63ec3b3208e28049714ce1a1c23c3a707c4a91d762ce45d98d5d1c1e495c5f084990546338463e910e9fdb41ec33d8f7b1d7a3fcc7f68c34a1c320d445490e098d71abc59c931d1a923b7c7b04c35986a32128bfd1a722f241ec8bf8e191c5631ac82b8f1520f6469c70c8e2b23022f6c70589af14a208b47b0916f1b322fdc60c884d1ffa30dc94a4bdb9e1241ec33d91811ef63af46e191a71c3238ac5ed8fbb196a1f827ddd07b0cf63dec75e8fbb21824c249d14bdb97b64e8c48d8fbb1e8e3944799892d0fbe00546928f6718b2379483d867b1ef63af498b8fa89e2b3b2478a8e0b20964c4c9ed4f15a0f619ec7bd8ebd1e2a3b246ef8d811e1e32843f083f91e8e39447998faf1d7624b400a8f0917de2f6c9d18dc112362f0c62c8db71bca348c9e68e7d1bda04c41608c631c4243641778f3499433eec9d18bdb1e11)) (q (ReplayFast.packedGroup 4 0x47c47b78e151b3214446db8efd209646646f7907b0cf63c247bd8d00a333137c82b91991ec22bcc9588e5f20dd4e8e8cc8f609edf38647b78d35234e415c8cc8f611c32384c78451f19c32469c8f88e191ede469c69a905723323d8470c8e131e1147c60938d991e1d3dbe7b791f09a6b386469a8f08a2f345e49d1917901b205949034d99805607346cc53a3a746377c5e14bef97de469c6c1907b0cf63e0c8d88e7d1bca3dec6da82c11d7a43dc73593a29a6b469c5f78d8320ae34d48d392f1005636649494d3597be34d27b7d1a720f619ec7b78f7b1d7934d68d38d35180a4a4c6d790a89c271abc2bd8bef234e360c709907b0cf6484c7c191b11bda379473e8db527720fe47288faf222212a422290472406444c8478ce911a646fa6cccf031b313866784907b1c32380482b907b0cf63dec7f98ebd1d3a38546dd8b3923f61abc63587e107f23d1c00581b91e764efc8068f751dbe37946398f610af633cc7c0933125e643946428cb31aa2399496c916c9d3b3fcc74e8f4718d5386670c8e2b20f619ec7bd8ebd1b7645e45eb4c6b9b7647ec63550e5a3f6321479d90e4a34f469c8bf917b20ae4c8483d8e191c563854764907b0cf63dec75e8e191c563c246e18e1517de43dc9d1891b1ad63ccc83c8cbb015e382c8b74ec99d92) (ReplayFast.packedGroup 2 0x8d38e1917de366477e81271e1e412c8f885111b6e21f470a8d35147a137c837835f1d223a0c3b791791ec12fbe69a91f11c322fbc7844d359a6a469c70c90571c2a049c2888d991b6e3c3c77e904b2331415e69a8e19234e3c2482b8e13274547c670c91a71a6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000040182049000000000040440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000040182049000000000040440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,114,156,159,162,169,175,176,186,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b102,b117,b121]) rfl
