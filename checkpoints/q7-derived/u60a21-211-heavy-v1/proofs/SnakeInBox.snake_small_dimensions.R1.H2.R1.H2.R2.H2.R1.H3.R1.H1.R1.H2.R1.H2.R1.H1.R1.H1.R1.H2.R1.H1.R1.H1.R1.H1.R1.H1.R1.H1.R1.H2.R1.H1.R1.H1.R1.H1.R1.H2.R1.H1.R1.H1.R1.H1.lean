import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440571)) (leaf 55253571)) (.fork (leaf 1119166711812874212685653246020) (leaf 4227345))) (.fork (.fork (.fork (leaf 455724622579) (leaf 85218258296859)) (leaf 139104127393965)) (.fork (leaf 70926621089897) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 141304358904033)) (leaf 1188499817268446144018875940960)) (.fork (leaf 53332689936415) (leaf 57252663))) (.fork (.fork (leaf 17044108140551) (leaf 132507191861423)) (.fork (leaf 80814775779332) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4571575)) (leaf 439079592649)) (.fork (leaf 4522423) (leaf 4456873))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4260225)) (.fork (leaf 4506001) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 125909316690019)) (leaf 599)) (.fork (leaf 120406926319643) (leaf 54893079))) (.fork (.fork (leaf 44535523156041) (leaf 693292364427729395758477246472)) (.fork (leaf 127008023044231) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136903762043093)) (leaf 56171187)) (.fork (leaf 1010214688548219814063071363096) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4260137) (leaf 4473257)) (leaf 4268551)) (.fork (leaf 59928820162629) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 66528037642313)) (leaf 52231030431771)) (.fork (leaf 44535523123217) (leaf 54628696190))) (.fork (.fork (leaf 40132468775) (leaf 53002939)) (.fork (leaf 35736342732817) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 137996964618331)) (leaf 130304007577645)) (.fork (leaf 127008828317795) (leaf 95119232573485))) (.fork (.fork (leaf 476933612333) (leaf 1124119076506712518494186946630)) (.fork (leaf 139105067245805) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 1129071441495734758279226654792)) (leaf 74225826193411)) (.fork (leaf 1228113899115946189564484649072) (leaf 467671458581))) (.fork (.fork (leaf 107211712913411) (leaf 4358465)) (.fork (leaf 52229017165851) (leaf 1138976170440675999679115264076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53221707)) (leaf 4522397)) (.fork (leaf 53205321) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 138003542139035)) (leaf 132505178595473)) (.fork (leaf 53959077) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 443777786579)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 54319569))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 742796666782183246296282071052)) (.fork (leaf 55401045) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4563499)) (leaf 120407194820635)) (.fork (leaf 4530727) (leaf 62129856700463))) (.fork (.fork (leaf 4456857) (leaf 113811198828687)) (.fork (leaf 1163737994057491022556762914902) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 633)) (leaf 85218258313243)) (.fork (leaf 130303739076653) (leaf 116008879808643))) (.fork (.fork (leaf 42682916941) (leaf 136903761928345)) (.fork (leaf 53778831) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 53331750395921)) (leaf 4587989)) (.fork (leaf 100617059377319) (leaf 4587979))) (.fork (.fork (leaf 55450203) (leaf 110510650499207)) (.fork (leaf 58384761) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332555702301)) (leaf 4456953)) (.fork (leaf 128106594902153) (leaf 4440499))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 460288582399)) (.fork (leaf 5014110) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 117110136348821)) (leaf 110512261111943)) (.fork (leaf 95115071037453) (leaf 41743278143))) (.fork (.fork (leaf 94018647187587) (leaf 827006209390692394298373619726)) (.fork (leaf 123709622493385) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 54499815)) (leaf 123710025162911)) (.fork (leaf 132505178595533) (leaf 119311039013063))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 42414448713)) (.fork (leaf 137997233119347) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 42334217674757)) (leaf 965653078595662189055595044870)) (.fork (leaf 42334217707533) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 33538661785629)) (leaf 792339655980340863884071403552)) (.fork (leaf 458543538941) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1208304440598833875863278780520)) (leaf 58383297)) (.fork (leaf 53330676293663) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4424185) (leaf 1247920940039705221737177612408)) (.fork (leaf 141303956300021) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 30239724216359)) (leaf 136904298930377)) (.fork (leaf 57662313) (leaf 470624609051))) (.fork (.fork (leaf 119311441764505) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 58384705)) (leaf 96218475782191)) (.fork (leaf 4358441) (leaf 226))) (.fork (.fork (leaf 53017886822) (leaf 66524279119913)) (.fork (leaf 4407703) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 461630923525)) (leaf 1143928535060736335292688089166)) (.fork (leaf 444985893593) (leaf 134702322573365))) (.fork (.fork (leaf 4489723) (leaf 55433817)) (.fork (leaf 46734143692805) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 66524279119897)) (leaf 30238650343447)) (.fork (leaf 127007083520135) (leaf 29140078338053))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 698225385127853240133640929290)) (.fork (leaf 35737416605737) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 72018481422339)) (leaf 87421443301511)) (.fork (leaf 1049843277800734667185862017064) (leaf 4440549))) (.fork (.fork (leaf 57729259987013) (leaf 43488321625)) (.fork (leaf 635) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 56515293)) (leaf 455590388467)) (.fork (leaf 18143888236565) (leaf 26941189365801))) (.fork (.fork (leaf 120407060602907) (leaf 141304224768245)) (.fork (leaf 464718308107) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 469148033815)) (leaf 4588031)) (.fork (leaf 62125695672361) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4292893) (leaf 4407779)) (leaf 72018749874179)) (.fork (leaf 583) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4555261)) (leaf 53942691)) (.fork (leaf 56187573) (leaf 476665144109))) (.fork (.fork (leaf 49796268086) (leaf 452771472107)) (.fork (leaf 767577834835439090877182820374) (leaf 95110776004621))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 56875785)) (leaf 4588001)) (.fork (leaf 4440475) (leaf 4456929))) (.fork (.fork (leaf 4587983) (leaf 476799378221)) (.fork (leaf 101716973658265) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 1228113899115955198962762645616)) (leaf 871577492225609516479488393296)) (.fork (leaf 118208171548823) (leaf 4407687))) (.fork (.fork (leaf 4424177) (leaf 4588013)) (.fork (leaf 57645927) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 96211495673871)) (leaf 639)) (.fork (leaf 4276505) (leaf 4424081))) (.fork (.fork (leaf 110511187370119) (leaf 57269049)) (.fork (leaf 140204713140347) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 120406926254107)) (leaf 4596271)) (.fork (leaf 53332555767837) (leaf 17044242358287))) (.fork (.fork (leaf 136901614280873) (leaf 62128917192783)) (.fork (leaf 53331750395977) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4505991)) (leaf 469282267927)) (.fork (leaf 117111747322053) (leaf 53188935))) (.fork (.fork (leaf 4571523) (leaf 38655893521)) (.fork (leaf 132507057627309) (leaf 99517816152117)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 7129)) (leaf 470758843163)) (.fork (leaf 58399683) (leaf 34638307647519))) (.fork (.fork (leaf 136905775554777) (leaf 80823165411331)) (.fork (leaf 95111849811981) (leaf 141303956299993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 43435608825863)) (leaf 40669405231)) (.fork (leaf 47834058006599) (leaf 133))) (.fork (.fork (.fork (leaf 42817151055) (leaf 458677773053)) (leaf 14844816416771)) (.fork (leaf 132506789388457) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 86322064891931)) (leaf 62128917192777)) (.fork (leaf 4456839) (leaf 26941055115281))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414902064898750246649135120)) (.fork (leaf 54532587) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 649)) (leaf 4530727)) (.fork (leaf 4587981) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 4407727) (leaf 812149115899509319876720771140)) (.fork (leaf 4325725) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 132506252353737)) (leaf 91819355463811)) (.fork (leaf 29138736029701) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 96210421899303) (leaf 55777923)) (.fork (leaf 54494462076) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 16084304263614980227)) (leaf 87420906365063)) (.fork (leaf 673482905652448238364382035976) (leaf 4440565))) (.fork (.fork (leaf 58384681) (leaf 1119161876109595754168954421316)) (.fork (leaf 30238247673863) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 43433863536647)) (leaf 4571547)) (.fork (leaf 58022805) (leaf 43354087511))) (.fork (.fork (leaf 138003407790235) (leaf 467805692693)) (.fork (leaf 132507192074449) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1049843277800703140339202981928)) (leaf 1158785629363639204299945443412)) (.fork (leaf 137997233119323) (leaf 4260119))) (.fork (.fork (leaf 96214717030447) (leaf 136904835915977)) (.fork (leaf 100615985488007) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 132507057823917)) (leaf 139105067180253)) (.fork (leaf 123709622509721) (leaf 48933972287513))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384695)) (.fork (leaf 132507192058031) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 822053844696854088489839919116)) (leaf 4309253)) (.fork (leaf 469013799703) (leaf 4407751))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 56924943)) (leaf 141303956300009)) (.fork (leaf 99517816021045) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4268551)) (leaf 653)) (.fork (leaf 35737416622125) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 125907840344261)) (.fork (leaf 4522421) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4407755)) (leaf 46843117578)) (.fork (leaf 1134023806189555049689116655690) (leaf 463107498759))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 62128917192781)) (.fork (leaf 136905372803273) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 437468783299)) (leaf 56138415)) (.fork (leaf 1158785629363652716749034520660) (leaf 134702322327605))) (.fork (.fork (leaf 53565813) (leaf 18144022454295)) (.fork (leaf 4506061) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127005338443943)) (leaf 127008023060679)) (.fork (leaf 131403384971431) (leaf 466194883345))) (.fork (.fork (leaf 42145980485) (leaf 35736342700049)) (.fork (leaf 4555177) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 18144022454287)) (leaf 250)) (.fork (leaf 4588017) (leaf 38521659407))) (.fork (.fork (leaf 57729796874309) (leaf 123709890961617)) (.fork (leaf 54303183) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 5021876)) (leaf 53330676293649)) (.fork (leaf 70926889607261) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 25841275035655) (leaf 472369652513)) (.fork (leaf 51129237069845) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 931005867666333557036501762104)) (leaf 1138976170883411369896696709196)) (.fork (leaf 62127843385361) (leaf 460154348287))) (.fork (.fork (leaf 54663675) (leaf 53401953)) (.fork (leaf 58384717) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 4 3 (by decide))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1178586625400023222798062420060)) (leaf 35736342749201)) (.fork (leaf 767577834835412069279418597398) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4243805)) (leaf 54680061)) (.fork (leaf 655) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4366867)) (leaf 85214231765019)) (.fork (leaf 57105189) (leaf 56335047))) (.fork (.fork (leaf 122) (leaf 172)) (.fork (leaf 134705007239381) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 139104664461493)) (leaf 4325661)) (.fork (leaf 575) (leaf 136904298930389))) (.fork (.fork (leaf 4309357) (leaf 5218911)) (.fork (leaf 105015105871919) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 141304224768237)) (leaf 1163737994057491022557568221270)) (.fork (leaf 137997098901619) (leaf 124808731320451))) (.fork (.fork (leaf 55614063) (leaf 53746059)) (.fork (leaf 645) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 2163392811492445440261135065858036871672676356)) (leaf 58006419)) (.fork (leaf 44535388905489) (leaf 134702322065461))) (.fork (.fork (leaf 51809779796) (leaf 767577834835439091427274276886)) (.fork (leaf 4497955) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4440525)) (leaf 990414901474535384244131266576)) (.fork (leaf 31339638497305) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481320841240) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 48934106112023)) (leaf 629)) (.fork (leaf 44) (leaf 24740957921293))) (.fork (.fork (leaf 43756789853) (leaf 85221614641283)) (.fork (leaf 437603017411) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1105924)) (leaf 1084509830362490931463398277174)) (.fork (leaf 105015642808479) (leaf 70926084087873))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4440517)) (.fork (leaf 54876693) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 141304224686305)) (leaf 128106595147973)) (.fork (leaf 812149115309177476872504115208) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4563499) (leaf 140204577906811)) (leaf 4407803)) (.fork (leaf 4522457) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 693292363247137775041065943048)) (leaf 103915996995637)) (.fork (leaf 443643552467) (leaf 4260121))) (.fork (.fork (leaf 4538769) (leaf 139103053717709)) (.fork (leaf 4571527) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 990414902064898750246649167888)) (leaf 114912724066449)) (.fork (leaf 99515801968661) (leaf 132506252353743))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 141304358985919)) (.fork (leaf 35738356211759) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 119311441666201)) (leaf 53331750412365)) (.fork (leaf 110511187435657) (leaf 53328528793617))) (.fork (.fork (leaf 67626206978075) (leaf 46732801155093)) (.fork (leaf 99509627953173) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 15971647750865510403)) (leaf 140202833862815)) (.fork (leaf 132506789404841) (leaf 64327672045637))) (.fork (.fork (leaf 53330676293657) (leaf 35737416605713)) (.fork (leaf 47830836371463) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 29139004465157)) (leaf 452368769771)) (.fork (leaf 4432411) (leaf 4407707))) (.fork (.fork (leaf 44964896879) (leaf 4522493)) (.fork (leaf 58186665) (leaf 57730333745221))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 35736342732825)) (leaf 4473241)) (.fork (leaf 99516339658901) (leaf 4334095))) (.fork (.fork (leaf 140203773452463) (leaf 52228882915351)) (.fork (leaf 56531679) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 53332287348761)) (leaf 136903762026697)) (.fork (leaf 70927023611969) (leaf 54155709))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4571545)) (.fork (leaf 124808194449539) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4342039)) (leaf 53332690001951)) (.fork (leaf 51407077454) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 136904835899561)) (leaf 87421577486363)) (.fork (leaf 16079734143533146123) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 62125695688749)) (leaf 445254361817)) (.fork (leaf 139103322218653) (leaf 141304224751857))) (.fork (.fork (leaf 48453926946) (leaf 48185458718)) (.fork (leaf 792339658304644129070137081888) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 70925010313249)) (leaf 1138976170883411369896697167948)) (.fork (leaf 647) (leaf 70925010083873))) (.fork (.fork (leaf 57285435) (leaf 4243821)) (.fork (leaf 101716973494325) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 54843921)) (leaf 123709890928845)) (.fork (leaf 464449839883) (leaf 132506252353681))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4506087)) (.fork (leaf 62129453998121) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4292973)) (leaf 45501833335)) (.fork (leaf 461496689413) (leaf 442032743119))) (.fork (.fork (leaf 136905775456473) (leaf 4325655)) (.fork (leaf 56908557) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 119311441272983)) (leaf 131407143362735)) (.fork (leaf 136905775308983) (leaf 55810695))) (.fork (.fork (leaf 4325685) (leaf 18143888220177)) (.fork (leaf 822053845287203943693542785036) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1247920940039705221737177874552)) (leaf 4522491)) (.fork (leaf 990414902064898750246514917392) (leaf 4243757))) (.fork (.fork (leaf 48934106603593) (leaf 15976151900248694787)) (.fork (leaf 52883652708) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4309321)) (leaf 4440493)) (.fork (leaf 4407711) (leaf 131404458745903))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 132505178579089)) (.fork (leaf 4587977) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 67627817787491)) (leaf 57088803)) (.fork (leaf 53330676293661) (leaf 478410187567))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 109410601984131)) (leaf 4301323)) (.fork (leaf 4211023) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53331750412305)) (leaf 101717107974313)) (.fork (leaf 141304358969569) (leaf 62127843418185))) (.fork (.fork (leaf 95111044505613) (leaf 18144022437911)) (.fork (leaf 24740152582149) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 34636696870927)) (leaf 4407743)) (.fork (leaf 34636696870935) (leaf 139104127590573))) (.fork (.fork (leaf 56367819) (leaf 54335955)) (.fork (leaf 85214231748619) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 110512261243017)) (leaf 132506789159081)) (.fork (leaf 4588027) (leaf 452637237995))) (.fork (.fork (leaf 31339772813353) (leaf 4440451)) (.fork (leaf 29140078370853) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1242968575382764907675556167798)) (leaf 693292364427837485998026178568)) (.fork (leaf 58203051) (leaf 70926084186217))) (.fork (.fork (leaf 42334217805837) (leaf 435857973953)) (.fork (leaf 130) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4465183)) (leaf 1049843277800734667185996464168)) (.fork (leaf 123709890896077) (leaf 51132995575837))) (.fork (.fork (leaf 70926889525313) (leaf 681)) (.fork (leaf 96217938911367) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4440501)) (leaf 436126442177)) (.fork (leaf 4522451) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53926305) (leaf 136905641074869)) (.fork (leaf 80823433846787) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 732911281978543932467369508872)) (leaf 53582199)) (.fork (leaf 931005867408065628105368862776) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 4489697) (leaf 110512261177481)) (.fork (leaf 1247920940039705215139034103928) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 767577834835439091427274276902)) (leaf 52822711)) (.fork (leaf 623) (leaf 54483429))) (.fork (.fork (.fork (leaf 53598585) (leaf 53975463)) (leaf 4522465)) (.fork (leaf 136901614297269) (leaf 122610110881991)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1010224360840251973481320742936)) (leaf 105015105904687)) (.fork (leaf 4571549) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384727)) (.fork (leaf 72019286728707) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 827006209981051255601953849414)) (leaf 955748349207967563039883952259)) (.fork (leaf 4473267) (leaf 97318524526737))) (.fork (.fork (leaf 4325761) (leaf 673482905652448238364382052360)) (.fork (leaf 1223161534459014884902752075886) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 130304812884013)) (leaf 53332287332425)) (.fork (leaf 123709085556881) (leaf 70926889607277))) (.fork (.fork (leaf 135805190037703) (leaf 140202699579551)) (.fork (leaf 457066963705) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 673482905652448238364382052364)) (leaf 136905775440087)) (.fork (leaf 70926621024345) (leaf 39192829977))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 24740957888517)) (.fork (leaf 55073325) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53762445)) (leaf 42336097181701)) (.fork (leaf 641) (leaf 4538829))) (.fork (.fork (leaf 57056031) (leaf 62129722466349)) (.fork (leaf 68726792233005) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 97318389293101)) (leaf 454248047345)) (.fork (leaf 58384725) (leaf 55417431))) (.fork (.fork (leaf 128108608430249) (leaf 1183547452611514839356069757022)) (.fork (leaf 35737953558581) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4260113)) (leaf 25839664226311)) (.fork (leaf 4538777) (leaf 136905775325399))) (.fork (.fork (leaf 56548065) (leaf 1158778375661147563935220793428)) (.fork (leaf 46732801122309) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 21442020302851)) (leaf 70926620958785)) (.fork (leaf 4210971) (leaf 55990941))) (.fork (.fork (.fork (leaf 4227393) (leaf 4456849)) (leaf 97318390243373)) (.fork (leaf 101716972740661) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 135804250415303)) (leaf 134705544077493)) (.fork (leaf 45636067449) (leaf 96210421866511))) (.fork (.fork (leaf 4506083) (leaf 5021748)) (.fork (leaf 139103053652125) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 46734412161093)) (leaf 4276521)) (.fork (leaf 464852542219) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 62127843418129) (leaf 96218744414255)) (.fork (leaf 665) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 99517815234611)) (leaf 671)) (.fork (leaf 631) (leaf 432904823479))) (.fork (.fork (leaf 132503030849709) (leaf 56711925)) (.fork (leaf 4407731) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4342041)) (leaf 35737953542169)) (.fork (leaf 1124119076801860423673539772486) (leaf 139105066262651))) (.fork (.fork (leaf 435992208065) (leaf 1064700371882249584611865968782)) (.fork (leaf 95111849844781) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 464584073995)) (leaf 4571537)) (.fork (leaf 136904298930329) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 475322802985)) (.fork (leaf 99517413531813) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53025075)) (leaf 66527500640329)) (.fork (leaf 50601672770) (leaf 53328528777233))) (.fork (.fork (leaf 4440523) (leaf 1168690358751333830316596461656)) (.fork (leaf 86322065793051) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 11545744547843)) (leaf 67626341195803)) (.fork (leaf 140204578824383) (leaf 96216999387271))) (.fork (.fork (leaf 58384665) (leaf 18143888236557)) (.fork (leaf 4440531) (leaf 58384671))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 454113813233)) (leaf 139103322218701)) (.fork (leaf 453979579121) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 657)) (leaf 46440415236)) (.fork (leaf 119307280507029) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 128107668906183)) (leaf 4407799)) (.fork (leaf 53008689) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 450892194535) (leaf 55024167)) (.fork (leaf 114912858284177) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 85221748859011)) (leaf 53332555767885)) (.fork (leaf 136905641205941) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 62125695672337) (leaf 4506089)) (.fork (leaf 4276533) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 137997098901595)) (leaf 18144022437905)) (.fork (leaf 4325697) (leaf 58384719))) (.fork (.fork (leaf 4440533) (leaf 43085619283)) (.fork (leaf 136905372803303) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4424089)) (leaf 443509318355)) (.fork (leaf 113811198697607) (leaf 57826173))) (.fork (.fork (leaf 97318390046765) (leaf 4506085)) (.fork (leaf 48856629288) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 643)) (leaf 56892171)) (.fork (leaf 4235779) (leaf 440556167885))) (.fork (.fork (leaf 4407791) (leaf 26941189365777)) (.fork (leaf 66526426767385) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 58384737)) (leaf 51944013910)) (.fork (leaf 1247920940039705221736103870584) (leaf 51272843340))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 55827081)) (.fork (leaf 455456154355) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 87421711769627)) (leaf 4473301)) (.fork (leaf 76425118900227) (leaf 141304358969585))) (.fork (.fork (leaf 130307497500845) (leaf 103915459813421)) (.fork (leaf 1015176725534081272640691126410) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 141303419347177)) (leaf 66526426865737)) (.fork (leaf 141304224751841) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 47832447000599)) (leaf 58384669)) (.fork (leaf 861672762837928402911926845516) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4211031)) (leaf 111610833232003)) (.fork (leaf 4407767) (leaf 125906229502117))) (.fork (.fork (leaf 47832447049751) (leaf 117110136316053)) (.fork (leaf 615) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4522395)) (leaf 4260161)) (.fork (leaf 140203907735727) (leaf 4342033))) (.fork (.fork (leaf 54352341) (leaf 96218610196615)) (.fork (leaf 458812007165) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 66528305913909)) (leaf 136901614280857)) (.fork (leaf 52212482138) (leaf 123709890863261))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4473289)) (.fork (leaf 827006209981051255601953816590) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53332287348821)) (leaf 1084509830362490931464203714614)) (.fork (leaf 96214716899367) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 122606218076311)) (.fork (leaf 841863304062539150880236142612) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4506057)) (leaf 1153833264669796396540917596242)) (.fork (leaf 132503030833297) (leaf 4505987))) (.fork (.fork (leaf 136905372803241) (leaf 96217938927759)) (.fork (leaf 4407759) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 121510330736797)) (leaf 67627683438675)) (.fork (leaf 688339998553290462583100424198) (leaf 84122371432583))) (.fork (.fork (leaf 139104664330421) (leaf 4522419)) (.fork (leaf 1129071441495703231432567619656) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 127005338427527)) (leaf 4456945)) (.fork (leaf 100617059360903) (leaf 679))) (.fork (.fork (leaf 123709085573265) (leaf 1228113899115955196763739390064)) (.fork (leaf 98) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 92919001325703)) (leaf 911196408632676376074215096368)) (.fork (leaf 92918464454791) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 470893077275) (leaf 585)) (leaf 732911280207620468745741565960)) (.fork (leaf 112711552868493) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 46173003905)) (leaf 136905372803301)) (.fork (leaf 131403384741935) (leaf 5014111))) (.fork (.fork (leaf 4571561) (leaf 4325717)) (.fork (leaf 4210967) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 577)) (leaf 4440557)) (.fork (leaf 1168683104938148213610415063128) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 16079800114231795843) (leaf 141302345441489)) (.fork (leaf 4432411) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1158785629363652716749034913876)) (leaf 70926889394241)) (.fork (leaf 58384693) (leaf 50467438656))) (.fork (.fork (leaf 17043571204103) (leaf 4424141)) (.fork (leaf 1183547452611514839355532492894) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 445120127705)) (leaf 4440573)) (.fork (leaf 1242966761957119472988094644342) (leaf 91818415939715))) (.fork (.fork (leaf 4588005) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424105) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 57629541)) (leaf 55056939)) (.fork (leaf 122609976598687) (leaf 139104933028021))) (.fork (.fork (leaf 66526426882073) (leaf 1010224360840251973481186525208)) (.fork (leaf 139100905971885) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 125908377215173)) (leaf 4210999)) (.fork (leaf 140204578660475) (leaf 4555189))) (.fork (.fork (leaf 4407775) (leaf 440690401997)) (.fork (leaf 1228113899115955198964373258352) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1188490447982663666200514658400)) (leaf 31339772813337)) (.fork (leaf 1188499817268455153417153937504) (leaf 85218258280459))) (.fork (.fork (leaf 7194383321030331514884) (leaf 100615582834823)) (.fork (leaf 132505178546321) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 27 8 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 62126769446957)) (leaf 57730333810761)) (.fork (leaf 4473321) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 54696447) (leaf 4555257)) (leaf 4309293)) (.fork (leaf 83022322917507) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 118211393151111)) (leaf 4596271)) (.fork (leaf 34638307647527) (leaf 66527500509225))) (.fork (.fork (leaf 134702591025205) (leaf 4473223)) (.fork (leaf 434515632827) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55040553)) (leaf 58384685)) (.fork (leaf 48051224604) (leaf 58384657))) (.fork (.fork (leaf 100616656707719) (leaf 4325657)) (.fork (leaf 1059748007188411278803332268172) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 51129505521691)) (leaf 140204444672231)) (.fork (leaf 437334549187) (leaf 4538781))) (.fork (.fork (leaf 123709622493337) (leaf 47245819920)) (.fork (leaf 4497955) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 136904835915945)) (leaf 114912455172233)) (.fork (leaf 457201197817) (leaf 4522489))) (.fork (.fork (leaf 67627952005219) (leaf 119311441764553)) (.fork (leaf 4473315) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 47380054034)) (leaf 103915996749877)) (.fork (leaf 4456905) (leaf 47782756376))) (.fork (.fork (leaf 35738356211743) (leaf 4235779)) (.fork (leaf 141304358985975) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332287234073)) (leaf 673482905652376172523805573128)) (.fork (leaf 1079557465668652625655670014100) (leaf 87421577519247))) (.fork (.fork (leaf 4538779) (leaf 114912858317003)) (.fork (leaf 4309265) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1262776220732490710621275799678)) (leaf 1129071441495734758279361364040)) (.fork (leaf 85214097530891) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4292909) (leaf 56498907)) (.fork (leaf 98416693764227) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bde4548a8695eb17245434af3855a2a1a578c71d150d2bbe21d8a8695db041c5434aeb8fba2a1a574c4ef150d2b9e0e98a8695cb0dac5434ae3950a18b45434ae1950a0c6c5434adf8efa2a1a56eca8507ba2a1a56dca8711b62a1256cca870d5209b24bdc97b150d2b5e543825d15092b561f58a8695a702b45434ad1917a2a1a567c5dd150d2b361628a8695971cac5434ac98c0a06b2563c5c50922135434682230f7e04b43b487e7079601a254bca9702152b1638a827a95872a143a383590f1216bc560c011157f0cb423e4abd94fe23e401482a5046605843098a8095771bb454389a513422a22556c31113b2275c4e98aab0d4e22fc279892d153e17d4556845495731f542ed84a71496292455c8a7f11f208cc0b0861315012ae615280290492043c54cc36315320722559c7b514962aca55bc7b5156720640e44ab5953a25544a9894d156a254c4a68aab04be27fc5018ab30b052ad645f8a01140e097c2c18623013d2ace545862304222ac64558aaf89e62352556c811073d2aae54e8311013e1a9c31184f30b062354504821115152aa6427857904c52a2e43d8a8b124624943f9845500ea102a545ca7d0f5e033c36d80750fe624a422a4aa795462a745538499115613cc3b8809f150623541088075151611544a38a0304bd2a2e2e68499115613cc04f877115152a9e54e8aa30ee2126404f894b12a22a9612f89ff0b052a8e2e68a9d83aa2a863a4821110f62a7c550892512522a72550caa1050e19e43a482df042222fc03a89d508a92a86067840b0f5e29f449187f3139e274422a88bf0b420b7c33c4a9f924e24ac54ec8ed14fa1fcc54dc6db0f5d2a6623c86e0952f0f4418880eb0d2223c428680af10be03143d04a9587a2282c5028a94951b1ed429c88190dc22a3254ac90b004e15bc549c583128e097a548c39f08a92a3e0a184130b4a11e4546c363148e0722545c5831506282446a8455042201d2544c21300ad2a1643a8a84950f166c542c68f07612a0e5418947129e097c50088be9507160c4ff8a0704be252445f4a81937626fc1e28a630d4129fe47c82f894fb18142834a7b85f612d253cc75f096929de2ae84b494eb0efc25a4a7389ca12d2538c361096929be01684b494db233425a4a6b8bd212d2534c1fd0969299e25a826f0319299625a87970319298e25a833903192986280858c94bf079c2c64a5d8ca6163252dc3790b192966025858c94af23942c64a5583961b22529c0350d91294639f86c8949f03043644a4d8c6e1b22525c6c904c20fda524c6c911820fda523c6c90e5e0fda522c4b5034a02e2521c4b5069202e2520c4b5002a02e251fc4b5122202e251ec6c90d9a0cca51dc6c907fa0cca51cc6c9017e0cca51bc6c90f3e0cca51ac2b70b1928ce088858c94631f942c64a2f83b61632516c64b0b1928ae020858c94530d7c2c64a278b1a00ac1364a258b1a232c1364a238b1a179c1364a218b1a0b441364a1f8b1a11841364a1d8b1a049c1364a1b8b1a1ffc1364a198b1a146c1364a178b1a19841364a158a6e02e2509c67f017128461f380b8941f02e445c8794941b02e41608794941702e42288794941302e43f78794940f02e42818794940b02e40f48794940702e41bd8794940302e4026879493ff02e4473879493fb02e4368833293f702e41ff833293f302e4061833293ef02e43d2833293eb18842c649f3861e16324f8c76f0b1927be1998497017127b61998171017127ae1998847017127a6199856d0171279e066833293cb1eb419949e3898a0cca4f0c0170665277e489833293bb18bc19949db863e0cca4ecc3330fd200024ebc33303c200024eac33306e600024e9c333008a00024e8c3330bf200024e7c33305ce00024e6c0650319272e13a818c93931b2c0c649c7831a247425a49c5831a18ec25a49c3831a218425a49c1831a099425a49bf831a0fc425a49bd831a231c25a49bb831a0b3425a49b9831a1cdc25a49b7831a1d2c1fb49b5831a11dc1fb49b3831a04fc1fb49b1831a204c1fb49af875609b24d6c5ab04d926ae0c681130f2926a60c684fb0f29269e0c681dd0f292696484826c9347051c13649a1903e09b24cfc53d04d9267610c826c93371a141364999875209b24cbc88304d926562d3826c93270a5413649918dd209b24c7c26d00c216324c6c26d10d616324c5c59104d9262613682710b19261e13683f90b19261613687990b19260e13681930b192606136833b0b1925fe13680090b1925f613680b10b1925ee1e9826c92f312843ca497790a61e524bac57d0f2925ce129879492e31ae43ca496f87c21e524b6c0a70f2925ae45a879492d317543ca496786ea1e524b2c0470f29258e46f879492c317ec3ca495f85d21e524aec79500fa02e24adc795110a02e24acc5a90f29255e3ca86ef017125563ca80e30171254e3ca84d1017125463ca83530171253e3ca801d017125363ca89010171252e3ca82ff017125263ca87630171251e3ca848d017125163ca87f10001250e3ca850500012506099826c927f2024136493d8a5609b249dc20904d924e6336826c926f0e4c136493590360002499c8fb000124c600087cd066524be00084e1066524b60008739066524ae00087fd066524a600085190665249e000838b06652496000805f0665248e00088690665) (ReplayFast.packedGroup 6 0x31c6579850e98df2d6c51e8a3717ee23bc5dacbb5038d31b659f899509d60552635c8070d9d31a611985ba98cf05ac3ac886498cb072461f86e098c728dc51c81e498c32cac2038a610fa1317e15e89191499300e0ab8890958b0cb43c74c0b85ae302c0f58153053200842b387d9158a1a8c55c8c0298bb0dfc33e82c698b7109c5ba8582988305ac6204c1187da30441934c59869e026262bcb010fce16ba60ec9bb18392df63ea862707b213e45be4c558c920852629c68d01cd2a3654684a698a31ed42534a8196b60cda53fc23314fe2ddc5404c4f88d61b3a626cab3094d301e603827a98972db434a4c498a921bd41014c1998321f52623c7a10da612ba622c091078a29fc2dd4c438cde2c6a5fdc5490842186c11f8069012a241433387690f7e20a45fd812d09ce09e41ef80a1151d31061548048951f110c513810c98672d6c6194bd9897a2f625ebc18717ad2af655e8574954708a45514bdf97be2a3a605cc0b04b5302660485a4987f2f7c23c4bf38bae0cb40f94a9997be2a625d9c1cd0a52100419586c10e620e142418bb317e60a7433584f309d209ec5d28b7f155930f613d8c3b89d219aa61cc751186f11140014c0786fa301a61ac76907952f9e5f383b6986726c44da8004986302a4617c11d066930b65ac8bea97672ecc5514c2b880a15340e84c29865a175a60ec9bf14ca299c1e286a1183a1f52613c699115e1f2c3bb4c2589120ef42ac875b1501308e12885bc979721bc5e54c21853a188a5e5cb0716761d9c5e54bb58e0e19625ffc61b17fd2ef65518bbd15422ed435f4c1f84a222da60ecb7709f215641ec842d0c4d306e324868098330f6427c4bb19762217a60bcb2b0fa12ed65d58bb5064d2eae5828baa97bb2af42ba8bdc982b0d3c14b4c13853a047c02c85529823047c02c882e950f2d245434c0f96ba03ca542c8bb11d12a1e1cc8673150e04545424c0d96ba070a605c915051a30260a18bdf97be2af41244bfb812a1da45fd87be980f15240808421180b186c3514bf197e2154a601c61b06fa30062a48420956f2adc3c2803297ff08fc0344bfd90a21c825fdc54910521084096861b17ee08fc13c806897f3127c2fe4bf7919e2c642f54bf58d821cc25f9c8ab0932109c4178bf180b21e8408f86d3095e0fb25f7c3ed023e01625f6c34f02892ece5d9822897d727f451e8a4303292fa606c885897cf0d3c0ec4be590be2f8e34880af0a1a23c25f0c6e1094d2f7e08787d4979701ac4708bcb0cd12f7627c87d497b72dac2074bd98b0e2f5e46181f50c160ed45514bd591da1fca5e9cb75084e1a44478850d015e217c062866b039a13a429484010da60cac25786c107da1cc408f838500b2055c2a98891053a009c31183d11156042c2798a8310222a4445f88d504222e9413d4bd1825a01a441483cb179f1efc3b44bcd893e063a5e5c707057d2f26582818a978f1e840cc86d30f152f065e089230fe6102c55384270d2223c428680af10be03143d04aab953a2aac31188bf140e160a4eec4b313ba09a25e2c937167e0bd45e1c15512d608925e0ca7d0f5e033c55384270d2223c428680af10be03143d04bbf96fe22fa5dec8ab0932109c5ddc6910f4223c4062850d10be02ba5dcc9cf08a92ede27986a704bd2ed61148bb391e21434057885f176303143d04b87970e24825d7cb5b04f21f9c580812a975b2e743f14bab96461e42548c92d15222a7a5d4caf905121bb41c14a83862217d41b684f311561a9c3118a82974f155c3c84ba593a6275c5454ba393e60b2c5cf8b9310b92e864f982cb173e2e4c1314b9f93e6298420382cb0e3d2e761968920973728b44f98a3b146e21745c987e097331c1c4564b9783521ecc459865909012e561a783b6972722b4383891a9723127c25d4b8f8bc61c7a5c6c707038d2e2e05a81c70e0e12c25c4c5d7170f0cb40084aad93b2275c45f892d129e2a7c22a8aad073e2a0c4088623170617d25c2c8d5117d2ac64a389490b0622fc3118ab0970722ac2794b81953a1264213818296ff23541084aa383061f140b98aa296fb292452583630392206406c4b7b96ee1a8254cca4914962a625bcc42d0ab20f125bbc8f90c2529fe53f816096eb1dc45514a9d813e2a72550c7df15412dce302882c96e302144474b6f8b660a6a5b6c6f708452dae07487c096d3136c0de4b6786b600925b2c9070c392d8e186876c96c312540b64b5f908a15a25aec2430d492d6e1e6809a96b3229c2e34b5785561c6a5aac43902092d4e1b4803a96a323442f84b4f85b61d0a5a6c46d02692d2e105867096930e5c0374b4781921ea25a2c4c103412d0e487862a96830c643bd4b3f909e15e259ec24d0d692cee24d8a84967305dc5424b37909a2a1259ac57315092cce1238a8496631abc5424b2f8c0a1492596c60504012cae54283af0b192ca654280830b192c9e26b8a84964b06e45424b2386b22a12590c30b15092c7e3b58a84963b124c5424b1b84fe2a1258cca850daa2a1a58bca85018e2a1a58aca85097e2a1a589ca85033e2a1a588ca8506862a1a587ca850c522a1a586ca85062a2a1a585ca850ef22a1a584ca85093a2a1a583ca850d2e1632582ca8507761632581c87115092c062cb8a8495ff09f45424afd8c0a112c1994afb91ae2a1a4d2c9a5150d2be6543861f04d9)) (q (ReplayFast.packedGroup 6 0x2df609688290f7d319632889970e022dac3c98a0b149626b45ed80d303922dc463284a716fa02543b487bf0d1a23a445d89c305ad2df6524836311420f0c5b389ad0e022dac36383f5167e282c0c18a3b146e2df416b8bb31352269c4d5832710961ab45188169167a2e8c0a04b7d99b6335c0c18a3d146e0b0c45d885911d22df406c8c93044620642578bdd07da2ecc08f832714fe0164048855316622c9414e8b9f154a04b43d5864d17162fda5cfc9c5147628dc5cf8c6118460f5255accd514162ae41be85490306274c07386f50d1a1da44748095117607343d082d70a521b4c64d8ab4954b323449887111416274c55a82d7152213cc4ae8aa5155a0c441e8810b06da325461283f51532129c45d88e90d1a1efc3b48309079633d403489410d6633e2612ccdb058621645be8c250859325666d87111416274c55a82d7058621645be842d184a3234548831107a211045168b3f155a042c1b68c9519f61afc4cb8a0b13a62ad416b8cfd152213cc4ae8aa50d6609ac0598b5115a62d6c59f8aad06220f44085836d192a28b451c8a3715f6049402e8a9f155617cc672832703de25ec0ba8c7095f71614008832d0bae07945af844901222bec4da819099fb199c18487bf0d1a23a445d8a99094d33ee0598b51167e28e451b82dd0e4616145c481e499f326b442d8693074533de5a1858500220d04196844508fa142c4458a150ea933d659f866714c20b2c64a8b9a99e72d9c3794cc996023322678ca9109e62a9414e818298272d2438c4ab1946a178c4f98aa8952b2d2421b4a9b946a2cfc1d2828f0b092f965f2866b0f420734274852915362a543698211021612bc55883ed1826060a5d3cb05168e083c5d34c9994b61f8254ac7a1152a1b4c64c86fc99df0d5c11f4ced8f86264c63c4ceb8dae2a3a674c21705262f4a673c4670f7e19543464ce595b224fc0068ac899c7034406e80f899c328045018aa918ea328e31c8bd595fa0d3c392492996aa03b25dcc5a1050e102c5dc8929124a2f525dccbb91945300e3608731070a300a66fc29917bf054c0f580ab17be0c8a5eccbd90f41337619183e897cb1e845f28b8099b717fc66cc08119af135466ac491191b1714498c93107223232605c13115672acc4e18c0a956730745594931807219ac1b3893097832f0433584e913b209ea553c18313a22a9a5e0c18313a22f02498caaf04f530ee3138c2508592a6e5d2827a96ff2dfc61d8a9a96ff275c13d4a838306273c553cca3084e2a9a54dc183139e2f0253eca9b14f92a7e54f8a83124e24ac02a4ca599a632942794cd399a62dfc498892519a1334e4968ccf117d33464768a8a999f333c66880b9104a0cca668ccd10f2a1d9405c4cd1800220f41994ccf999e33440008563066533463ca83030171333e05c814f066533364c88b4712f62124573850e99972dbc1334a91974a08444ec89d70bea23544088a91117d26e64e98ca3154e109c0c14b7796ce22225e9caaf0cd600e42e2849109aa02042ff8a0517a60b5c161885916fa10b45bb86a113720f146658558971f28ec51b8b8e96ef2ddc2ac89bb0789332e5bb89bf0d412f4e4ff89bd078a2abc33580390b8a124426a80810bfe27043d086a117a62ddc42c8559085a2df25e9ca051406280439482c311d20b5c346895303061efc2c18769012a2f4a664cb5b147a28dc08b8b350e79331e37d8557190f2d1c5828b3f190e1e22662ca35167e00443f18585051e00fa661c5990655330649389250c020a9c10d8958997f2d244054a9396e21a1a54eca9d04bd31965248a4b18ca0d8a5bacb4304412ef64e9827b09d219ac5a1818317662ef440783269703060c5058a05084e2e045ba8a9297af03145eb4beb96b21e6c5f54cbd93e6296c51a85e3030a0b8465dcbfd033932e64ad81e2996f1a2c588888a95070c4455583d108aa042c1cf8a8310212e1646a8532955724944968931129625444768aa515162aac279821114022e12555c94b12a22aac12f4cb5912a198c4c54cb38a26116a658c45b0a261cb2657cb490a5932b63a083ac99571ca44744ca98d1a1efa53fca7f0b752f3e04a868d179d32762ed837d0a92108430d86a314ce24bc13d8101030614a45e0866b09d202543b487bf0d1a23a445d82d7156a32743d04ca788662b742e04c85968e32125c7ca5b171d32964a58951154a03ac34888f10a1a02bc42f80c50f412ace29c8413064602ac0f58153053200842b387d90e2a1a8c13d861b1566108425385490bb60df2651c0cf08161ebc3f9892314f9328633e837e993f13a41034c9d8da6326e14e8c99895e2fbe5f78552992f2d4447089df09fd309e1e286a10eb6309a552c31111561a9c3118aa4992b28242db83b30bbe04ec5454c93987e282c37084a70f421b4c29481cd012a1da43df868d11d222ec4e182d6992307342944aaf93a62f040c14ab1941e28345058a0506222a0c558881104be2a443538aaf117d323e59f81030dba1d4a5f2c0c517c932365ec87a0991711141a04c899272168c3a94c87970e1e42642c74717552a264d2899315e2106c5444c8387e62c4c4314c8195f225bc4bc850898ff2d1c3a38c7698f32be463c4c7d8e1a164c07c4c7b96d6296c12b888111b131e63d88aef0a1131de5828791170e2aa263acc6317122aa2639cb4301f1) (q (ReplayFast.packedGroup 6 0x27140458c169cab27142de8c169ca717646a74e518aee028a727c95b0dbe34fa726c95b01ae34fa725c95b082234fa65bcb430cee11a465b4c7b8e6a28bc63d4c67960a2d1c2388c669c9327e45a080fe96db2db41174e4796da0572722cb4f147208ea721cb4f1472059a720c97b168e196a71fc97b168e23ca5d4c9a117512d8e5b18a41013938f64d38b61062d38ee5b08a3f0a5d25165a089450f3938e65a0894504ed38de57c80569c6b2be41c14e3392f62d1c4794e3192f62d1c2874e2f95f207c2716caf90a1138ae5b6883296b32d6452184b69c5328e45a785609c4f2d2c0f64b6996d20d2a712cb63148215aa711cb6314820f3a710cb05168e1e425e4cb471791387e5828b4710c927765a38b0513b938765a38b0504d1386e5a38b050965386651f8b610ce92d4e51d8b53148a1aea70bca3b16a6291412a4e1580aa11543f985f51ad92cbe5a68a37165d2cb65a68a371659384e4c7867d029a1a22708c98f0a42150c3444e0f931e208c3444c23888a149c6114e0d8e0e19a46114c0b825e308a5ebc7a117ae0662661c7a11816330a5fac32717ea0e142414aa3864e2a8c057850c9843060c610858298b7316c0c14c039806060a705c183053a0c42704c183084e1262703c25f0d7e15bc2204aa184be1afc3538aa09c0b097c2b7810a98130d8c01986e10f0933761b182d718123372701c3630066302431a4be197c20d8a5f4cbe906c5336616b846719b222ec0274c9f85ae104c66e4a85950a0b5a66dccdb05860b5a66ac12d0406335441480e699af335c111812c97bf2f7c2d8820298a7080c6298cd497b309ec3678c9f17b1301613d8c0502013806013858298d331a40484cdf8caa119a677c66700d2337c6774dff8cce241404a4c8d991a0c243334c3580d230d44984c558faa31540e44abd8faa1c4455e84f89837306c3ea4dfd9032072261fcc3f039137ee01984130c692ace01987b50f09313e5598c4e931719f428f898a959319f420a8ac89bf319f44714df78cfa1cca56fc513068e2b7a6fac51301b62b226f9c513047129a608e873b14d1310e08e8c429be3047448f4def888a170c07e4a4d888a066c526492f888a21e44974afd888a1adc57e4ded888a151a6f5c445006137a622283d49bcf0cb419f8a4c96370cb40368b1a9bcb0cb42cf892e9bc70cb410f4de1865a1dfa6efc88d0bc1377644682c8942312e42528a109bb712e41ce892e9bb312e40bc8afc9baf12e44204dd5869e14745344d4b869e0b8c6a54dd3869e1af45084dd1869e1b644974dcf869e121a6e6c34f034d372e1a7816e9b930d3c05e4dc7869e21526e2c34f0c29370e1a784529b830d3c1e449598b7e086c4ac4dbf8b7e225a6dec5bf062536ee2df838e9b7316fc2374db78a42004c56f4cb98a421fac65c4db58a421edc5644db38a4224326d8c6bf07a211026d7c6bf11562a825dcc8bf0bbe0db409d4b85917e177c5c28bb89b5b1c1c4008a689b571c1c0078a4c9b531c1c4398b1a94531c1c2718a289b4f1c1c12c8a109b4b1c1c2e98afc9b471c1c3a24da18e0e0fea6cfc70702f5367638385ec9b37068c56f4d99859e2b7a6cbc1ff1315365622f898a99eb1fec67a4d93823232e26c8c44d1971363e3938cb89b1b145c65c4d8b80ba2b225cfc419173d36260948a689b0f0b4c5344d8588c629a26c1c09301f936063d18a4c9aff0e5458d4d7d82fe28426bdc857142135e6039892e9aef0a144974d75835621626b9c769012935c63d384ae9adf0f440854aa391e22a8a53ec47314f935b64088a7d873e29f26b5cb3f0bae0f7c00884ac998b2dac6624c7596a231d25d1cb3f17452e8659f8ba099272d1c6494c6f96ca31ba5cdcb3f173531f65a18c7c99132cfc6444bc3967e2f0a5a4cb4915de06fc254852c98af2d0c62b4d6996ba1f3a6b3cb5d0e092d6e5ad80049acb2dac46c4d6396d6191a6b0cb6b0bed357e5b5836e9abb2d941774b5596aa10a26adcb550dfd35665a1889c9aaf2d7c1274d55967e21726a9cb3f0b09354659f87889a9f263c3f64d4d96ce16b26a5c95d0e99352659f87529a8f2d7400d4d4596921f6a6a1cb4909d935065ad84649a7f2ca40d44b6f96de1b1269ecb5b0e7934ee5ad812a9a732d6c16a4d3796ca182269acb650ea934ce5a183ac9a632d0c03f4d2f96ca1202696cb6511dd34ae5ae87ba9a532d741a84d2796ba1332692cb5d01bd348e5ae81b09a432d441bb4d1f96a2238268ecb5103c9346e5a880489a332d0c2d74d1796a213fa497c92f081134565b788f49a272d241064d11969204da687cb6f0b1134365b780b49a172d7c2bd4d09968603e2683cb65037534165b284d89a072d6c0c84d0196de0bca67fcb6f0c1d31c65a8821c95c72b8c3ba4ce596aa0f5a555cb6b01a52a7e5b2802295f72cfc1124cfd96a2151267dcb3f105533d64ae8780984b2cfc23f4c95967e152a556cb3f02a9326e5aa86ac98472c1c0354c6196a2193a5c5cb6b007d2a9659f8184973f271c47f4ab5947e2d844064cb9934a32e2631cb5118c52eae5a38baa97ef2d6c5fb4c8396de320a632cb43196d2b2656c8ac8994f2d0c6534bc593462f12642ca311909333e667838095332a6463284a7156a080a53fcb6b05c12f765aa88a5100a07042b84c9392f62bcc4794bb3967e28ec51b85b71745) (ReplayFast.packedGroup 6 0x264c6354ecf949629246254ecd947628dc52d871e9d972af462489ad0ca22f6a5f3cbe716a930c66188e1c9d9330bc3554ec7983230ec32f899f15f52f3e2948a85179e0732762cbef1c153b0e4ff8a91170630846238bee9a9f28ec51b8a5b0e6a1c7a5d2c9d9174a274c53ecbb9124e24ac4968a7c92532b345104e49987e3022625cc3f17c13a165258e849a8f0a043288ce4992335cc6488c469c572ae41be8aaf19ae2df4740ce81150938964ca810319f52c6e5388a4b14923a1a722ca71149637f45594a71955e32ac66d8ca91d0128862558d8a9cbf2b6c72f4a259cb2246c6a84e299ab22db66f9872c973f08c470d4a6394be019c6114e239412281c6d24b63948e2f825cac99d134239fc6084e1991da01546678dd89b97197c4ca8d950e122ab2539c5b71aa1394e5018a0115f939866d88e611541378641a8e1a954f0d747174e7f989e311a527ca27143e2c8c3a38aa900222afc4de8a1f16461d1c5138aa900222e7470e8a4f172211646f1891b1b46331c63b82311cfe322c31c87b9069a20d42648aa71476275c6f08e53149e29cc5368a591a5e0aec3918b769ca7394c40b84d31b962cfc70c8b01005e2b0a6e5cd5d1482372c21e8dd29b97372c5ca8dc51a162d8a6f0c9d7143e2c8c5ce8e1d149e378455f8dcf1c46299c5318dd31ca6205c0db84d3173e319416c8b6c9c4728ec5ca8a3916aa28f44eb8a37143e2c8c5ce8e1d149e2b146f18de118522afc6e78dcb182a37146e08e231c52293c6f18dcb144a28845058dd514e229647228b1b060e352c712804311ba2dda714ce6b16ea38a472981b71c5628f451d81b709a6351a711cb9516aa293c6e78dcb182a37146e08b2318ca346468e8b191c46282c16c8dd5189629b452c8ccb16ed388e5278e231c9224a471581b71c52353a553ca1f16462e7470e8a4f18bd342e5058dd4973f373c5cf8b01060e2a9c6854b9f96ea228c5b6ca1516da2e7a553c5cb1a95391656d832d0496028a714ca651af524a64948e291a49351e58083071a16351c3858b551c45351e4948e291a8d2d8e6978d5d05ca2d8c7228b54950726e45418aa71b49328e5f18aa313722a0c5538b230e8e331c6518aa89ad3382462d8daf13fe21f454e4e39945e16045c54dbf8b023592760c20f101e36c45c24eb3986a32a42ed8a8506fa2f946008bfe9d6b308454e4bd19c12316c4ff8a9c926324c400684ab17a12b1e56389309c8f2944091889b1c8d3afe2f7815f101e2c8c5158ebd05da3afa756cb7f187a32945ec8ead1d222f045df8a8b19a23ad45d88be29d6b24dc61e8e091d6a382449b8c3d1d66155c5158b471c1239ec4918be5128e0e8462d83b31d82197c3008657187636ec6df8ddf1c6e38d45708ae515de2d2c5eb8e391b5e1d044078bbd1d5e0cbc61b8b4f18b21d444da89b31826350c60c8b0d14aa37f46988c5116be226c6b48cd89d832b441d0855714562d1c49b8ad915f2352457d88390e1238d416384570e5a2b244c58db3197237cc4e68e130c2238f43c6863d1d6236bc591880f177a11a41978c3718b21d444db8db715ca2f5c1768c13161a2dd2759ca9d13fe316c20687c3020638d41638ca11a913ad675a8937081a1f0c0818e351d660b1a75acc5b13fe2a741d08bb115462bb471b82c71bee3ad275fcbab161a0cbc62c8c129d7b28ac2ab8b23101e3aee7108c3916e939f67058e7c9d732bb47184eb79952314c07d8c349d6b3284718869b1a913ace6508d489d632bbc6844eaf977a11a46e8832e9d5b2ec45f18e0917053aae2758d6c9d53352434d8ea795da38c2752c1751c613a8e4fa8e589ae32e0c6b88bef1d4227fc6104ea19c162eda74fcd49107238d274ecc011ae637fc74c8e8916f93a6e464812515da38bc0468e309d3330046b98dff001a2df2749ce0b1d253a5e5158b2513b93a5662d8e09128e2a72749caa11d1a36ba748c92712563a3e4768e149d1b251c6104cdb9956336c6548e8b9ae62f92744c93f15aa362a743cdfd17d13a1661f8dfa9d072ec45f14e819ae639e273fc011157e18e46e08aff13fe2dd47358e749cd326ac4d38e691bfd34164d389a91a0e190c6824e7d9b5e2a844ff8c209cf7254c62d894d13fe382454e4e79839a30f42948e7797e2399a73acaff1a3139ce5488daa9ce3253454e8e7112a638045db8a91180a30842948bf09cdf2fbc6028e6e937b27dc4fc8b74938327044de8c6998d231145318b7a93ab313c6238bef12a625345c18e659cca30825c2cb8513aa177c2fa813a93ab27444ea8a8a9ce3330c6014e6f8a52311a736c42508d235445608b749cd7228c7244e698282262440a4e6792a625346784e659c1627fc5db4b7383de2dca731ce6312aa254c4a68e0b1842282450389ff19a22edc5df4e6392aa25345c18a9d1cc3280c5008bbf19a133de5b28cf6972f256c5948b9696e723b402a8b72958728c45a18ac298f314d459f899f18f231743a94c7794622d1c63b4bcb94ae2f2a6b6c05508aa1fcc45f836d1ad929f602a84550fe6177c01e8a7c995b2d0c58f8cac98ff28c45918c7e982f2be41ae8508988311c45a88c40938b271408e8899182d34fe4ad84b9051634fa72fc34f07b6028a72ec9c50e0e10bc60b4ae38e0e18945714d4f8e0e113c6a74e5b8e0e1ac40514e5992b61c1c3d98d3e9caf)))) (q (q (ReplayFast.packedGroup 6 0x313c58d8c1918763b0c55e89ad1d8e1bb42aa8aaa9d8f292c61f8a711492302458d8ec3157a32445f78ecf189e3b1c7678c4f16363b0c55e89a1183230ec32f895b1dfe3bf45d24ec7983230ec46486271d9e27547844ec3940a3b3c4e18a85195235cc0e68529149630fc6488b1b12b63bfc6278a7114923b0c6048ec716ae20c426e8ba51d0227c46124ec7949630fc5388a491d9e313c58d8c91140a270c5428ca91ae607342948ec318122fbc60c8c3b12b63bfc7638ba51e5633c45c78ed29e57306461d86271d9e3cac7844ec792763b1a761cc1918762fbc7678ec316ae3ba479e8f089dd327fc5488b8317de308460c8c3b1d9e256c77f8ee917493b0e767895b1dfe3b0c4ff8a9117063ba46104ec3974a3c4c7614efd82b624ec57d4d1d8e463472555c9a111921e4c71a81651555275651689a113fe256c7678a91170626e45f189d5184232a477e87c31daa35cc71681b301c21d840e68ae115ca2bb46348529178e304415d82310e8e39d4682cc39175533d677e8c209da7219c2f189f513fe28147678a91170630847698cf51a0d2e3e5028ecf16c2111c5c78b031c553b4e5488e0b1b62256c5028ecf1da6037443b8e2a99e328147678aff171e21dc71585e3146a27fc4ad85db06fa3004772886719e2219c5028ecf15fe2e3c43b8e2b07362f4c5b085e3146a296c4fa8c2504ae3a046b28281056a341c5c884cb15620b744aa4cf199e238045f78c470a5207346b98ca9150a34145af8ce0971f27d478c8b8e92ab176c1be8c01155e2ffc73c8eb299eb0a046128e809e5727c45178cc313fe256c5028ecf0bb60df46008ee5024a23244338f2b0d8e0fd45028ecf0bb60df4600851107de3a044aa8cf49e5730947408cf50a5207346b98ca913aa2a1479589a912a6269c6828aa9153e38045af891b083631d45c689c11e722ffa67aca2f19ea311c5f74cf591922bfc4c989ff15222e0c4dc8be31842311c3e18097050238b467a8ae115ca2bb45a08bc7182208c43a38eba9d873b3c50289f10d863094740899313fe3b9454888c90d8e3b0c36383f51d9e28144f886c3184a3a042ed837d18023c7c4aa8f3c9d87255c5f78efd1d8638042948db1039a2bbc6b98e2d1952059441c8a85135226ac64d495795222e0c7058c2119da36c24aac529039a35cc5ff8ca9150a26a44aa8957135639a45ee84ab03dd3cf64648c4713e2264c4ff8a91170626e45f18bef18421f0c7168ae515da2f1c79e8c109863234c6184f4395fe0aec5cb4f4194e2292c5248c3f18113cfe3068d549e7b08c463f4f3b93ea28ec51b8a2f14b61f843558bfd1aca095c5e98b3107362712776cabf1ce93ce6548887f09963ce46d84c99945e296c2f18c9917361aac1478eec9e7333245be4f379a7e10c2670c9f11522274c26580dd17fe33846d84f358e2e33ea59cca2d0b6e10f46aa8d35176b2e4422c4d2f9a5e2ed45fb4f339e6610c422c8d3d1a6a2ce421e8d869e672f8c5c88bf91aa632b43a38f159e2a2f1a780c9411e013b867708ba49e632b045544f2f97fa31ea796ccf314fd33de3618a35167e16dc67b4f2b93261d1c5fa8f2995da3c9e753808d1c59338616e8ce09e4b1e4c0928bdb046e3902791ca4b149230fc5f04f219606032c5cb4f1f8d8628d439182dd18e9309651a8c25010e05645c88d549e3b38b441c8d489e3724ec1168afa9a9f27d436b8d4f1e3337a47254f17903a22045e94f15999a3042789c6d713ea296c6a782450d5634fc5fe8b1918f627145e94f11932a3c3e0818d489863134c3918c309e1b2d5c5474f0b8dda2af458d4e8b9d0231247454f09952230647738c3b195223246b981cd0a52311c7618bef19da382c6d84e818bb60df45578c5318923a02612ca391476021c6124f0793262bbc71b4c9993e628ec51b85e319313c165658eb103f630ec60c8b1a9e072e94081865f19293c0656986b31b1932262758c889db32cd407b8df11a193bf65028efc93ab2a447338ea1140a2a12627caaf1522313c63589d5039a35cc6548a85140a3b62778cee71de2311a77fcee5121635bc7028e0b140a27fc5f78e011dfb254c7794efb959a3be649f8a209def39fc5f74bad9ac22eb45cf4ef594163bce5428c471de332a42948d7303993bbe5b084c31b1a2b4c66b4ec59ade311c7624eed97fa3592775c9b9147228dc68e8d1711a62d9c7754edd9192267c49c8edd1c6d324658d8ecf1dce32a46484eeb98222bb47194ee98cbe267c49d81031a913b9e4e18c1d15093b966618c029dc72a146544c258b022d52618ca39146e30c469049838ca22aaa64acc9513063092770c93915f53b7e56589411b193b7656e8d8c9db738dc4cc8c47182139de5488ed717053b6676c8a0b1cee2a1276cca911706311c5f78ed79842251c7504c939216381c6d88ecb928e380255cc9411162363276ac9930f8638d2768cb7b16f13b4e5578a911cce382c6788db11da62d7c06e887f1da22c6c5578c191876232476a8c19187623240928ab906fa30044dc8a39147a28dc6b98bff16fa2fdc3e98c1f1d9610fc2f98d1716ce324c6088ced1cfd3b2e6b98c1918761e4c6008a39146e318c690845d07de0e1c5b38ecb1bfd3b560e68ced18d53b4e7228e8518322a1461d8ca9119235cc0e68ced18d53b467678e67155e2a146548d73039a) (q (ReplayFast.packedGroup 6 0x38bc1098cdb15662a640928c3b183231146e888f71bf9255e4ff8edf1c922f8a5d4ce091b5d2a6e55985391bfa291c6044a9995662dc457689911a5e30ec7198a991c722d9c4c7863314fe2af2697cab3183231146e888f71bf9311655982a91bf92a664c88ea7168a37f4799c2a91ba13c1651685b70cee354431c8c5908d22d2c1ae8bd7163e0bdc7708e6c995b33345eb49c987862a4a571cae31b5136664d889b71b31383e4e48e0e92cf0ca4564858f18653b7e7048a9c9dbb2c8c76e4c318c8638ba4e2c677145a2c8c6634c7b9d222efa5f3c677196e2b046a84cc5987a2a5a5cbcc3d194a2e145c18bb117c638225c2ce91170937b65dd8e7a99d3176c1be8c01191a37fc6548be5150a39ec5f18c3d1761392661e8bb093133b3c77f8ba515222e0c4c48ec3081a313a4c4cc2119222fba556c2a115593906092865f132a3c9472089890d362ab2538ca71149629247244e89801a3a225b2c6d713ea2bfc72587f70e462d946748dec96cb2d943918aff172d357638b8aac9a9f0ae46c64e3586522a02743ca71149629247434e3992f604946ca81c51c613b865868c129e171d1c70e4b3994e2292c5248e86930b2fe462b4eef85ba1c8c63183e31722021c6a94ba396fa35ca51ecaf3133a0f0c7194e0595e638c2775c99d011e38ca790cf211c553b9657a869f1c653bfe6b78eff1dca382c4a68ef517dd3b2e56884ab1b232b246c84d179cb21902745c5db06fa3a2a6f6ca39149628dc5248c1f1bda345c63182b11a993b967728d6f1d963bfa761cecf14e226e45f18a91149629246278ec31dd6264c5578b1b192230fc60c8ee717de30ec6548e0b1cee23246b981cd0a52381451685b713e628f47678eeb155e38144f98ec319222fbc73b85b7145a2c6c60c8c3b04d62a4475086271dce30744df89bb136e26d44d88c4f15f228ec51b82cb174635545bc891b16f62e645478b6109863bbc715898512ca36646818af116be2ce46344a3d981228f45b88c991e15381658d8c191876232432f8ec319222fbc73b8a911d42189c7678c1d1c0a292c61f89bf13763bac5578c4f14e228e451d8a49174a3b845ab8e391d9e313c5488ec319222fbc7508b1b183230ec32f8c1d1c0a3b845ab8ba512723b9c73b8eeb155e28ec51b8e351dde2dc45478d4f17322af432c8089198a357271ccc09151218443ab889318d22af44aa8e8106aa296c2c0855117ce38e251ecf071c6e36c45708ae515da2f1c51e8c1096730a4c59c4e3592723b3c62789930cbe232471a88391a91353e7678eeb155e296c5178b57127225345058a85195235cc0e685291dea313c4c989b917c628ec51b88c91a9e2a3c12285cf0d562e646eb8bfd0cb231ec6b28d5d1a161b8c3dc8581142a27147408b13161e0a846098955178e30c460b4a3d84623b763a38c86955f176c1be8c011bfe2f945574eeb9d863b3c6278a711522292c52489bb137e2c6c6488c3f183a30647738bef0c4e30ec6548e0b1d4239dc4648d731e02073471585291dd62c6c60c8c3b0cbe3b0c6488bef1cee2a447508e0b1d9e30747028c4f1dba3b3c58d8ee7195235cc0e68529183a306461d8a911d8632445f78ea11e0238ac46489bf137639dc7058c4f13722f8c51e8a3713263b7c5b08967195a2a445af81df1e0a36c2656cbf708622fe46568ecf1dce32a46b981cd0a52306461d8b711e662dc460c8c3b0c4e3b3c51e8a370d8607dc0598abd12aa038454c8c4516f219345bd8bf7087a2e3432c8d369e6716dc516812503f62fbc7058a91147a28dc7998db115de31cc5af8d2e995b3c1c71b8db115ca2c046568bc69dbf264c4a088c913722f8c5488a3d146e3b7c6c68db115ae2b740ef8c171c5a2f1c5a58cad0e8205444138b8d17ee1eac68585b715353b767708ba516ae267c11680ef12aa3b747404eeb98122ae456b8add159636c44dc8be313262a2460b8c69178e2c9c66481170e8210c45f9cbf91a652a6e21e8d4a997732ec53f4c3197de382c54889b915c22bb45778c11186236c2662c1091d01293e3a38a35149e331454d8e20986328cc6184edd94163b3c7808e2b024a2a441b8810918de2d8476e8edf16e236c469a8bf31dd53c265778e2c9de7282c7794bcf8d662b4c65c4ef39cce3bca797ca35059627cc51d8a370b6e2e8c6aa8639033a3cbc6854ec5910220747684d1d947228dc68e4b87970e3882799ca0b137228f451b8b0103be3cca702cee512163814762894d179d3b865d2899f1dc1353e51f8a851ddd2a6e3dc84c91aca32ec6a94cc5945e2f345ce82b50022331454d8d649d873b3c6278a7115222e0c5258a49140a27fc7618aaf13ea353c4dd89bf1636324461f8c191e122fbc3138c3b184223243e18ed517522dc40708c0918d21b5c4ab8b571e85255e76788c91a9e256c77f89ff15222e0c5f78c2112ae27547814d4f9d9e281455789f512b63bfc4ff8a7115222e0c5258a491636324461f8c19157a3c245f7862718762bfc61088c91a9e3b546048b711b7e326479d8ba49b7f2d5c7678aaf147628dc64c8a2f14b62e943f088930d563a045fe8dbe9e77197c7678a05155e0bf4267841b18d23cec1788e810e2e3252557c5db06fa30045578dff191a39e47714ec39d862dc476789ff189e2a445c18b1b192230645f78c3b1842232476a4ec39d9e) (ReplayFast.packedGroup 6 0x262c65c89cd15553a4661d8c189be7195c6dd8ddf1c252b7e4d889b715bd36ee56589470c0201446dd8df31df93cee61e8f3a990f38841588e1a9e773cec4ff8a9d1c1239245f14f3b994a33145e08b7f12ce31ec6688f3b17b22dfc5e08ca512ce31ec54586fb145a33445668ce91d06321c5bf8bc1194a259c63d8a8b0df633446748e831bda2f9474885311d662b347418ded150a2c2c4c98aef145a27d43d88ced0f862db408d82c71c521b946de8df712e225d466b8ea71c662c0c43b8237083e185c72c8ce512363cfc6294b0b98b62ec45f14e918df628b45668ce913ea2ca45f28ded150a354448d8e9119d227d451686fb1aa200446148acd17ca37b422e8b0b18b62ec45f14e919d663a445838a5f1452122c5d88be318b62db473686e5162236e2736c9f5145a1bec6a8863918b239b45b68b0d0dca36e2748cded1d661bec5168acd19d227d45428e911622289443b8cd70dca2db462d8bb117c53a466f68eb319d227d451686fb1aa22b34748855b1a2218e400889931bda1ec43e18e2916821e1c62f8de507823362688cc5b17622f8a748cce913ea28b437d8d5100222b346f68e911a220d345a5899315de2a143d88ced1c52046c163872d168225c44ba87871b7a37dc6f98de519b23a9c7198d09169e227c11b841f13a9344662d8bb117c5321e4ab8557041e264c4fa8c87163a2f5c1ae8d1118b62ec45f14f3b970a3cec5ec4efd9a1235644368944955700647084ec795e638cc3de8c7c9dc72ba42548d589e7724dc63c8c5b17622f8a63cc1030f8631e26dfc9f5160621dc72c495992b23362688c7b1095238a24acc45d0e1e2a946f280109b73289443b8cd696db2bbc6768b6d18f927566728c529c532bbc7148e2c9617264c57787b119da0b1c3968df71be638cc6ac8d0916ce1e1c5af8d1b0e1e3362748c9f5145a1bec6a8863912362ca474889f5145a1bec6a8863918b22b345858e6d18b62ec45f14e919452297c5308bed0df628b462f8dd511ee05f429d4e6d95de1ec46768f030e5a2f5c6f982f718262d046ac4cc5998a34bc6ca8e6d187a33a45ec8ca517822dfc741896713ea2e1463d8a2d151619dc37d89c51aa2255c0088abf1d062bb465289671d2237b44c989d5163e2f5c1ae8849199a1fd46598db912b21cb47098969136e34424eacaff16ea2d042f78bd706ba212466687f51b7226cc5434f0395da26446668cb1182d3d0e60c85391811365661e8a99953236ba736ccc51a5e33147364e9f8742232432f8939129626546ca8e9e988b276c6994d8f95a22b644d28db31972328c65a89cd1c7934be4a38c3d1c1d24be07d8227125d366e2f78d549cdb39b461e8bd9194a2f045bf8d9b11da24dc6978a2b12ae3aa42068c5b17622f8a697ce8315fe23b449b8ded1d6604e44ca8d2f081a316c5d88be29a5f3aa469789570cae2c8c2ab8ddf1d6e384c61b8bd70ea217bc5ba4d2f91da24dc7888c5b17622f8a6cdca8b12ce31ea72dcadb1cb5393e07d82271ba13a0e7418ede9cdb39b461e8be519d237b45428bd9187a393c47689371d5210347074e4f92ae203c2ab8a2b175630dc515855717ca2f045bf8d7b13ea203c5d58c2f15fe23b449b8e4f16c221dc66b8ad506522b242c78c329cdb30f45e08ca516fe2a2c63d896797062a667418e089753203c2ab8baa9d6f203c5d54e0f9776316a4abcbb1154533166628c3d12ae383c5d88be31d6e2ea2707c9ff1dbe39245f14f0591da35b24e5cb0103be3462651c3291b692ab638b8aac9d6f30f449c894917ca37b45428ce917b20e8475b8bd9074224e44a48995187a32945e08ca3132a3ab45ec8c3d17622f8c6528bc1139631ec7048b8293972ec455183a1132a2dfc6688a8b1396384c75f8bd69d6f3acc4ca8c3d194a2f046518bb1154628ac4698be3132a32945e08b7f1c122e0c63d8a8b08d20ecc2ab8eaf05523adc782871717ae352462e8e1299473aa44768d6d09d605d46a48ca31d4d3aa64ca8ea9107202346a48eb9194732cc0284eab89d635226cac9391292265432f8d951d563522709cae5182d272e5688939132a0b1c22b8ca1159236cc65c8afb0652272c3ab8e3c9b2b2b4456c8939134a265432f8d8d1b16352457d89cb06521c243ab82f51c7a365470983449aab0bdc6094ea9926e2bb44ca8e2d058e37dc6508ea89e0b234c5158bab186e1d441978c590c822c8c1768c13161e2c346988dab110e039452f8e0c9a0b203c51584690aae34146324d359a6a0acc69b4957987a2e5c4ab8bb117c62ea461e8bb117c633a44f985b7145a2f946f68a8519b632945e08b7f1e0a30f45d88be3134a33a44f985b7145a2f946f68a8505963554651891b00222f644bd899115da2afc54188ed196e2b4449e872303be3acc66b8329159236d46fa82c702423a9c71981c5011a0f0c6cb8e0f1c5d3c167048b8318f633445458ad1127a11a433b8be7138a35445518639033a2ff45ec8f0515323c1451685b70cee35440088abf176227145518469127a2b446f68a8512ce0b1c6fb8ac9199a0ca45eb8cd7163e2c04736496795da264449e8ad115b226946f68a851c5a258c4b38cd7136226dc5808d9b16ea37dc58f8cac95333acc563845d153223246ef8d2f04260ae46c74d2f987627cc51685b71aa234bc31c4a9995da264449e89a51c5a))) (q (ReplayFast.packedGroup 6 0x2c5e662893f18b631e45ec4a7989562b226a0cd3b1a8214fc6164c1b932a2bec6a483210d36365c6598e309d5330f44b34ce9938630745428ca91ae633a461e8bb117c638244e18c1d150a32a46b98b7f17822e0c63d8a8b19a230f47548bd91d2227fc5d88be31dbe2b4456c89a518362b6474889a515a22bb46cc4c1b95463afc5eb8ae51b313aa674889ff138630745428ca91ae630f45d88be31dbe2dfc5e08b8318f633445688ad9134a36bc5ec8aef1b3133a64e18c1d150a32a46b98ce9145a3a446978ea9024a17944648c3d12ce32945d88e8317c639cc4f88c5b0df619dc4e28d5112ae00444c88abf17b21f0c5768e2d12d2306c58f8bd7109226cc5434d4b88d228b402983b3164627142ab8ba7142e0cbc5f68d4b14f214ea65dccbb1aa5306e57f8b750bde33345eb4ea99192270c60e8a85195235cc6ca8c3d17622f8c62d8ced17b133a674889c3183a2a146548d73187a259c6528ce91709291649d822d178533a64e18c1d150a32a46b98c3d17622f8c62d8b7f1782259c63d8cd10cbe3c3c2068bd897d72c7c5f54b8b97fa2e2a658cd4912ee38b25f5c5ef16e9372648d8b8d0c7237246a08beb1a75254e3138c18998b33144a985db06fa30046588b8117c630142948c4719d22c8c58f8c11178e29140928ccc948b35cc6548d75195533a66588a0f141a33146b98ca90bb60df46008c050a523c7463d8a8b188e2e045f189531e7633a452289f31d5204946358c1b13261bec33b89f3145a33347538bc7168a17bc6a886391236004462c8dd1157e2dd458b8b15161a366c6a2848b14aa28a452f8de6983727146084ea9995235d46554a459962283c5068cc51ae632a45028a0b0bb60df46008c050a523c7463d8a8b188e2fbc73189251702291451f89531e7633a45c2893718d6309c7548c1b18222a3c515880f0aae3b245d54c1b995235d46554c5584260a2475a4c27881a0e8475a4a8f8cbe24dc4ca8f0f15f630845ab8a9d151e2b445a68d8a9aeb299c53289bb137e309c6ba4aad932a2ab26bacd7518aa306c6924b3d948a290459e8717189203ec6ed81591ab5254e6628d731952398c2ed837d1802254c6588c05140a282c7584bb79c0221f45db4dc59a1221b46ac4eb18a522fc47494bfb99563b9c54d4cb1998a35cc65489c3150930c61ae8c31182d3c0e781864313220d746668cb11c5d256661b87511a6134e66168d38977f27d436b8e4d95fe3bb47264e638bb60df46008e63150a28345078cd118f63c74602852898f731ec4968bbe9cc7398c5f78c47180a14a24a9c5db06fa30046028cc51ae632a479d895312b221f463549598bb633a46628d7319523cec4ac8953129a2a145fd837d134a30046028acd15b231ac5778eb11b6e1a7278ecb831e3a25344a38c47150a2fbc5058c209b2326447724bfb941e2834492894706fa30046028529188e2fbc5058c21170631ec5458a451486290451f8bfb0dca21fc6c8887d18d536465668c6b1b2237146d9869c92a7176c1be8c01180a14a46628d7319523cec635895315de2be45668ad9140a282c54e8c4717de30846768db708ad254e4e18a849e3b3c745428953188e34ae5f78e649e3b28145f88ea09ce7280c5008c7b151534965238be897f72d7c37d89f3145a35cc654837d18022ffc298845d154a2fec31c891b00221d7460a8b991852337c27a870f14be349468d8a511ce525662ed837d180230142948acd124a248c6628d7319523cec6748959129a251c49e8c47150a2fbc5058a0d141e28fc5208a43148a30845c18b8518f6168c4ca8a8b18d62bbc6f98f1d1a9234246ac88390e2e2d7c5a0886d1e12312466f82c7113e34ac6508de900f532864ca8ca115922bec5a68f0c92b3176c1be8c01180a14a46628d7319523cec6358959124a28145058a9d188e2fbc7508c21170a24dc63c495993862a1278ec9931076157c6ef8ca11e3939967328b829e7737b45428bbb1701351e2dc8d469d5b265449b8103098e3522787c995126e3c3a6dbc9b1136e36da662ccc51d5a3cea6e2c92310fa2bbc56589471d62356443686e510fe25146d98664970f27cc22e85f3170e2a926e3cae9064a3562756cce9187a2ec45f18e091706252c5e08c7b1d5a2e146978b7f15160ecc668893d15b22b2c4d2894d17ca371c5ec8aef10fa264c6e28993041e155c4f98a2d08ba2a940088b9d174e2c745eb835d1c522d0448b89589b8b3acc6e2887f1d6220ec34e8ddf19722aec71680a51c2232d26e2c99310fa2bbc6c88bd706ca083c2ab8b0513e628b41d9893d12462b2c4a38bd705da2c745d38641065e2e7462c8dc51ba200446aa8d4314aa2a94584860d1ce6390c52f8b5d145225f46c7869d0cca25146ac4dc7987a2ec45f18e091706252c5e08c7b1d5a2e146978b7f15160ecc668893d159625346748aa313222bcc5ec887d1e062f5c1b282f71b8e3acc71e8ca31b6621fc758883b1bba377c7934cb581ea32d26c8cacb132621f45778ad9134a384c56f872c9c7b264409084571e4d36ce49e8db3197226ec71e4dc793e628b422e8531154a18e448d8dc71e66393c5cc8b531b22297c6d54d91927a1f8427a8b4d16c23642799c8f71e653ab67568aef17b13ab65bf8cd1132a168c49e8ad912462b2c4d28bd91d5a37cc6a48afb10721c2478482c708ae) (q (ReplayFast.packedGroup 6 0x39ec5188925129a176c1be8c01180a14a478e8a0d1baa2c8c79d8bb5174e30dc3a8832f1b9e31643208d9d138a289c61785570df639c46238bef17022f8c50286771b66232463589931486391c62a8e13178e2fac6bc8b01165d391e4a68cab19d22a6a571c30715c535e62f78beb18ca35e458c8b0d1a8a391c52a8e0d1b55290e49285db06fa300460285291e3a2834518867716462e9c61b87511e7630f462b8e9c976b30ac6624e71964628c433b85db06fa30045428e7113e2331a6f3c903107e36aa73dcdd5124a25342ed837d180230142948f1d141a35dc33b8f3b187a32ac662893f1b6602dc0928ce91cf63754492894d0bb60df46008c050a523c745068d771e7632ac6d98ce9145a1bec6f38e71150a28fc5208b81176a311c5f78c11148631ac62a8a9a9cf72ffc2558e7b1ce22a1451f8a4117022f8c6238c111322288456b8add15a233347188f1b178e2d142f78beb0ea2209c5fc8c8b08b228b437d8f291c5237446358b57169e3a6c1448c7116e22a6c5af8d369cf712ac33b8d73195614a449f83f5024a176c1be8c01140a27c457f8a851cf6311c5f18c1114422b546668b7d178e2fac0a88dbf1cb239a406583b91535290e4a685db06fa30046028f3b1b663ca64c888c9024a3ca46354de78cee14a40928a0513e22bfc5428d511cf600446238be3157e30445f58ccd178d3c6e54e8bf1184135de2ed837d18023014294894d1e3a24945c289951e7630f4662893f1b660fd432f8c2b1aee331461585db06fa30046028529129a3c744928b851baa283479d8c3d1b6604e478d8b231456155c5d58c370ea2315c74e4f1b985635cc49f81250cbe176c1be8c011e3624fc092865f0bb60df45028aff150a39ec6238be3182233346ae8bc71bce312278dce71150a2e045f18c47182233346ae8e9d178e31245808de69aef2ffc11684ab148a39a46c58a8515a2281454e8c4717de30826f3cb1f0bde0bdc6f34dd5929a37542ed837d1802253479d8db3140a30142948c4717de3a4c4648d770bb60df46008c050a52311c5c08db3198a24fc4a68f3b187a249478e8a0d1e36281451f8a4317c62fbc7498efb17fe30ac6848c11145a14c456688c918d62bbc4c98ced182e30845e38a9d167a2ae45ce801119422fea6eac9c315092f961548d20994302cc7144983935a265c4c14bf7971a155c37d8a2d0a6237447998dab1676007c4378e0d17ee289c3788aa49a131bec2988acd0a52311c5f788c9024a07ec1be899115e638146c58e9d168a2d346848d7798d621f46768eb49a1335646848dc516822d7c66f8bf70e1e2e346bb4f1b9e7630f46b985db06fa300460285291e3a249432f8b851e36328450289c31509328654e8c4717de3a4c7568c20929b32a46b98cc5187a34bc7418b7f17823aa463d8a8b129a3654650867713e22f9451686fb138a35446ea89569c1f1f0c7074ca1995235cc6978ea9124a2e1461e8e83129a36546f68b7f178231ec5458cc51b66197c4ca8bd919423acc5228c5b17622f8a650c8c9024a197c4ca8aff1942265449f8ea7199a35745a28bd71c42314a650c9571d7a17bc5eb8e13081a2eec62d4d75845a2bea54ccadd1c59393e09c8a2b1c9e0cbc75b4f35932a03bc79a494d995235cc61e8db3119225345ec4db39b662a646ba8ca91ae634ba6d9ce63195235cc5bf8bc1162e283e63d8cd095332a646b98ca91aeb32ac4e18d7515092ed633b8723016634b45da8e28941b176c1be8c011ce639c45428a0d141e3ac663d8a8a9b0300445c88b9d179205ac6c04a79959a24fc53c4df395de26647184a9995322dfc5e08b1718f62a2c6f98a2d187a3a0c5f28ded150a33144f886770df635444e28dd512ad33064f889c49bab2bfc31c891b0022396455f8beb17ae33340908a8f19ae01c46ea4df39be63652714c6fb1aa52cf60af8b1d190d37ce61e8acd15b22f6457c8aef129a36dc22b494d99da2eec62d4d5b959a2b646db845695332a646ad894d1ae632a45428d7519b5356e6978a989a4b2b4456c8d249e37252c65485db06fa300460285291e3a2e144ca8c4717de2b44662894112b6253474985a31e3633144a589471952176c1be8c01180a14a478e8b85188e2fbc4ad8e93132a168c4a68a85141e283463d8a8b18b6356c60885571e762b44491894108e231ac5778df315f635245ab8839167a2d047144f1b9d6612ac78d8df500a136ee09c872318c9356e4ca8ad115b225044d285a315e6356c57989230cae36ec6ee8ccc9ab7352434d87091c62306e60d8db502412a664e18a991ae632a46558d751509388658f85ef1bcd3bf67098efc95332dfc5e08b1718f6334454c8c3d17ca24945c28a8b198a2f646f68a8518ba255c591880f0aae28ac7108c370ea23b247598d5b095624fc32b88eb1bbe36d456e8b151981356e6cd8c5b17622f8a6edc1bf1c5931061f18d1b1882360600f8d80949b20c467d4c67986e319c4ee801f1499349657c8db711d52ebe5158e209e6f27d457f88771e6e2eba764cec91b36316c5d88be29d9323ac5478c5719ad2a3e49f800d15aa36d262ecc5d18b62ec45f14de78272393c4138b749abb26540778d5c9b3710347874b15932a1f0c2068e2c98bb2bb44ca87c3081a38b462e8f0e962f30f44b34a99987a2a644928ea9170a2c5c5f18c3d1761) (ReplayFast.packedGroup 6 0x3a445468c1a924b23b47398e83180a31aa737c94b12a239bc7324dfb976230146354e039c0637ec58bca47187d299e5808da8928325045688a209427284c6324bb78f622eda5d6cb1d17592a9e5728aa6993b2b9c3b98e309963267c2068cb09837306c64e8a6713862a1264ecc1b193a32a46b98b7f17822c5c4ae892519a231ec61e88ed194a35c44a48a971ad924966548d7316fe2f0460d8ea918f62a2c58b8925141a2e1461e8ded198a33a46b48bd91326352c4a68bbb1d962bb433b846919b628b46c98dbb15353b2e61a8ecb1be935a66548d7316fe2f047548c7b15162c5c4928a0d170a109461e8ded19b633144ae89ff19d22e5c5668bd913262bbc5d88be31c123b7c6b48eb30a6225644a68a311b26155c6c08e48977727fc5dd8ede9c932a6c0598d5292b3264c4ac4a0d932a32a46b98b7f17823aa463d8a8b187a37b4662893f162e28342348bd915f2392456883a11762349479a8eb91aea314c4a68e4f1d6539266548d73162e27fc76f8e4917c528366548d73162e27fc5068edf1c922f8a4a6cbb115452e5e5cb8dae962f32a46b98b171a5e30f47418b7f17823aa463d8a8b124a25345c289c712ae2f644e28d9515de2c5c61e8d2f1d062dfc5e08ea918f62a2c5ec8af915b233046ca8acd196636dc22b49c593e22712659cc3d17b233b45dd8c5a938f32a46b98b171d5224944a68b85145a2dfc5e08c7b15161bec6978c3d1d0627c46628ce9138e32cc6548d73162e30f45798bd915f2356c6768c5b17622f8a659cd9515fe377c6a88011157e2fac5eb8bd915ce3a0c6f68cdb199a04846598a8f0e5a335c0658c30938f26446b98b7f1782306c58b8ea918f62a2c662893f138e19dc2988d95186a2b3453c8af3095636d42af82c702960484702808d17b233b47178f03139130c64c98c311535377e4f8867714493b8e2548ee31c1f25b465749c9895624fc6da81211dca38cc4dd89c8929b32a46b98b17187a33144a68c35132a2f647078ddf081a316c5d88be29bbf12ac49f8d750cae23ac6ef8a991b6925366548d7316fe2f0458b8ea918f62a2c61e8cc5129a365409c8ec9162e32a46b98c3d18ba2f62764c95714562c8c6338bd90ea23b224a6cc3d129a2c5c662893f18f22f624a6cc5b17622f8a60dcc1b129a35cc7318ca8929b25345038a091836334463d8c3d12cd306e4a68c1b1ae632a450589c315093c0e5798acd124604f47818dc51ab238b44a2808d1bba200a6b4c9231b5e35a45778efc9d9724fc10988b11d9537766ee8df29837306c4c98bd89837306c662894d187a2b1c5d88be31c122b445048a071d5231ec5458f3b195224fc6748edd04d63abc5ec8c17186a12ac77d8daf08d23af45808cd70d6630ca757cedd187a2b1c5d88aa317b22b6456889a515da366260bc20f0aae2d1c4648a2d084a37b466d8c171b5e3afc6828eaf17ae1c8c1548ae518622ada60bc20f0aae2324516842515de21f46c68f01182e2d8466b8bd706ca2cf4320832f173a37440088bf69b7702cc6dd8ac11c513b7660d8a2d198a30ac4a68c3d158e2ec45f18e091412281c7548c7b1516109479d8ca91bda336c4ff8a0b19d230ec76e8a2d084a30f46f68cdb198a2f6457689591b5e11a433b8d931bea3acc56f8e290c7200447998abf1b7637f45594edd9546155c1078bd91dba2b44654893f12462574577887d1b262ef41078557145a10946f68cdb15be38a431c801117222e7422c8ba717922cf45888b1302d62f5c55b8c1708ae2f3c65c8cd716c237241b8841d1a5a28546e84bbd9dfa30d276ecdaf08d23b7475e8ebf1a0a3abc5de8a2716322c045eb8b5f169e19041978bcd173a335c572835d1b3a00440068d931c522d5c56f8c35165e2ad42a785b51cae342a55acda3156a362472e8b711c5e0b1c6fc8f4318ae33f277eca790a46157c1638efc9beb2bb456889a5127e2b642558db51bea048422b85411b2238cc71883c3038a02346cb8e2f135e26fc5494adf81662a6a6c9cad1134a24fc56c821311622b7c6c9495995da2b444d28ad910fa356c716808d1c0a36dc0904c87985a34f2563c94d187a27fc76f8bb117c52e5e5dd8e08983730f44a68a071412306c4a68b97132a30f479d8ded198a24fc56389a515a22ec4506846917b20e846928d5d1aea314c7598eb91c9e2a8a563c94d187a27fc76f8bb117c5306e5458c7b17062eec7044e4f8aae393a75cc93f132a3524384869b15b22bb460d8eb89a4b2b4449f88eb1a4a2a3c6da8ae115da335c2558aa316023acc563880f0aae28ac4ac8c86941b30f45d88be31c122b444d28995198a24fc56c89ff141a36bc5ec8aef1a4a352441c87091e120b1c22b898b1592035465c4a0d9c123b7c2d18dae929b253458bce63195235cc5bf8bc119a22c5c63d4f1d840a339262bcb671c1935d649f8d7497ef36844f2870f185a2fda709c9931c253cde6df815102723cdc5898c56929b176c1be8c01180a14a44a68f1d124a28344e88f3b1b6623246ea8d770cee39ec5828a31164639c451f8a4114ca2e045f18bb50df6155c5d389c50c820cbc5e68b9d186e30bc50b8a27144636745f68c591b8637346e7845900221d447148a05139602cc0fb86c3165e35e45e38e5b18d6389c4c9835d15ca14ec7178b6916e2291c5298d371ba20aec5714a059aee))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc4dd82cb03ee33e474589971c5619444c18bdb16e20c045b38c690c9a332467a8c4e92d73b3c5dd89551dde26b46488bef1b76382c58d8e910f261b1c77f8953137e26ec4e18d9315222e0c76189d913a630844b5896f1dea07dc74589970ca2260c6728f1d17b62dc4180880519b62d9c6348d6d0e9e24fc74489291c5633246d84ef59d862a445c18c9117de30844b4896d1cee3bd476789c3153632a46b981cd0a522c6c74885e513662a144dc8be3187e31fc5a28231142130fe6488bef1d9e33d46274a11950e2f1a5ddcc9117de3b3c5dd4eef950a28c46488bef1d9e2d5c2aa86930f8e39e44aa8e8b1dde33d46274b8997de2e225cdc9f313b2275c51d8a370fc22e6c12285b714212eee54285f31a3a2e2667a8c4e9a3b2a1451580b31a3a2e2455b4c09998a313a69aca85149629245a98d3516ed29ce4f98a729def2a447618d2b1b62381c70582131ded3c8e50a8c4e9d0f234c5a94ef593fe27c44c44d939b2632445f74f3193e22a145188b230e8e3cc473a4a85950a26244e18ecf1dea2fbc6278a15931227fc7618a911c163a846b783a1174934d615d8d35142a3192542cecf189e2a147438cc51e461b0c6044f239d0e33145388a851d0e26e47918c111d9e02cc4aa8bbb187e35a2791cf231ccd3a1e6488bee950b2a147678e87142628d45428ecf19862fd45488a3b146e2aa44ff8df513322bb451c8a3719222fbc6628d6b143a00446148d1d18c239145b38e91024a38fa6b5cd6b14e137d66488bef198a3a846048df515622e8431c8d0b110233dc7964df5933225546488bef198a2abc6fa8ce902ea3a9c0928e9116352aa655489f11cee32445f74aa9942628d45428ecf17ea292c5248aa9123600446f18cf31e3e2ce46488bee967333145384cf399e633145f78ef1167133ce6048c9117de39dc57f8f1719ee396467982831dda2f4a743ccf517de3bc458d4cf59522382c67a8db09813292c5248c089427284c7438e911d9e330c4bd8a8515da2be47618c6315223c946a68ea112be3662509cabd1635287650e8ab69ad734743918d6b14260f8a6a6ca9119ea382c6d88cc5198626645768d4d1496292476c8b65181135367198c3f824a3a4458d4c09987e3022733ce67153632a46b981cd0a52311a631cc9117dd3c965428ecf19862abc7928a2d150a2fd45488a39149628dc5248c9117de382c67a8ab71b6200446f18c2918c631842e88d4c9e4b3b644aa8693135a26647928e9116353bb651a8d7d04ae2ff46b04f2d946a2fd45258a4913e6296c5588f1f002206746f18bfd1e5933de59382bb146a2adc67b80111dda39da6bec9d913ae06745548d5313e216dc6be4ab79552354c4f88ab694272fe45094a859d9e313a55bc5b71ced3b665258a491db2292c5248bbb1896330a76ccc4b12a92fd64dc8bf519223042662cec3198a2a42664cb271db233225facecf17e933a66c98dbb03dd2fd65fa8ce9156e307416e89551876270c5428ca91ae607342948c471a9626447654d4b98760b744aa8d4b14962fa460e89c3150a32a46b981cd0a52311c5f78a911dce3a844f88ec31cca25bc4b58951129e30ec363812505ba255462789991d4e3d047898aaf184a08dc0ba8ded1d023c740f78cd91d120b947904be99bfa2fa255bcc19163532ae55b8caa9c5730747154c039806324a66ecc1d19b930266048caa942330745084d7b983a35ea6e9cc1d1ba538066018e0094d330745344d85983a36126c4cc1d1b11361e60e8d86993330746d64d7d983a35f266dcc1d19b1369e60e8da6993f307464f4e0799b6381a54dcc1d15093b2e5f78dbb1b2604947658a9b19322fbc7618a9102ea07bc4a08e650512313a54dcea7189d326664c8aae9b772a444a4894f1cc9364e548894b12a23992765c125177638cc5768c4e944324fc5104bbb96720f0c55e4d4b949604945f48dfd157a0f0c70a8aed189d35a657689991c653b9e61d897b1d8626944af8d9915da313a674cec315222dc458d8e91119233a44bd8ecf189e3b9c57c8aed133232a47178d7312da07342948c4717de39944af8d9899d326e46488c10998b084c1448e64941b084c7324eeb95ea3baa677c627187604947758a8d937626fc6344bf59d9e2fd267acec315223bce43e87b11cc934ae5488ec3027a01dc0688e7f1a552fd67618a91198625ec58d8e911dce32a46b981cd0a52311c5f78e0b1b622bcc5fa89ff1d4226944af8d9897eb311c5f78ec315222e0c61087b1189d330e6618a91170626e46088bf51de633d473b4bb798063b0c5db8a90983b307458d8a8c97bf2f7c07782a119dd2f7e5ef8bff045a37fa59dc5951c19298e59d8a62951b30745468c1a99a329f46684a978cf6353a533cb3b14cd35c65668d8a954b14c437d8d1b17122a925a9cb231c39294664b8bfe9997332c5288d0c9c2b26747194f07827a3c1a4c1c7c713052e166698b84925b2e0c6fd8be31c1134be6978c3d1d05249e5bf8bc1151631ec61e89669bdb30745ab81c10d263a046128abc9cf329c47018c1a97d332ac6288c1b14922fa266dc90b1807330c6014cab995632a46b98cdb1cf237b2495c92b124e23b44968e149b3f297c4fa8a031b3e2e6432281d70afe2d4a492cc01124a316c6fd8be2994b2dfc5e08a0e924b334c6008947124a334c5c28ead0cbe) (ReplayFast.packedGroup 6 0x31444c88a4717c130ee61d88c919d9311e5f18c3b024a311a78acc051c1214a45f18c47988e3c52503cb2101e2343a5eaca09140e2f5257eca09140e2bf24f6c9ed13d228a26d3c9231c122e0c54b4cd191da28245038cd09c2730ec4648e12939f27444e78e7518ca3b7c23489e31822369c3208bae9a2f27d436b8d1697bf2d5c5ef8b5509461e0c62f8b371b59392e36b89f51802301472c8e4b02a22f646b98b7d03be31145918c6b129930ee61d8b62942b30046b98bff16fa23145e54d63987a2ec250fcd0d14ea2dba6b0cd61143e358a791cc8b1d9f28b4648c6770df627c46a84de1964a378269ccda1171a34e258dcc6b172d306e57f8d2e950b37ec5514925950a2492737ca851cdd34be5428d2e924f2a144934e039c06306a77fce03183524b6542892c9bf72a146fd4de7950a379a754ca851d51319e5428c6698832a146204e23950a388a70cca851c31394e5428e5297ab2a145ea4c05950a301262fca8518bd2f865f08c1a95fb2a1457e4da5950a369261eca8518792f665428bd894c3298472e4c7f97622f8c5e84b3f8df637fc5ff8531167d289658180cb144933764fd8da8962f2d7c47e8b6f0546339a747cb83170a1bec6efcb831b5e377c5c24d1795fe345c75b4e8d90de38325f3ca2d13e62f9a59dcbe31c2e3a5252fca5f16662cea752cb831ce52d664c98b591d493b561448ed49bb32a145048a071bb12a9e5538bc699af3a5c5514c9f95a2084c55c49c39386327a60ccc1b1876306466b8be0980f2a144e18c47193e301a758cc111c122e0c7588e731dbd39867058db11b5e39845078e8c983b25244a78dfc980f301c2944a678c4e2d8a55eca851bf5312e6258c1a93df3b5c5c24bf1940e28045f88ed696ab18c40ac89ef16a93ac66088dd31c1228245038b831d612e1e5c38bfe9bfb39947398a9d1842385e5048a071d613ad64768e65141e39cc75a4e5b973e2f1a5acc12518762d8a622ca8515fe394c6228e7495b724dc5c24f0594662772785ce091b5d2a5e4768a0f1ce63a525b5cb27164a36bc6088e08983330ec5238c18941f28245038a0e96c7306c66b8b63183132f657a807918f935063e982731a81338e47b82a91bdd293e5918a4e96872d0c5678ce2998f083c5168cc6967f2cfc5b58cbc927324e454b4a31964628c47854ccf999e3c12728cadb1ca127f64fe8a8516b127ee4fd8e5a93df27bc70b4c5198a22af46fe4c1998a230646fe4991957a14e266bcc190a71337e66f8cd6954b28b45524e39932238e25d6ca2b175928964f88a2495872cfc5614a73945a29ca583cb0714cd377e57f8dde9b5b30746d64b8794622e1a5f3c42517cd351e04b8d46991f26546474bcb96a22f2a54bcad3152d381e1e18e149a9f2b4c6a74d5d9276357279ac93b1e6937865158de09d37266474d4aa793262a9a730ce611c0e24aa669ccd31d1d39ce6698e729dc33b846984ed79dae2e0a751caff07363a8a64fcc9f162e33724fccdd31dbe311c6084dd3928e311c6088c5a93d727ac5918a2b09922eac320832f186e1d446e98a8513d627e44f08da49ba72dd44fb8aff1ba526f64f58e7518ca27e46e94c8593d613245918c85065e30dc3a889bd190a30dc3a88641164627c457f8e7518fe16d472c49bd937a374a628cc511837306c542ca851dfe2af458d4a85950a32447678bef1e452a165428a1514562e24591874714e23b3c6488bef198a313a538ca710d86293c6be8881103a29a25c4cc911d9e2e22703cdb11292253c70389ff1c012e7e5158b1d173d285650a8c4d1c8a296c4eb8b2918562e6a4ebce45142a275c4ff8ef713ae27fc7228a5b189a28544f98a8514622cfc58289d916461d1c5588c77123606745cc8da314522ff411885b71e5e3b3411a8e5b1aca29bc71d8b0115860e346214ef79dee3cbc6558e851711275e7228c4d142a27cc54289d913ae274c7618b230e8e2ac463b8639002237046e98abf04622bfc7988e6b16e93b0e7228ec3152239dc6018cf517de34ac78b8f129a5732ac69582891c0236c2601cecf189d39de5488e7718062fbc5db8e7e9c8b3bfc55e8b1a989b285477f82cb0bc62af46488c4d1c8a2fbc6628c4e9957292c6554a15942a32445f74cab99563a147784a15942a3b3c6274eff99223b3c5f78f231dfe2a147678c9117de1d1c67a8c4e9dff2a1477f8a2b1d9e2abc6488bef147628dc4d68c09135a2a1477f8a2b1d9e2abc6488bef16d63b0c5488a4b149227fc5398ea1123600446458abf173a378c2858c4f042633d473c8b231a3a3c2c5d98d34981339dc6048e79059633ac5c98ab69a6b34d45bb8293193126b67678c9117de3c8a77fcecf1dfe32445f78a91135a3a2c4c48ba513fe24ec0ad8ea1134a32445f78dbb16363a4432f8ecf1dfe364c4ec89d31b9631b456c8d6c9d1732445f78ecf1d162c6c748826b19222fbc7678ec315222eec4aa896b13fe3a844af89631dde258471589bf13762c6c4a98a8514622ecc5bc8b7b087a32445f78ecf098631bc62781df19e938ae715885b186525867778ec319222fbc548896b13fe3a844b189611d9e2eec4aa8a8514622c6c74883f519f238ac6278cf516461d1c4e58ac1156d3a2e5388cc5189d3bbe7618c9117de2a444b589ff1d42258c4b08ecf1776255477789ad16363a443c983f512a6)) (q (ReplayFast.packedGroup 6 0x2f8c57f8a011406270c1be8c01180a14a460c892d15f236645728bc7173e19046d285ef1d7924fe49f89f917062bb470449f9927e2c9c6aa8d7313860df46008c1913f2385c507846915da3b7c65b8a7302a20bac4138bf913be2df46d08df1182a11646cd89fd1bfe2f9c6aa8d7313860df46008c1904d626d44d88adb17fe0ca45ad8a8116c202ec0b18e7919ce13c469385151a6d2f9e5f38e25170a24e47014aed980e270c1be8c0117c630445768dfa9c4b2c9c7128c9e94e727e46aa8b27196e277c4138c1502a22e346d0875119162fe470b846913860df46008b011d1a2ffc59a8a0f1c2e35546b989c306fa300460c865f1df237fc5398b85126e362c5568b4d189234ec69e859d185a361c44f8d2892e32cd41758df102a234345b78a1f05463264528ca6f1a713a3659a82eb1be2054456d8d0d16de287c64c8a6d14de3a3469c8abd8856312a56dc6190aca312a4efc827182a05445c68da117f2385c2348a0f1aaa35cc4e1837d1802306432f89df027219dc6978bff170a37fc49b8d8b155a2d341948c4916fa2cd45808d3b1a7a16746168d871a530abc3e48d28996f385c2348a0f1ae6270c1be8c0118323194699813916022ffc5be8329196e2b6c6c54d2f93860df46008c19027234ba4fcc93f13860df46008c050a523a544fc8be315da2af24bdc97b183236644c3898111da270c1be8c01024a197c7198d8b17862d9c5a68b57036a2942576c97b18322be45768d989c1f30642f289b7136625a47074977983217944db89b312ee25c46574ae795ce30642f289b71366212437c8cbe9d4334346418b3101e2361a49fcd5513860df46008c050a5224c449f8a2b1d42301c5f7832f19223b5c6828bd49923270c1be8d551ae628cc5be8c370c7e0cbc62c8641145624c45828b27183209ac4da89b1192218fc3a88931164e30645878b311666361462584df106a320c5b8829314ee380c54a8aa717c63b7c74a8dd9150532466488d0d16de287c7018b7119322cac53689ed13ee1c0c1518c4b19ce302c70649f78ea2306466e8aa713ee2f8c6bd8da51bb23b7a750ca3117522e7c7438bff1d422e1470b8e9517c62f1c55e8e9f980e2fbc6138e129d43301c5f78e0b1ade270c1be8c01180a14a460c8ed717e23a844b38a0918d62a2c74f8a7c981720dc5a68a809bb324e465b8b84954f270c1be8c01180a14a460c88c9154e37ea519cc370c7e19044988b05164e2cd45808a32927f24c45828b271aaa35cc4e1837d127e37645078a9719a6302c49f8dd919a624c45938d55180e2fbc4e1837d1802306432f8c6d127e376454b8be3141e24c45938d55180e2fbc4e1837d180230641358f010d6630cc42d8bff11a6293461b87511a322c646488e0318aa37ea526c9c306fa30045188b85074237ea636ceb518da24c45938d551ae6270c1be8c01183209ac32f89b51362111c6818c33099620dc5a68bff19ce234c5268bcd14aa0f8c5998d21086a312a526ca311d0e2e144c681cf149931b673c8c6d126226fc4dd8a6716622ccc5bc8c4b16f6137c1498c830c7e30dc6f04c6d992228c45c2893b18da24c45158e8698db2ffc1168c6c98172df459a8b011816190461b863f146734345b78a1f19322cac5378cdd054634e2605cbe31262301c5f789c306fa300460c865f14622e1449d84eb132a302c5ff8e87146637ec6288c2702b633ea605c93b045a31b2526c93b0dba293252ac641186e2f3431f83e31a1a2dbc50f8d2114aa32646258a6d1815376649f88ed12622c9c6aa8d73180e2fbc7058d6f13860df460c8b831dae3a847048bd51bb22f8c19781891462334455c8b3516622ccc5be8d87189624e426f8c351cf12ae64e1837d180230646868a1f1b0e37ec10b83a1157124fe6aa893f12622c9c5a98d55127e24c45938d7313860df47708b7d160228ac70e8c370ea234625a9ce791c4a32445158b5295732ae47014d9b983209ac4da89b1001a1acc5ad4e25964e299c4df89bb16322cc45998d1916f2312c1758b7b1be2137c61ac293190532463208c370c7e327e6868a1f042e3262498c83f1206312a49fc9c306fa300460c88d31a5f3be45ff4ee1983209ac4da89b1001a111c5ad4d5596fe2f0461e896718f62a2c5ec8ca515b2306457c8d9915de2e5c5728bd70bde2bb44a6815f101e35545d88be313860df45158ba90c820cbc61b8b9d18b21d440088ee116be0aec2e881171c0634bc4e1837d183209ac32f89b5136224fc4988c9f15023b7c5e88b7d19220a2461a8b8507723892697cd2f17622f8c4b38c190cbe256c6488bd11b362e12697cd2f1dbe0bb449e82131a8636346a780f10ff207e45b08b7d1a1629846464ee196fe2f0461e896718f62a2c2f78ee11a620bb460d4d07934a3662771cc190bca07ec4db89b31dc5355660c8ae11b322be45ec4cd5987a2ec45f18e0916fe2f047548c7b1516270c1be8c1910ce162c32f89b3136a2b3456a8ad1172e3b7c5e88b2719aa2c9c4df89bb14ce30642c589c3136626d45878b3516622ccc5bc8c4b16f623dc0be84df19062d7c02182bb19be380c2018d67181e2d3c5a081971bde2f5c12086031aa933566878d0d0dd62d7c15d85d1022e337c7018b7d080630d46b38c0f077208144b4897119aa341c64a822716c22e145168dde9323123c1e38c4a98a3) (q (ReplayFast.packedGroup 6 0x23247838ed51cf93a6614982171b09281e5428e9316523074476893f1aaa35cc4e1837d183209ac4da89b1140e2b145828e99127e30744768a07158a2a146aa8d7313860df453389bf13762cd45988b3316fa2de46258b7b0eb22c3c26f8c1d11da35544e1837d180230dc5e6863f19062d7c71a8bff0552360a74cce99127e30744768a07158a2c145428e9316522a043208c3714c2337418e863f1b0a2c0c6868d0f09be25fc3758c4b14be355a540ca07150a307449f89c306fa30046028c19024a3a5c5768e0918b636bc61d8dfb18d62a8c6668bd69d333a5c3208c3719ba18fc5818d0d16fa3a645af8a809b0705f46c14ac595b2270c1be8c01180a2bb47048c5b1b5e2bbc6358ee317ad2c3e5428c1d127e270c1be8c01180a3a5c5768e0918b636bc61d8c6b1dc62f5a503ca85183a23b449f8d551ae6270c1be8c01183209ac53389bf137626d44d88a07186e2c3c56282a30e0603c46738c4b16f62de452e8c23169a2a54531859516fa2ffc0b18a80952b2d346b989c306fa300460c826b136a26c46ff8b9f152a2bb45ff8e0910de36bc5be875d15012b165428a07161e30dc6458e93183a23b449f8d5513860df46008c190cbe343c2588ac51b122a145038b0f1a1e001c6eb84b11d263074476893f1aaa35cc4e1837d1802338c5a08c3716be2c0c4e18b9f05ee180c5768d431c121f5c6d78ce71a7223f40658e7896832d0427e8bff152a37fc17b860314c6350c62589e502fa37ba5a0cb03186e30642c589c3136626d45cf82f70c062bb46a18c5b16821f5c6738d39181e032c2018e0299c72a145038b0f1a1e12c461b8e93183a35546718b5f150a343c2588da113fa270c1be8d551ae62df40c48c15000e375c60e893f13b6270c0af89e313ce2bb46918e0919ce1d746d749db8c06270c6a189db0fae387c6738aed0eba3c2a671c9c306fa35cc5be88ed183209ac4da89b11502340c6718b4d1d3200345b08d9f189536266c48a611bfe2e7c54a8aed17fe382462d8b831b5e3ab45c289f10a6228b437d8d5094c30e6c5304a959df23062587cc1d1aaa35cc4e1837d14ce26fc4dd8b0f166a2cc45998b7d16f2312c5bd870300b6338c5af8c83000e375c54a8d4514f627946f74ce391da270c1be8c011c6a2ffc0be8ce2940f30741208a07161e2cc45998d85189603c402d86031529281e31f8a851d2635546b989c306fa306413589b5136234346878a0716be1c0c6c28c4b14ba39545b08071147b340c5be4a85983a23b456c893f1aaa270c1be8c01183204944c8893115b631445768bff1c1236bc5778a3d15093b8e5748ee29d2b24dc36e8f109d2730744768ad9127e270c1be8c01180e2fbc7498e9515de37ec5f14c1d927e34bc60e8ad913860df46008aef1ab2256c6fd892d167535666038bef1bfa270c1be8c01180a30ec6ac4d2f980e2fbc7058db11ce6385c7494aef98322be45778d989b8f270c1be8c01180a3566635892d1ce63a0a71acc1904d626d44d88e3492ff2d7c6aa8d7313860df46008c1904d626d44d8864d08922df471a8bfe983b301c5f78c1d127e382c6b789c306fa3004730897f1bfa25446678da717c635643d88dfa9ab3301c5f78c1d1c1635bc4bf8dfd12a2333c6d38be313860df4600893f1cc235645778dfa9ab3301c5f78c1d1c1635bc4bf8dfd12a2333c49f8e61030230640fd8d5892ff24fc6038bef1cc230747058d6f13860df46008c050a52306446481fb134a252c6678da717c62bb46fd8aef10fa3664639897f16be38dc5b88dc712622c947508b9e9b8f371c5e34cd1980e2fbc7058d6f19a227ba750cc37179a3a824a7cb5f180e2fbc7058d6f183207ec4a880d1199e0604653493f9aaa35cc6038bef1c1635bc4e1837d180230642c5826b136626d44d8893f16be010c15d85d1022e339c7018bff16fa340c54082b9065223b475a8c1d177d24fe593893f15fe253c7398d2f1a76276c6994d3b964e24fc6978aff1a312efe4a88403199e0cf46074b8d95fe19dc68c4d2f93860df46008d551a5e37fc49f894f1ce623b44ff8b270ea205446458b8d177e270c1be8c011aaa34bc6ff893f129e39cc4768aff1ae6306409c867717fe2e1449b8d8b169a0ca45be8b3510ee34ea5dfcbbf1be2380c5b38de713222b6c6288bff090a28846038c190cbe2f1462d8e41182137c64e1837d180235546978dff164e24fc5df8e0305d637c43a88c1f17f205444fa894f1ce635cc60c826b136a26c47518dbf1c9a361c5be8b61143e340c6198b3309962d346258be517fd28867678b849a5f24fc4a78e7311da2c9c6aa89c306fa300460c8d2f14422ffc73a8adb02a2355449f894f1ce623b46978aff16522c9c6b989c306fa27e41758df102a21d446aa893f129e39cc4768d2f15fe2c9c6b989c306fa2efc7018ee116fa2cd443b8a631a722af45b749f993f20bac6f88e2502a127e67018ee116fa25c44fc8a4705d637c40a88b8d1b421d446f58b351d1a2dbc596842b190d27e64fd8b071895253e49f895b1402280c6038bef13860df46008b831cde3994704894f13f223b45b98da50c822f8c5938aed150f270c1be8c01180a14a460c85e5136624c45158b9f1c362f1c5a286f900162a1a750c63f1d4127e656c8b831c1224fc60389f9170638245a38aec93f330444988b831c12) (ReplayFast.packedGroup 6 0x26fc4dd8a67180e2fbc7058d6f13860df46008c191192320c5b88951166a287c5bd8b79042e1a0c7018c511daa252c5688abb199e37ec5f18da69dab301c5f78c19119237f476a8dc692a33aa46038bef127e2b4c6fe89511286382c6b789c306fa249c6b98b7d15aa333c6d38c01180a14a44bc8eb115ba30644648b711b8e26644b68eda9907248c4a78b211a1a320c5998d3e99a726747194e6f999e39bc669496d92da38ba4bccea912f2253c590893f15ba301c5f78c19119224c46988641186e28cc7508e9915a62dc47018dfd1b8e0a2471b89a115163142698c931173d2a2e34186e719312ee65dc8a8a9d5325e44a78b21127e2b5c2f78ea91262203c0af8d311872387a754c93f11da2b544bc85ef129e2c8456e8ad713860df460c81251d5235cc5be8f231ad2266c7198b6712e234ca6b4c8ed15a224cc56e8c0713860df46008c191192197c6088aa317a232c46fd4f23927e23b47548ad112f2253c5908c071e46270c1be893f11da2b546b98b7d15a225e44a78b211c3224fc4bc85ef129e2c8456b8c19024a35a45b389711a653c8e6088e091dbe2e0c7918b849c33270c1be8c011bf624b45f18b851dbe3c8e5c68f230ea13aa649f88ed15a225e44a78b21187a3aa45d88be31dbe386449f88ed15a230f45d88be317a224cc56e8c191192197c6588bd89c332e145c6875119163b3a491c979127e2b7460389c306fa30046028529183204944918b67132224c46288e190bde3ac44ce8e329c33001c5fc8979129e2c8449f8ad71a65248e49f8007124638645688bf912f2253c5908ad715fa17bc6994afd800e2fe431f8add15ae301c5f789c306fa300460c858b119226cc4da8afd1ca637f46e389270f862c544c98d731c5a27bc64089691a66346401b82dd19ce2ffc6068713181d248e31f8c37127e270c1be8c01180a14a460389231b4e23b45f18bb118d62d645cf8eb096b32b745ac4d3f8e06312a4bcc979127e301c5f78e6115963ad44768c3b1b8d25e649f8ba3166a253c5908add15ae301c5f78e0b13860df46008c0518322324092865f12662b345688b971b5e36c46978aa11cfa38244bc8e79019631ac65887c313262e1471789f116e234fc6638007182234345b38d6892f324fc56e89c306fa30046028c6b05121f0c4bc4b7f987a259c5cb8acd19492e8e4e1837d1745253e49f89c306fa253c5698ba30576380c021894f16be24fc4a18c0717de382c6b789c306fa30642c589b3136a2dfc6738b7d15aa2efc75a4b7f8576380c021894f16be24fc56e89c31832162c464865f136626d46b98b7f178230f44b38bb1194a31ec5f1893315aa2a2c5e88edf19be100c4b98c0f12d22f647168cb113322e144e28aa297472e8c5668acf11da2df46b989269747301c5f789c306fa39845cb8ad517452b4e4a18c0717de382c6b789c306fa252c5688ad3199e2df46d38d731ac62f8a5d1cba31879253e5af893f15ba301c5f789c306fa300460c858b136626d408b864d1042380c4a788ed159a2b445cb8daf1cfa30f47048d7317c6339c4b98403181e25a44bc8dfa929f19347018117127e250c6038bef1a5e2b34565894f1bf925e660c88c9132638b24b9cc190b1626cc4da897312f2303a49fc93f183a23b456c8a8512ba2b941768a5d15de30dc74c8e03065e31643208c1d150a24fc4768ad912ba2b941b28af302be24c45628d551ae6270c1be8c1904d626d44d88d4318261fe41c48a7505461c0c5868c9919ce312c5378a6d1a7238346058b7c94bb2bbc1978c590c823074542893f11da2b644ae8ae506ca2bcc0af8931158a35546b989c306fa306413589b51362297460e893f11da2b64542895d05da2b9252ecea116be350c0fc870301e2312c64c8a5d1cba2d847064aef983a2bcc4988e9695cb270c1be8c01180a14a46038bef18322b944e1837d1802301460c8aef1bf631ac5f18bd717a22ba46834ae5972e36bc73e8c6b1c1226945f18d9915ca2f1a5b0cb6100c628f2579c93f183a23b456c8a8512ba270c1be8c0118322bb47048bd11b5e26945778d991bf62bcc5514ac5950a257460e88ed15b230645708b251b322bb44d28bd0950b3074476893f150a2c845928ac4950b2a1460e88ed15b235546b989c306fa300460c86c7024a07ec5038e9315de37ec4968be318b63a5c5518b1715e6307c6cc8c7d1302261c5af8d7112f62d347638b8517fe14c464b8d21070e0fbc0598b4f189231446a38efe9d27281c5428c1d127e36bc7048e9715d93ab67568b84940f281c5b88e9312b624fc6038bef13860df46008c051832232461b8e991c062d0c6df8e9313860df46aa8d73127e30744ad8a0716e230dc74c8e031e0e2df45818b350c7e19045428b2911da2b646008c1915de3bec58b8bff160a13f466e8a1f16de36141518a5096872e5c73e8ed518d536fe74989c306fa35546b9893f183a256c5038b71186e3a647018f0716fa19046008dbf1bfd2c5e4e1837d180237ec5f18c5b127e30146358b971aaa35cc60e8e9312b6281c5b88e991c063c1c5be8b350c7e2a144768c1903f62b145518b1715e631f2783c9c306fa30046028c1903f63c1c6fd8c6b17c62e5c62d8b4311da3b842ab89c306fa30046ff8e0918b62e0c6d78c3b124a037437d8e35170d2d0e5518af316853c1e6038bef1832)))) (q (q (ReplayFast.packedGroup 6 0x2b344998ad713860df4464865f1c122f447528edf1b5e25b4658841b170a3a3c73c86771d9e032c36b80111d3a2afc3e18c3d17d638b47078bd699a7299c49f8a8d1832334c57c8af11322334c5158a67127e2a34578898d180e2fbc60c88c9170638245768eb114ce24fc5468af1131a3064464895f1c6e03845178c509d6339944b680e1145e31424c8c9911d622b647544eb19456299c49f8a8d15e226344e1837d180230142948c07183204944768eb11c7e023c5178c50932328ac533893f151a2bc44c689c306fa30046028529180e306409289911456299c49f8a8d15e2301c5b18c8b15f2299c49f8a8d15e2306456c8d9912662634464865f12da32c40708b85146a3142645cbd1182233bc5178c50932323b47588e3f011e28bc6284cd393860df46008dfb19a6299c49f8a8d15ea2d8c6778a2f18a1334e5158aa29d532b446cc493f93860df46008c05127e2b5c7548cd311da2b3456a89910962322c5928a19143632b46b98b7d166a33745938b1a995b322c5ec4b2599163aa44e1837d1802301460c8125164a37ec6358cad1545322e4c8863f186e334c64589311d2d322e4c8863f191624fc66988ed15a22b344998ea915ba270c1be8c01180a14a460c88c9024a197c78a4b25932218fc61b8cd3164a24c44ee4f15988e3c545e88edf170636bc6588a20932324fc66988ed15a22b344e1837d180230144c88c51133a32745b589a1134637ec635892d170a2f8c5cb89c51dbd2dae49f8cd311da2b34603899d16d63b445b88ad115aa24cc7548add13860df46008c051832232432f8aa717c638245e88daf12da2f646358d7317ae2df44b98ccc993b3b445b8899118a224fc66988ed15a23aa456e89c306fa30046028529180e30644648c1115462f445e38dfb1c1e3272666c9771c1e352470c499d9da22dc44c88c51127e334c4768ad11d522b744e1837d1802301460c88c9133a2a9c5f18bd1199a2f5c635896d92da38da666cc19024a3332553ced116e23aa45534ed19322314449f8cd311da2b5456e89c306fa300460c81251da22d9c4988adb1c2a2a8c5d88c3d1ae62ffc5be8b351da224c44c88c51127e334c4768ad1159a3aa456e89c306fa30046028529180e3064092865f1c0e30445518b6b1c122f4476f8bc7170636bc5e28b2912e62e146658b8d189605444fd8b069da32644628893f19a623b45688acd1d522b744e1837d180230142948c0717de30644648ed1166a2a1c5bf8e7d1b5e35cc7048be3178e25cc7078d0d164a2e546ed8dfa9da324fc66988ed15a22b547548add13860df45be8d73187a2ec45eb8be317a22f647078e12932324fc66988ed15aa270c1be8a67137e26ec4c88ed116f23b444c8893f19a623b456a8acd1d52270c1be8c01183204945988a59186e335c6b98b7d150e36bc78a8b251e092de65bc8b7b19aa3b444c8893f19a623b45688acd1d522b744e1837d180230142948c0717de30644648b35150e2dfc73e8daf1ae638245f18bc71c1e25cc6868b6b1bf626646ed4cd596fa35cc66a8cd7191a2f34517825714b60ad46af4973927e2b7460c85e5138626dc4d98b5f1042339c0cb8973195d335e4c88cd31d5230640928c3d17622f5c6668cd694b329645988b2b1da2264449f8cd311da2b4456a8acd13a23aa456b8c0717de382c4e1837d183204947288e551a262e8c5be8b271ae635fc61e8b0517ae33344a64d13966201c45508a87964e045c6864ed194ce26fc4dd86830dce3b42669c93f180e2fbc6698a8718a2344c5688acb15a6398408b8b35164e287c49f89431a262b447378ea913860df46008c050a52369c4ad8cd3186e3aac6234d139a26249c6b98a8718a2334c49f89c306fa2b3456a8d2f16fa2c9c08b8b35143e24fc5668d2f13860df46038bef1bfa24cc56e8ea9180230142948ea517c62f1c7078cd3186e394c54e895d180e2fbc4e1837d18023064092865f1e2a3c444f74a1f8c7e343450f86831b0927be51889ee950f3aa449f89c306fa30046028529150e2b447528be3178e311c669893f150e2b3469789c306fa2b546038bef15a237f44ae89271ae62df408b8a3314622cd45938add1802301470789651a1a18fc7298e8313de3a7c6354ea59c123a9476f4965927e2a1c5688add183223245b88dc7193b268471b4a879d5224fc4a189c306fa30046028529180e2fbc7378da717c62f1c5438c19024a267464e4a879d622a1c6898acb15a6398408b8a329a2724fc4a18e6f1b4e2f8c75489c306fa30046028529178e2b746038bef183217944db89b31bfa002c657829f1a252a1e5438e231ce62c9475489c306fa30046028529127e250c7378da717c62f1c6698add180e2fbc60c85e5136e26cc7558dfd0016344c5a28a2b1c352a1e49f89431cde334c6038bef1832197c3208a8712b62592543c641164a24fc4a18e6f1b4e2f8c6038bef150e37f2755c93f128639bc6038bef1832197c4b2c95f159625947308a3119a226547554e2393860df46008c050a522fc46038bef1c4636945018ed69cdf301c5f78e0b1ade270c1be8c011cdd334e49f8add180e270c1be8c01180a14a460c812516ce26444988c5119a63ac2754c93f15ba301c4e1837d180230142948c19024a3aa44bc8eb112462d9c4c88cd318a1248e7548923129e2c8449f8add1286) (q (ReplayFast.packedGroup 6 0x23244d989b115e239844b38c3d1342264c7308b831c12299c49f8a8d15e2301c60c8125141a2d9c5d88e33182128366698e61141a39e44b38c3d14ce24fc5468af115f2301c5f78e0b13860df46008c19119207ec6d88e6117063824533893f151a2bc46698c0718320cc409289b3136234546698e61141a39e44b38c3d1ae62e0c7048be314ce24fc5468af1180e270c1be8c0118320cc44d989b11ce6334c7308a0d1cf2259c61e8a67127e2a3457889c306fa30644648b510e4623146238e3715ae259c61e8d73170638245f18a67127e2a3457889c306fa30046028529180e2fbc60c858b119226cc4da895f1cca25b46408e0f12d22dc41158c0f178e29fc6738b1f006e2fcc15a4e379c6e2dc453f84f70fc6388c61488ed0272346c56a82a9142a312a739cbff0d3e11ec6088cff16462dc47398a7f0d86197439a8c491bfe2fc43038e1b0c8230dc711875111da203c4e58e9c9a2b340468a8aed16e22d7c5068e7912ce30f46b98b831c122f8c533893f151a2bc44e1837d18022c8c7398a7f0d861974462873518922ffc6ff841717e22df43038b011c36190461b8e23101e3a6a576ce33182136c66d88aed136e366456c88ed1c4613dc7798c73074e38dc5ff8b71118a29fa576ce6117063824533893f151a2bc46038bef1832232409281fb18222bb44a18acd159639bc7328e3f12da060465349a198a203844d08d151c6e25b45b388a11de639945ff8db112be311a779cc0717de3bca4dbcb831c122f8c4e1837d180230142948c0717de30642f289b713662b3456588ed1cca388c5a486411cb5386e4e1837d180230142948c190bca26dc4d98e1b173e2d1465f8bc697e32e0c7048be313860df46008c050a522fc4533893f151a2bc46038bef1c1635bc60c88c90cbe38b479a87c31c2639946108bc71412252475f8bb89ce70ad427b8bcd13ba388a623ce6117063824533893f151a2bc457c8cd3183236645768ad91d0e23b47118640941b299c49f8a8d15e2301c5f78c191192106c4c98e3712da2832730c9931cc2311c4768e73194a283c533893f151a2bc466989c306fa30046028529180e2fbc60c8331119226cc4d88dd3188e23b47398a0f137e26ec5338c0717de24ac62a8e791d8a299c49f8a8d15e2311c54b8d611cc223b47398ca5141e301c5f78c2719a21b0c5f18cd314ce24fc54689c306fa30046028529180e2fbc60c812514fe0ad45fc8bcd146230445768e3f15ae257c34f8eb517fe383c39182dd178e2c7c68c492b94ce24fc5468af11832232471b8c47152e24ac7378cd3180e2d6454b8be3194a24ac7378bb114ce24fc546841b1cf22dc44e1837d180230142948c190cbe384c5e38b9f179a0ad453f8b570d861cd45c28dff127613ac67d4b5998222d645764dd398a2038468a8e3712da33fc5b3808f114231546138eb516be374c5ff8e7919a22c8c3a38a3101660cbc61b8b9d0ea200444de8d529ac3301c60c812516ce2ec471f8c1094ff29fc6b08a571dd539866238a97125639bc533893f151a2bc46038bef1832232409281fb1cc22664533893f151a2bc46038bef1832232407089a11c6e25b46fe499998a226646038bef1cc22a5c652892b1cde267c5f18bb114ce301c5f78e611ae624fc5468af113860df46008c050a52306446481fb1876264c75a8acb10fa2a246398e371c2639e45af83a705222dc45e386c317fe2df45d685f317963baa4cfcb85133e301c5f78c190cbe30ec6448eb4933330445768999159638fc7188eb5126a25b4653c7b10456329a6fec87d1d693bae1f28c4a988f334c4c98af914ce24fc5468af118322b646cc8ad1159a2b5c6038bef0662232409289b31362311c62880e11dd634544b68cff16ce37f45e88e7d16be3044591880f1d4a3a6a5d8c23d060a312a752cc3713b9311e6238af914ce24fc5468af118322b646cc8ad115aa2b34499892b180e2fbc70589c306fa232432f8ea517c62ec461e8d7316fa34bc76089c306fa2be4533893f151a2bc460c8ad91b322b547528be3176230f46b98b7d15a22b344998ad7180e2fbc70588c90cbe2a84533893f151a2bc460c8331136626c45918ba9186e3a6c5af81df19fe106c7014aa19cfa2a844b68cb108362e1473c86fb144934be57c8a67127e2a345788c1915b236645688acd12662b5c6038bef1192197c70b8dfd1a5e25b46588b7108362e1473c874703be1b0c6428a4f13e62b0a760c80f1d8232c473e4e9b8ea23462623caf914ce24fc5468af118322b646cc8ad115aa2b3449989c306fa30046028529180e2fbc46481250cbe3a945f18c11176238cc7728c3d16ce2ffc6b98b7d188e270c1be8af914ce24fc5468af118322b646cc8ad51d4a2f8c5d88c3d1ae62df46008125180e30447728bff1c662d9c5688acd12662fbc464865f1d36299c49f8a8d15e230640928af915b236647198b6715a22b344998c0717de0fbc37d8531154a04947198b6715f223244b68b711c72263c65d4aa59cfa1f9c5e58c4b05520f9468d8aa50152289c5c54e9b970a32c473e81390fce3a6c5ab88c515f611d47014e9b98322f2c62582a907ca346c0548bfd1ac22dc474d4c479bfa34bc4b68cb10fce2dc420d8b851cf20fbc16e8a1518960f946238d61163e261415a4ea595f2299c49f8a8d15e2306456c8d9915a2) (ReplayFast.packedGroup 5 0x2d9c6808b5f13860df46008bef125a37ec5f18a9715b236644c08bd9024a3be47198e0b17fd319e5cb8c6717fe312c7198aa29c172a8c625c16b003e312a65ec9c306fa30045f78dfb17c624b454b8ad9183236646028c6b17b232f45cb8e0b17fe3be45f78bd913860df46008e0b17fe30146358cbd172e299c6fd8be3125a2a5c56c8c191b3226945e889871ae624fc54683310b1626cc4da89b116be340471a8b7d03be05247018ce70806359c0b48d8a9df3270c1be8c0114ce2fbc6fd8be31c12269454e8aff17a2371c4c38981125a2a5c5ec893f151a3064092865f1dca3be46c58aa31bfe0ca45918e4b1c32380c3ab8bc29c17270c1be8c01180a2fbc6358cbd172e382c6288a671bf62f8c4968a9715b230646cc89a517a2371c5ec8d73127e2a34198826b0cbe26cc4da89b116a22d345af87e70e4633fc5be8e0316e23b846818b3f10863c3c5c24b4d97de26944e1837d180237ec5f18bd1130e26044968a971832197c6c58b4d1a3e2d5c1f78bc31709347e5f789a51b8e04e44e1837d180237ec5f18bd11c122a744968a9719a6306432f8d1f07c602a460f8b9117fa29fc5108881103a3612510ce031d2a288265ece0b18a2270c1be8c0114ce2fbc6fd8be3125a2a5c56c8c191b3226945e88e09153a371c4c38bd91ae6334c49f8a8d03f6319c5ff8cbd13860df46008bef1bf62f8c4968a9715b230646cc89a517a207ec4ee8c7c997b2a8c65e8d711cf231f45a688c516be0a4464b8b7d057e02a460f8b0301962ff46a08a7f14d6220464c4c6794ce24fc5468c1903f60e9c63e4e0b93860df46008a6717de24b46fd8be3152e2b6460c8d99134a30146358bd9127e2a3419889b31362382c4e1837d1802299c5f78dfb17c62f447048a9d1b8e24b454b8bd9127e2a3460c8331024a197c4d989b118ce34045af8e0713860df46008a6717de37ec5f18e09153a24fc54689b318320cc44d88dc718ce34045af8cd316c633bc09c8c07168e2c8c4e78e8699df33bc5514e0797fe381c5e28c389c172e5c7058bff163a2a8c4ee8d01060233fa58ec93f19de2d8a4eec9c306fa30045f78dfb17c626945e88c0518d6277458e8ee317ad27765f78dc708e2270c5ec8d7314ce24fc54681af19ce1c3c1be80791cf22d7c6008dfb17c62f444968a9719a6306432f89dd179a31040598eac9c17299c49f8a8d18320cc44d989b1074e22846804c3995462c8c70c49cf9872273a633cbef17b2270c1be8c0114ce37ec669893f151a306419889b31362023c18088a1154633fc5ff880f16462d7c63387511ce92fbe533893f151a301c5f78e0b13860df46008c190662))) (q (ReplayFast.packedGroup 4 0x38c46248bd717fe2d142f7892e97d72fac73a8bd7164625dc7078aa3133635226ffcdff10ee3a3c64789951cf224dc79b8d9117fd24de47689370cbe2bfc4ff895b14022ca44a68b050aae28ac591880f1d7a27ac75b85ef13ca2f64320832f186e2f3472f87511b5239d43918d1717be2f0c63f4ee593363b925c2cb851bbe19dc4f889e11cb205446324e9593860df46008c0517de31ac533892d1bf62f8c54b8ad9159a2e5c5ec8d7315aa2df45688bd11b8e24fc5468c19024a197c74a89c306fa30046028bef18d624b46fd8be3152e2b645668b9715a22f447048a9d1b8e2b7460c865f192a2fbc4e1837d180224b46fd8be3152e2b645688dc7180a31ac5668b97101e2c8c56b8cd30bde057c5d58c370ea22dd264acbd712ee383c64a89c517093a565518e951b222b9c5ff8bd70fce2c7c70c4c959062325256cc9c306fa30045338bef1bf624fc5468ad915ea2a8c6028c6b15d62f5c4968be315c2251c62d8e1715ee3afc5cb4ae194ce270c1be8c01180a2fbc635893f151a2b645758bd715ee2e5c6fd8af515462b845f18e0919a6371c54e880f0bde057c75b8aff186e1d445ba4ad993860df46008bef125a37ec5f18a9715b230146358bd9183204946cc8981134a2f4465e8b6718ce299c49f8a8d1366306419889b1197a) (q (ReplayFast.packedGroup 3 0x2a5c56c8ad112662b545668dc7153a2f445be8b971bfe270c1be8c01180a2fbc6358a67125a37ec5f18a9715b22b345cb8bd91ae62b545be8e0915a22a746e38ad719a624fc5468c19024a3a5473c81df01962e1456e880f02722a8c7728bfe95bb334c4e1837d18022fbc4968dfb17c6382456c8ad7152e2b345688dc7153a30146358b9717b235cc56a8b7d1d2a39e40ef80cb170a2f444998add1832197c5f58cd313860df46008bef125a37ec5f18e0915b22b5c54b8acd15a2371c54e8c0518d62e5c5ec8d7315aa2df474a8e7903be032c5c28bd115ba3064092865f0ea230dc5d48f0f132a35745518e0f148a) (ReplayFast.packedGroup 1 0x533893f151a270c1be8c01180a3064092865f19a62fbc5ec8dfb18d624b46b98be31c12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000001040080050000000000080450000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000001040080050000000000080450000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,100,102,106,115,160,162,175,186,192,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b50,b51,b53,b57,b80,b81,b87,b93,b96,b117,b121]) rfl
