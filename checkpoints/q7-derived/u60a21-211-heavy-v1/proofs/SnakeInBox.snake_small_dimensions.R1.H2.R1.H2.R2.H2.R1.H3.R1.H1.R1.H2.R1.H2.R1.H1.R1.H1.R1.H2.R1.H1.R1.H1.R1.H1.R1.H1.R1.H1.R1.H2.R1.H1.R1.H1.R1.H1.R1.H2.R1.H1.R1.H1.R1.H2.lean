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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1005271996146404661023355322390)) (leaf 114912858284177)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 437468783299)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4489629) (leaf 4243741)) (leaf 87421443301511)) (.fork (leaf 127007083520135) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 708149458509379421723259224078)) (leaf 98)) (.fork (leaf 100617059377319) (leaf 4211015))) (.fork (.fork (.fork (leaf 4456857) (leaf 1247920940039705221737177874552)) (leaf 85218258313243)) (.fork (leaf 101716972740661) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 67627683438643)) (leaf 141304358985975)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 33538661785629)) (leaf 55024167))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4424089)) (leaf 4456927)) (.fork (leaf 141303956250817) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 131403384938543)) (leaf 4587989)) (.fork (leaf 1049843277800734667185862017064) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 693292363247137775041065943048)) (leaf 132505178595473)) (.fork (leaf 70926889525345) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4309289)) (leaf 141304358772929)) (.fork (.fork (leaf 67626206978075) (leaf 54499815)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 105015642841255)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4358441) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 139105067032699)) (leaf 105015105675311)) (.fork (leaf 575) (leaf 56711925))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 62125695688749)) (leaf 123710025162911)) (.fork (leaf 95111849844781) (leaf 62129856946281))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 85214097530899)) (leaf 4407731)) (.fork (.fork (leaf 105014032031895) (leaf 140204577906811)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 42145980485) (leaf 649)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53332287348809) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522453)) (leaf 4325661)) (.fork (leaf 57105189) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4325685) (leaf 4506057)) (leaf 121510062301261)) (.fork (leaf 123710025162959) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 132504104607917)) (leaf 69825364418591)) (.fork (.fork (leaf 17043571204103) (leaf 51129505521691)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 123709085556937)) (leaf 141304224555201)) (.fork (leaf 132503030833297) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 451026428647)) (leaf 40669405231)) (.fork (leaf 4473239) (leaf 4555265))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 117110136348821)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140200686117023)) (leaf 645)) (.fork (.fork (leaf 4571573) (leaf 62129722695761)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 58384681) (leaf 1242968575382764907675556167798)) (leaf 4571547)) (.fork (leaf 1188499817268455153417153937504) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 123710025179345)) (leaf 114912455172233)) (.fork (leaf 99516339658901) (leaf 4227345))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53762445)) (leaf 4506085)) (.fork (leaf 665) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 48930482233367)) (leaf 96217938911367)) (.fork (.fork (leaf 56548065) (leaf 53332287348761)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 141303419347177)) (leaf 96214716899343)) (.fork (leaf 118208171548823) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 40266702889)) (leaf 87420906365063)) (.fork (leaf 4440475) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4366867)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4276533) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 441898509007)) (leaf 464718308107)) (.fork (leaf 1010214688548219814063071363096) (leaf 681))) (.fork (.fork (.fork (leaf 57285435) (leaf 4407755)) (leaf 599)) (.fork (leaf 136901614297269) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 438945358537)) (leaf 114912724066449)) (.fork (leaf 443643552467) (leaf 4440565))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 137997098901595)) (leaf 812149115899509319876720771140)) (.fork (leaf 1129071441495703231432567619656) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 42951385169)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 57432909)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 14844950634499)) (leaf 436126442177)) (.fork (leaf 122609976598687) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 466060649233)) (leaf 98416693764227)) (.fork (leaf 96214716899367) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 54352341) (leaf 97318389293101)) (leaf 671)) (.fork (leaf 30238247673863) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 70926620958809)) (leaf 136905372803303)) (.fork (.fork (leaf 51407077454) (leaf 585)) (leaf 4325717))) (.fork (.fork (.fork (leaf 54696447) (leaf 2163392811492445440261135065858036871672676356)) (leaf 861672762837928402911926845468)) (.fork (leaf 4260169) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 57730333745221)) (leaf 1084509830362490931464203714614)) (.fork (leaf 95115071037453) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 122) (leaf 643)) (leaf 72018749874179)) (.fork (leaf 136905372803273) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 72019286777859)) (leaf 68726792233005)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 127005338427527)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53221707)) (leaf 4407799)) (.fork (leaf 130303739076653) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 50064736314)) (leaf 1208304440598833875861399470184)) (.fork (leaf 34636696870935) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 43756789853) (leaf 812149115899509319876720754696)) (leaf 470758843163)) (.fork (leaf 4473315) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55974555)) (leaf 52229017165851)) (.fork (leaf 4227457) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 435992208065) (leaf 861672762837914890463374573596)) (leaf 47832446984199)) (.fork (leaf 16079734143533146123) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1084509830141125496230477217846)) (leaf 120407194820635)) (.fork (leaf 141304358969569) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 57056031) (leaf 47380054034)) (leaf 141304224751809)) (.fork (leaf 4538783) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 56695539)) (leaf 434515632827)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 56515293)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4440571)) (leaf 4473241)) (.fork (leaf 4432411) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1049828770395719859609753681960)) (leaf 911196408632676376074215096368)) (.fork (leaf 4587981) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4505991)) (leaf 455590388467)) (.fork (leaf 130) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53331750363153)) (leaf 29140078370853)) (.fork (.fork (leaf 92918464454791) (leaf 4489665)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4342041)) (leaf 42336097181701)) (.fork (leaf 4473335) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 62127843434573)) (leaf 106114751766673)) (.fork (leaf 139103322218653) (leaf 54483429))) (.fork (.fork (.fork (leaf 4506083) (leaf 4588033)) (leaf 767577834835439091427274276886)) (.fork (leaf 52883652708) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 4440541)) (leaf 135805189939383)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 458677773053)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4292891)) (leaf 136905372803301)) (.fork (leaf 437334549187) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 911196409186092210183895384112)) (leaf 136905775440087)) (.fork (leaf 127008828317795) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4538779) (leaf 4268551)) (leaf 46440415236)) (.fork (leaf 105015105871919) (leaf 48933972287557))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 39058595863)) (leaf 137997233119347)) (.fork (leaf 113811198697607) (leaf 475322802985))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 46734412161093)) (leaf 4227333)) (.fork (leaf 4211023) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 97318390276241)) (leaf 4522491)) (.fork (leaf 136905775308983) (leaf 39192829977))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 135805726941411)) (leaf 106115691372703)) (.fork (leaf 4309265) (leaf 122610110881991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 43433863553039)) (leaf 72019286728707)) (.fork (.fork (leaf 4440533) (leaf 1228113899115955198962762645616)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4276485) (leaf 1218209169838954549289179250796)) (leaf 4210999)) (.fork (leaf 641) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 51132727140421)) (leaf 4440531)) (.fork (leaf 4334095) (leaf 55777923))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 58384737)) (leaf 56138415)) (.fork (leaf 59928820162629) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 1025081454921766890906921844766)) (leaf 62129453998121)) (.fork (.fork (leaf 4276503) (leaf 30239724199943)) (leaf 58384727))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 673482905652448238364382052364)) (leaf 53942691)) (.fork (leaf 76425118900227) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1163730740281207899548793618518)) (leaf 127008023060679)) (.fork (leaf 44) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4424185) (leaf 119311441272983)) (leaf 141303956300009)) (.fork (leaf 4358505) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 137997233135739)) (leaf 4538839)) (.fork (.fork (leaf 107211712913411) (leaf 123709085573321)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 767577834835439091427274276902)) (leaf 114912858317001)) (.fork (leaf 137997098901619) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 688339999733990172990103502854)) (leaf 4588031)) (.fork (leaf 1168683104938148213610415063128) (leaf 47245819920))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 950815326183454880137059500096)) (leaf 1138976170883411369896696709196)) (.fork (leaf 47830836371463) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 16084238292916330507)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 141304224751841) (leaf 4555257)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 30239724216359)) (leaf 841863303177095435342177665044)) (.fork (leaf 85214097530891) (leaf 787387293610801321311109300254)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 118209782145159)) (leaf 4292939)) (.fork (leaf 131403384741935) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 464584073995)) (leaf 57269049)) (.fork (leaf 437603017411) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4407683)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 31339772813353) (leaf 132507057823917)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58384671)) (leaf 4358529)) (.fork (leaf 99509359501333) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 51133264076869)) (leaf 965653078595662189055595044870)) (.fork (leaf 4522423) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 476933612333) (leaf 5021876)) (leaf 4473301)) (.fork (leaf 4424105) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 123709085573325)) (leaf 4505993)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 56924943)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4489723) (leaf 53332287348821)) (leaf 30238650343447)) (.fork (leaf 931005867408065628105368862776) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 727958917284696616160911966214)) (leaf 1138976170883411369896697167948)) (.fork (leaf 1079557465668652625655670014100) (leaf 133))) (.fork (.fork (.fork (leaf 4571585) (leaf 57629541)) (leaf 24740957888517)) (.fork (leaf 1059748007188411278803332268172) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 100615985504407)) (leaf 4407759)) (.fork (.fork (leaf 7194383321030331514884) (leaf 85218258296859)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 141304224686305)) (leaf 85214231765019)) (.fork (leaf 631) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 109411541508227)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99515801968661) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4571523) (leaf 443777786579)) (leaf 87421577486363)) (.fork (leaf 1223161534459014884902752075886) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1238016210762704572061983604852)) (leaf 54876693)) (.fork (leaf 673482905652448238364382035976) (leaf 4210983))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 56875785)) (leaf 18144022437905)) (.fork (leaf 112711552868493) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1138976170440675999679115264076)) (leaf 58384685)) (.fork (leaf 1143928535577249675705230868558) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 141304224768237)) (leaf 56351433)) (.fork (leaf 86322065793051) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1138976170883411369896697168012)) (leaf 24740152582149)) (.fork (.fork (leaf 118208171532423) (leaf 99517815234611)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4538849)) (leaf 122608365592731)) (.fork (leaf 123709890896077) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1109252612881106658073752371264)) (leaf 134702322458677)) (.fork (leaf 1124119076801860423673539772486) (leaf 53746059))) (.fork (.fork (.fork (leaf 4587983) (leaf 125908377215173)) (leaf 140204444672231)) (.fork (leaf 48856629288) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4522393)) (leaf 457066963705)) (.fork (.fork (leaf 4473317) (leaf 109410601984131)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4538831)) (leaf 4596271)) (.fork (leaf 53331750035473) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 56154801)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 4571545))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 140202699514015)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4555259)) (leaf 139100905971885)) (.fork (.fork (leaf 130307497500845) (leaf 11545744547843)) (leaf 4522419))) (.fork (.fork (.fork (leaf 42817151055) (leaf 67627817787491)) (leaf 105015105904687)) (.fork (leaf 1158785629363652716749034520660) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 55237185)) (leaf 44532435656719)) (.fork (leaf 70926084202605) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1010224360840251973481320742936)) (leaf 67626341195803)) (.fork (leaf 101716973494325) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 43891023967)) (leaf 132507192058031)) (.fork (leaf 812149115309177476872504115208) (leaf 460288582399))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4563499)) (leaf 4571537)) (.fork (leaf 119307280507029) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 66524279136309)) (leaf 4588001)) (.fork (leaf 56187573) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 54843921)) (leaf 4243739)) (.fork (leaf 123709622493385) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 127008962797667)) (leaf 132507192074449)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1105924)) (leaf 4555191))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 43435608825863)) (leaf 140200686117039)) (.fork (leaf 464449839883) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 26)) (leaf 57088803)) (.fork (leaf 57662313) (leaf 4391243))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 53332287234073)) (leaf 1084509830362490931463398277174)) (.fork (leaf 841863304062539150880236142612) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 478275953455)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4358513) (leaf 4456849)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 55450203) (leaf 136904835915945)) (leaf 55056939)) (.fork (leaf 58399683) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 76424849481731)) (leaf 136904298930377)) (.fork (leaf 911196409186092210184164016208) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4465183)) (leaf 110510650499207)) (.fork (leaf 455456154355) (leaf 119311039013063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 53385567)) (leaf 58186665)) (.fork (.fork (leaf 58384665) (leaf 871577492225609516479219892256)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4292973)) (leaf 101717107974313)) (.fork (leaf 4407711) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 57072417)) (leaf 4555181)) (.fork (leaf 137997233119323) (leaf 53401953))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4555261)) (leaf 54680061)) (.fork (leaf 4432411) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4473305)) (leaf 128104447402121)) (.fork (leaf 44535388905489) (leaf 4235779))) (.fork (.fork (.fork (leaf 4309357) (leaf 55040553)) (leaf 53332287332425)) (.fork (leaf 861672762837928402911926845516) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 119311307448473)) (leaf 51944013910)) (.fork (leaf 96214716899371) (leaf 4587993))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 633)) (leaf 4211007)) (.fork (leaf 4424161) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 455858856691)) (leaf 58384647)) (.fork (.fork (leaf 96210421899303) (leaf 66528305913909)) (leaf 54335955))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4211019)) (leaf 629)) (.fork (leaf 1005271995260933923337441165334) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4506059)) (leaf 95111849811981)) (.fork (leaf 58203051) (leaf 4506087))) (.fork (.fork (.fork (leaf 56367819) (leaf 1049843277800703140339202981928)) (leaf 132506789159081)) (.fork (leaf 83022322917507) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 141303419314385)) (leaf 127008023044231)) (.fork (.fork (leaf 4292909) (leaf 53975463)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4292893) (leaf 461630923525)) (leaf 111610833232003)) (.fork (leaf 123709622509721) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 66526963769429)) (leaf 693292364427837485998026178568)) (.fork (leaf 58384725) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 450892194535) (leaf 66528037642313)) (leaf 4301323)) (.fork (leaf 85214231748619) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 132506252353741)) (leaf 35737416605737)) (.fork (.fork (leaf 123709622493337) (leaf 732911281978543932467369508872)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 625)) (leaf 445254361817)) (.fork (leaf 123709085556881) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 119311441764563)) (leaf 66526426865737)) (.fork (leaf 99509896388629) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 4473303)) (leaf 53582199)) (.fork (leaf 4587985) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 891386950410734484999266664520)) (leaf 99509627953173)) (.fork (.fork (leaf 469013799703) (leaf 841863304062557166928214392852)) (leaf 4456919))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 85221748859011)) (leaf 250)) (.fork (leaf 140204578824383) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 53286355050)) (leaf 136904835801289)) (.fork (leaf 4374789) (leaf 4407751))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 120406926254107)) (leaf 122606218076311)) (.fork (leaf 970605443289509498214958530568) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 123709622395033)) (leaf 615)) (.fork (.fork (leaf 42682916941) (leaf 1129071441495734758279226654792)) (leaf 4325657))) (.fork (.fork (.fork (leaf 54139323) (leaf 141303956299993)) (leaf 123709622509769)) (.fork (leaf 53332555767837) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1148880900271092483464258715728)) (leaf 139103322218701)) (.fork (leaf 457201197817) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4440501)) (leaf 139105067180253)) (.fork (leaf 4497955) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 1188499817268455151218130681952)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 623) (leaf 112705378295877)) (leaf 5021748))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 127005338443943)) (leaf 56892171)) (.fork (leaf 132505178595533) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 443375084243)) (leaf 439079592649)) (.fork (leaf 14844279480323) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4440525)) (leaf 55433817)) (.fork (leaf 4391247) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 135805324288227)) (leaf 54303183)) (.fork (.fork (leaf 4374801) (leaf 1262776220732490710621275799678)) (leaf 4538755))) (.fork (.fork (.fork (leaf 53598585) (leaf 469148033815)) (leaf 70927023743073)) (.fork (leaf 95117218521101) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 139103322218709)) (leaf 443509318355)) (.fork (leaf 464852542219) (leaf 4440517))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 46173003905)) (leaf 139104127393965)) (.fork (leaf 138003407855771) (leaf 95115071168557))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 30239321546759)) (leaf 46732801122309)) (.fork (leaf 461496689413) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4407727) (leaf 4522395)) (leaf 123709890928845)) (.fork (leaf 655) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4292897)) (leaf 4407719)) (.fork (leaf 34638307647527) (leaf 57826173))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 130304812884013)) (leaf 4506089)) (.fork (leaf 132507057627309) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 119310501748873)) (leaf 55401045)) (.fork (.fork (leaf 135805190037703) (leaf 141303419248833)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 46574649350)) (leaf 67627683438675)) (.fork (leaf 128106594902153) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 47830836387863)) (leaf 55253571)) (.fork (leaf 4276505) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 48934106112023)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4424129) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 136904298930391)) (leaf 4407703)) (.fork (.fork (leaf 47834058006599) (leaf 138003542139035)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4260137) (leaf 445120127705)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 136904835670185)) (leaf 639)) (.fork (leaf 688339998553290462583100424198) (leaf 4276553))) (.fork (.fork (.fork (leaf 4571561) (leaf 66524279119897)) (leaf 4407803)) (.fork (leaf 458812007165) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 95118829920301)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 7129)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53328528744465)) (leaf 58383297)) (.fork (leaf 4588027) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 85222151577731)) (leaf 56171187)) (.fork (leaf 1134023806189555049689116655690) (leaf 58384695))) (.fork (.fork (.fork (leaf 4407775) (leaf 1208304440598833875863278780520)) (leaf 106114751766697)) (.fork (leaf 4506001) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 101717107974297)) (leaf 4587977)) (.fork (leaf 4210971) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 577)) (leaf 4596271)) (.fork (leaf 132506789388457) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 70925010329693)) (leaf 46843117578)) (.fork (leaf 4407767) (leaf 44025258081))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 125909316690019)) (leaf 4260225)) (.fork (leaf 106114751783085) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 29139004497941)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 53565813) (leaf 4260113)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4506029) (leaf 4358445)) (leaf 673482905652376172523805573128)) (.fork (leaf 120406926319643) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58384753)) (leaf 4522397)) (.fork (leaf 136905641205941) (leaf 4473289))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53025075)) (leaf 25839664226311)) (.fork (leaf 4555177) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 127004935774343)) (leaf 4506061)) (.fork (.fork (leaf 53205321) (leaf 4407779)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4588005) (leaf 15971647750865510403)) (leaf 990414901474535384244131266576)) (.fork (leaf 100617059360903) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 57990033)) (leaf 53332555767885)) (.fork (leaf 53008689) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4538769) (leaf 99509896421429)) (leaf 1178595087991454503742496538716)) (.fork (leaf 100615985488007) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 92919001391241)) (leaf 99517413531813)) (.fork (.fork (leaf 123709085573265) (leaf 106115288703129)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 128107668906181)) (leaf 55958169)) (.fork (leaf 1228113899115946189564484649072) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440477)) (leaf 58006419)) (.fork (leaf 990414902064898750246514917392) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4211031)) (leaf 4522465)) (.fork (leaf 48934106505241) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 762606125262424593148619816980)) (leaf 1247920940039705215139034103928)) (.fork (leaf 444985893593) (leaf 4522493))) (.fork (.fork (.fork (leaf 4325659) (leaf 990414902064898750246649167888)) (leaf 96218475782191)) (.fork (leaf 99517816021045) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 1267728283084220674327277469824)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58022805) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 44964896879) (leaf 118207768879239)) (leaf 5218911)) (.fork (leaf 80814775779332) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1084492905179650891422031331382)) (leaf 4210967)) (.fork (.fork (leaf 53017886822) (leaf 4489631)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 87421577420827)) (leaf 110512261111943)) (.fork (leaf 31339638497305) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 140203773255855)) (leaf 124808194449539)) (.fork (leaf 141304358985951) (leaf 43085619283))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 72018481422339)) (leaf 136901614280857)) (.fork (leaf 56908557) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 648721082183211673325238550535)) (leaf 54494462076)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4243805)) (leaf 172))) (.fork (.fork (.fork (leaf 4563499) (leaf 140200686117047)) (leaf 134705544077493)) (.fork (leaf 18143888236565) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 70926621089889)) (leaf 4407783)) (.fork (leaf 140204578660475) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 43433863536647)) (leaf 58384669)) (.fork (leaf 48933703852101) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 141303956283609)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 931005867666333557036501762104)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 92919001325703)) (leaf 62128917192777)) (.fork (leaf 58384693) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 124807791796355)) (leaf 123710025179351)) (.fork (leaf 4530727) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 86322064891931)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 132506789388489)) (leaf 4497955)) (.fork (.fork (leaf 62125695672361) (leaf 4473257)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 827006209981051255601953849414)) (leaf 95115071070253)) (.fork (leaf 70926621089897) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 55630449)) (leaf 4440557)) (.fork (leaf 66526426865689) (leaf 55990941))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 29139004465157)) (leaf 1064700371882249584611865968782)) (.fork (leaf 1228113899115955198964373258352) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4309323)) (leaf 139103053652125)) (.fork (.fork (leaf 140202833862871) (leaf 87421711769627)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 72019286745091)) (leaf 66527500640329)) (.fork (leaf 136904298930329) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473337)) (leaf 52822711)) (.fork (leaf 647) (leaf 4440451))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 121510330736797)) (leaf 48932092911641)) (.fork (leaf 58384761) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 931005867666333557035696324664)) (leaf 53778831)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 47832447000599)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 96211495673871)) (leaf 1109271653573455062324326301760)) (.fork (leaf 62127843385361) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1143928535577249675704961974350)) (leaf 4530727)) (.fork (leaf 53332689936415) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53332555702301)) (leaf 41877512257)) (.fork (leaf 139105067245805) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 42280214599)) (leaf 53331750395977)) (.fork (.fork (leaf 54663675) (leaf 136904835899561)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4506097) (leaf 136903762043093)) (leaf 891386950410734484999266664488)) (.fork (leaf 110511187435657) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 52642485)) (leaf 53331750412361)) (.fork (leaf 48051224604) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53331750412305)) (leaf 14844816416771)) (.fork (leaf 121506572230797) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 57809787)) (leaf 132505178546321)) (.fork (leaf 106115691372719) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1109271653573455062323789299776)) (leaf 911196409186092209084383756336)) (.fork (leaf 53959077) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4489713)) (leaf 130304007577645)) (.fork (leaf 44535523123217) (leaf 4227421))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1158785629363652716749034913876)) (leaf 673482905652448238364382052360)) (.fork (leaf 56531679) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4555249)) (leaf 4522421)) (.fork (.fork (leaf 55614063) (leaf 119311441666201)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 673) (leaf 4227369)) (leaf 469282267927)) (.fork (leaf 4588017) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 990405230067978467210733617168)) (leaf 53332690001951)) (.fork (leaf 132506789404841) (leaf 4424141))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4243781)) (leaf 74225826193411)) (.fork (leaf 46734143692805) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 673482904471784551806394269704)) (leaf 70925010313305)) (.fork (.fork (leaf 42334217707533) (leaf 4292895)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 53331750395921)) (leaf 52231030431771)) (.fork (leaf 105015642808479) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 45099130993)) (leaf 140202833862815)) (.fork (leaf 50601672770) (leaf 56498907))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4456841)) (leaf 1119161876109595754168954421316)) (.fork (leaf 871577492225609516479488393248) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1158785629216065251710269030484)) (leaf 5014110)) (.fork (.fork (leaf 120407060602907) (leaf 105015105872015)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 822053844696854088489839919116)) (leaf 66526426882133)) (.fork (leaf 52212482138) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53332690001999)) (leaf 45501833335)) (.fork (leaf 140203907735727) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 53926305) (leaf 106115557138605)) (leaf 136903762026697)) (.fork (leaf 4325725) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 95118293082253)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4473321) (leaf 4342113))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 34636696870927)) (leaf 452368769771)) (.fork (leaf 458543538941) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 140202833862863)) (leaf 4276521)) (.fork (leaf 45636067449) (leaf 442032743119))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 132506252353737)) (leaf 4243821)) (.fork (leaf 80823433846787) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 54712833)) (leaf 66526426767385)) (.fork (.fork (leaf 132503030849709) (leaf 1188490447982663666200514658400)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4538837) (leaf 42334217674757)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 29138736029701) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 841863304062557166928214507588)) (leaf 4309253)) (.fork (leaf 4473267) (leaf 4588013))) (.fork (.fork (.fork (leaf 4374809) (leaf 141304358904033)) (leaf 31339772813337)) (.fork (leaf 140204713140347) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 48934106603545)) (leaf 57645927)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 95115071037483)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4571575)) (leaf 4456953)) (.fork (leaf 96218744217647) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1257824460501553204927940493436)) (leaf 955748349207967563039883952259)) (.fork (leaf 4571549) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 40132468775) (leaf 18144022454287)) (leaf 435857973953)) (.fork (leaf 635) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 713101823203226734181090525200)) (leaf 105015105904807)) (.fork (.fork (leaf 130303739125805) (leaf 657)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 16084304263614980227)) (leaf 653)) (.fork (leaf 4506031) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4243717)) (leaf 4440573)) (.fork (leaf 1247920940039705221736103870584) (leaf 4243789))) (.fork (.fork (.fork (leaf 48453926946) (leaf 135804250415303)) (leaf 732911280207620468745741565960)) (.fork (leaf 1163737994057491022556762914902) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 78624276406403)) (leaf 58384717)) (.fork (leaf 1242966761957119472988094644342) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 137996964618331)) (leaf 4210991)) (.fork (leaf 583) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 107212249784323)) (leaf 131407277777123)) (.fork (leaf 135804653084887) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 110512261243017)) (leaf 141302345441489)) (.fork (leaf 54532587) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f940638be298732f944ed8be2986f2f943498be2986b2f9418a8be298672f945068be298632f943c482c495872b0c5f24c2f97ca0ad45f14c2d88e62f92615c0d317c930a64f38be4984f1a8c5f24c25863e2f92611c81b17c9308636a81ea983f1a1429d85850ec209cc466815910d223f4226807497e72fcc0994c1d90060b3a60dcbe310760f34447866b002630661c98518982f2f6c515803505f60a0c0ca86e117b930261bb8b19162e2c4c603878713d2168c5398bfb0d7a30242754c1591c61a842a98b9d173630545ed8a2b050606543708bdc982b0bec01a829d02722fd61ec8bf5040d303e45e8b9d181d304e45e8c0f9266081a608cbf9153e2a7454b8c11153a2a5c60382b7167e2d0c607863c982327a45a08b47056e18f437780bc981f2f9c377825b181b2744605c5a3140130264948418980f2fe41bb80bd0f0e1bbc2d1863d14022d2412d8be6980b25ac31782ba97cf266c5f38a6914d6242c2758087092d2f9e5ec88b701ee1f1c043890b14de13aa601cbff17f2300c2a289d10b4621c405e8be11402096c0438be709d62a445a182b697cf1a342a289d10b4602f44388be698072fe45ff88710a8a02f454a8a9b18030adc59f863c97ff1a345fcc21b17fb20f412d899b17f62ff45358a6f17f12ff65fe82db0e9a20f419c825b13d2021c58a84ea97fb03dc24b88b717b229a44858b0f162213ac4f4865706721d325fdca6d14e22fe650e8bd912162fde3e388b697eb143c3e74bf388ae0ddc0898767144216f406b897d01da22a25f8c45716962d145f84be9917a179449987cf17d12fc652180330c4a2fbe31e8a91056d2fb620c84ea97d705c424e865b0a1e2fa61ec8b99040d2f9e31e8be116922804275825b010d2f8e4ca8be297cb194c5f1c763085d2f865f08a9115320adc5a089e897c318f459f8b47056e2a4c4f44bdf888e2bf43bd4bdd95fe2c0c2238bbb0ef52f6e515835c97b31b542dc4bd786c6158a5eac19b0ac52f4e308856297a30a1c2b14bcf8ee6158a5e6c4410ac52f2e2c9856297930f5c2b14bc78076158a5e2c9f50ac52f0e3578562978309042b14bbf8ac60b1c0e44bbd8ac622840e44bbb8ac60e7c0e44bb98b66191a5dbc22d0c8d2ed6391864697670fcc3234bb180ae191a5d7ca150c8d2eb610587ae975727e43d74ba98d6a1eba5d3c8330f5d2e9627f87ae97471eec3d74ba181d21eba5cfc7070f5d2e763d782b909012e6e3d789eb09012e663d7881d09012e5e2b181e301bd2e562b183b301bd2e4e2b1801901bd2e462b18a4b01bd2e3e3d787b707312e363d7848707312e2e3d780e507312e263d788a707312e1e4d78646970b0c443234b839022191a5c0c4d90c8d2dfe09d864696fb23e43234b7b8b56191a5bcc21f0c8d2dde38c864696eb0fac3234b73809a191a5b8c3d50c8d2dbe323803705892db632389f305892dae32386ad05892da6323832905892d9e323882b05892d9632384f705892d8e323815305892d86323823f05892d7e323873505892d7628680de96b705bc06f4b598bc6037a5abc26101bd2d561db80de96a7007406f4b5188de037a5a7c0df13c622725a6c0df063622725a5c0df09d222725a4c0df120e22725a3c0df0b6a22725a2c0df045e22725a1c0df07ea22725a0c0df00b2227259fc0df142e227259ec0df0f7a0e6259dc0df09120e6259cc0df01d60e6259bc0df11560e6259ac6ed0c8d2cce1ba8646966321bc3234b2f8732150c06f4b2d873206b406f4b2b8732258c06f4b298732188c06f4b2781ea0e62592c8b507312c8e00d8398964329341cc4b1f8dfe0e6258ec38307312c6e43f839896330e6447f8000962f0e641128000962b0e641f7800096270e64028800096230e643638000961f0e641a28000961b01c40e44b0b839229842b14b0983921c342b14b07839225fc2b14b0583920af42b14b03839211e42b14b01839227c42b14aff83920c942b14afd839220942b14afb839221042404af98392142c2404af7839205ac2404af5839224b42404af388520b12578c66705892bbe0e4813d11392bb60e485ad11392bae0e4822111392ba652082c495cf05dc1624ae584ce0b12571c75705892b8621182c495bf26841624add8cc20b1256dc7d905892b66162806d0c8d2b5e16289890c8d2b5632582c495a70b14164864695a30b143d98646959f0b142418646959b0b142b3864695970b140e7864695930b141d08646958f0b140048646958b0b1452f8646958711641624ac18a9e227255fc96f11392af631a889c95770aa444e4ab98f3a227255bc46911392ad6066889c9567277c44e4ab18d322272557c05311392ab6508889c95571b2444e4aa9868e2272553c89d0eb6037a552c89d011e037a551c89d134e037a550c66511392a7e44e810b01bd2a7644e858101bd2a6e44e83c301bd2a6644e802501bd2a5e44e8a3501bd2a5644e836501bd2a4e44e886101bd2a4644e853501bd2a3e44e890900012a3644e85b700012a2e16283330c8d2a260af82c4950f247c1624a858baa0b12541c24f05892a063a182c494ff10341624a7d80020b4c44e4a7b945a000253cc00111ba0e6253bc0010b1e0e6253ac201000129ce0008829073129c60008917073129be00085c9073129b60008405073129ae0008069073129a600089870731) (q (ReplayFast.packedGroup 6 0x2b42238bdb0cf135e62fa84ab0dce0a4c03a80af14721cec43488cd128635e40ac8595059a119c05f8d6189aa2dbc09a4db7998e36da6adc56f1ab535660e18d58982f305c3154bff84f62ffa5f5cd6117d536266c482b29b0f361c32d4d719ac2143a6dccdb911b52fd66b08bf49a5b083c2e9848b07221e9c40f83ff0a4634b46b882f10e82168c2cc82cf1a3a33ac6044dc9859e371e2cc87409b8b0e4c2ca4dc3991a2dec33588991b8321346dfc4d7000536f621a83bd07f936161fb8d849b7721a42264db98ef621743b84db795ea2be40024db5819e36ce0a3839a9b63331459e4d2d9a5a2ffa6d7c4910bf6084a6d6c3930d3536665818bbd177e111c3bd8d9911c536ae3b889d511b621da6d4c52b087a183442e8bdc9b4f282413182069b4b0a9c33d4da3997e1c826d0c3931345367e3c887fe9b3b0bc43774d2f8fea1ca26bec6e71af934de5ff8d3717fa34bc3d24d9b854e27826cccce30b52183422f84bb0de5365e38b87529b2b117c2d44d2b9a5625f26c9cc9511bd34be6908d2f071934866348d209abf305c3158d5e9b230ef41754d8f85e2052403086029b1b0524030894a97cb32cc5f24d8b999204725f1c9e514312f9620a874717ca04fc5f14d8994aa0b846c3c1711ac3358460b829c9af302bc4348d79119936162fa81290956360e373877e9adf35bc3014d818dce0fdc6bfc5f50955304e6098889008135f614980749af725b44074d798bea250c25581590dce35d414982cd00e935de2a686cc9aeb27dc63d86b09ae71e9c40f4d7193a21514259894b1adf018445481490f7e157423a4d6d88ea05240304d6b877a05ca696cd2d04f52cf659e8b8f172a07426b4c10312e9359e4be8d658ece035c2de8a209ac71f3c2a94d618272238a6afc5a911c5357666b84989ab719046acc9ed046e1b642198bfe9aaf28744854d5599c212cc3b38a210b7a035c4be80ed0e82083c2cc85d309161efc1c8855d0f4e11d440f814907fe01840c48603136a0bc401986ef08ae274409985a317c224a45f689e91402096c68e82ce9aa723344344d518a9a072a6a6cb7716662e5c5c88d4c9a9f135c09b4d4d8d4e169468281c09a9731a40e34d49828e047a6a3c2771a8b22a40eb87bf112134ee69d8a691216125c60184b30ece28842de80d712fa03b44544acd91722b3416e4d4398d62e6c1c587050632277440a859118ba2ca45968b70980f2fe460386ef13d22d1c31e4d418ac22c7c1604d3f94fe32a41ab8d3d830a2acc13a4d3b97b222dc07b8c0309661d9c51085bd01ae25f407688a89a7333ac4f44d3793a215142598d358ece22a451080ed0b7a25f406b4d09996e2e1c52e83ab13ba0a9c2c8800d1a1134ce58784ea9a63168c3c382b69a5f09ec696ca210b7a035c4be8d2b81da22a267bccf714cd34a666382cd11fa318c0ab4d279a2a23da692c3a7028e2432691ccd7126a18e45024d21991a22625f6ca7317da2fea5f0c3770d7a0f942d189d10f0e1bbc5f04d0f996e2ddc6874d1f8c16226268ecb13162e2f9a68dc96d03b5346659983231a2e34144bd4d1796662ee42498323101934561c98a669a272ddc5998b8d171225ec68288f49a231fd44e94d0f830e2232686c1e71176277439485209a170ef421a4d09911a14b45b84d0792da0e9a682c9d30fea2972681c54d0ad93406353880c99ff1fd41024cfd81b608143fa855e99f71ca448689dd12da22ec1d381e718e618ea67cc69b19ef0e4c0094cf58756135c0064cf394ce0e4c52c4c0996322c5c4f48a7315322fec2758c0908322f8449486ef19de1af2678ca0113d130365488a930c7a27a43778c0c99df27442d14ced97f2151425981be99d7280412d4bff837e234c0d78bfe99d32e6c5ce83d9040e24cc0814ce799c61dea5facb9b173a2fd2672c4bb0c1a111a671ca2b0dc12f6e5ed819499c321c45ff4bf9817a2fe25fec8f117f9337e36a894899bb02644d94cdb8ce20bba66cc7e3095d335e08788ce99ab16240fd4cd387a200ba668ca3f0dd5333e1b9886c999b14fc0d44ccb92c2187a664c2970f05331e22880b6998b27243434cc3860a2022660c4cb025932fe1ef8046997b27f435c4cbb866a20da65cc50302c132de49185d6996b094c3a24cb388260202658c0f1116132be2b881de995b292437c4cab86fe21e2654c96b0c5d329e1508796994b151c5f14ca383662f8a650c62917c5327e14d8be2993b1e3c5f14c9b8daa173a64cc6d5048d325e36a8408992b2f8c216864699272f8c04a8646970f2e1c5f14c918b0e2f8a647c1f717c532361e68be2991700b45f14c8994762f8a643c6e917c532161b88be2990721ac5f14c818a7a2f8a63fc1a717c531f616a8be298f72f8c3e08be498f32f8c2468be498ef2f8c0778be498eb2f8c0ee8be498e72f8c1d68be498e32f8c00a8be498df2f8c37a8be498db2f8c1bd8be498d72f8c3b7864698d32f8c21d864698cf1b5403d4c6593222f8a631c64f17c531861688be298bf1b541f14c5d8daa137c1cc4c5b94062f92574cae917c931664e58be498af1a245f24c55860e2f92629c4cd17c931460978be4989f23b45f24c4d8b3e2f92625c21517c931265f186fb17c9311e5f1838117c9311643d8be498872f942a58be298832f941518be2987f2f943cc8be2987b2f8c2318be49877) (ReplayFast.packedGroup 6 0x3a7e654873b17720c8c71d8d129d3b34146b04e9b99a61f7a737cc631cdd35265c78b891912377c63183a71a9213ea74ccbed0b46300417881be9b1f32cc4034c0d996613225f8cb8519521074172863e97b32e1452c8b870682338a6b3cd670e8222a410785990ba62f645f887bf04b604cc2ae8c0d08ea363c0df4d1f98d232c412c8d1e9c7f2ecc47a4bf191522fc43df8e3f0fd13a5e52c8e9587261e02749c3cb05253a463e18d609d1f13f446687250ec13a366188a87001e3082745c0f9020e0482699cb411686301470c87091aaf31741de881494df330408a4e478cae0b6c24b8e4714de29ac6ab4e479a66391a700c7a7103e0ffc7004e8985da2fae0c1823101a22fac1c34e87870e11c26b3c8a91ace33b2742c6cf1d07024c740c5851b1314ec6adc68514f329e42058d5a981f05746078b071b11303e6cc8c0e94f301143a083dd14f134ee69d87410b322c641674c03837e2c446014d3b837e2c4469d4a799c620b3a6e3c6f31b5212ea5eccd1d059d33ae6758dc717b133ae58b82ce97c306fc5878c039c8e12cc6014bd9837e2c3c69d4bf797ee2f625fdcbfb17c229b4538805e9c9339fc72485a29cff39fc6758a7914d639f273fca731cf627a273eca1d17cd39ee73d8e7d01be24fc1cc4e7d9cfa227443280de9cfb00044ad83989cf739ec73e80010c2e0e6273ec89d06d2037a73dc0df02fe0e6273cc613050a208473bcadb19622b0c4b28c4b0b7d39d6669831710261f7a739ccdb057d2fb668e825b16322c5c35e8a0112522fb44f44d559626391c60184b3037d2c1666989aa99c732dc31d4b019c621d0402286850a76161404986cf168a2c04197831d12ea33a425d8ce30ef62bf42238b050c1934065c68b891a01338e671860d15fe111a582cce316061dea580cb3f1602111c7188741008a1a1429d858501261b3c58288a90ef6355467189750c1a12ec6744d55968a2d0c5a08819063a28641978761153a06fc466863d10d202bc6aa4e719982162a737ccc7171e2e240a08ca1105d39b65988b4518d232a4736843f145e223c3848a5d063227742e5859116e22f145e04e6d894233da735c7e70c1633de6588c69195233dc4474e69970a32a400988f70c7e0b940254e678ca20e4259eccb312492fe65fc82b699c32cac59685e69c172e6c5ce8e0b07b12fbe65682709a6f2c4c16785990e8232b40df8d2d1a6e249c1c64ced837e2d2c5a284b319da33845f74d5981da3562662ccc511462cf2732cd7b03b5398e55182269cc31d7c63989ac97c30ddc603845709d604cc20c8be11251397e50085de99e3063c578825e980f29ac5398a79152a2a6c50e8c0117ce301c2d1825b168233c2603ca951536301c15b4e5d93721cdc56a4e5b8b8613ba72cccb30bb1395e41a842a9cab206450c4e538ec22332728cac304712f6e5ed86789c9f1b5410c4d53815e1d846a94e438d420fdc2fa84ab0dce1dfc5df8a77059e04a40df85d31a761d042cc80af10d223343b08a1913ca0cbc6088e43115139366608b8b171a0bd2725c4c3187a19fa714ccb11c5134065d98d009c932a5454d8c0102261d9c51085bd01ae25f407688a8981f179424e838701a208c40c182ed0056186c47388030efe0b3c3738c0f0956154c2fa86a107ed391e07b8497116e242c5348bd89c8b1d441fc4e438f7e39061788e3f8aba35b66b686029c7b32f45098b210b6136ae223877b10ba36aa600c37713a21e1c3778c009c772d2433984310d4a05a45f34e39970e32dc4464e37971a2e245dc8655101938d66b88b4b0f9e154c45487bf0ba6083c0578869119a1d8450c89e5160e0cba719c20f0ba538c65898d3b037d302e5c38cb712ed30365a78b4d16962d141bb8be1181a24a415b8bed0f0e302c4f44c3f80c630fc42b4e2f995204ac3e4884e9acf03b46b34d5b9ab622a2716c4d7075538ae5408659109d33de67b88989c5320ec6904e2788f631d44c04e25996220ec70d4e238ff619340904e21801a0a9c09b8e1f99ae2ecc157808d1409387666b8bb3055e267c5024e1b98d2226467b8c049c33382467c8c049a370e9c68d8c049c2f32b40904e1598aa16fa697ccc7171e2e246ba8a1f1a5e0812709cca915ba166c0c24e11850619e2707c1a510b6260a706cb870c7605144464e0b840e35c43e74e0997122e2c1144e07992a124c5dc88de9c0b0c6452d8b9e9c0732ac4004e01831226d26c0ccb7170e223260ec393112d36261978d890462060c176802b0c36239c60e877f182a36026ffca6b1b4537f61de833c9bf7366c4264dd196ea061c6ef4d25996e2e1c5058d251ba137e665b8b870a3a02341578557140a37de6a7800c9beb12cc670863c9be709c46f8cc1914b1373e65b8b870a22124c6e74def96f62d1c5a481871bbe0e2c52c831908ce20545338c5d0c1634826c6c4751b1a0e326f6c3bd016537ae63188fd0cd5366657f8d9897bf12ec21e860d10ba2f7a674c8e30de6117c2d48ce89bd332fc1154de7902626b26f2c71704c5378e3b0810c97d32fa42a94de1917a154a6efcb87196e22326eecb8917161c725eeccc707392f6e1418bdb19c62f726edccc714c537662a681d49baf303c2a94d859b0a0b3a6eaccd90ed9374e2fa87e1049136566ca88e29ba3282c2904dcf8a423496692863a9b9b22a43df855c9b97))) (q (ReplayFast.packedGroup 6 0x19f41358aa09f4319f44dd4f9f8cfa0de27cec67d12053e6e33e86809f3319f42fe4f978cfa101a7cac67d0a093e4e33e857e9f2319f433a4f8f8b9a005c6224f8d8b9a17b45504e638b9a24047314f8b8b9a22fc6104f898b9a291a7c3c5cd0f613e162e686be9f0717344c74f818f4a115c2694f7f8f4a27445fe4e5f93d21a941f281689c8f27a43528e5f1c8d3df63fa891917813dee3fa8011173d3de63fa899318f93dde3fa859116e13dd63fa82b116a13dce3fa869718b93dc63fa88389edf1fd42424f6d8fea1aca7b5c1e118893da61938c449ecf090c56a4f6589ea2b5274fca4f1d3d3d8e48a8e9e9ec3050c7314f5f89c2398a7aec5c71cc53d6e49c8aa09eb305ec5504ea588063a927abc7d118413d562bc8c209ea7019c6104f51894a2c2a7a7c15517813d361958bc09e9713e45e04f49881e31f27a3c3e91e053d165038f029e8706e45a84f4192e62d4279fc08514ed3cf63198c5c9e7721dc4ea4f3994121d4a79bc1e912e93cd643480ae9e6722b42ae4df388ae04ca5ffca2117fd2fde2848bf6998f24a45fbc41917ed39a666b8e689a93331c6a44e19997a38626e7ccd11b9d34265ba8d089b5332c46d44d2f99a234ba6f3ccad1bcd344e6548d129d43316c7504dd1995a31ec63a8df31ba1388e6568e229c5732a47154d3d995234f270fcb791c3d3cc66688a1e9bd732b46f54f2f99921fca796ccc700093cae66580c89e53332c2324f2799ae2812792ccd70e293c8e66b86c09e43335c1f34f1f99a20d42660ccc105e93c7666084b49e3733043f54f199982235a78bccad13813c5666582a49e27334c2544f119952156a787cca912f53c36654863e9e1732a44474f0995b22412783ccd30cd13c1666e89a49e072a944224f019952213a77fccc900453bf665988e89df732cc2ce4ef9995a1fea77bccc709f53bd664981e69de7336c3d54ef1998e20ba777ccc702ad3bb6663832c9dd7334436b4ee999a2214a773ccad08553b9666885209dc733244624ee199920efa76fccc902113b7665e83f09db732f41144ed9997a015276bccad0cd53b5665e85b094ef29dc24a4ed399b6289a768ccb304a93b3e65981629d9b33742134ecb99a614da764ccd310c53b1e66d86429d8b336c06d4ec3999618c2760ccd114793afe65681209d7b33440fc4ebb99a20f3a75cccc703993ade66d83549d6b336c36e4eb3997a0242758ccbd13513abe65e826c9893312443a4ead9982117270accd701f93a3666b8576980f337447d4bfb995209d2755ccbd0be13aa665489449d4b29dc4234e9f954a220271dcca90a35302665485f69b4b32a40c24cfd9986224a600ccc10c4d381e660878c95db31ac03c4e35997a1c72545ccd700952f6e65481c096172c2c5194dfd954a14046448431030e37444228dfd0715338e5c38ce29abf2e4c667878498172e046054e6395d2398a728ccb11ca1377e6448dde9bbb32f46ee4e09997a3822706ccb71c1934866588d209aeb331c6ba4e2799b6389a674ccad1cc1319e59b8c66984330c46104c3f99b630fa725ccad1c95310e663889f18861592566ccd7159934fe5738d3e9a1f2e1c6874e2996fa38a2705cc891ba139ee73d83fa9c832e1c6448ce29b7b335c19d4bf599a6288a6d4cac318aa288a608c1bf16962e745898b9b1822356c6d48bf51b7a154c11d8e4113ca092450c8e0b0ec21cec466836e9b7b3a046ad8adf0ce632a45c58b8d08fe2fd42a98e4113ca28643b08273119a0dbc39d8af10ed636f45cd83d91d0a279450c8761119a21a4057831d12ea2b7c66b8ce9173a334c4e182071abe2f6c66b8cdd04ca15dc4e180ac9b7b35746de8cd50e3e3334459824902b212d4751843515160ef4384897a98230cbc60882f10c0601840a484750aba0f6471a82069b7b335c6688b8b171a15dc6ae8cdd19aa1c7c1248131096a36f41a84d1999522e345c486731a3134b60ac89431199382e38f8adf0fda335c44d8b4b173a2bc46ae80fd040e337470585531a5a02bc43488cd0ec228644f28b07065d34b65cd83d9138611146698af10fda335c3d6847f19522d2c0df8b8d1712357c1978d2d15da2bac577838d12ce1e345be81a3194e34640b64d5f9d0a3a040df8b8f17120c744f28975143233a40818e3504e624cc2ae8d5f08ea34b40a4838d17b601840568603193a323c1788e0718020564459871b19fa35d2703cb09171a2e2468b8e071b4a116a720cd89169630541fb85f5037e2c4c08687e10ec221a450c80af13ca083c454832f0ba61efc7208c109803356c53c87ff16962c4c608832f17da168c5528c0118120ddc22b813307ca38ec6d4847f17ea154c4f28a190ec22334434836f089a3a7c03a8a890f2a3a8a6d4ce85063a25d46748da9097538ee74287ff16962c4c608832f063a25d467484bb1b52356c5f6837708ae134c5bb8ca9181204cc1f28e3b1d4a1e9456f8b4b162630441978ea917da168c5528c010f2a0b0c06c8cbd1856331c6548c0906ee115c09983e51c762ddc5c58b891d5605440338bfb180e1aec746838d046a2b0c0d88e149d5718fc00983930d3608a466584dd015a316c57c81cc9d531cec1b788cd0ec228644f28bf50aa53a9e26b86049d4b036465e8ca917162e2419b88130c7e33e41144ea395e225e43b5841a9d43331c4bc84a314c5) (q (ReplayFast.packedGroup 6 0x36ea871ccbf1ac143867d8839498a3314482850df8362414286ecb3521113cce6778f331ada436c59f8d9ca1b7407c69850d99afe3cd480690d7218234b286bcd7f1e6a40340078d2ca1ab06c475250d3a02634c2866d01f219943465b98c8f1a81433e6fa901d15222fe2866cbfd218a3dfa865cb77191e347a864ca6d14e2431e50e902ca18b2a446ce4e859caa3a1472990c39e6a359a860ca87185a3d4a85fce531bc6356c0ff8dbaa17b2c2c1fe8ee897bf14ac5ef50bba01635a285ccce51606339a85bcd71201142d66958d64a1673cd4856509d802630643848fa318c22cfc5f7909f21552bae3fe8ee295df2bbc575909d201942c67bf8bfd167e3672857ca9d1bea2a5c59f901d17f142b61078dc90ba635bc84b50ab98c23b5a854cbed1ef5429654b8bf9214a2a748098d3117da360c6ce85d31add428e6b68d832145429e59b8b3917dd2c567088dcb1776339a84ad0951b39391e7238b150d4a1af40b44b1596222c545f350a59cce3802851c5d31b994286643903aa13f271483b509d82da2b4c497509b990e2dcc1408277213340ec6798e38a12f2a7454b8e98a12b407c59f8d3099bf08d466f5093a1262a7c54e8a97203e36745a48b47167e39f46988d38a1272a7c54b8cef17f242465a18b411a7239f26c9cb7b170236345f08c031cbe39f2686caa3192634326e1ccb118d2370a67dccb7170e33ea66fca1d00be337a60dcb7d195a306a70dcb7d1962386a692cb8319a234926f7ccb1190e37ba663c05f09d6242c4f483e5198d2fde02f84eb12161a940248bf69caf32b46418e569c4b2df46468e249bf3335c5bc8df89a9b32a45d98d4c9a472ec45bc8d2296132c240a389bd1b253bd6551856b05be3bd2847c3bd08c2030a846cb090fea12fc6c94c498fea1bc46244f098fea139c784508b8fea1e4c061508995461fd445d8ef4a10f2c240518d92a10b2c2433d8d92a1071a7c78450818c5a030a83fcaa30f9a3bd283ecaa302023bd283dcaa309363bd2730ccad0e9614047304e1d90462de470e4e0f98d232c42838e0ea0f32ce465583029c072ce47015077967232ac093507599b21822839ccd904fd41c666c8190a0df32ec5c5828ca0db32ec5c581a0a0d72b0c658872aa0d32b0c6588a22a0cf333c5c980b8a0cb32e40734da395de368a6f4caef1bd1418e5758ccd0a9141865758ccd12d1417e5758ccd06f9417665d8208a0b732d43b25059999a2e442ed4a8f99562a3c452505799562a3c165505599562a3c0715053958632c45115051958632c42df504f99b22542826ccaf0e61412e65788d4a0932e2c65d8614a08f32dc5c38556a08b32dc5c38976a08732dc5c381bca08333541da503f999e2e4c310503d999e2e4c229503b98d232c444c4d4b9962352a6a0ccb118d2350281cccb118d20b0281bccb118d2158281acccd1722095a819cccd17220592818cb91199a1d2265fcb8d197e2e5c3cf502f971a32fc5cb82aaa05b017c275890b0d7a331a633cc2f0fea1cfc6334c9b99722e2464d4c9799722e2464b4c9999722e2464c4dff95de37fa815cad90ea205f43ae502995b217342f7875ca04f2b6449e875c95db135c2e88aeca04b0e4c1268aeca0471fd439e8aeca043056c5764c0f9152075c60786510e1535664548d5903ad399e4548c0f1ccd35ce1c68d7307fe148a5ffc38d17fe035c2de4d9d837e367431e4df59bea06fa700ce01037d407e0df82f106ed40760df84b30a89406e15b87a50c4a134a5fec2b70f4a1e1c5fe5019856e18940994e8787b201043e788889b0f0f641978d871d0d405e1ec80411b0e1c0a6b1cd6307b135a66b483d89d070cbc27e8e8313ca016a80ac32f093a3a1a5f1cbe3065d3a16742831d065d36260ac82491b12250c0864e819d0209cc0ac4beb97d619b41244de38492378c6c44d83859e360c0945013806618f2808c447015a18343f84db99b72111a708ce1101593a2639284fc9d271cec03a8e891d25403e39d807514f228e4226500d8e7628e40574d5b9ab60dbc39d4dbb80ea36ec53c4de591c637941034c1791c61ffc60b85a89b2f365c471500b9266081a6b8cd71040d4026020849d0e05401e02088bd111140163ff8877018130863a8849f1841400e3a88816a0031d444104c458b860ec46224a758b86028453a4fff8b8604146104ffd8b86009a7fdc5c30d953fe62e180769fef170c1454ff58b8609125e0c147105a2f025b8c147097a2dc27f9c1470d213fc60a38a649fdf051c30e4fed89ae1a0c0924b9f89ae07645cf4feb89ae046c5b84a7789ae266453b4c5d89ae1e6c62e4fe989ae03fa7f3c4d70be53f9626b88829fc7135c01f4fe189ae0cfa7efc4d708a93f7626b845a9fb70e4c1d48b9e98fb0e4c03e8c7c9fb30e4c0658c5c9faf0e4c1ac4fd5872609ba7e9c39310f93f461c987b49f9f0e4c1484fcd872602ea7e5c0d505c630827e4c0d5033d3f1e06a823295ab26c448d8ad49f8b26c428a4fc393620f127e0c9b104b93efe4d883209f7b15ac1288c7c96a315ac2a88b509f7715ac0da8c5c9f7315ac4af4b0b877a00845854fb7877a172c5e04fb5877a131c0924f03877a0cf47814fb3877a1e8c5a84fb1877a1f1453b4faf877a14a27d6c3bd03553eae1de80e09f530ef44b84fa7877a1b8a7d2c3bd09e53e8e1de844a9543) (ReplayFast.packedGroup 6 0x406488a8a971aa546265f6901f21b637cc8c45067894e419a89fcb9117c644fa5f8c8c10af63c9c7328f0c9cd32de46a88d15061e004c7348bf11e4d381e16b871f0162381a718c6a107ee35fc718900d1ab642b48984c4392f2310a8d6d1531b39466e8cd9108a3571a841fb8d7f1c6235f485690eea35343ec5ce8b9b1ae23a1a5b8cc7116e134c613b8e38a25b2fb46f9912d1a61440632f9100a34f05d40468b009a0300347ee8b811666340277fc6551dfd46964438f1ca3472dd45c68b89176623d48d0c2990f1637646bd90450fa63c9a8cfce2d1e1546566838e409c433064855513d96f22ecc3538e3f1a261e2c172913c9c6f328c71b86551fba4212680c6a71a0238848ca519d808639dc6a2519b98ca265c8c891999dea13028cbcd0720fd465620b8b00a3270b5c75e5191971e2e246328ca11de144ee6b081310c0244ea896d11115ce063c896518fa22209f48c4518d807a328c843518b9c3a35128aeca8922b946268888add230f44b4888518599ea411285ec1192179460e3e18e9122e60a628c0c9791d6145fe79182e51e1d45f65ea8ee8a2f7226c0a88d5d051241aa8bcccfb1dc93f365c28b131916338c5ec800d1f9a34547168c051e1e317c2bd81f3206d343663280f31a1945de3d48b8510260cdc70c5175970a44bc04d818d1a063c3a8b9cdd91dea31cc6715171950609f45fd516f9fba41ea8b6d04505b21474580516b884214445805169990e338a584cce3208a321c6a38e1d9cee3632889c7c3166a2ecc88982990f163bd46bd8c7b1c3a2c24580516795ba45960958f00a2732e2c5c48b13062e42ac89c8e4ea28f37342e9820f1e6a394c5f18bbd177e451a8b1ccc31ac1430e8598dd32185451e29983c1223d38460468175068238428a7ca9b1532453c7258c25228d36d623b8b81190e36d274cca9b153208f474c914b046936d635d8db4a2c3407c7c050b38d420fdc7188de31ba642ca897cb8b171a026c8974e3f96662e345c486a71c7d457e5d990f0a2bb30ac3ca8f5c9c57166c715515b9942047c7f88ec4a2b3136c6ed5153968a454a8abcbed212e436c5a28be2a28344d48a08dcca2ab44cc5218df32032407c5a28b3f1ada404c8a9ca9d2285454647e8d2ca29f315475f514da08e33cc5e44db58b0637766da8ddc9d2f3a5c77d514b984a4526543904e9d3306ec7255107a20e3a628a3c1bb046941665dd90589a4f3c8c6938bc89c9b18e472651459696450e5f18dcd2283394c2e98f35041d44fe66685731eba30ac74051159be6373488a513d9af63c9a89dc68f1a163c6a719d103223a44d47298e32a2730f2476a5137971a2e246b08d5aa26b2c1c6cc8be2a267399c700513197c6394a897c6391e392b2e29983c1118e2c5271dc71f1c2930266048acb1c7544b65408bfaa257308c5448f5ca253309411a512797da33bc57ecd9d1522436a708cdcb1c222bf467351259486406c7c091239522404a6d4cadb1b51448654489d71eb9447e6738ce4a23b2e745cd910aa2372e2c5c48edd09a23b5288cc71f1ab9445e0958c089b6b36d481c4d538ba62f8c6a9820ea22b35b480f5113971a2e245d988231019444658c8d1d16262fde72f8a6d14e229cc5fb510f984a413a886cd711d0d442e6b88d62a16f2e7485b4e339e6a38cc6e65109982a0fdc7188e811a5a42ce8598be2a20f2b740958c08a20b2b740958ea8a20743ec5ce8b9b217544062f48b00a1ff43ec5ce900b200d43f657284451d1943ee7188e551d0a394c8594eff971e2e246518ef6a09f15647a9508f9866423a601d08914ba3c2a5e4c281206d2db65db807315d9427e5a48b471ee543de5cc8d62a1f3323c81b4c1b8e662b747b287f71b4941be77a90da979719cc78550838a3a411a824cb4316823172848cf8121222ff2761c953206d429e5b78b65191a20ec60280131832429c5b28c8d10762dbc60280131a2a40e45d08d0309da3f5452e8f711cd6386c140909d1c5a1c2446083b912a615ec7618b8d162e41248418ba117962f145d88ee5062e204c5825083a10624c42c1906f195240c4631803d183541be78f8b9320de133c7d9506f9f5a342c7d390f520dd412658b8b65191a345481c8ba11fa630647d79049177e2eec7d99083126207cc2c190f919d20cc487b5049971a342c5c58f1d171e2c5c5c48b65191a345481c8ba1183a3f547e98dad18323ebc7d68d911f4e3e8c824909f17423f547d68b6d16d22d2c7db8bc9176243cc63e836d1e0640fc0278a0f1609427e84f8bef1806420c0f9904f171e2e340f985831dfd41266858f1d17423ebc7d68d911f4e3e8c6468ce91dae3b6c63d904916960cc47db8dd5178a2ec47398b04a0932e8481e90772092413c0f98c031e113b0e5b28c8d1a2a40e45d08e04a1eb2d2c7db50f99f5e43e4631836d21ea3b0a87ccbef138a43de5ac90731ea143d63458f02a1e730cc1c9829f0185300e5de8f40a09329bc8248ede9dff318c1b68ec31dfe1fe478e903c9dff29bc8248efea0df3b9478f834320ce41bc78e4be19aaa2f846018f72a1e318e479350ef9b76394c3508be307ee359c6bf8d7ca1db36745fc4c1fa03a37d459f8bf894f3307c53c50eb974e053c4df9070a1d32dcc3058c8d124e40ec6e0cdc117dd42c680f90b0a1cf394c6f181231b75439640982231a5a)))) (q (q (ReplayFast.packedGroup 6 0x33fc8d28e6f162946be666908ca3a7474c88e91552222440c6ca8dc70e6638cc6b6901f173a35c458390fb17da2e6c71891af167e354c86d8cc322462a04743913f141646828d7d11d1c62440c6ca8dc70e6638cc6b68bed19de449c6ce9107234e46ba8e9d11d22aa44448818d951b8e1ccc7198d6d173a35c487d8bed173636bc8e98b3f21b646248c78cc3129e045c8d58e871a46430a8e9ca83220636546e387331c6635b45f68cef22ce36728dfc6731702321c35d8d0f19ea3c3289bcac302a23d941019050a39f2e043398e0b19ea3c3a826cc8718fe2f3c82685e6a36f0cdc77fcc891c1637c46f54b71907640e28d1ca5907163a547d68efb1e060be408c903ea17743ec5ce8b9b217538fe88e8e3116662e045c38e3f23462ecc3c58fdd02ea344c74e835f16e1346e5c086bb1a363bfa8dec00d0e0a38b467f8c05237a1aec8db5193968a44745f18e531e6a083c2e98a9b153235b480f8b331aaa35945f691931f0226748a791291c9636346a28d471956222c6438eff05023a0c0068a591fba3a548e791371df5464e5a28b3317024474630916f001a1c1471690891e1e33344cb809b2212430c2be84b723253a76006911d1c622ccc5c08b8d1712383471c84a11e963c3c5c88e9ca26f027c5804d0d96622e046308c89066e46c4602916b220229740ed90891a0e3fcc6864d33a23a46ac8a98151047a2cc45c08bed1aaa2e2c5c48b13234e36d46c691b11f02453c6658d33226e00346cd8ed519a646fa8d8cb811c820cdc68d51bd999646f48d85001a002184a77fcb81190e3bfc6714d0d9c1a2f1c60351bd968a332c08391bc9f9b322c8808ce296d332245988b81094209dc84e8f0aa06739bc7628c9d206545f68d8917d1ce5419e16c9066a39347240068d4f22d62e045988e2d1e1e0b947938bb116022da4250857b180a37642768a591fa63f7c1c58705170e2c645898b9b1f9a317c6438d0d23a62d4c079803118923ca45858c7d013e43ca686cb011d2a3f3c8b58b8716322c4c5cd8ee51a1a3ba45a98c49042e2f5463e907923a1474e78f9089042e319479451d19df643ca8d9cd2d1e693bd677a91cd0e0a3e0463090889deb2d144c2911d17da33bc80f8d9d05ae47347c08c611912390477a8e0d19ba13048d951cf971a2e2420b8bb9101938de62a8ae5088a414a8b7d16f1c81303e6078d3198fe34c274dcd6d203e2cc45a2823d170244745f68d55171e2e2474d8d8d1c6e44048b78f81239a453c8d58ccb020e46c488488e1132e35d271bcb45223a2fb472090451f0214748a78b01020e2ee471b9108a2df2e345c48c61191238345808bc5178e45bc4064e9b97022e1c88e8bed190e338c71c8e0d1cda20ec74d4eff96622e046348c871c7238342508b011e1e2f146844e9b8d763a6a8d9cb011d823bfc8d95031961235528cecb3117022e1c88e8bed190e46745c0911d17da38b46df8e291f0247348d584d1206242828cec00d19c638e47068e6d1076134474dcf81239a46aa894ce4b189a0e248948ebea2af469c5988aa319a205445c0911d17da33bc5ce8b9b1ada407c6ce91571ca63cd410785d3226e00343828d011c5a353c7f38cff1ee23a6c0a88d6d203e447455191571ca63cd410785d3226e296460c800d1b7e38b4382909716622d144c28b811aaa35945f685c108ee430c8d582d7239a3e046308c891c5242246c68ccd1d7a332c1b08ee7233a3a0a74dcf0f180a0b947938f231762334c8df91ab239a3e046308c891cd2422474d8e6f206547364ce8e98a397315482850679dca419c78f4e7595ca02ac82951778f5247240068d4f22d62e045988e2d1e1e0b947938bb116023c8c6698dd909da3f9c6df8b45223a2e745cd8e2922ee39d48d58d0d1dd2442410b89791d06066475851c9a2d61ea45988b81208a338c28e84a118ea2c047878bb105b238b484251c7a2d61f0c8bc51c5970244746aa8e29066e363422291aaa38708d40d8906b088a305c85d51c19a1a44228dfcbed1aaa36d419b8d8d1b523e028ded191221138a641d8e29206315ec78551a598ae1de48295137a34e2c246aa512395022d2c88e8cc3129e38c44db90c3160e2f8c7299123001a0e2c7ee8ea7226e469466690f520623d72891c23d1502061c5ba8bed1c1638e47c08c4718463afc05a8f5ca2ab37cc8aa9123203e2a5c8a28d6ca06319548184a9f81163afa53ec99d1d7d354e88e8b4b167e354c88891891ada2a7c53e51bb98423d7a757ceaf04963a0a883cd6d1546441a53ecadd17f629f453f82350b3630228dcd1311da9445e5739116a36f453c6c650c38d420fdc86151b5829a160c6de51b38afa4422584cb75161235928d8cb8b173a2e245cd8d9b1fce3b54704830b1e0d460e8b59182a34b2e2c5c686012349460e5ba8b35171a2e248c151a197662e0c5c68b89234235828d7ccc3166a468c541873322cd465e8cb8e40a24744cc6f9912322a944c66cd800c987730ec61c8f64a06330ac8844e318d420fdc6bf900d1ace38c25f8cccb1ae92a7e54f91449cd320ec5c290a71cd22fc481d4d2382622d2c5c58b8d0c023c6c3b4894d1a163dc46bd83fd1a463df44cf8ee91e3e0fb48184d1799fe39ba8a1cb4b228534be1918b4b171e2e345c48d751a5e23846e284cf1fba345c7a75143a12e450a6a9d1331486) (q (ReplayFast.packedGroup 6 0x35b48198b3f21b645748848a8923a6305c5788ae9220e407c5ce8d7121f635545cd8adf236e3e04611912b224233347438f63173a35c487d8b9b17da38cc6b69033167e436c8818d951b8e407c6cc911d22ba44248db8f8118464484743912b199a474c60b8adf15e2441c44d81510de62c0c57f8d55171e2e2466180d9047646ac8618e370e3e36346ae8c871386343c58a87050e36460a7b1cf632066441c5c0910323a6305c6ca8dc7113605443798e3316062bfc6aa8e371b1a30446438ce51a1e339c6ec8421099e381a7b1d1ab237e363462a91369c0f13b478f518399fe35d28dbd10323a6305c56f9033220e2e047198d55173a2e6c6448e0b236e354c00687051b1a36fc7f38cff107640e47378b04a067441c8e991031b2a371c4c2823d1c6635b480f86f31b322e746b88b0315fe2c1c88e90fb17da33bc6aa8b9b224e367459890331c62460c88e90331c6238cc6b68bed19de367454d8a99224e2a8c883910323a6305c6ca8dc7130a0b0c3d68b9d1ae22bfc57c8af521f62e6c66183230db613c474390c323560b5c38f80b11c0e3ab46f4891d1f3a08d437b8f63133a309475e909d20c13d8e8198e331ada2fb46778d9d1536440c8e98c17198636546e387ad173a35c487d8b9b220e447471883231d0e1b6c8618e071bd213947fa84f123560b5c058871f1d5a24741258adf224e054480f8d5516263e045b48d8d088a41ac73b80a520aa3d8a8c1d1831d0e464c8d58d0d1a363e046c6914f1996022c083919b162942761c78bdc96d332245988b8110762da484d8e39213a00346df8e28a06738cc6b68bed19de367489391072206474c6ca8dc7173a35c487d8b9b20663bd467d8e871d362e746b890fb173633ec743911d239a46ac5f68e331ada407c89390331dea45bc7c09107166233bc6ce8b8123a6440c6ca8dc7047a46f46aa4cfba23a47348d58bed1c6635b480f912720663bd48b78f81220e2cc45518cef1b3a2e048818d951b8e19146cc8af7160e2be48b587c319f63b9478f8ccb0a26333c741888b1b1547365f68e331ada407c89390331dea45bc7c0910716622a8c6778d9d1702440c6ca8dc7173a35c487d8b9b239a3a647438ccb238d45be8838b311702474c8818d951b8e0b0c6cc8b9d1ae22be488e90fb17363184686916f23561c148448ccd0f86265c7438c4322113bd681991071c6635b48938b3117da33bc6ce8b81203e440c6ca8dc7173a35c488e90fb1736330c19186db09e2178474390c31dea46aa819ce331ada2fb46778d9d220e449c5988b812206474c60b8d951b8e054411e901f0de62c0c57f911d1aaa2e2c5c49033225a3e048988bed1c6635b480f912d1f0240cc8839127166233bc6ce91031b2a371c6cc8b9d1ae2447487d8b9b239a3a647438ccb0faa45ac8e05131a356346c6c6914f1b52332c66980ab1daa44c458a512da066440c8e98c1715e2441c7198d6d224e2cc45c0911d1aaa322468691ab0ed644b46c68c691076429c6848c04a06738cc6b68bed19de367489391071702440c6ca8dc702a208f480f86f3173a35c45818aff223a43ec6aa8b9b20663e048ce8bed1c6635b480f90331f0233bc6ce9127220e447488191351ca63cd410785d31b2a371c0a886f31b322c0c57f916b01b240c48d587051d3233fc66587d5083e44248c88b14a33b3a1c8ce91cd1b1a46ac8a78da91996022c6698b15223644c68988fcca067330c88191d3182e2b7c57891071c6635b48938b3117da33bc6ce8b811b2a371c44d901f0de62e746b8911d21f635545898b9b18c232248198cc32206474c60b8adf1c6635b4883912716622e0488e91351ca63cd410785d31b2a371c44d81511aaa45ac06c823b206246ac861800d0e3e38b46df8d5d1c5211146c650339d0e46746c6912d235613442008b69218638e438f870514b2357470a8cff1ee2422460e8cd319ba2b2c34a9032a25b440c8e98c1715be36546e3844522f5441e88191d3182e36546e387331c6635b480f8b9d1ae22c1c88e915521f62fb45c58b8d17122e6c8888ae7220e2cfc86d912d1502461c7188cc32246027474390c3227e44ea883d10323a6305c6ca8dc70e6638cc6b68b9d1ae2447487d8b9b224e441c7198d6d17da33bc6ce910323a6305c6ca8dc70e66063c88b51079c62441c66186df23063a1a621c57d1885474e8e98d33223a38c43538e3e9a67474c7198d6d203e440c6ca8dc71b322bec57a911d17da35546d78d33167e436c574915d221246848ab91031b3244746ca8dc717da38cc6b68b3f21b6457488491d317060e5c80f86f3173a35c45818aff15ee2bd487d8d5517361ea423b8e872356275c890912b187a3e046448e0b001a1c146df8cff1cde2c5432e8eb719a61de45b88d8ca2af440c6cc911d1b2a371c5f68e331ada2cfc86d915d2212474c33981871706407c6438e39001a1c141c58e2d1e1e3c345b7883b1bf23e0487a912b02ea328c8d751a19b1a2b0c56d8d53234134ce8e9911d220644d47298f35041e174c6ca8dc701ba38cc6b6901f173a35c458390fb17da33bc5cd91271b3a2cc46998e331ada449c8e991031b2a371c5ce8d7121f62e6c66187a922ae3a1a699cd3322ea32f485f91571d0e45dc8e451a19f02308c62a8f689aa7440c6ca8dc702a21bcc5818aff223a382c8db87052356) (ReplayFast.packedGroup 6 0x31dc3938a1b1f7e3e2c73b838f1ab23a046a98efb18de2f5487a8bb91ec531de5408add17c63a1474e8bfb0e9e41326e8ce0b001a37246958d3b19d62ffc6f78c5c9bcf382c0068d3b19d631745c790ef1c1637641c58fad14b23a5460c87051ee200347f38ea71fca366c6a78fdd1a0e061c6448d2b1502359c5f18e85167e33ac8378a1d0a0210c40b38dfd1bde30c46148de71ba233a45f78eff199e2ffc6658a79141e1a5463b8c6d1aa6356473b815102963efc6e38f8b0e4e19bc65c90590c1e23045148b271b2a409466e8ebb22f940965ba8b871b2a17948128cc323063eb45ba8b87198638d48af8de3207e027470f51839c6a365c8af9007136e378a812ca8115d22b746d28bfb100a1fdc3a78de31cba3a1c292915f15b2409282ccf3f02461f7465f903f20b23582843cb3f17ea344c6b24ebb8e9e0c4c75d4e1f9c3e367a8afc9cd22be3c747838bb721ea3ddc07d908696af28746634d4998c6088c76b4d2f9b623bda7d2c85906ae401c7d281751ef93d8e32a9086a2570e3c7c5504d9b2a45f274eccc310b20bdc1ab90071bc6457c7d2cd9f1b2d3d1e09886011dd607d47a34fcf900a3f3a8d1c59b1e01354e1ad8d8e9c532b746b38be319d639f45f38a7f1bfa04c46f1880505ee36943688f9d1f3e37a46004def924e37ba8e2cc2f18c63d4c1c78e8096ab30b45aa4eeb9dd20c347754c0197c6333c09885a11bc63a0c40282f70496300283bcdc91c9e34ac6b28c791b9234ac6b2906f166619cc5bb8e491a7633ac80e8cef1d5e2f9c3a58f0b03b6341c7054c79a03a3dfa8bed0070bca402c5cc8e869e130c047d84f6995ea2bec7b44b55871e30843248db697eb40745fc51398e962ddc6468e6a9d5f432469c4e4f9b9239248a98cef1a56359480e5153a192391a5c7cd35215d41be35083f71afe356c8068e531ace2f8c8578d651b9234aa689cdc91a5544ce8998d131c6635b2899d133223a4554888906f17da33bc5c78e31220e2fb48a987c91ada407c5ba8f81160243ea5c7cd9d1c6635b2837d1271c6635b27e7c2f71b4944360a8873315ba45ec8358ad30eea369287dd0fb173a2e6c8864b0198c22cd43e1916b232d44ce8998d131c6635b2819c659222146063ea9180a26744cc5f68cef223a4554888903317da33bc5809133223a3f3c8aa911115222a745418bed171a2e245898b4522a62cd43e1916b1ada407c7c08c8918c241bc84482990982273c0c08705171e338c8848ad716ca2dec4068cc3122221548d58e4f218634f44bc90ab00ba332c1a18ffb1d5d3f3e8938e331ad92c066ce8e331ad940ce8198a83220e2fb43e490ff1b2a44d46e38e530e663cd410785d31b9a35b480f91271f0231846448b01182e2b9c0c78d3ca06736747198d6ca183003c8604b01966a2e0c8d38ce3001a1c146a790890bc2105c70f8b00a26744cc6898e331ad945b656e8cc30e5a369440290c2a2e745ac5ba8dd922da45ca894c7ad123a3a941448eac9a27441c5f68cef203e36746f98575222144ce8998bed223a344c88e9155222244a481991ab1f9e447481991ab22aa444456e91291c662de48aa9111220e43ec5f68cef1aaa2e2c5ce8b89173635b48938d9d0f9232248d38ddd1c8236340068a5915863f7c6cd8c1915fe2c0c8818d711d0e365440991390de6371c76a8b1502a2315c5fa4fcf9c662b74541910717da33bc6b691271b3a1f247e790ff1b2a305c6e3818f0e6634f27e7cc8916ea31846498b131736204c8b58e41001a1c1452c8dd91f9e306474a8c1d09da3b9c7748ee516aa0b645808f090a3a45f410b8bd518f231bc83b8c0d0c1e3dda819d11d22aa44445f68cef04fa40ca8e9cdd322bb20146d24ddd8b0627fc6ee5129a23a45548888bed19de44a48ae9102a25336747198d6c9a2744947c0901f2026454c6b6515d95062b748838ab3198636546e387331b4940ce8198add150634f43998dc71b2a440a819cd9d1c6635b25c7cb8f171203cc1118d74a1ab247486a5107973a2c4c88e91031b32441c5c0903322ba38c40c386731666344c5f68e331ada40cc59f90db203e44a4883911d22ba38c459990330ce6440c8e98c1715be2fb47198d6d167e436c5c08d951b8e226c0a88d99173a35c487d8d551736382c8e7800d19860c8c36d8e2d1b7e3a1c8618f0b238a38a438f8d8d1aba414c6a98ad3187a46dc88451299f02308c883915d0ce6061c88e8e31152a2a4c88191d3182e44d47298f35041e174c6ca8dc702a208f45818aff0de62e746b890fb1aaa35945cd83230db613c474391ab133a38dc72591291d7e36346558d45188e31641408d0f23462c52689cd131e1e2d845dc870903b638b45e08fa51ad6341c74e904d208946de1898f5ca2bb2fb47198d6d20662cfc86d91072206474c60b8d951b8e037480f86f31b322e746b88b0315fe447487d8b9b22ba44248db912b220e40cc7b191b71666473a895cf81184644ac8908ccd03ca1f2c7438d2f19961c6c1f68b152356270c7584f63a206366488e8d951b8e2fb47198d6d20662cfc86d915d2212318c64491b7220e2e048e98c17072e1bcc5ce8d7116062bfc57b8af521f62e6c19184f10bc23a1c8d59121187a3d8c7378141194213046a48d7716ad3d8e58a8acb0cba3ad25abcb571dcd46de8818d99223a36546e38bed1c66))) (q (q (ReplayFast.packedGroup 6 0x412c82d8f93158a0bf4766803911d63acc70a8eca9d9b3b047978ecd034635727c9cfc7012e01747fd86d11f26286c3938ad503de40a43d082ad1d6600e4760502b9f12371c742902b0c162dcc28390a1072a3ec41808d95182540ae877912b15fe417a74ecf0117f620146f190e11a62003452c838b1b7e353c74a8fd71e06350477d81310612273474e8ba70b8a41c281ecdc91a5633ac73e8ee117fe2f9c7f48d67152e2f8c3058b730862061c643903d163a4262586cb0d20560ebc82f4a7d9b8e365253bca371a823544810503d8c162dcc56e8659150a30c46118ae9152e40f440287f721c229dc5428c231436017453e8e5c94ef2fec82088590eee3afc1e387d51eae308456a83af14ee3d7a81ecadd0cb22a146188c2315d23c04622805c94fb3fdc53e4c4595ea2bec6224ee18cb22a146118c551dc239dc0a58fbf1f06398c7c5872712b2410475f889520c93b8662a8add0cb22a145348c2315223364780877520a2243c7df8f9712b2346a66ccc2315221b4402e8f971fee346a8cdcdc923353c6656d8c5521bd3bd677a90a0a19340ec77ac30b206d466e8cd8b3f17f240746898d64a337392483b8d3b19d642d46978eaf1cfa2f9c8cd8ceb1a7639246978eaf17ce39f483790b5171e359c77a82590bba2c8458e8de721de432462a8b350fce2ddc6128b8f17c63c6462a8b77184a2cd45f189651cee39e42aa87e5121e388c7ca8ccb0faa0eec5f28e811d0633646af8a5d0e0a198c2a08f0f1dc20c8c36d903c9e33356413b8c7f1a621c1452c8d071abe3a547408d530faa0e3c6368e2320fe1ddc6668f871b6d43266fa8d2b1ac93bd685a8ceb1a7639246978eaf17ce1f9c5bb8e7d20de2cd478580131a2a3bd45c790b5166a2ddc3f38f0b03b6341c6988d59184a392469790c91cee243c5508b77166a1f9c78581db1a0e34c46ac9061156a2ac478c8c7f1ab2259473b890f1f2a2bdc5f24f1995622ad459a8b770fce3c2c0ed8d071c7209dc6ac89651cee243c7ca8af717c93bd66f3860b2141466e8a9919b14fe2b74612906f1ace15d48b38727143601747df8f8b1fee309461b8d5918fe0d6c13b8b75166a2e3c5f18d310e0a29641c58d5f1d2a3a041c790ef1dea141c58e8de71aa63bec62a8c6d1c463c5c844898b082e3a0c04f8fb69deb30dc6ac8ef519722dd45c78c5520c2414c7118f171ab2334c4648ccb131634c48778e83001a1ff478c4ef5a136379a8cdcdf51a5635928a7c259190e39aa68dcebf1e2e262c5474cf7990e33da686c5071e06300487750e1a1de439c28390e121412f4667f8c7f1dde31bc6518d8f1efa37b47dc809f07161d647708bd1208d464e62a90531192388a61bcc4d0aaa3c5a78ccd9b1db940f681e851d17a241126afcb3518ca265c844506198aa39dc2aa8fbf12b23c5a83bd0771fd241dc59390611b9241bc5ba8c891c92359c69d8ceb171e42d46978be318c22cd48a98eaf1cfa2f9c3a587e720b23aec6018f0b1bce356466687c3082e265c3848a5d0026076c4b28c4b1d023ea46858fad1a2230646838d7b1fe630b45f78ed71c7239047068cab13f62c946658cb50fa6357c78c90ef071e30da6edcddb1e153e965998323180941565998a8b1bb738b4644800d1c712a2e2788c04a33f467c0064f1989e21a5478c8c0717662a2c49d8cbf11e930de73b890f02963e547c38ecf186e376a593cdc9209b41347bf5061a0ee3fa483b8dc920de39246b38d3b19d62e3c69790b521923abc6308e7d17ce29fc82c8de720c242d482c8de718c22e3c5f18b7519122c9c6958d651bea2ad4558905520b2379c53f8b3518c22e3c7428b7519122b7484487c3132e3a04616838f22563d4c0a58a1b1b8e39dc69e8d5904ee1adc1ad8e39001a29646a78e951df63a745e68fa4a0ab1c1471c82771ab239dc4b2890f1f2a2bdc5f24b2794fe42d459a8e491a5e43245c78b75164e42243828e3904ee356473b890f1f7e2a843939166a0c343bc0b38ebb1ab239dc4b2890f1f7e3e54550872722ce2ad45588af717c9381e58e8ee6a0832a0456e8f0117f61fdc42c8e5d985230c45748f891cc644ac72e8a77961a417a7f4ca911b92374270fce1f1fd23f842f38a770602410270fc12304f229da8afc6b71aa5460e616912a9d772dd464482770d6e38e4812cdf117dd2c9e53f89971d0230b41c7912b1842286c8b38f58a0b32cd46308b751912182c71487111a2a36fc8448a59082e38347a5508b9866422a8dacbb323693d8e09182791f6142d685a8bf49a5f33bc826d0b5203931de493860b1a4138a64938d209ba334d46fa4de79a562ffa63ccc2d210f0e3c7a950779b9241dc8438d2b1aca31e46e48de71c1600346e48d3b19d641bc6e88c5d1c16296460c8c891a5635945408d67171e2f8c7248d3b143a140480e8c2919de38a450e835b163e35645f78e7718c6052c8958e809c533abc71481871c1600345ba8b8f17c62a04644838b0e0a3dbc67f8a5918323a546fe8a1d185231dc2808a1d02a247147a98e7717de3b9c65c838f1ab22c7c7408d531df605e46378bd51b6243d432a8ef698ef371c2808d4f1bb23a1463b8bd11f4a41343938a1b1f7e3e2c73b8cb9071e35647408d5318c631bc77390f502f21954697504d95022b747428bfb0e9e413263bca1d185214045408b8f17c6) (ReplayFast.packedGroup 6 0x309479a8e53199635e41dd87d51d1234b477190611b1a321c12c8e6aa2c7458c3f38dcd1aca2ccc5bb8e5307ee17742788bdb0e1229740098d0b1a2234542d28bb7215228a41808f0921423c6c6558d8d1ba6392c56d8c5520c202c44ac8ff71a8a3efc47290511d1202946c85163a1de458c6768d65184a30c47298e5507ee2b6c62a90611c4635146a3823d12b2184c3bb8ff718fe371c7df90511c6e02943ba8f3915d62ef45df87e719562c744728e9f1a9a3a24802841115fe36e2575cedf159e3e3a8b1cd8d190e0964735504196862d047578be69dc3182c77a4da7986e392c6a28cab05f23bea79ccf371e72369c76ccb991ad13b7e5ca8b91184244ac65c8d2d1dbe0a6405f8fb91b8a354c6378c6d1ded3b7e5cb8b911666394c72a8d61043a1a9c5db8d9f1b2e35a26c8c07f1d3d3b8e6768d65172a2e4c5bb8d451a8e0d6c63f8ee31fde1c146c04fef972a2e4467f8f7b00e635d2771c8e5088610e47718efb1fde10926bccccb0fce2ccc5bb8f351ca60fdc6bf8d7d0bba13c45ed8d790e122974009885f1b2234446d68e890b4a1ff45db8edf1db22e9c8544c538d420fdc6bf8d830ba6314c6e690771e6a394c54b8be319da29ac5488d6d1696367467791531dc236345b98b4f169a3abc5f3860b0cb235945df8b97172a2e4c5c88a85184a29a48378c872082321c5b9860b184a3bd438883951a2a34446c8919b1a8e31348b186131d7e3c5c6658cab13162bac7445041a1de41045b9860b0cb22a146128f351ca6332c1dd87d5133a3a246d080bf22c60ebc7af8aff20bd41068208ebf1c9631346558d451a8e466c68a8e951b8a3f5c6a08d531df631bc6368ba71fb62e8c51b8ef720e234b4664912b0e722a3a820c6130eee39148204da19a2a36848508b21163a3b8a8b1cadd1c8a30845fd8cb922c5314e35083f71afe360c2e990771e6a314c58390e298a71a841fb8d7f1b06174c83b8f351ca6314c5838be29cc7357c69650e1990e2dd45a48b47030e3abc71c8be7001a182c6df8ef4a1c7321c5ba8c2514d6394c35083f717c62d145a58b4d169e2e445ca8ced17f235946e68d6d21b636748a98eaf207a29fc2ba8be7143601747c5860b1fee32e461b8d451a8e466c68a8e951b8a428477a8b1d21de354c8958c6f18da3bdc6965095a12a33ba74ecb350f860f8484487291e613ea610685a11e05314e5ba8c2514d63cd472983f71afe2d145a58b4d169e2e4c5ca8ced17f235946e68d6d1b1a367486d8adb18aa3abc8a98be7207a29fc2ba8727143601748308fbf1f163fdc6a28d472326388c78b8c7f1afa332c4c58cab23363a246d08aea9e272e3c5f18d3519d9466e52c8e38a07b2b7453f812b0aea3c028b2cadd14fe45927c7caf515f63e3a83bd077207a466a67bcc4d07123c5a7c4c733047a3d4c5fd83c71d7d3bd66438ef4a07b41bc6e48d2b1aca40746778a951a763abc81e915316662ddc7f48ceb17ce10c47c4860b04b233da7c4cdc91a562ffc62a8d65203a33bc54a8d3b1d5e40f48a98ceb1cfa2a145f38fe91ace2a5c5f18e8518462a448378f8901123c4c73b815102963efc6e38f8b12b232e4629818716662ddc21884f10bba3c3c3848a5d0026076c6d68d07208a36547d48cab164a3a7477c4fa99a223ea42188ceb1e063c24609813103fa438a629d0ef22563a046298cab041a438477c4c539b8e061c5998b770862314c5998b77086200347168f0f064636548be4c539a1e41146398c7518a60c8c2b98f0f0e1229747818cff02223bba629cdc71b2a45f2789c1871a562ffc62a906f16662ddc2188a6917c635641ed835b18fe34c4006870514b20e2c7168fe71d2a3eb47818f0b1e1e354c77d85dd0d4e0c8c36d8c6f17aa43bc81f8f7d199210e417c8bb91ef63c4c8118b6d19723a047c587d50eee1ce45478ef89f1334ac5ff8c5516ee10c45428c23152e41bc7c4818720de2ccc5bb843117c60f6c1ad8c7f1a6200343828a59071638b47f38e951f5a3c0c7858f0f1aa63bec2ee86a706461b6c6378bd521de40fc7be843905f22ee47bd8f1320462db465c8e811f161f546294f899ab239dc0a58fbf1f12398c7c5895919723c5c75f8a57199622547418cf921de267457f905e961b2a147c48e6315fe417a8ddca8511ea169465c8ccd237543861dd8e829d3b332c76d4f0994523c2267ccb3309e217743fe8f0f19f23b6a629c7771d7d40f66e48fe919d62f9c2188e7d150a30c46958d67152e2f8c6118ae920de196456e8ee117fe2dcc305903d188e314c6268c591ab20f6c74e87331eba3d4c7808bfb100a1fdc8708f6510b20d5c1c78b0c9d3b0f6c0c3860b16e62b7432c8431150a2a5c5f18e851b8e3a741ed818716e610c454b8be3152a1b447ce8f9f1bd23e5c6c0909b1a1a0e2a7cbcc23150a286c7c58cb90cb2398c6668add15d230c4368805d1fee1c9c7e08f970c162dcc7708a6915222a5c656902b062603147408fc70a6220143fb90e115aa32f442c899d2052392c5478cc91ff600343828a591b7e3dbc67f8e951fa635046d88efb1aea053c7954ffba08e33745668cd31a821c441ca8d511ede33fc6f686fd1b623bec6ba89131e553f1e7e3809700ba3fec7fb8add1862286c7c187271f8a3f0c7e086d11f423e647cb8f9114d2419442c899d1c962a3c57c8af71606)) (q (ReplayFast.packedGroup 6 0x182c5b98d370e22345452c90e90d6e422c7bc8f7d17863902688ca8304fa34f270ecb071b322f8c7298f351fd237246958d651bea2b7483b8a831a5e392485a904118c205443998d3d1cee09f46ac90ef02ce3aea6f2ca7d0e662c1c6cc8be31ca63cd469d8ceb164e37246978e491a563abc8a98d651cfa40f46fa506f990641ba6dccc891c1942e657f90b8954f2c8c5f7506f8d6e2fba662ca5d19fe1c247d58ef7198a3bba795cb7d190e3832629c6f31b2941de83b8c530d420fdc6bf8f2b19da35946c185d31b9a41bc6468c831b1a351455381511ced2a9e79a8e531b56395288cd1191ba537de6fb8f269ca3312c7284df79bee411a728c9651ca141be7958b4f169a41dc79a8e530d420fdc6bf8d830ba63c6c7578be718a641bc5538b331b7205443a58b771b9a33b47358e1d1bc936e67298dab1ca92a9e83b8f351ca61a841fb8d7f1e56424c5a28b4b1b06174c78d8a6b22a629fc5a78b4d1d5e2f9c6e68d6d154e2e5c5c98b9118a641bc5ba8db9124e182c6908711072a34546df8d111a1629644268ffd0e6638e425087d314de1ccc53f8add0d420fdc66191d31a7a36948778d9d100a2fe46e98c291ce23d4c592838f16a929be6b08a6f1972374c7a98fcf185a35346be4ffd9e6a394c6d58e549b733cac67690771e6a394c35083f71afe424c5358d830ba63c6c6e691531b1a3cac83b86a107ee35fc6c185d31b72314a6a6cdeb1a5946ee65c8f529db31f243a78f8c9b572efc5de8aff160636ac79b4fcf95ba3f3a8e9cadd198614948e94de596ea33b46b28d451a8e34c475d8a5918da3a548af4db99e6a394c72a8b4516962ef45df8aa719da35946cc8b4f169a3c6c7578be71b723cde79b8de51b2e3b626dccadd1b9a35b45ba8f3b15fe2c0c6738db902a239dc6a28d470d6e46ec698912b14b23a548af8c6d1d76059c87791a520220c5c6a6917ca37705443998a7f15ba45947808bfb1b3a1dd43fb8bf920a241ac6148c57187646ec5288ec91ffa409a6a6c7c90e9e43b2629d0771e6a394c84986a107ee35fc6298f2b1b062d145a58d4ca1a703e404490d29f932ee47bb4d919d7e262c78b4d4d8ba635bc866512b96ea32246a28d471a622c3652c8c191d2a3b9c636915ea37729fc56e873302a23d4c5fd8f0103e21dd48354f2ba0ee3cd47298b0717c52d566968c6317dd3bb66d88eec9af30f1c7a95163966a1f0c710507d8a02382c6f88ce89c433184710907ca1271a841fb8d7f21262f8c5a68b4f1cfa3abc78d8d830ba53abe7578a731a71424e8498d6d1b9a360c2e94c538d420fdc6bf8d830ba630946188a6b195a41dc79a8e5320de314c5999163152e2ba45488a851b9a2f8c6b68b4b169a2d3c5c88b95172e33b46ce8d6519de3abc5f38d79155a453c6c68c5516aa1f9c5998b77184a13c42ee8bdb14ba076c6888d071ac234c465c8d451f16052c73b4b55a1de2d546968f2b1cee3e3c0a54f2b8fce2ccc5bb8d451a8e0d6c63f8d31001a1c1452c8e2d19fe3a547e98f0f1e160c8c58e8d8f1df631bc6368eed1dee01cc85484390fde3caa6bcc6a120de41dc79a8e5318a6458c54b8be31af22d3c5a68a6b15220fdc6bf8d830ba637346b68b4b1b3a33bc7578be70fce33b46b28bbf177a2e5c5c88b3316ee46ec8778b0d19a244ac6238c55189a36346a28d470c16096468f8d4d072a354468a89d9002629645ed904719861b6c66e8c071ba6364465588e51c963a247e488af012e3b02895cae9184a30c475f8f8f0eed2c365488d7f1b06174c6e68d6d169636746778b4f169a29ac7578be719da2ccc5868c55229e3632586ca85184a3afc3bb912b16193c6e6778f1b152e2a446e68be31ada2d2c6ce4d919bda3bec17c8fa6a0db2b6c8d24fa79f4e37b47d88efb175a41b28ddc7e7150a2ccc5bb8c2509e217745ed870914ba34448dd8d61176e32e48548f8b1e121ddc6558e4a9af32d3c5a68a6b15220fdc6bf8d830ba637346b68b4b1b3a33bc7578be719da2e5c5ca8b9317222ba45998c2518623cd47298ccb1af20eec3ea8e891a5a36442cb8ee3229e363473b8f8f029536462e98b4f169a29ac5488dcd1ada2d2c6ce8cef1d5e2f9c6768a851dc631346c887e7172a2e445bb8c25190e182c12c8d1f0e2236cc67f8fef1aea110c65c8f3f1f1632ac3bb8f169b2336346268ae9184a30c473b8f8f0295458e8378c530d420fdc6bf8d830ba641dc79a8e531e36458c6c88b3316ee0fdc6bf8d830ba630946188a6b1e6a2d145a58b4d169e2e445c98b95172e33b45fc8eaf1aca37345f38d6d0fce367455a8ab12002453c6c68c55153a388c11e89590c261ddc73c8dc71f7e35146a38e3718fe34c40068e2d1e162c7476f8acf1f1d40063f38dcd1aca2ccc5bb8c2507ee35fc6be8d7909e23c3c00981db1a2a341c7708d311b1a351462a90011ced36465838be2953b0fdc6bf8d830ba637346768b33229e36347298ccb07761f547448d2d1dc639dc4b2890f1f2a2bdc5f2514f96ee453a800d0011c453c6e78d8be3153a37346b690949e372d146b790daa2c72c1c8378c5316662ddc35083f71afe360c2e98c2514d641dc79a8e5317c62d145a58b4d169e2e445c98b9719da2fe47578dcd17ce35b46ce9163169e29ac5a68eaf17ce0fdc6bf8d830ba637346768b97172a2e4c5c88b3316ee) (ReplayFast.packedGroup 6 0x1adc7678d58a077394c79a8d671a7636bc81d504d9ca63cd48e98b9314d641348a98fe91b922e3c83b8b93229643bc6758d3b23a63abc5f390b517e2379c66c8f56a09b394c79a8dc90e6640f46fa8d2b1ac92e4e5c9904d1b56394c79a8fe89727424c7298f3519d634ec7ce8b9f9d5e39f27fbca870ab22d3a72dce5b1fee3fd45348c55173d42665bb82590c16321c84c504da09a3cd46d58e52a1fb2bc43b590fc9b5739545838dab17c52e5e7b68bbd172e2e4c67e8c071ce22c9405490e919d242a463d8c630d52326c8114b4f9dee39da5a6c6a107ee35fc82090a517c62d345a790059d5e2f9a610cc25150e3082826d04d19d634ec7ce8eaf17ce40145bb8dc9216a359c5c78be320ee2cc43a587e71e1644e479c8de6a0ff2e9c8384f3998c21c2452e8013211230648378d591cee052c8c18e8101063eda694cc871a512fc6598914ea00b2c9c8028d671b9233ac69d8f9d1d5e2f9c83b904d1bca42d45988bf1170242d45988c25171e2f8c7428a8714da29ac62a8cd921de15647c58fff02961ddc73b8e3720da356463f8f5b1e7214ac07c8e2322fa1f5483f4bf1a29e379a7cac7e71e19336666c85dd18aa2cc455a8ab1233e356473b8965121e3e5457d8ecea00b359c6e48b8f17c63a146758d3b1f3a3abc5f39077209a379485a8b311eae43bc5c09005184a2a1c2ac8f8b0eee052c2958c5520da39dc71b8ebf1ab23ce44ce87d518fe41fc8be5005a29e379a83fce8101e6319483f8d0719c6144450586c3200a2bfc8084f579b9242d4598914f1bce2a5e66c85dd16623094830919f1ab133666fa8d2b1ac9467e5c087e7233e34c2826d04d19b22a5c79a8e5317c636ac7424cd99fd2413276dca951ca61a841fb8d7f1b06174c78d915315ba37346b68c2920ee2a245518a97219a196476d9077152a2a4472986a107ee35fc6c185d31e36454c6e68d6d1546433432c8a9717c62d3c5a68eaf17ce37d47e18d8d172e2e545c98b911aca30a45448b730c161a841fb8d7f1b06174c6e68d6d219a41dc6438cd91dc2383c6a384a10fa60e544708c4d1a163d5c50d805d23063e2c7fb8d2d19722fc475f4f57a2ba3d5c6e94edba1de45c62ac91711ffe01727abc1231ce133666438ef51a2a466a7e1cadd185230c45448ae90cb231547e18c5514d21c9c66c8fbf1ced3f0e78087750fee41447e18ef79f16052a826cb07209a3cd47298e551b562f8a5cfce771a3541366758d3b1f3a3abc73e904d1b92359c535915317ce379483b903b1b5e41da754c94f1d51383e6df8e0f1a8200a45cf4d299c723f6e0068a591b7e383c6a080291fb5466659a8c61132e46646944dd1957e37428c1ca87001e30b47c54f6382ce3d8c4a08beea2bb2b7408b915ca07742d45ba8c8918c2324c81d90b515ba31845c78be3150e460c65e90ef21ce34446fa8d2b1ac9460e85a8b7519122b746308b8f17c62a1c7e48d590d6e0d6c75d82771a62059c006870514b237648778fe31ede33fc60c8e951fae09f4773915f1df62fec6378a1b1e9a460c740814102f2020c8388db117323bda81dcde718d2249c305909b20761c4468a8dbf211629647a48e4117863d2a873cb7519123a145368a6b0e4e286c7df91831cee3a046ac86b71a62296460c8ee71db2088c8be4cbda16a322456e8c61171e2a1c5368a6b197a059c75d8d591896259473b890f1f7e3e5455087270fca2ac469e8ecf1986045c61a90e71eae32e40078e8114f237ac6fd8eda9def326477b4fc994da29ac73b890f1f7e2a8439391649f3f1c447e48f9e9f37204c8b14f9d9b9234ba826cdc9209a29ac8e991531f3a36bc83b4f9d9f3a35946e48d2a9f3b33ac69d91d31d5e2f9c6b38dc9171e309483b8a871bca37d45fa903d0aea286c02e8f8b1fee156461b90ef1ab23e146f38507213530862ac8c209f3f34547a74fc19b9234aa7e1cadd17f63c041c287751ece396c8284f8598fe09dc1ad8be3150e309481e8a1b1f16003c7408c650ab243bc65c8b7500ba3fdc7c287271f863f047df86d11f3e3e747cd812b0aea2b747428a6918aa41448298e231b223c5c1448ccb1d0641746558abd0ffa3604543894f01163ab47648dff15e23854227825e9b0345f40798d8117a21c128e9cdc91a5d37965838d9917c6394c79a8de51b9234ac6b2901d160e36645f18e531e6a33ac69d8cef1d5e2f9c73e8b3f1b9234ac6b28bf514fa474c53e8b071b322f8c7298f351b9234ac6758d3b19de3abc73e90771c923dfc8a590ef14de43845ff4de59bca2c1c6cc8be31ca63cd453e81511fd23ff46e48d2f1c9242d48208b310e9644e470e8de696ab1d2c28090771912382c52c8c1917de318c8608e80a07f43bc5078401207d474e6149077151243048278e8121de059c77f4a6f967e37246958d6517ea30a46188ae918aa3da269bc73318522a2432c8add1ea63d744428bfa9c3b318475d8e771ab13ff60a88de516ee2c1c6cc8be31ca63cd469d8ceb20ee3fa45938dc91a5e392485a8eaf20822cc473e87e7229643bc2ee914f1e16379c0ed8e771a0e34c46ac4de5960e36645f18e531e6a37947fe8a7d1fd237246978e49216a454c8208e1d1bce182c5b98d371a2a29646dc4ffd94fa37945838d9917c6394c79a8d3b1fd237246978e49216a454c6498c61208238746f38c69191a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c79a8e5316962c1c5f14ddf830e377c64490249ec741346e48d2b1ec62d245a391d31d5e2f9c7e58adb21322ffa7e5cf63209a2d245a391d31d5e2f9c84c8fcb1ec641346e48d2b1aca40745a48b4723a63abc5f38bff1b923c4c5aa8a6f1efd3f2e7b1904d1b923f2c6958d65203a2d245a391d31d5e2f9c6f28fab1b8e372483b8b7718522e3c0c38f6b1efe14043a58c891c1637f483e800d14b20e2c7168c191d2a3eb47ca8bef11a231b48af8d591fee40fa7d5cbff2133061c84c4f6b830e2ddc6d78c2915d212c47898e53171e2a1c59f8f6b1f56394c5748c29030e3dac5bb84b1171e3a145438aa51ffe30a47298a871c6e2bc462a8c2915d23a145438c3101b2396c7b3820323963e3c0a54e379b76156477b8e369fff3ffc6148a8701b211dc72d8d9f1ec2401a7ffcdbb0ab23fdc7ff8d591ec20f6c1ad8c7f1a620e2c8be823b1f523e9a7d5cf950e1229740ed8fab19fe3dc46838d311c72302c6ac8c7318ea3fdc5a790ef1972003c7408cc5178e40d41f68fa91de336c47784f618112275c7b050079b2e401a72dcc291cb602248be4f6b98aa2ddc61885dd163a36ec6108ff71ab231fc6988a591d2a354c6198af51ed53f2e8268dc9167e2fd46958d649a6b34d480e4b93984a3d4a7b1cdc9209a2d1c5a48f63209a393c6e48de51726378c7e14b93a09a372459f8bf51a5635927b1cbe71d5e33bc69a901c9bc714046958c2915ba3c4c7299077150e32246f78e0b030e2ffc52c8c191d2a460c0a58a1b1cee45746ac8de306b6457c6368ebb1ec62e4c6dd8aad0e9e3f2a8c1ca8723063e2c740855918c629e47734fc39b9234ac6b2901d19de30a456e8b8f20ee29ac59f8aef1efe3f0c5ff917121c243ba8b8ca8722e13f2e13e8a870ab23f2c34e8fff00ba45746ff8add1b4a329c1e9806b19122e3c7428f1316963fdc6ac85f922fa30046db8f451d02306463182231dcd2bbe80e8bf50cb23dfa826d04d1f3b424c7298f3519d634ec73e8f9d1d5d3e8e1258eac9727059c5fd827d1b7541565c09054969b2dec69451999abe06040b3919918ea37aa826c6a107ee35fc6c185d3209a3c6c5358b4d1e26372479a8b9301ba3e8c577874b168a2df46468e6b1a3e1c4468a8dbf1eda004c4268f95214a352406c823b1a5a435c64d8d7d1ba61d2c64687e70c162df468f87111b6644e45b783951bda3ebc6df884d1e7e34540098f951986296465690991c821f4c2ff86c31b8633a463d89fb164a3a2483a819904963aac66990231c0942965778b4514d6413435083f71afe360c2e98f1b169a3e8c73590a51a162e4a79fc6b720de33a479f8c7b18da3bf48758bad20463dea685cb7d0e96323468f8d1500263e546df884d14b235444ec83a3072a3ebc685913916d62dbc388860b0fce2ef46348b111e26372479a86a107ee35fc6c185d31e3641dc6f2909b2132390484587d3172e2df46468d1f1a2a2964720874b2136004c7ca8dbf109a35444ec800708d60e547d787111eda37ac23b8c0711961a546748ed713f62c9463d8edd1de6325c5cc8dd4972f35f45cb884306823ed48578559058630b426d8db6a15f34b46318bef1ef227ec5928ca520ea38127dad17d1ca938167da8e049cd736bc83b50a5991a2df43a586a107ee35fc5f190a5166239aa676ca3712ba3dea5a2cfa314d6413435083f71afe360c2e98f1b169a2bbc5c98b770fce2d148528be319da37346c6904d0d420fdc6bf90a517c633b46b28aef14d6360c2e98f1b169a3e8c83b8daf0e963c4c6e48b930ba6054486c8e7718c63aec6a24b458e96174c0a88b45166231845f18f0b215e004c6e68d65183236348378e771a892bbe35083f71afe360c2e9904d1e3629ac8a98add1e26372483b8a87172611fc3998daf15de41dc6d786a107ee35fc6c185d3209a3c6c53591531f462d347898dc91726059c5c88c8d16e6182c6908dbf109a37ac86c4b919b5e3cd454381510e661a841fb8d7f17222a1c0a887330d420fdc5a28c6117c642bc6e68d651b1a39dc8ae8d45172a374a5c8d0a517c633b46b28dcd1b1a39dc8ae90d91a8a374c6318b9495df35f413e85591a222bbc7a98be318522d145fc8dcd1ada36725cacc830d6e0d6c7b14fa3a09a3e8c35083f71afe41347898dc920ee2e4c5a28d830ba637346b690cd229635f46768d65177a2e545c88edb14d63c6c5a68a871b5e387c7708d8c9f472c1c5f14ee198d22ddc2ee8b11170e3b84643909b0e220e546a88d151b7e422c67f8fa308d6001c4ec801314b23e5467180d908ee301c4658fb11eda319c7a48827193e325c7028e0386023b727d8cfb10b5e32847018d751de6263425c8e049c772bc456f8e3a9f6333fc30587e716ee17747d88f091ef63294014898d204635d45b787dd17b5387e61285d302a208f41fb8adb18aa39dc8e58f5321b235146578cb90fce2ddc2ee8d471a62467c006870516be38b467f8f951aea11dc6658e1f19563be276dcf131b923cd435083f71afe360c2e98f1b14d61ccc8a98edb20762d145838be2a0772fe46e68d6d219a40f46ce504d9ca63cd483b8dc91fd242d46758d3b23a63abc5f3904d164e40ec3a58b311ace2ddc3f391391e163ce46f3503b9ca63cd47f491d314d6454c6e4904d164e33ac69d8eaf17ce41dc6f2903a9ba337443ba90e91956) (q (ReplayFast.packedGroup 6 0x311c62b8b1517b2371473791091b6e1ee475c5143a2062c2419b91431aaa314c85c8c1721fa38cc6c64bdf97be372c0a88e7598ae39d285cc175011a42e287eca7d113605446298cdd15ca2bfc581911d235643f48d28e31162a2ccc88091cf224d450e7198d6c96132c245c091431fbe38cc6b64fdfa23a399c5f6901f1f0231546d48fdf1ae61b0c8564fdf9b2a440a8a1cb091626450c671800d1fbe317c8d68e55001a366c6aa8bed173a2e6c0a891031c6635c46ca8d6d1b1a407c5728f8118aa36a46b990531d0e334c26e911aa35b29f488151619b5245828a1cc8b188e35547198d8d1ae636548814d738de6371c0a88e7522ff2bfc5818b149b53441c5f6808901f24252584d11d220e2fb47338ac3220629f489a8c1702a2394c79a820f0ba637346b6901f1f0231545848b3f21b62ba45548f68961337346b68b851aaa449c59891a7161236a40068cd31c5a353c8bf4bcf95b22f3a733ce6717da33bc6aa8d8d1ae6450c8d691269b3336648818be897d72fac08b82f71d252fae5f58d7d04fa40325b6cca516d929de6478c9f14ed336653f835717f52fa66cc8be91ec534966448d249eab09dc8234de795b639427b5c7ef0c32389a73ecbf71cf946de3a791b6a30732948c14de3984a3d4a816cc8d2071456671e8d7c98b730b40078c5b1186456254fcc2518b22a7a732ce6516373c3c58d8c04974f39cc5d38ec49a732b9482951bba3762bb26a5cb7704b2182c6a54db18e963e5271dc8d91c7535d664586c319c53c9e5d88f26a1072dd48414fd19fa237146d88d74a2a739fc8a95115a22a4442723cdf5203a2d245a38cef14e2391c69c909917cd42d654d8a91153240745fa8cef1c8e45c48204fe99fd2372485a4a7399d634ec5f38eaf1b9234ba5c7cd99198607fc3b590b322ea305a736cb7b190e2e1c59f91330d762cc460281db1a0e38346718e6d1c7142b687d90171ec535a672a8de11ec62e6c6b44e85948638067338e009cab39547298f351d0a42b45c74a7194e229b450e8a73205938465ba8bb30c723842804cceb1a762e7a7f5cc6b176e3faa851ca951536428c84a4e119c2237da724ce491a5e37d42ba9152a02f405c804904d973235c28c1cc631ef12a265448c29209d37962678eeaa0ef312c6ac4bf399e640da799cb3306463c3a693cc811a4d2f3e6a78dbc969719cc0c38b81170e2d2c787870914ba076c6b58f771a0e179c6058bcf178a3df2678ca8319e13f0e625887320a1390e6df884d1bd52efe0c98e289ec73d8c5df8e429f3b2dd46dc4bbf977e2c1c5f14e439ec6390c7298f3519d634ec7ce8aa51f8639f47578dc9143a39247998a9317e6331a7e1ce531e6a3d8c8e98f9d14d63f0c8a990771bca394c79a8ceb1a76474c7578be70e9614046e48b8110a232246dc8a5918323a545f79099185e31b4610918322be052c73b8d589bcb394c79a8dc91a6a394c79a91d314d63f0c8a98ceb1a763abc5f38dc920ee2a1c7ce8de5209a378c83b8f631ca63e7479a91d314d63f0c8a9904d15d221446128ceb1a763abc5f38dc9186237945a68c2115b631547b58f691b8d378e6dd910f1b8e378c56d8f6aa09b3cd459f8bf51a2635926f1d09918413f0e7ce8e531e6a33ac69d91d31d5e2f9c7e18dc91bca378c8264fc39ca63cd47ce8b3f1f862fd46898d64984334ac5ff504d967e2fd46898d649a6b34d47bf4f9d9ca63cd47ce8fe91b9242d46758d3b23a63abc5f38a6b209a454c61091711bcd3a867508e8098433d8c7298f351f3a474c535904d22a62ddc6758d3b1d5e2f9c3f38fe91b9242d45988c211eaa394c79a8f9d23a629ac8269153184233ac69d8eaf17ce3fa46e490b520ee30945988cd9233e36ec7fb8d589eab2c9c78581db1a0e36e2610cb771e6a33ac69d8f631f3a474c7578be71b922e3c83b8a8714da29ac7f4874b0bba2c7c58e8b271b7630946108c550ab23fdc7aa86131ab21b4c74b8bbf013e3a0c1dd8e2315413a5e6988c7f1d2d300e598874b180545c6598914e986f155461b8a97956a396266cccd9152d41367298f351f3a41dc8268dbb22e22b7413e8ceb1a76474c7578be71b922a1c39981510d56413c8878da5185e30d461e8b270eea37448288de6a2e32dd4729904d1b763cd46758d3b1ec63e748e98eaf17ce3fa46e48b8f20ee45c42958d291ec62b7483b8e53209a36ec79a8ceb1a763e748e98eaf17ce3fa46e48de51f822c9c7ed8b75216a36e452c8e951912318428e8add171e3a145438bbb0e4e439c7df8fc9234a35641ad86b71df62bfc79b811920223cea7edcd111bea34ac6b251719bce182c8b88b271b7233cc714517195ba29b45358c25184245c42ba8f589a5336bc83b4df196ea32246f58df11b7141367298f3519d634ec7b191d31d5e2f9c6e4904d1a522c9c7ed8f9d1ca63cd47f48dc9216a41346948b2718c233ac69d91d31d5e2f9c0b38b8f20ee32f475d8fc91ab13f6e7ed8de69a5337247e08de719d634ec7b191d31d5e2f9c5b9851d1a513f067ce8c2519d634ec7b191d31d5e2f9c7f48dc9216a2e3c83b8bbf1bca3f046b28df50aea41847c28d58a09b36bc83b4fdb991a2dec7ed8db89ec73d8c8268f352126394a826d04d168e2d247b18e7d1d5e372469750259772322428884931c821c1452c908d183231ec5f74f63a09a) (ReplayFast.packedGroup 6 0x35b486d910314fa1ccc7098e50a06744cc59f910717da407c86d8df320663e02728d1071552413c7284eeb862e3bac5ac8ce89bcb35546f28e19223a395a6f2ce331b19373e2768c891222204c6e78de49ca32a4c54a82349caf395c89991552356444472891552222395c8d58e3117da44cc59f9107173a2e6c85d8b010ef22c1c53e8c531ae245143998d6d203e436c88a8aab0cb23a1c8b68fcf1f02061c8618c891c2139468818e3115b62cfc8838bed160e29f462991450e6605446b69053234a41ac86d8c470eea2aac0c38da51f9e330c1ab90c31c22305a72bd103160e395c2e9820f1e6a394c88e913ca2873a5460c9142a22b44cc59f910717da407c86d8df32229450e41a9142a22b1d3c8884de59bca3d3272bce57226644545f68dcd1ada407c8838b3f21b619647c0874f030e3224705800d14b2366c74a8c1921f629f40a88d551aca2e2c5c48911102639446698ed4a287450c7734e57a23a38c2728c81315b639446a288351cae450e63691431b1d386688e8e1919862fb47338b811612451c6238c3d18aa440c53e8c53226a305c7298f35041e174c6e68d6d203e3e046d483230db613c486191ab17c62b940a8906b11362e745cd871f036235745668d7121a62b4c7438cdd1ea62b2c671838f0e0a345c8844da997da399c8a38c551c32311c6259103226a394c79a820f0ba637346b6901f1f0235546b28d4514fa226c5848c1718a62e046618e311a62296460c8da901b210048e290c31c762b2c8564da99c622bc47338ae517c645ea8e2c4d10d2a33a48558835224d451e70c8e6716122e048a38e191cce2c2458091c52205451e8d580d90802134427890c31c622fb45c58b9d17122e6c8818b0714fa314c6ca8c17238a226c6b98e3b19a6322c66e8d7119c63a1c00691471b3635b476e901f1b521a547c051c594fa305c0a88d3896132e046618bed0d4e11dc2e08e312356430c56d8b09238a425c7198d6ca12f312c6aa8d65212e44f47298f35041e174c6a391031702441c6238e39001a353c1c58c3d15b62fb46778a7d02a21eb482790fd21a606c44e3891d20d643547528cd31956367484a867315563c0c6678ead19aa0bf47908ad9187547167198d6d203e425c6d48f81227a32248818a7d18a6054485c906d20a2338c0d8870521a633fc544904f21822a1c8e290db1882442489b8b311cde2bcc84480831b952c263d490fa9c3338645848b85970a3c9c6838b851af63c342508c7120893c9e58c8b1703b630147868b310ce63d0a638c175011a2f026bdcd7b170e2e1458c8b170e12297471690fd19c6411463881870a3a3d045e08b3117623c9c0cb8f76a1fb2c6458b91a702ea023487a8fb29c33386487e911d1ccd386660b91029fbf30147868b311fbd43f65bb910314fa054487e8e771c322cc45848b19162e36b47868673224e3ecc6b6838b181d36b670c8b3116122e2c58c8b9d162e2e245cd87090026076c7d98dad1faa341c0c38e351c12317c6054e1996122e2c5ce8b891736301470c80131b5a3f5471a84e31e0d317e3548f06a1fb2f8c8818ae514fa0544829906b18aa2ddc53e8ae517da38cc88e8d6d2356407c7c090fd18bd3f7e339912698bf317c7ef91c296132ddc5844be3973a2e6c5f18b9d17362c048858e6697c7442c8d54b099aaa2c247198d8ca2b732448ad8e6e9d4b2acc5588ea49613447458450d3a2362fa411a5143995e41aa584cb092286434c6cc83372356371c5838be31ca63cd410785d31b9a440456d8c5ea20336645838be31ca63cd410785d31b9a35b46e38151066e46ac5f68cef22022e746b48d99160e2f8c7298f35041e174c6e68d6d17da2f6486d8b31220e425455b8ab115662a6c54c8dc70f5a054419b91ab1bee2b8462891a9222638c48ba828903622e3c8598fa3046a3a0c8608343238137de6cc8c61166211fc6568ca9220e20fc6448e4111e600343828d011c5a3a9c8448e311e1e33348978b8f05ca128485991291bee29d456c8a871b8935a68058d68a203470c5498a91152a367456d8b0120d606c488091cea1a736548814e019c02434a7cfcd991f3d304e6098e54a213366488451259c0244926c3cd991b0d3a1e7438e5496a336645a84f419b323d027d9cd991f65404e7009012978336645e04f4b9b323d2a7a7cd991e9d3d366cc8f4c9f6f36647db4e859b323df27a1cd991e85406674290189d2736647414f759b323dd280acd992029406e742901aa27b36645f151ad9b32147a62fcd6d17d2446c0a88c5f235a44f462f8e9319a6062c0d88235209e2a1c6208e41226e2f3c0064e9382a2414c61e904f036208d28d6d06b19a639040068e2d1a9e46b289ed13d1c612fa65f68a931532425288dcbed152a2a6c84a51ad9e4636f45b782e51e1d317e6b6815117da2c048358e41001a3f747ef909521b62a6454d8b3102a22c048298c3d20d62e745c68b89036208d46b4900b182e149c8278e3122f62b6447a504f950e413a7efcd6d17da33bc5498a91152a36748e781b1220308d45998a891c612c0685d8445182d470e6b68bed212a436c54c8a9b1caa05445ce8b9b15b6470c72a8b9d02a235c45cd8d691d0e402c60b84451a7230f458091491c6137162ac841a97b336646e382c30de60cdc8d58ac3220e2ba45548aad15ea2be457f8b031ed2))) (q (q (ReplayFast.packedGroup 6 0x34753912f1e3638c46da911d2356430c0ff8ab4962f2c6458b8bbb20ce3dd278dce511b6a44748d587a916e6282c8b4800d1d4e44bc8618d07121a353c7168dd9190e2fb459f86731e363c3c5b78df91b7a3d34669918d1d0246046e68d6ca30338c44bc81ff220e2fb480f90db1f022aa4556918106923e1c6db518d916646347724e31a1fe447471850ffa1fe2aac7288b7d16322c5c70090ff1ca22aac5be8d01234e45a2700ce01107644947288b1315562ccc5be8c1321fe2c4c55581db1a0e35ea609c6731e1d449689391251ada304c50591691eea1c12700d0ff16262e1455550ff9a3a305c8814b13955634747288b1306461a9c60b8e3321fe35b48b08e0116d2449a609cb9d18252aae5558e331ad9304e60990b722812aae7288b7322662cfc68e910717da2e7480f911521b637cc5559111228639448198c8d16e644cc705800d0e0a29641c58d071bb236fc7f38c191bca24346e78b9b206644cc705800d1fba1c147288c8d1a3a2e345c48f471bae305c5d988231bf23a142498daf1ac13d1e81991331c16341c1c58de5030e24347a38dd91ca22dcc6e7901f1be644448d590c3204a441c59f8bed21b62aac3998fcea04b29f48814b9b97362ecc4118df91d0a124c8128b591e3d450e60990b714fa314c60b91430e6642e40068d4f236a46ac87883531f9e430a878ce5116e646d48d58bb321e23f3c8614d1d9ca2441c5f691031c66447453e8d6d22aa1ccc68e8e311d5a3bac7568e511a3a2dcc88e8e311c6635b441d9161215a33d488e8d1d1c6238cc6b68e511d5a20ec8b090ad06462ccc5c68b891d2245cc14c4cf5a24e19cc5828cf51e653bae8999115222240cc8a28b3f215a27fc1c58d0721b646ac0c38de5121a2aac7e78f4721853ab67288d1d16e644747188e331ada2e345c48ead1dd63ab47288d1d16e644747188bcb03b6341c5824eeba24e3bac85683231d2234147ef4ead9ca234745b9911d1c6238cc6b68cd7226644548199145215a003452c838b1a0e37646df8fe7183237947564d1da23a45547198d6d17da2bc468e913322222cfc541818f21b62ba47198d6d17d2440c53e8733223a455488d8b191626306c7098c31198d3ab64868dcf173534765788e331ada3474756910314fa0b0c7198d6d223a441c5f691bf23562acc59f90db15522ab471d8c1122122c0c57f910318a639445be8d1919ca3cac6735109a21225e46db4c119c76441c7198d6d17da2acc59f90db155a2aac88e91bf235639445be910314fa226c23f8c5316062bfc6588c111d4633948848f2b19cd3ab687d91611d5a394441d8c8d16fa4474583913d1ca63cd410785d3220629f444d86ab1c6635b457d8af7220e35546b28bed167e436c555909b160a2b7c6a2800d1b7e40e46908cd3195e35740ce82fd18762cf2756d1271a1f38cc6b68eea9e57133c7288f2b0842341c4868ee9007a3c7a71dd1071c6635b45f68ab3167e436c5568aab223a46fc8d58d1d15e2440c53e889b08fe314c5818aff1ca20c8c11d8ea321862b7c884871f1c76357466e836719a62c546478ca10e363b140038dd91a1d2ace88e91bf235634745788e331ada2fa480f910314fa226c3d6915518a62c0c57f8b0722362fb4677910716322c4c6ce8ab3156e2ad411d90c315be1c7c71d8ead1f46357466e8367123a3a4c6698b15198e212c54390c1221e44248ad8f80956b441c5f68cef1c6635b46ce8ab1156a449c72b911d160e44f47298f35041e174c8818a7d0d562bdc7288d551aca45ac7128caf050239b28b5d10717da33bc7198d6d1b3a2adc5588ab3224e395c88e91bf235639445be901f220629f47c0914b22d6434c8b4800d1c5a3c3c04d9129218539b65f28d44a37f39447198d6d01b246fc73691269a3b39447198d6d223a330c303876b215a46ac73691bf224d3796288842121e92c167288b73190e061c71c4e019c023942775cb3f226639445898b6922c12e6e7288b9d173640b47758b049c032dcc41d9018a24b441c5f68e0122492f2e5998bcaa033061c59986731bb5446656f8cc3047644628dfce5101b246fa8b0d16117d9450e8a08d6d228b44cc70590329ccf27fc8164e57967e2cc48994e1995064574861511ba23638cc6b64ddd9ca232345be84771bb939468818e511c3244cc6aa8d65160e29f462981511cae44748aa8e67235644d48a291111ca635b45718f35222a40cc1078c890ba6414c62b8c4b1a8a17e457f8b03215a2c5440986c32286296482151439906450a72bce511cae406453e8e511bca38646aa8b9d1736347479a820f0ba637346b68d8d222a40cc86990c1223a44d48848a791d0e314c8dc90b90d8614442108aff17be305a8dccc8919a6314c8ad91b9182e02ac8bf4e879ae23a1a72bd11d235534765838e53223a44f280ccd55203229f40a88d1d1ca2379470c8adb1cae3f0c66190bb223a455285dd111031e305c85d8cd318a635546b28b8b17123b545838e53223a44f276acf35041e174c6e68d451ada40cc6418b832172338c0068d9b1daa202c71a50bba23a46aa80cce331b1946e65c58b89170627bc8dc8ce29a3b379470c9133167e441c58c8d1d16262a0c555901917ed395e72b8e331ad9395e53e87331c32407c6f98e13222139466f28e1922662cfc5f6911d22aa4444541827d1c66) (ReplayFast.packedGroup 6 0x2a9c78551bb911646ea6c4cdc91a56359480e8ceb1a76474c7578be7202a0fdc6ca89850c8a1ccc57b8af9184a30b46148d3517ea307c6488d8919222c0c57f8b631b2a191480a8af715f231bc6508c9d193e33948858ce7145206dc2c68e271996013c18b8e891ec6123c7978d8b197632ac0e98fed1ab20a543698d529b133b1c76287db19960c5c34a81411d123d8c696848f1b763cbc6c5843704962ac455c8d891d7a302413c8ccd22a62ddc59b51bb891e362a6b1cc9f22153df629c8449221537866f08f7d1732358a828cdc702a22b6c8284dcd9aca371c0a88dcca317360c80e85d31aca37366e6918a9ef70f6c1ad85f918fe37f47058e97001a1c1452c8bd51a9e3a545b88d531ef631bc5d791ba965f02340ba911e968f321408c8ec69aaf2d245a38d569d4f2d245a38c5c9eef2cb45948f769fcb14745ba90449dd33ba42dd84ed1fca3a9c6ec8b2f19821f4c8224f41961e2c447a051798f862cd48bc4c1794d240746778c169cfb28745a48b471cf9379e6e68dc702a235946c68de71a8931e66308d7f143a29fc6be827d201a31e48994e2999122dd46308b41192631a430589271c523aec38883951b7e423c0068f7919c636e45e18d98a2671f0c59a908920f606048818f351a5a088c6448e06a207372482c8c209b8f371c87b4b2381163ad25b2cdc91a553c965c08ce2979b3b145e68ef29e473c8c5b28f24a18f2ddc863504d9832457a863c74b0fce2cc47855017991e3b0a841cc8b21053bb67b78cff1dd9428e5ba8e409ca339448514fe99ca23fa2539ce5114e53d8e80b8f6299db394467651d39ca2474a5a6ce511699383e7288e0e9bdf39446f74e4f9ca2393a593ce51164d344e7288d12a13f394484f50499ca241227ecce511fb1355e7288d569b0739446c14f7b9ca23dea79ece511e79358e6b18f6298bb394462e4f739ca23dca6e4ce511b9146166ec8a70997f422c7bc4b3b91163a3a59bccef1efe300c8a95023931a408a8afc34f20de31b48af4d43a036433a635cc6b0e0a350c59b8b3b1ef13f767f28fdd043a1c4c31b8cbe96bb394484f87051c152d6e677904097ef2fdc5f34fbb9ca22d245a38fbaa18b43445ff4ddf8a02377a740cc5b1a59405658390149b2b3d8c6e38d951d02358a6c2ce51160e373480a8d849673363480e8cef1a4241045fa4f1190260cdc06c8b81236239047888b290e0a29647ba8c19167233a2848d01f1f023dfc8488b9f21892a4e5498a991b3936166c285d29e232e047888ee916b62d748c28f0c9e2316ec3948e2d1e212d8e37990f69e23394484f85dd09623c445b18f94a217442c7b14d7595fa454a772c2d9193a3b9427687291bb242345b28d749adf2d1c5a08d6f15f93c76380818d165e3c72690cd8d1a4240745a48b4719de40126ced09520822fe46ce901b96922d1c8024c839b1a2fd2876ca1d212a2e7c82090ec9c0f394463090491c0e42aa805ca7f22a52dfe5bf8d40982f28745cf9041219d40be6488c8f1efe363480e4d959b8e2e646ca4b9f96922d1c5cf50f79ec63a0487b8d94a10338bc8a94e7b98ae022c7115121811244825b8cb7508da3a145d881751e412df651483011fd93e2653f8f88a2f32a8c8bc4e9796ea09dc74b4ddf96ea377a745ccad184e3a2a8dbca81236d32366468b7d16e12d5e73d8b56986730cc840508b9676422a597cb2f205d32fe5978cbe9bc3378460b900a9b2b37846ca900a9efb305c2f24e819b2a1792744ce891d0138461a98e10a2f72b948bd4d2796e6349a74ec8551d3940665ba9018a30731ac8c14c0398c2300a6cccd991ef9457e641915e9bb72e046ed50599b324162545cb33151538be56e8e2ea36f30ac8db4a719702338a573c4451a7133665738cd8a0ab0cdc82a515d950645728dacb7f23693b0e5b98ec2a17342e4379516996f645a277acb7b1de92e4e53f8b929a632dd4698509194e24242850cb7b214129c680d8a709cff39fc86350419cfe41027d7cfaf1f6e32748384afd95fa33ba6c3cb391676363a86ecc61082e437280ad015209a361a68ecd2117ea37346c64d21952237346c68df496572cac6468b730af6348438883951b7e213468e8e5116562ce45918f729a3b2fbc59b8c611f6537866f08f639ec639467288d1d182e440a728ce51226638c48818e33223a29f46b69155228a1ccc88a9111001a43ec7538e190e5a04c47264e519ca243fc5b98c15191a20ec734910314fa0b0c60a8ddd223a46ac7198d6d226a314c5818aff1ca220ec7188b73220e2fb4687912721b62aa45568b0521fa00346df902d03e62c5458c8ea09cd343ec3d48e691e4e267c49a8bc0963339445b99169001a36fc69088c114b23f5c3828b192136422c6ec8187170e32346348b9d18c6377c63e8b590662328c8398f511d09305660a8e331ad9305660a916121f543f687e838b1609406e7c08a931532406c59f901297932dcc6408bc8982b1ea47288b73182a0fdc6bf8db5141645a400687050716341c6ec8d4f1d4e3eb4486912f1e36174c1078f351afa374c8c687a91e36174c1078f35170a30541fb8d7f1ca236d46be8e3116e6282c8b4800d1d4e44bc6e981ff1a9e321c63482af1bf23c8c5b08b6f08fa2d2c55a518d9e9a2ec48c68b171b7a34b459f8cd3230238cc6b64f1b8f52282c7288b7322d2)) (q (ReplayFast.packedGroup 6 0x35fc6c185d31b2a1aac57b907716e62f2481b8d45195e1f940058be4973f1c3c6dd4f3d99de407487a8c6119222bbc6c28f3d21ea32446e08b9e9e7b363483b8f3d21963b5c4268dbf21a2412279ecaef202a0fdc6bf900d16822d0c6e0905922d2341c79e4b9f99de40746b28aa31b0a35b484a901507ee35fc6c185d316ea2fbc6718d45001a2c3482450f5992240541fb8d7f1b06174c6c28d6d1b2a43d45cf8cef15fa436c80e8ae91aca36345618dc11ed2312c6a288350bf2410c006912b1d4d2e7e5cf8c7a9b1f32446c78a76a04732841a58ff103023b147798bcd05f23a145e38eec978b32841a58ff1030239847628ef3179a3a145e28bc720463bb4805c4b922153986372861922152e7e80d8501173e32445778f35202a0fdc6bf8d951c16296460c8ce91dce059c6318d7d1a5a0e3c730900b1ea5393e80a83f71afe36540b38e4e98f7324463d8b0f16223dd43828ea898f743d480a83f71afe360c2e98d1d1586433c6b28aef1b0a35b46ca873318f62e848a98ae315062eb46e08c9104ee3b7413b8dc114b2376474a8c1d1b762ea45ba8c6a9dbb2dd48234bad9a8a312c7b48ae91b3a2afc54b8f0098f7433c80a83f71afe360c2e98c91201a2edc6e64ea99b822dd46715159958636547b48acf1592287480a83f71afe054439990531ea634f46698cb9198607c48ac4a979b2a1aac57d8af715622a5a55fcd950d562bec57b8abf157239625d0cdc1192240541fb8d7f1b06174c5c08ce314b2376474a8c1d17422b0c6c28d6d1b2a312c7b48ae917de36725d0cd451b7631ac64e8ba9128e3d32635ca59183a37045c38ba722162e846354bef989636543558afb15ee25943f28b3c976f2dd46e08b8704ee411c52c8dd91d2a30746dd8ba9174e442c5db8c6a975331bc64f872f22162ea46064dbb9d8a389c64e81191e9943d66488aef202a0fdc6bf907721ea40345b98dbb1b7e1c3c83b8c9117de1c3c83b8c9d193e3d2c885858d1b82389a5f7cdc11d8936ee63b8ec3206e442c1dc8c9f176e2e1c6e08c6b208d355e6c28d6d16ba2bf28dbcdbf0e1e1c4483b8c691922328463191b6a1eb41dc6348c9115de3cd480a83f721ea355c73f8dbb21ea355c73f907719222bbc6c28d6d202a0fdc6bf8d950e662fbc83b8c9115de40541fb8d7f1b2a0b0c3ca8db712f235f44ff8ea91b7e21343878ed718f637047624ea996f6399a5f7d0ed17de41dc6488aef1e6a40541fb8d7f1b2a0b0c3998af915ea136c75c8db70afa255465c8d7d1d1e27fc7548d51175a11ac64f8edd098a442a754cc8d1cce454c56b82111d512fbe8568bef20ee2c0c57f8b63193a327c672910b19ce16341748e270e1e36fc80b4bef97de32348a98a83163e41dc5b98e66963f35f413e8e129b7734b46508c631b761c446df870f236f3b147798bcd1d0a32545e38cbf05f23bb26ddd077202a0fdc6bf8d950e6632348a990211afa2dec7335021950609f47094ea995061f247544bad8e2236fc6a8870f08d63b147798bcd1dba2eb4742910b178a40826abd0f5143a41dc6488aef1e6a36146b6901f1be640541fb8d9515fa436c6ab8fbb072a07146468e7d1b76328464e8c9f1a5a3d3488591b70b1a2c7c8564dbb9b823b1287acaef219641dc64890f515de432c83b8c911e6a40541fb8f2d1a5a318c5b990391b7e213476b50f5a15a363c5f78b732059363e6488b6316062bfc63d8c9d193e3b5c672910b0696339c7f8858d163f0ba47134bef8e2236fc3878a779d8a2f341328e84a0ef257451b910aa19740541fb8d7f1b2a27fc727d1491af93cb66ca82c315f22bd400784db1e592bbe5778dc11b9234bc8048c31191633ac69d8eaf17ce34ac6b28d9502a242046fa8c1f0a022ba45428f691c9e1d2c5c08ce3001a29646df8e951832432c8af90771841393e7278add1ea632e453b800d14b20e2c74a8c1917de249c58f8c211cee35642fc8efb1b1e04643f78c6f18da43d48858ee7176a053c5764befa02a0fdc6ca873317de33a463183170d2a3d8c3a791b717f634b442c8dba94ef36540a89169208630842fc8e771ab12bbe6e48d2b1aca407469790091b2a1ccc7bf8aef14ee37246958d6515de2a445fa901d1efe34bc8048c31191633ac69d8eaf17ce36540a8823d1702472c6958d65152245c45fa51cb984231547b48e2315922b3c66591cb20a6378c6578cd3197230dc6ac8faf1ec603e47458a311e2e32ac7a78e95183a3d945b1901516062bfc08c82f919ce3a2467280831fa13d967b28ef29e9f29646718e0d0bd23d3a53bd03d22a52c3635b8277161a34c26e0cb6316062bfc32f85e9223d428635b8927032637048504f6598de3bf27d7c6c314e229641c58c1d1c4e3b1408c87ef05f23eba61bcd950d5608f457d8af7186d2bbe6e48d2b1aca40747bf8ceb1a7634bc7578be7201230c46ca8df5183e2ba47b48c55184242646758d3b1b9234bc7578be71a5635946fa8b3f203a3dfc8048c311b2a307c5748f69189a35641ed8c551842064c5bd8a850e66393c5778add17263c0465c87f71eca2b6453b910b0fde3a5a840cdc91a5635946758d3b1a5e3abc5f38a9117ea3af45ba8dc91a5e40248a98a7f1a5635945488bf51b2a1ccc671800d14b23064703831721023d8a75ec74b154f31845988b8119c6003452c8e2d1832) (ReplayFast.packedGroup 6 0x420e6e08c8b001a1c3c7628c9d21063d2a739cd8d17fe40746fa8f7f1ce638b469090ab1a8939ce87a8d851b1a40747bf8cef17fe37046458d43143a40541fb8d7f1b06174c6908d451a8e3d541ad8a591d2a39cc6658e2b1ec603e45778f35202a0fdc6bf8d830ba6365411e8e4b1b4e2cea739cc8b1b823d5452c8c1d1d2a2dd46a18a1d15de3cd480a83f71afe3654322873315ee2be47d78f7d1cc237846be914b1a7e2ea480691531ce62cd458d82f906463a3c7b1836123753ebe6e08c8b1b763d52690cc4d186d2ede3f38f0a9b2740541fb8d7f1b06174c6ca8151215639dc6a250ab801a37046458f549ac729fc3e491669bc7350c50e8aef202a0fdc6ca85af09e24362754cdc1191636ec7544ff19a8628746188a6d14d62c4458790f515de40541fb8d7f1b06174c6c28d6d1b2a054411e8b07219a433c7a08f431aca36fc7f88dc11ed6363462a8f6915922b3c5748de3235a464c61b8e231afa35146658d629ed7322c83b8b7b1a81350e6a190f520363dac8558d93190a2bbc80a83f71afe36545db914b1afa39846e08dbb1ea92ede642901507ee35fc5db900c9ed742ac618901507ee35fc6c185d31b0a35b46ca8d651a8a31347b48ae9186e36726a1d01d19de41046a1501b9b0a35b480f8f812082406c8664f5596ea3d526b1ce61190a3b147b58d629b77321452c8dd9183a36ea6c9d0ab15de3cd46c28d6d202a0fdc6bf8d95058608f457c8af5199638ac7b18cf71b2642ac7158f6319ee332c5778f35202a0fdc6bf8d830ba636146b68d95047a427469689371d1e392c75f888b18aa367456b8d209b2735f42d786c51a5a3a3c75c83131b3a222c7254ad7a0ee32146e08b75229933de6c28d6d011203e46ce509d9b2a0b0c57c8af5213938ae6658aef1e6a40541fb8d7f1b2a0b0c57c8af50e361374696909d1af942ae6c28d6d152643d45778f35203e37cc80a83f71afe360c2e98d950c8a2bdc57c9091215642b47158d9d15362d5c0dd8c171aca33dc6a28ad7156e15d46c98ccb1096362c7474d93a02a0fdc6bf8d830ba636146ca81511b263704642907722d23ebc00690491cf9364e78c8b3895af36146b68a93203e37cc7158d9d15362d5c60b8d65202a0fdc6bf8d830ba643d48488cf71a8a321456b8c55167237045bd907722992b5e6c28d6d1526407c6f98e2b1b3a2a6c5ab90f5212206ec6ca823d1e2d33de6ca823d189a2a5c67b4e2b9b0a35b487a90911c5637046458d851ada2a4c80f8df3152a2d5c60b8d6515d243d4848901507ee35fc6c185d31b2a2b1c56b8f6918aa31346908d4520ee4532715cdc1191636146b68a93203e37cc54a8b57182e3594551901507ee35fc6c185d31b2a1aac0a8873315f62bdc78c8e2b1a42364c73e907714e200346df9037195e45346a28c4d1c2d453613b914c9cfb36146b6901f1be639f46ba50aba1ea36146b6909115262bbc80f8df3202a0fdc6bf8d830ba63654355815115f62bdc8559121202a0fdc5778f3521ea36146b690911dae041c6968d7f133a35f405390ab1526407c6f98a9b16ae06ec6458aa51942398480a83f71afe360c2e98d95047a3704762870f000e41246ec91691a3a315478b5121a1da2a548908b57201a305c78c8d651a42323c5db8d45189a291470bc3891da13b5e87a8d851ada4244549901f1be6365411e8ed7215643d46c28d6d21222a4c577901f1be640541fb8d7f1b06174c6ca823d152a44840448b57201a385c60b8c47189a35945db8d449daf367454d80f916ae06ec7254b9f9b7e35445cf50aba1ea36146b690911526407c6f9901507ee35fc6c185d31b2a054411e8ccb168243b454a808916ae385c78c8c17188e31346908d6520ee2dcc6a28dc11a8e45325a0cccb1b0a35b480f8df31b2a08f454d80f916ae06ec72550f595de3cd46c28d6d203e37cc80a83f71afe365432282c315ee2be457a90f51996013c18b869502823a3c7b18d7d1a5a3ae45ee8313071e28748768a931ddd43d664890f518c22d0482090ab1dae2c747734ed7992243d48558c611dad3bbe54d848f16ae0e946c5516398c21d2c76b50aba02a0fdc6bf8aef2156403487a8b412082287459f8c91109a06047168cff22c640541fb8d7f15de42ac80690f51682410450e8c611e6a36540b3874b1afa454c53f8f5319720e3c6968ca1132e3bba8b1d1631c423d8c6698ced1efa39846f08d7d0a4e431c6c28d950e6634fc6fa910d1b19388680a83f71afe2bbc855900d192243d48b18f6306963fc44268d9b1aee060459a8b4120823cd46ca82c315f22bd486e8d5f1c423d346968ccd179a3ae46db8c9f0afa32e48858e031af9431e8639152a15743d45a09041143a3244577901507ee35fc6ca8e4f209e35f48558e6103022bbc87a8b41208228747278c611926324479a901507ee408c1a58ff10302213457790f51682410450e8e4f18c2324479a901507ee458c7b18f2d1a5a32844cb8b6d1dda402c7795023a0460d2c7f88d8f0301408e7b18f2d1a5a408c66f8b9906963fc40c08cff1ede21347f18ca1178a3bcc64c84b91de1337e8458f3da306442a5a0d0f515462d045a18d851ada40541fb8d7f19de394484a901d15323cf450e8cdf1fb23dcc52c87111aca324480a83f71afe360c2e98d8517ca36345f790cb9a6235125f2d01507ee)))) (q (q (ReplayFast.packedGroup 6 0x36146b68b57182e35946a28be51b2a05445728fc297cb2ce45f28b7318462a548488141236d2dce6268a8d16ae305c6b28ad7202a0fdc6bf8d830ba6351461e8d851ada36543558afb15ee36740058e5905e63b425f2cbe5213e41046478ad7202a0fdc6bf8d830ba631345468b57182e35946a28e51187a36146b68d950d562bec57b8f731b3a002c7688caf16e640da5f2cc4d151a2d5c7288d851ada3654399871117ca2a8c8d14be58e22323c6268a8d16ae305c6b28d851ada2f946ce4f73989a2a345ab8d851ada365439991a39552308c5579091191a39f456e91a2a13f40541fb8d7f1b06174c6b78d851ada427c7b98b4315f92d5e6c28d6d203e37cc80a83f71afe2d5a728cc4d187a361480a83f71afe360c2e98d9502a2334c7be90771bc2394459c4ad7989a30f46c2901507ee35fc6c185d31b2a054456b8faf16722a6c6698f7d1ca2378254dcdc115362d046428ec51c4e327c8404e5195ca414a5abcb571ca239fa7d7cb41190a41dc7d78dc1173d3ebe83b8bc895af2b5c5a08c8516192a6e0038dd9190a37047aa4ad7990a31346178a8d1b0a35b480f8df3202a0fdc6bf8d830ba636540a891b319422b5c50e9091184643b454d8b571e323ebc59c870f000e31a483b8b7b170e37046df8dd91f7a411c49090f8a1031fbc8854faf95ae31345468d851ada407c6f99091184643b454d8b57143a46cc6508b41190a40541fb8d7f1b06174c6ca81511e322ce483b8dc11d892b5e6268c251efe40745a08c4d187a36146ca815115ae3ebc6c68cd31efa414c5728de0a01337246978d35184a40228d9d01507ee46ca5a0cc4d202a0fdc5a08a9523660c5c7b1804f1682332c6268a8d1b0a35b480f8df3202a0fdc6ca864515ee2be48408e8f1a5a30b477790eca1033cd46e48d2b1aca307c6428dc1210146ce8d98c25184e28746968f3514e546ce6c28d6d202a0fdc8488d35185a46ca54aca8d1b0a35b480f8df3202a0fdc54a8c2918562d5c6968c171e6a2d946b251b3a36637225a0cccb189a30f46c28d6d203e40541fb8d7f1b2a19140a88af715f2050438d85af126e3d8c5a08a1d184a30a469a8f7f1f0242c46e4901d1e6a35f4747848f1e5e32ec1258dd31582370450e8c8519b62d8c6ca87331eaa09dc13c86391bb238446b18f1d0b82454a560cde115ce2b5c6c64b418e363d8c0a08c4d151a36146b6901b184a308c5a08d9c957736543228af715f22aec5608d8a989b31346458d431b822dec7b58dbf001a338a626d01507ee35fc6c185d3189a37346c28c4d1b1a35b480f8ff1167e43d46258bfd18aa36540a88d43143a29b46188aa514d62c1c7ad8c451592414c6698dc1191617e46dd9042989736146268d8d1aca350c50e8c311b82322c80a83f71afe360c2e98d9515d23da46258d4518de350c50e8c311fe231346b2901507ee35fc6c185d31b0a36346ca8ae91ed2312c6a285f907b62a146e08c8b15de3cd40a88cd31efa39846f08d7d15ca41ac7a98caf1eaa32e41c7870514b234b47b78cff1d2a32846a98efb18da3bc2637cf551b77322c5778f35202a0fdc6ca82c315f22bd4006870514b20e2c6dd8c6f183a332c7638b470fde3edc8858bb5211a2bb4666806f1ce5313687a8d43143a30c47f88aa51b82322c5778f35202a0fdc6bf8d830ba6365480e8c1f1efe2ba45428f6918aa31345ff8d4507b617e47aa870514b238ac7b78cff1d2a39845d48d7d1ea60d6c6a98cb9071e3bec6368ef11a5938ae6a18a1d150a322c6ca800d0e0a29641c58dbb18de30747158ec7168e3d8c3f78fb70112442c5da91af1eb93bc60a782f91de131be6a18aef1e6a40541fb8b6316062bfc6378ca1193a327c6968ce52216339c3f78065213a332c71380071f72303477e8bd7164a3fb284eca1d202a0fdc6bf909d1afa06dc5be4e739d7234b27f8cd431b823fc47b58dbf001a45a27f8cff121ea40541fb8d7f1b06174c6c28e731fe2350c50e8c3121ea2bbc80a83f71afe36540a8823d2326364c6e08c8b1fe2350c50e8c3121ea2bbc80a83f71afe360c2e98d9502a208f46cd8c37202a0fdc6bf8d830ba637347168ee5196638b46e08c8b1546350c50e8c3114da29ac53490f515de36146b6901507ee35fc6ca8151047a2c1c62a8f691592414c6698ea91a8628746ca8c3118aa3da40a88ac920a6334c6e08c8b047a388c6658dbb1ea93aa67ad90951fea346c7548ccb1c563be47b18a8f125633248a98b311702338c58d870514b23f4c6f18d7d1e2a452c6af900c9dcb2a8c87a8b0315fe2d8c6c28d6d2162407c7c08dc11a8628745778d950e663b9455190f51b0a35b4858901f1f02350c50e8d950e6638ac7b18d6322a62e046658dc11916350c50e8aef1e6a40541fb8d7f1b2a2cc458d8ce31bc61c146be904f213a398c8064ee59dca37046458d43143a2bbc79a901507ee35fc6ca8b3117022c6c7548ce31986334c7be8e610e0a37846be904f201a45ec6af8ad3210e34b2772d15314fe2b8c69e8d63198642b47728b7504ee3394754917919ce39845f5888711de42f261bd01d1bea33bc7bf8c551c463da461b8ccb159235148ac905322a6334c5c08dbb19c5464e6b2901d1bea33bc7bf8c551c463da46658ac9159e414c7a98cd31972464c6be90831c5a366c8ac8e3d22a613445988b81176d) (q (ReplayFast.packedGroup 6 0x174c6c28d951ea62b4462b8c59189e3dfc80e8d651b1a351455c8a1d202a0fdc6bf8d95229235f413b8b4c957340346a38d31169a1c146be8d5f071e34b2568ca1d14fe36547a98c311ed22b243998ad11a7a2ae45518b3f18f232a480a83f71afe360c2e9903d1c5e45947bf90ad152e2adc80e8d651e2e35142358dd91a613c5e6618cb91e6a2d8c7be917f202a0fdc6bf8d95072e191457b8af915ea3c5c6618a1d14fe361480a83f71afe36546658d791afa38f48ac8c8f1b193c5e75b8d8b19a607c47478d7d0a2638f2865d01507ee35fc6c185d31b2a1ccc80691651abe2a5c38290ca95a32ae450e8c311b2a3da45648ad114fe3d4c5518b3f18f232a479a8a6d14d62d8c7be917f15fe36146b6901507ee35fc11e873321ee2c1c7ad8aa121623fe437b8ef91e2e332c20f808b03da0b9c6be9065215a3a3c69690630ffa31946d28aa314d629b45838f59200629fc2568805202a0fdc6ca847f1b46374c74e825e9b4b3694661818f022e294c6f08dd3170642e41f08ee8957328746188d951ed22b245518b3f18f232a479a8a7f14da29ac5348b631efa45fc80a83f71afe360c2e98d851ada08f43998b0715722ac47ad8f8d21623fd42f590091a363c045fd8ebf1f12364465988051986332c04582e71afa3a3c6e68dd3215a34b46438b7b1c1e0f8407985bb1e612ae66ca8733203a307c7bf85751571402665b8b631efa45fc6ca839716062bfc57b8af5106224ac75b8eb506ce3c12558cab115732ae47804ca994fe30c46548b631efa45fc6ca823d0e6637248048b271a5631646b28f69183e392456490a39e022ae478b4df198c232245c38deb03020d2c75d8df11a0e3a148518bc3010632fc5b3908898f332245518a1d14fe2d8c7be917f202a0fdc6bf8d9502a21ccc87b8c792182440c62b8d7315c646948298de119a62e0c85c8e41001a29646a78c191b7a381c6618d3d183e35946958dc91e6a45446be51039b2a287463c90c118c22a8c53f901507ee1ccc8818add21ca322480a83f71afe360c2e98d851b2a1aac57b877512ae04ac60f8d651b1a43a48508cab1cd943967808da519860d340c7827d215a37848728e291a4a308407990d91b91440e5ba8d8520b236348818aa3183e2cd46308a1d202a0fdc6bf8d950e662d8c5818aff1e6a34b44cb9199232e35f45978d3f9a7e378263ccaa3143a29fc6c2901507ee35fc8288c790256307c6b28d8d1a5641648068dc898f3287453f905115ba322480a83f71afe36543998f011b4a0d348568e29184237248068c7902ce3e6a828cadd16ea2d8c7be917f1b2a054439990f718ae35cc82890531bc21dd466990b91b4a3904661800d1a9e36f26e0cae32349323e0d28029221544166ca8733198611dc4f791531ec61f248824e2396c63df48bf8d95047a107c7114ad79efa35cc87b4baf96c63df48bf8d95072e2bdc57a841f13863ada791cd851b2a05446698e5120d236326decdbd1e462ebc236910a9ca30a3c1b5910a989b2ba46148f689efb2dd47be80071bb231347288a1d184a2b5c80a83f71afe36540a88c8f1b82462c7bf8c9119c5323e7be870f1b7e394464790771a813df66e08f7d1bc231347288a1d185a30f480a83f71afe36540a88d8919a641dc7308d3917fe34ac6e48f351afa34b46508d8920ee3df46f08c4d1ca228746148c2515ae30f480a83f71afe360c2e98d851b2a05443998ae71b1a2ffc817901d183e2fd46a28cef1efe34fc6498abb22a62e9c8b1910b0302422c8c14d89989a394450e8c29184a2b5c80a83f71afe360c2e98d851ada36246508b73201242c47bf8f35203a35946a28abb19163b126c4cc4d1ca228746148c2d15ae40541fb8d9502a246cc6968f351b9236246958d591ab6359473b910317e93df66268e51143a30b480a83f716c62c0c57f8f7d17ca35445f28f7d189a394450e8c2d184a2b5c80a83f71afe36540a88c9d176236fc8628f351a5a2dcc7bf918b191e2dfa6a8cce519ce35445f28f7d189a394450e8c29184a2b5c80a83f71afe360c2e98d851ada32845b9900921623dfc79a901d1aca351455d8c8b1d8935466968f351b1243146ad8d5116f20abc5d9830f1e412aee6268c3d1b2a1aac80a8afb15ee332c49b8e8f03a62aec72c50c59efa394456b8d9502a237246958d591cee43125d8cbb1193a32545f28f7d189a394450e8c29185a30945888ad7185e36146b6901f202a0fdc6ca81511866421461191b31a5a324479a8f491b9231a46ac8e771841308e64e808317fa2dce64881411d892f965b18b0315fe1d543eb911e9ca331346c28d6d1ca22f946f08b731852308c54a9091028232846488bcd189a2a345b98c2916ae2b5c80a83f71afe360c2e98c17154639446df8f731b992dce5b98a731e6a2f946f08e51189a40541fb8c25185a406c6968c91028232845e68c4d184a406c80a83f71b0a35b46ce8a7b187a2b5c6bf8d830ba62d6c6b28d45152e39446df904917f22a946c28d6d202a0fdc6bf8d9502a21ccc8c591671f852f363878ec5179a1d547a54fc3991a35d25f2cad7189a40541fb8d7f1b06174c5f28c2916b637347288c4d17ca309480d901507ee30b45398f351a5a05046348ca119222b5c6178dc11d8a157c5c38cbe96b740745ad8bf497cb2b5c6268a8d202a0fdc6bf8d830ba6) (ReplayFast.packedGroup 6 0x32ac0218d45148a3b425eecbdd1a5a390c6c28d6d18f22a4c8b38b57182e35946958dc91e32322480a83f71afe2dec7a98b7b16c636146b68c791526459c5ab8c171aca3c646448b871efa45fc80a83f71afe360c2e98d95072e2bdc57a908b16f63c646448eb1050234c46698bf29d632d8c6c28d6d18f22a4c8b38b57182e35946958dc91e6a3df48bf901507ee36541cb80dd15ee30fc7588cdd19860bdc1ab8dd31bc218e47288d26a11735146278eb71d6a334c66e8e41001a1c146df908b1d863cf27a9ce671af9390e6c68c5721bd399e64789ff1c86399a6e0cb631efa45fc6ca81511b81437e56e90dea05b2dec647902c94ff332c5b18d851ada31e4549916716ae305c6b28d2b1b923cd478c8c891efa45fc80a83f71afe360c2e98c57189e2ce46a28b7b191e40b46df884d1bd633a469680430a5e3a3a8b3cc7919d63cd48b38c3d14fe3c6480a83f71afe36547a98a9722920e3c8068d2d18c641046ab9049166a41ea820cf1918f2459c6ca8ceb152e2d745b18d85202a0fdc6bf8d830ba63df48bf8c5716722dec6278c89072e2bdc82090cf1aca35146a382811d5e459c61e8d9518f233ac54b914916c6361480a83f71afe360c2e98f7d22fe315c59c8c4f1a8a0a046a38f350e6629fc7e78dd31e3240345bd8c69187230c46448b8718362ca45968b7b18d22e1c1ca8f9f1ad6221c6704c1ba06e39446f0835718362b6471c8f770e093abe5f38eaf1b0e0a546f68fb91b7e0e2c81b8f9d1eaa334c7b18cdd0cba30fa83dc99720f533ae6758d3b23a6401254bcc7916c6361480a83f71afe360c2e98f7d22fe459c62b8b3916f6313c78c8d7d191e27fc733871117c2359484d8d44a2cf31348b35105a1ee42e48828dbc989b30c46268d94a2cf29fc63c901507ee35fc6c185d31b0a35b46ce8b5b1aca459c54b8d4518f229cc53f8f19202a0fdc6bf8d830ba636146ca87331a6200346df905116720a045e48ef51ca234fc6be516798f236146b68d9d1b2a1ccc8b34f1998f22d8c7be917f1b0a35b46ca823d0e66406c62c8f19186229fc6128f6915922ba46ce857521453c665b18f7d22fe31e480d8c591b0a35b4549901507ee35fc6c185d31b2a0e5c3558afb15ee2bd45ab8c171aca34ac6e48a911e322ce45bd8d3707123b4472c8caf196a3454864919b206d34de63c901b16c6361480a83f71afe360c2e98d6d15262d5c78c8b3916f62a4460b8d651a5637247be917f18b236541cb8af715ea35146a382811a2a2f24864919b99a635f420f8eb69a2b31e46c2901507ee35fc6c185d320363c6459c8b7b152234548cd4f199b2a054478c4a91982e35945b18f7d22fe316480a83f71afe360c2e98d851b2a1aac57d8af718fe321c6a28d8d10e6385a63ccc791b0a2a4469b91ad195a2fd45348d37143a29fc8284a699bde3632656cd3718f22a448d68501191232b450e8a7f186229b45358a6916c63df48bf901507ee35fc6c185d31b2a19143998af7160e2be45748c291ea63da465c8c57189e2efc5ff8c211a8a37242fc8f35161a2d8c7be917f15d228746188d9518523da462b8bbf1842372479a8d3718f22a448d6901507ee35fc8608a891c9e34b477f8d7c961b40347058b7508622c346fe835b1d2e00343828a591996333c17f8bd51a9e3f8474a8c191fae3a3c742907120fe457c6c58bb916e22eac0b390571bc2179c6be873916be0e3c66c8ed91fba34b42b990ac977f34dc63c8a911bde46b650e8c3114da29ac5888b0f16c63df48bf901507ee35fc6c185d31b2a2c1c7a090cf235a36fc6b28ae918523da462b8c4f1a3a35145bd8bbe9a6f2a4463c8a1d14da29ac5888b0f1b0a35b46ca8b071a6e2a4450e90b11fea2d8c7be917f18b228746188d95184a3da45748c7917ea3594689901507ee35fc5488f8d229235f479a873322ba374c0918a6b14da2c1c7ac90031b4643046968aa10dee2bfc49590ad20c604c451283ed1b2a11fc5b18b0315fe2dd46d78cf11dd22cbc6f050b1952228746188b631efa45fc80a83f71afe360c2e98d851ada365469a8f7f2162372480e8ae9185235947b48c4718ae313c6c68d4508620f6c2fc819316f63cd450e8a7f1efa40541fb8d7f1b2a1ccc5a68e391d2e35f40068a5907163f3c6df8fd71e06374c6a08309139a41fa69bd1ad219a34dc7c6ca6b14da2c1c5b18f7d22fe31646188d95184a3da45748f8d0bd63d6c7fc8b93047a3fd48048ef9083e0b9c8324ff594da29ac5838b631efa45fc62c8c311b2a30947b48ae91eb63fd456e8a7f14d21aac11e873315f62bdc7808d1b12ae1dd459e4a9198f228746c28d6d203e36543998a9119523ecc50e8d950e66358a7d9d0ad18f22a945888b0f1f660e2c5a88f9c995340f45fe4f9d99122dd47ce8ce31e9b14447a64a9f96c63df48bf8d95047a2a7a63cca1d15462cfc63c8ca91e6a29fc80a83f71afe360c2e98d851ada36543998ad1187a30948d98f7f216240746b290cb22ca35948658a7f202a0fdc6bf8d830ba6357c38285a71a7a361480a83f71afe365439990f7157e2a5c6048f01031e09f45718de11afa363485c91b49a7b34c46a2516595ba45748b28d3d1a22374c54b8cc3031e35f409182791a8a378469886391bb23c72568ca1d15462cfc63c8ca91e6a29fc5b18f7d22fe40541fb8d7f1b06))) (q (q (ReplayFast.packedGroup 6 0x2dec6b98e4716c63df48bf901507ee35fc6c185d31b0a36540a88e751b1a2ce480e8bf5143a1d2c7bf8c5918992b2e5bd8acb215a447c6b98b81161e2c4450e8bfd1c8200343828a591c5a3dd460c8db10a0233a44688dfc95cb2ce462b8ae5015641a25fecbfd16f6391c5b18f7d22fe361462c8ad7189a320a5fecb7b1c8e2d8c7be917f1b0a35b480f8f7f17fa2a6654c901c96f735cc5c08acb215a391c5b18f7d22fe40541fb8d7f1b06174c6c28d9502a22a8c5988b7b1a0e39d46c68b39203a2c6c6778f7f064628746128b751b8e1ccc60f903d22a642d43f38b311e1e308406c8dc91afa45248064d079ae62cc456590ad223e2e0452e81db1a0e338c639908905b23f947424b7b959642b488f8d7317023224720800d1d7a412288fcb6316062bfc210911e9ae7391c5ee8b631efa45fc6c290f722a633bc80e8d8d18ae35ca723cb6317ba391c6b28d2b1b922dec6438acb215a3df48bf901507ee35fc7db8e0d001a2ebc56590ad1c1a00347168fb717ba391c6b28d2b1b923cd45bd901507ee35fc6ca889b18ee2d746b7883b191a3e945958cd3201a3c345789118975f399c62c8baf1afa323c70790390d7635ba706cb7b190e2d8c5818aff22d2383488fc511223d3ede1ca8dbf001a2dec64391691c1a14447db4d6f9ade2f746c28d6d16862d246ba4d6fa02a0fdc6bf8d830ba62f748a98d6f1b0a35b480f8df317ed2b2e5b18f7d1b0a2b2c5918e7d1d6a3df45b18acb1cfa34d48bf901507ee35fc6c185d31b0a365444d82c31a5e30fc5ff8d8d167234ac50e874b1b923cd43f38adf17022ccc80c8ddb1e16433c28e870914ba43747db4adfa01a2b7c5788c5b1d1a34b44e18c631afa377c6f890ce9d6b3dfc80e8d8d1ccf2f746c28d6d203e3e048a9901b22e242648664c3f97ba30fc697883b1efa2d8c565917f202a0fdc6bf8d830ba636541cb8af715ea34ac6e48e671d6a313c84d8d44987f3594723d0b51c8d34be7be8b63159639f45ee917f202a0fdc6bf8d830ba636146ca839715ee2bd48a98cef1a5e40746e48d651b1a399c75a8c3f189e270c6a28d7d13fe426a733cb7b1e6a32245b18f7d22fe40541fb8d7f0cba230c6be8e671a5939f65b18f7d22fe36541cb8af715ea315c0558ed29a6b3df45b18acb16462f748bf901507ee35fc6c185d31b0a36540a886070a4e34d473e8f7d16c62b2c59186070a4e34d46448b750cee330c6688cd7202a0fdc6bf8d5b19122dd480a83f71afe2ccc8e78a731666473c6448b7516c63df48bf901507ee35fc6c185d316062bfc82a91b1066e2f4c13b83b91c3630146738a5d19ca43748678de71a3929ce6be8a731fd21d2c3f38b1b18062a9c6ed8709082e2f4c7db4d5b9ab640348078dd31b920cdc04d8d2b1e1a359452e81db1a0e3fcc7058be11c1a338c6038fe9178e300a73ed1531a5e37248068d7d1cfa31840b389ff1cea2ce273ecbdd22a633bc80e8b631efa45fc6c28d6d1cfa35d486d8b5d1bde2a666268c571b1931865ee915319de407480a83f71afe360c2e98d6f16c63df48bf8d851ada407c6f98b431546318484a8a991cbe2f9c82c8ebb187934d65ee8b631efa45fc6c28d6d203e40541fb8d7f1b06174c80d8f811a6a3dfc8a98dc9203a40346be8b330bba453c8cf8c3d9b1a379e0558de696472d8c7be917f1b2a0e5c57b8af518b22c8a5eecbdd187a36146b68c791526459c5ab8c171aca40541fb8d7f1b06174c6ca86ab02a21ccc57d8af715ba166c86f8b39170e35145228ed1001643b45578aa91e012f765b18d851ada31e4549916716ae305c6b2901507ee35fc6c185d31efa45fc5ee8c4f1a8a332c5c38b3897bb31e46c2901507ee35fc6c185d317ba332c59c8b7b1ada2a4c8b38b57182e35946958dc91e6a3c646448d9505861aac3998afb15ee2be457a8ac70b362e1c6a28a451da22cf4655800b0ad232d48768e8f1c722a0452c8e131e0230641a68aad215a0d0c6748ee713fe318c6be8d2d078e3ae25c3cb7b1b0a35b463c8a9322ce2d5c60b8d651a56372478c8c89170e40541fb8d7f1b06174c6ca87331966426c6a382811a6227fc0068a591afa36fc7f08e9520422f246c3900d18ba2cb45948ce11fd62e948854ac79b2a2b1c5648f6899972d8c6c28d6d18f22a4c8b38b571efa45fc6ca815118ae437a5eecb631b0a35b463c8a9322ce2d5c60b8d651a56372479a8f7d22fe40541fb8d950586054457c8af517ba2d8c6c28d6d18f22a4c8b38b57182e35946958dc91e6a3c646448f7d22fe40541fb8d7f1b06174c6658dc116c636146b68c791526459c5ab8c171e323df48bf8d9502a229fc4ff8d8d18ae437a53fcd851ada31e4549916716ae305c78c8f7d1b2a054487b8a7f19ba21340c08dbf1a9e427c8168d8d15863da46b98ae320d22b3c5748de119a643b45c1910499bb29fc6658b631b0a35b463c8a9322ce2d5c60b8d651a56372479a8f1919123df48bf901507ee35fc6c185d31b2a1aac57d8af71bd633a46968cab0a5e3a3c0218d45148a3b426e0cd7d0cba145c00f84a3215a3a3c6968c631b822ce45bd8cdd189e35140218ee7069635dc68391691c1a3d3266ecb631b0a35b463c8a9322ce2d5c60b8d651e3232247be917f202a0fdc6bf8d830ba636541cb86ab15f62bdc57a8ed319ba390452c8c191dce) (ReplayFast.packedGroup 5 0x45fc80a83f71afe360c2e98d85152633cc7288a9922a63e546238c5718b2313c5ff8d8d1a3a351480e8ce31efe29643a5904c9f2b2f7454c91531f2a33cc6698a93143a29b45358b11161e43dc7238de121722e0c65b8b631efa45fc5818aff1b0a35b480a83f71afe36541cb8af7160e2bd46268ed31d6e2fd44248d651e0a34ac1348dc9154235f4552841f1e864654866504d9d2a413254cce471bc233cc7288a93143a2d8c7be917f1b0a35b46778a9921b533ce5498a1d21ee391c6f090b917062f745b18f7d22fe36146b68cf3152643dc7238de121722e0c80a83f71afe3e547f48f95152628745b18f7d22fe40541fb8d7f1b2a054484c8c2918ae31345fa8d6520da35f46894fe99fd23d046be8dbf1a9e36f43d48f631a962b946144cf3a2a633bc86d901d189a311c62b8d8d1a8233cc8b44f959526391c6f08b8308ee1774885830f1a063e52614ca93143a391c6f08b631efa45fc80a83f71afe360c2e98d851b2a2ffc6c68d1d203a2fd46148a85189a31646278f7f1ef63512549cd851ada2a4c6b78ceb16ae411c6c28d6d152633ac5ab8c171ade43dc7238de121722e0c3d48dd9061e36f48a68e471bc22e0c87b90b9061e36f460b8b631efa45fc62b8adb1e4545367288d8ca08f3d8c8238dd9061d411e5b18c171aca34ac6e490f71c8e378485c8b831efa45fc80a83f71afe360c2e98d851b2a1aac57d8af7221635f45728d8d190e39448238e471bc239446438c171aca43dc85c8b8316c63df48bf901507ee35fc6c185d31b2a1aac57d8af71b7e453464690371a8a399c6578c4f1c2d411e8a6800d1a8a411c6278a45196a2cf2885d0f71c8e378485c8b8308ee36f43be8867221537666c28d6d152633ac5ab90f71c8e378485c8b831bb23eec6718e4115224332675cd6f16c636146b690f71c8e378485c8b831efa45fc80a83f71afe360c2e98d9502a233ac80d8ceb1ade43dc7238de121722e0c6c2901507ee35fc720800d0e0a36fc5f08d9d21ee391c6f090b9170639040068d4f19d635bc5b18f7d22fe40541fb8d7f1b06174c6c28d9502a21ea47888dbd1afa39448368b389b3b3d8c6ce90f71c8e378485c8b831c82296460c800d1c5a322479a8b631efa45fc80a83f71afe36541618337151637ac740900c9b3b35f45728d8d1ca2323280dd01b18b230946268ac717ea36746b28e231afa11dc6908cf7153d34868568d211c8e37845c18c871ca21aec7db90389a432ce48298d2119a635146de8c7f230a0c3a572cb631efa45fc62b8d95072e2bdc57a87790cba3ada723cb631efa45fc80a83f71afe360c2e98d851b2a05447238ae51596)) (q (ReplayFast.packedGroup 4 0x42e45498aa3167e311c62b901d16c63df48bf8c4718ae2a4c55190f71c8e378485c8b8317ba36146b6901f202a0fdc6bf8d830ba636540a8823d1aca34ac6e48ce3001a29646a790491832287456d8cb11a8a41b48298d7d19a6442c6de915313de053484a8f6321b231948378d8d1f01407680e8b5b1bea32246778a1d1efe454c6128b31158e39ec82990ad19a61ea47328dbca0df059c8374cb1988e32c480a83f71afe360c2e98cb31b99338e6b2901507ee35fc6c185d316c6338c63f8d451efa45fc6238c5721ee391c6f090b9170636543558afb15ee411465a89651679338e87b8e471bc242e45c18ce29b1b309473d4c47a1ee391c6f090b9170636146238d8d190e3c947238de11ca2321c5498b831b7e35048244f25801a338a623ca93167e43dc7238de121722e0c5ee901507ee35fc6c185d31b2a1aac57d8af7203a37d46779153188e32247bf8f2515262a8c5ad8a1d203a32247bf8c47167e37d46128e2317ba33bc8a9901507ee35fc6a7910b1afa37248b88c209e4b00347929169208a31fc5ff8cb51a8a155472c4c8995262f7480e8cef22a62a8c5ad90f71c8e378485c8c891d79311e5498bdd203a33bc8a98aa316b643dc7238de121722d8c7be917f188e316475e8f7e952743dc7238de121722e0c5ee8b631efa) (ReplayFast.packedGroup 0 0x87b8d9516c608f40a88f7d22fe2f747238de11706))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000002040080050000000000080450000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000002040080050000000000080450000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,34,47,58,66,100,102,106,115,160,162,175,186,193,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b50,b51,b53,b57,b80,b81,b87,b93,b96,b117,b121]) rfl
