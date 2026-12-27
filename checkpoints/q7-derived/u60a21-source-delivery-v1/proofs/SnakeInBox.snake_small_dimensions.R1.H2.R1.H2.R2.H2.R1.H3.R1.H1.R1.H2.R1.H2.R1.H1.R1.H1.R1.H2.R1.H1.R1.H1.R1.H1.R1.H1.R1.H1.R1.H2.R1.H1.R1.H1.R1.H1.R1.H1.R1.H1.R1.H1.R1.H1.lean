import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 46732801155093)) (.fork (leaf 4210951) (leaf 51129505521691))) (.fork (.fork (leaf 131406606508239) (leaf 4456951)) (leaf 4522491))) (.fork (.fork (.fork (leaf 4358499) (leaf 476665144109)) (leaf 4571527)) (.fork (.fork (leaf 106115691372719) (leaf 4424089)) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1193447346517305449837751713954)) (leaf 121506572230797)) (.fork (.fork (leaf 53332690051161) (leaf 136904835670185)) (leaf 4456953))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 34638307647519)) (leaf 40669405231)) (.fork (.fork (leaf 950815326183445870738781503552) (leaf 4366867)) (leaf 4538755))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 133)) (.fork (leaf 4522457) (leaf 53975463))) (.fork (.fork (leaf 4325685) (leaf 1148880900271092483464258715728)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 4309295) (leaf 4211027)) (leaf 645)) (.fork (.fork (leaf 64328477483107) (leaf 64328745918563)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4342085)) (leaf 68727329169461)) (.fork (.fork (leaf 4292909) (leaf 87421577420827)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 56695539)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4522497) (leaf 464584073995)) (leaf 698225385127853240133640929290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 110512261177481)) (.fork (leaf 53332287348809) (leaf 127005338427527))) (.fork (.fork (leaf 4571561) (leaf 99517816152117)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 66528440148023)) (leaf 54303183)) (.fork (.fork (leaf 647) (leaf 136904835915945)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 89619526868995)) (leaf 123710025212113)) (.fork (.fork (leaf 130307497500845) (leaf 55630449)) (leaf 4424093))) (.fork (.fork (.fork (leaf 4489723) (leaf 53689057392)) (leaf 45501833335)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 43433863536647)) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 871577492225609515379708264480)) (.fork (leaf 841863304062539150880236142612) (leaf 4407779))) (.fork (.fork (leaf 35738356211743) (leaf 53332690001999)) (leaf 53942691))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 123709890863261)) (leaf 46732801122309)) (.fork (.fork (leaf 99516339658901) (leaf 121510330736797)) (leaf 44535120453701)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 57252663)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 53330676293661) (leaf 42334217674757)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4211039)) (leaf 4325661)) (.fork (.fork (leaf 4588027) (leaf 118207768879239)) (leaf 70925010329681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 103915459813421)) (.fork (leaf 56482521) (leaf 70922862534689))) (.fork (.fork (leaf 48453926946) (leaf 84122774184073)) (leaf 866625127531766708720460546126))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 55810695)) (leaf 4538839)) (.fork (.fork (leaf 4334095) (leaf 105015105904783)) (leaf 4268551)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 70925010083873)) (leaf 4506055)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 76424849481731)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4227393) (leaf 846815668756404478836625522758)) (leaf 105015105675311)) (.fork (.fork (leaf 44535523123217) (leaf 4268551)) (leaf 55024167))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 140204578693311)) (.fork (leaf 46734143692805) (leaf 4227381))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 119311441764563)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 54139323) (leaf 688339999733882083300511727622)) (leaf 4407731)) (.fork (.fork (leaf 58384725) (leaf 4587987)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 767577834835439091427274178582)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4473237) (leaf 72019286745091)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 56367819) (leaf 141303956283609)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 29138736029701) (leaf 836910939368709853920291733522)) (leaf 475322802985))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 757673105447744466510940487698)) (.fork (leaf 112711552868493) (leaf 136904835899561))) (.fork (.fork (leaf 49796268086) (leaf 140203773255855)) (leaf 4358509))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1168690358751333830316596068440)) (leaf 141304358985975)) (.fork (.fork (leaf 575) (leaf 577)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 732911281978507899821858521096)) (leaf 100615985488007)) (.fork (.fork (leaf 4489697) (leaf 67626072694811)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1138976170883411369896697168012)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 641) (leaf 57629541)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 39192829977)) (leaf 4506001)) (.fork (.fork (leaf 4440533) (leaf 4440477)) (leaf 4571547))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 131404458745903)) (leaf 4440531)) (.fork (.fork (leaf 4571549) (leaf 86322064891931)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4456937)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4227457) (leaf 822053844696854088489839919116)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 55941783) (leaf 4391297)) (leaf 4260161)) (.fork (.fork (leaf 135801968418967) (leaf 4292941)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4374825)) (.fork (leaf 76425118900227) (leaf 56515293))) (.fork (.fork (leaf 4538779) (leaf 140204578824415)) (leaf 47833655336967))) (.fork (.fork (.fork (leaf 54860307) (leaf 1124119076801887445271303995462)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 44535388905489) (leaf 445120127705)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 139105066262651)) (leaf 48934106505241)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 443375084243)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70926621139033)) (leaf 35736342749201)) (.fork (.fork (leaf 45636067449) (leaf 53331750412305)) (leaf 57731139264581))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 931005867666333557036501631032)) (.fork (leaf 56908557) (leaf 473711993635))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 26)) (leaf 58383297))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 4243797)) (leaf 29140078370853)) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221737177874552)) (leaf 141302345441489)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 24740957921293)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4227369)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 4309357) (leaf 127008962797667)) (leaf 140202833862815)) (.fork (.fork (leaf 4374813) (leaf 4374849)) (leaf 681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4243789)) (.fork (leaf 119307280507029) (leaf 53332287348761))) (.fork (.fork (leaf 4292987) (leaf 78624276406403)) (leaf 851768033450251791294591041608))) (.fork (.fork (.fork (leaf 601) (leaf 4440499)) (leaf 99517413531813)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 30239724216359)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 463107498759)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 970595771292620742025836265480)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4588005) (leaf 1084492905179650891422031331382)) (leaf 53331750412361)) (.fork (.fork (leaf 4473319) (leaf 4456841)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 442032743119)) (.fork (leaf 47830836371463) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 109411541508227)) (leaf 861672762837928402911926845468))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 112706183602245)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 139103322218653) (leaf 130306155323589)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 950815326183454880137596502112)) (leaf 52232775721031)) (.fork (.fork (leaf 21441483431939) (leaf 92919001325703)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4374809) (leaf 53385567)) (leaf 464315605771)) (.fork (.fork (leaf 52212482138) (leaf 110512261243017)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 128108608643239)) (.fork (leaf 4473335) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 4424185) (leaf 95118293082253)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 4407763) (leaf 4538761)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 70927023808609)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4571551)) (leaf 101716973658265)) (.fork (.fork (leaf 107211712913411) (leaf 69827243663455)) (leaf 4358453))) (.fork (.fork (.fork (leaf 4358521) (leaf 945862961526514563876414799934)) (leaf 128106595147973)) (.fork (.fork (leaf 4235779) (leaf 4260223)) (leaf 4325717))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57730333745223)) (.fork (leaf 4424105) (leaf 56924943))) (.fork (.fork (leaf 56122029) (leaf 50064736314)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 475054334761) (leaf 116008879808643)) (leaf 52229017165851)) (.fork (.fork (leaf 70926889607261) (leaf 4243781)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 130306960662733)) (leaf 80814775779332)) (.fork (.fork (leaf 623) (leaf 114912724066501)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 4587983) (leaf 1158785629216065251710269030484)) (leaf 4456961)) (.fork (.fork (leaf 123709085556881) (leaf 141304224768237)) (leaf 693292364427729395758477246472))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4571545)) (.fork (leaf 99517816021045) (leaf 657))) (.fork (.fork (leaf 55220799) (leaf 881482221023039860632889884708)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407707)) (leaf 54494462076)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (leaf 4243739)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4243757)) (leaf 123710025162959)) (.fork (.fork (leaf 4276601) (leaf 107212249784323)) (leaf 54122937))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4407683)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 439213826761) (leaf 4465183)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 466194883345)) (leaf 4276533)) (.fork (.fork (leaf 135805190037703) (leaf 66526963769429)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 85218258280459)) (leaf 134705812644067)) (.fork (.fork (leaf 66526426865689) (leaf 1208304440598833875863278780520)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 54319569)) (leaf 4522421)) (.fork (.fork (leaf 4473321) (leaf 128107668906181)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4407775) (leaf 140200686117023)) (leaf 114912724066449)) (.fork (.fork (leaf 121509793800269) (leaf 4276569)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 47245819920)) (.fork (leaf 4227417) (leaf 4309321))) (.fork (.fork (leaf 4440523) (leaf 478275953455)) (leaf 4358525))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 96210421866511)) (leaf 35736342732817)) (.fork (.fork (leaf 113811198697607) (leaf 673482905652448238364382052364)) (leaf 4301323)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 451160662759)) (leaf 37934560485379)) (.fork (.fork (leaf 31339772813353) (leaf 35738356146207)) (leaf 250))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 54155709)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 69823216607263)) (leaf 56859399))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 54483429)) (.fork (leaf 4210975) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 112706183635021) (leaf 4473337)) (leaf 4407799))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 58384719)) (leaf 4505993)) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246649167888)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 4440469)) (leaf 57449295)) (.fork (.fork (leaf 4243837) (leaf 46574649350)) (leaf 4440493))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4211043)) (leaf 639)) (.fork (.fork (leaf 136904298930329) (leaf 4309347)) (leaf 1010224360840251973481186525208))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 713101823203226734181224775696)) (.fork (leaf 85214097530891) (leaf 11545744547843))) (.fork (.fork (leaf 95111044505613) (leaf 762606125262424593148619816980)) (leaf 39035280089091))) (.fork (.fork (.fork (leaf 452503003883) (leaf 139104933028021)) (leaf 53331750395977)) (.fork (.fork (leaf 55528894341157) (leaf 649)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 817101480593356630685620125706)) (leaf 4555253)) (.fork (.fork (leaf 56548065) (leaf 66524279136309)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4325757) (leaf 455858856691)) (leaf 443509318355)) (.fork (.fork (leaf 66527500738601) (leaf 66524279119897)) (leaf 452771472107))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 35738221977645)) (.fork (leaf 4587985) (leaf 4506065))) (.fork (.fork (leaf 44535523156041) (leaf 4374837)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 432904823479)) (leaf 54876693)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53025075)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 26941055115281)) (leaf 58384647)) (.fork (.fork (leaf 105014032031895) (leaf 767577834835439091427274276902)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4440541)) (leaf 4440557)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 633)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1158778375661147563935220793428)) (.fork (leaf 1188499817268455153417153937504) (leaf 4407695))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 101717107974297)) (leaf 4210999))) (.fork (.fork (.fork (leaf 154) (leaf 43354087511)) (leaf 68726792233005)) (.fork (.fork (leaf 96214716899367) (leaf 140204578889967)) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 64328208916533)) (leaf 48933703852101)) (.fork (.fork (leaf 4325683) (leaf 1257824460501553204927940493436)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 54696447) (leaf 96210421899279)) (leaf 4588031)) (.fork (.fork (leaf 124805644050563) (leaf 4555261)) (leaf 58384727))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4407751)) (.fork (leaf 935920755438411884356153589818) (leaf 109410601984131))) (.fork (.fork (leaf 57729796874309) (leaf 688339999733990172990103502854)) (leaf 48933703852103))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 50467438656)) (leaf 99509627953173)) (.fork (.fork (leaf 140204578660475) (leaf 48934106112023)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 53188935)) (leaf 56531679)) (.fork (.fork (leaf 42334217707533) (leaf 4358445)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 95118829920301)) (leaf 4530727)) (.fork (.fork (leaf 4325697) (leaf 130304812884013)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 18143888236557)) (.fork (leaf 4211023) (leaf 106115288703129))) (.fork (.fork (leaf 4506083) (leaf 47830836387863)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 17044242358287)) (leaf 4227353)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4563499)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 58384657)) (leaf 635)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4374835)) (leaf 671))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 68725987057749)) (leaf 4587989)) (.fork (.fork (leaf 122609976598687) (leaf 4588033)) (leaf 121510062301381))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 91818415939715)) (leaf 101716973494325)) (.fork (.fork (leaf 53017886822) (leaf 4243717)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 53598585) (leaf 26941189365801)) (leaf 124808194449539)) (.fork (.fork (leaf 4374789) (leaf 68726792429613)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 56335047)) (leaf 55401045)) (.fork (.fork (leaf 4227437) (leaf 469148033815)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4522393)) (leaf 114908697059469)) (.fork (.fork (leaf 110511187435657) (leaf 57432909)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 141303956185305)) (.fork (leaf 4260169) (leaf 140200551833759))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 891386950410734484999266664520)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 54628696190)) (leaf 141304358772929)) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (leaf 4407803)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4456873)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 4227361) (leaf 140204444672215)) (leaf 4596271))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 475188568873)) (leaf 57088803)) (.fork (.fork (leaf 443643552467) (leaf 124806046703747)) (leaf 127008828055651))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 478410187567)) (.fork (leaf 4424129) (leaf 4243805))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 139105067032699)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4473299)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384737)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 69825364353055)) (leaf 123709622493385)) (.fork (.fork (leaf 47834058006599) (leaf 141303956299993)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 4588009) (leaf 4309289)) (leaf 439079592649)) (.fork (.fork (leaf 120406926319643) (leaf 54843921)) (leaf 96217938927759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4555183)) (.fork (leaf 136901614297269) (leaf 70926889590881))) (.fork (.fork (leaf 4571585) (leaf 4506059)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 38521659407)) (leaf 4301323)) (.fork (.fork (leaf 57662313) (leaf 69826975031351)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 734096635537178628)) (leaf 52883652708)) (.fork (.fork (leaf 7194383321030331514884) (leaf 1138976170440675999679115264076)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 66524816023605)) (leaf 58006419)) (.fork (.fork (leaf 55761537) (leaf 4440525)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 57826173)) (.fork (leaf 55530505150469) (leaf 4473257))) (.fork (.fork (leaf 139105067245789) (leaf 35736342749209)) (leaf 4596271))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 467671458581)) (leaf 98)) (.fork (.fork (leaf 53008689) (leaf 53332287234073)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 901291679798411096616602468428)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 141304224751841) (leaf 53328528744465)) (leaf 4227357))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 648721082183211673325238550535)) (leaf 4407743)) (.fork (.fork (leaf 118208171548823) (leaf 713101823203226734181224775704)) (leaf 471966950177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 42414448713)) (.fork (leaf 58399683) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 58384741) (leaf 30239321546759)) (leaf 130306960629957))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 29140078338053)) (leaf 5014110)) (.fork (.fork (leaf 457201197817) (leaf 15971647750865510403)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4276531)) (leaf 665)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53286355050)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 118210990497927)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 4489725) (leaf 118211393151111)) (leaf 68727732084845))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 55990941)) (.fork (leaf 130) (leaf 4489665))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 85222151577731)) (leaf 4456927))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 134702322327605)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 50601672770) (leaf 4440501)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 822053845287203942044074016780)) (leaf 4424161)) (.fork (.fork (leaf 92918464454791) (leaf 4555237)) (leaf 4260129))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 135805324288227)) (leaf 136904298930377)) (.fork (.fork (leaf 58384693) (leaf 70927023824991)) (leaf 4211015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 4227345)) (.fork (leaf 583) (leaf 4587999))) (.fork (.fork (leaf 4342109) (leaf 990405230067978467210733617168)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 4276485) (leaf 47782756376)) (leaf 457066963705)) (.fork (.fork (leaf 464852542219) (leaf 56875785)) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1119166712108022117865006071876)) (leaf 437603017411)) (.fork (.fork (leaf 130303739125805) (leaf 4211019)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4424137)) (leaf 4407783)) (.fork (.fork (leaf 57613155) (leaf 4506057)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4243813)) (leaf 4342047)) (.fork (.fork (leaf 55614063) (leaf 1163730740281207899548793618518)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 470893077275) (leaf 460154348287)) (leaf 55253571)) (.fork (.fork (leaf 35737416622125) (leaf 56302275)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1242968575345848894931856703606)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 461496689413) (leaf 16084304263614980227)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 53926305) (leaf 123709085573325)) (leaf 4407719)) (.fork (.fork (leaf 4227405) (leaf 119311441666201)) (leaf 4391243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4276579)) (.fork (leaf 4506031) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 139104664330421) (leaf 127004935774343)) (leaf 1158785629363639204299945443412))) (.fork (.fork (.fork (leaf 4399639) (leaf 141304358985967)) (leaf 434515632827)) (.fork (.fork (leaf 70927023349823) (leaf 461630923525)) (leaf 732911280207620468745741565960)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4424081)) (leaf 57039645)) (.fork (.fork (leaf 42682916941) (leaf 56154801)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 96216999387271)) (leaf 139103322218701)) (.fork (.fork (leaf 128107132035271) (leaf 46173003905)) (leaf 52228882915351))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1188499817268455153417690808416)) (.fork (leaf 83022322917507) (leaf 30239724199943))) (.fork (.fork (leaf 138003407790235) (leaf 51133264076869)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1247918824308831417896466317432)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 48051224604) (leaf 46734412161093)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4440549)) (leaf 4538783)) (.fork (.fork (leaf 134704738771141) (leaf 14844950634499)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4407727) (leaf 29139004497941)) (leaf 53332690018385)) (.fork (.fork (leaf 99509359501333) (leaf 29139004465157)) (leaf 1208304440598833875863278518376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 53401953)) (.fork (leaf 70927023611969) (leaf 7129))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 39058595863)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 827006209981051255601953849358)) (leaf 4407759)) (.fork (.fork (leaf 53795217) (leaf 4571575)) (leaf 110510650499207)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1129071441200555326253214793800)) (leaf 4391247)) (.fork (.fork (leaf 120407060602907) (leaf 1084509830141125496230477217846)) (leaf 4227333))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1005271996146404661023355322390)) (leaf 87420906365063)) (.fork (.fork (leaf 127007083520135) (leaf 643)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 44025258081)) (.fork (leaf 140204713140347) (leaf 4456849))) (.fork (.fork (leaf 141302345490653) (leaf 40266702889)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4407687)) (leaf 4391267)) (.fork (.fork (leaf 14844279480323) (leaf 4505991)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 12645390409731)) (leaf 114912858284177)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 625)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 42280214599)) (leaf 136904835801289)) (.fork (.fork (leaf 96210556149775) (leaf 455321920243)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141304224768245)) (.fork (leaf 105015642808479) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 55530505183301) (leaf 55974555)) (leaf 629))) (.fork (.fork (.fork (leaf 58384713) (leaf 4473271)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 141304358985951) (leaf 53332287348821)) (leaf 4325655)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1138976170883411369896294056012)) (leaf 4358505)) (.fork (.fork (leaf 67626206978075) (leaf 4489645)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4563499) (leaf 4465183)) (leaf 66526426865737)) (.fork (.fork (leaf 136905775308983) (leaf 4211031)) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 135804653068439)) (.fork (leaf 55073325) (leaf 138003542139035))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4358523)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 124808731320451)) (leaf 68725718556749)) (.fork (.fork (leaf 44) (leaf 68727732084829)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 84122371432583)) (leaf 86322065793051)) (.fork (.fork (leaf 453979579121) (leaf 4440571)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 72019286777859)) (leaf 4325749)) (.fork (.fork (leaf 4243811) (leaf 58384705)) (leaf 4243715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 80823165411331)) (.fork (leaf 53959077) (leaf 458677773053))) (.fork (.fork (leaf 55531042021381) (leaf 466060649233)) (leaf 4473241))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 4505987)) (leaf 135804250415255)) (.fork (.fork (leaf 99509896388629) (leaf 99509359386645)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1044890913106860332580175134758)) (leaf 455456154355)) (.fork (.fork (leaf 54663675) (leaf 1267728283084220674327277469824)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 57596769)) (leaf 4440573)) (.fork (.fork (leaf 31339638497305) (leaf 53332555702301)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 134702322065461)) (leaf 55204413)) (.fork (.fork (leaf 69827243728991) (leaf 57072417)) (leaf 56892171))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 48933972287513)) (leaf 70926889607285)) (.fork (.fork (leaf 57105189) (leaf 128107668906183)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1010224359954776731096469012504)) (leaf 4309317)) (.fork (.fork (leaf 4210971) (leaf 105014032031887)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 128107668971721)) (leaf 4588001)) (.fork (.fork (leaf 631) (leaf 4489631)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4342097)) (.fork (leaf 18143888236565) (leaf 4260113))) (.fork (.fork (leaf 17044108140551) (leaf 85214097530899)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 66527500509225)) (leaf 66526426767385)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 53331750395921)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4522489)) (leaf 4432411)) (.fork (.fork (leaf 53565813) (leaf 1143928535577249675704961974350)) (leaf 4325755))) (.fork (.fork (.fork (leaf 56679153) (leaf 136905775440055)) (leaf 4522397)) (.fork (.fork (leaf 69823216672815) (leaf 140204310323383)) (leaf 48185458718))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 127005875364007)) (.fork (leaf 30238247673863) (leaf 103916265447477))) (.fork (.fork (leaf 57056031) (leaf 841863304062557166928214507588)) (leaf 4399639))) (.fork (.fork (.fork (leaf 460020114175) (leaf 95115071168557)) (leaf 4506061)) (.fork (.fork (leaf 4243795) (leaf 1049843277800703140339202981928)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4555189)) (leaf 4243763)) (.fork (.fork (leaf 51407077454) (leaf 123709085556937)) (leaf 4473301))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 54712833)) (leaf 114912455172233)) (.fork (.fork (leaf 4456905) (leaf 125909316690019)) (leaf 123709890961617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 470356140827)) (.fork (leaf 458543538941) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 47832447049751) (leaf 708149458509379421723259224078)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 51132995575837)) (leaf 58186665)) (.fork (.fork (leaf 136905641205941) (leaf 131405666967751)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 4342033)) (leaf 4424149)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 438945358537)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 55450203) (leaf 42951385169)) (leaf 136905775440087)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 53762445)) (leaf 65424633258007))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4440565)) (.fork (leaf 4555201) (leaf 4555257))) (.fork (.fork (leaf 4424109) (leaf 52642485)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4538781)) (leaf 58384717)) (.fork (.fork (leaf 4456839) (leaf 57219891)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 120406925860891)) (leaf 134705007239381)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 53221707)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 1025081454921766890906921844766)) (leaf 45631544647683)) (.fork (.fork (leaf 128108608643271) (leaf 437468783299)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 100615582834823)) (.fork (leaf 100617059360903) (leaf 123709085573321))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 441898509007)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 4391291) (leaf 440556167885)) (leaf 139100905971885)) (.fork (.fork (leaf 4473239) (leaf 4342041)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 470624609051)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 127007486189767)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 4227409) (leaf 693292364427837482149534138376)) (leaf 57730333810761)) (.fork (.fork (leaf 53332690018391) (leaf 693292363247137775041065943048)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 136904835899593)) (.fork (leaf 58384761) (leaf 47832447000599))) (.fork (.fork (leaf 136901614280873) (leaf 4588003)) (leaf 653))) (.fork (.fork (.fork (leaf 4506029) (leaf 452637237995)) (leaf 4587977)) (.fork (.fork (leaf 117111747322053) (leaf 117110136348821)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4334095)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 43435608825863)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4391293)) (leaf 99509896388659)) (.fork (.fork (leaf 4309329) (leaf 1158785629363652716749034913876)) (leaf 57731139051561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 56498907)) (.fork (leaf 861672762837928402911926845516) (leaf 33538661785629))) (.fork (.fork (leaf 134702591025205) (leaf 55531042054213)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 467537224469) (leaf 59930430972003)) (leaf 4407703)) (.fork (.fork (leaf 4440475) (leaf 4522395)) (leaf 4243821)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4260119)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 58384665) (leaf 4243741)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4342045)) (leaf 127008023060679)) (.fork (.fork (leaf 123709890896077) (leaf 18144022454287)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4456897)) (leaf 138003407855771)) (.fork (.fork (leaf 118208171532423) (leaf 4522495)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 4276597) (leaf 119311039013063)) (leaf 98416693764227)) (.fork (.fork (leaf 141304358969569) (leaf 1010224360840251973481320742936)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4456911)) (leaf 615)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4292973)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1188499817268455151218130681952)) (leaf 4260177)) (.fork (.fork (leaf 68727597867061) (leaf 99517815234611)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4358465)) (.fork (leaf 123709622509721) (leaf 87421711769627))) (.fork (.fork (leaf 140203773452463) (leaf 48934106603545)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 4260121)) (leaf 114912724033613)) (.fork (.fork (leaf 444985893593) (leaf 2163392811492445440261135065858036871672676356)) (leaf 831958574674898568059919368264)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 95110776053773)) (leaf 105015105871919)) (.fork (.fork (leaf 140202833862871) (leaf 123710025179345)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 4292893) (leaf 1143923699357457876775989264462)) (leaf 52822711)) (.fork (.fork (leaf 56187573) (leaf 443777786579)) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 114912858316945)) (.fork (leaf 59928820162629) (leaf 4473333))) (.fork (.fork (leaf 4407791) (leaf 1049828770395719859609753681960)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 226)) (leaf 53778831)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 55040553)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 55417431)) (leaf 4374791)) (.fork (.fork (leaf 4276503) (leaf 4538849)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 4325659) (leaf 4292929)) (leaf 35737953542169)) (.fork (.fork (leaf 4432411) (leaf 47380054034)) (leaf 4342113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 66528306044981)) (.fork (leaf 16079734143533146123) (leaf 105015105872015))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4473305)) (leaf 4456879))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 472235418401)) (leaf 135805189939383)) (.fork (.fork (leaf 4587981) (leaf 85221748859011)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 139104127590573)) (leaf 473846227747)) (.fork (.fork (leaf 4374801) (leaf 140202833862863)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 51809779796) (leaf 43433863553039)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53823291506) (leaf 140202699514015)) (leaf 4424117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 112711552966797)) (.fork (leaf 4243835) (leaf 140204577906811))) (.fork (.fork (leaf 4588021) (leaf 139103322218709)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 53328528793617)) (leaf 48934106603603)) (.fork (.fork (leaf 53332689936415) (leaf 35736342732825)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4587991)) (leaf 72019286728707)) (.fork (.fork (leaf 469013799703) (leaf 1178586625400023222798062420060)) (leaf 4358451))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 92919001391241)) (leaf 120407194820635)) (.fork (.fork (leaf 70927023825015) (leaf 4358455)) (leaf 140202699579551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4440517)) (.fork (leaf 931005867408065628105368862776) (leaf 54499815))) (.fork (.fork (leaf 450892194535) (leaf 43891023967)) (leaf 110512261111943))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 1183547452611514839356069363806)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4276505) (leaf 96211495673871)) (leaf 4506085)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4391245)) (leaf 101715094462601)) (.fork (.fork (leaf 123709622493337) (leaf 4522453)) (leaf 599))) (.fork (.fork (.fork (leaf 4260137) (leaf 122610110881991)) (leaf 70926620958785)) (.fork (.fork (leaf 58022805) (leaf 135804250415303)) (leaf 172))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4227433)) (.fork (leaf 4497955) (leaf 4292895))) (.fork (.fork (leaf 119307280507017) (leaf 124807791796355)) (leaf 55958169))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 128108474425541)) (leaf 4497955)) (.fork (.fork (leaf 95115071037453) (leaf 125908377215173)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53328528777233)) (leaf 4309265)) (.fork (.fork (leaf 4571573) (leaf 4342039)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 54352341) (leaf 4555259)) (leaf 53332555767885)) (.fork (.fork (leaf 4358441) (leaf 65427317907527)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4276553)) (.fork (leaf 473577759523) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4538769) (leaf 1109252612881106658073752371264)) (leaf 673482905652376172523805573128))) (.fork (.fork (.fork (leaf 4506095) (leaf 1134023806189564056888371396682)) (leaf 127008023044231)) (.fork (.fork (leaf 4530727) (leaf 34636696870927)) (leaf 4260225)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 95119232573485)) (leaf 35737953558581)) (.fork (.fork (leaf 123709085573265) (leaf 119311307448473)) (leaf 4505997))) (.fork (.fork (.fork (leaf 435992208065) (leaf 123709622395033)) (leaf 69827243532351)) (.fork (.fork (leaf 128106594902153) (leaf 99509896421429)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4587979)) (leaf 4325725)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 131403384938543)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 4325665) (leaf 136905775325399)) (leaf 44535388905541)) (.fork (.fork (leaf 131403384741935) (leaf 812149115899509319876720754696)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 5014111)) (leaf 24740152582149)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4292891)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 43756789853) (leaf 673482904471784551806394269704)) (leaf 4276521)) (.fork (.fork (leaf 437334549187) (leaf 4309255)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58384695)) (.fork (leaf 4538777) (leaf 1105924))) (.fork (.fork (leaf 59930162520133) (leaf 16084238292916330507)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4342087)) (leaf 35737416605737)) (.fork (.fork (leaf 58203051) (leaf 58219437)) (leaf 4309293)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 58384765)) (leaf 85214231748619)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 57990033)) (leaf 4555235))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4571565)) (leaf 4309253)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 58039191)) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 131403384971311)) (.fork (leaf 48856629288) (leaf 585))) (.fork (.fork (leaf 66526426882073) (leaf 95110776004621)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 70926889607277)) (leaf 57645927)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 72018481422339)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 41743278143)) (leaf 80823433846787)) (.fork (.fork (leaf 4473317) (leaf 58384671)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4456857) (leaf 137997233135739)) (leaf 4342049)) (.fork (.fork (leaf 464449839883) (leaf 137997098901595)) (leaf 124805778268291))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 141303956119745)) (.fork (leaf 655) (leaf 85218258296859))) (.fork (.fork (leaf 4391269) (leaf 51132727140421)) (leaf 4342043))) (.fork (.fork (.fork (leaf 52828443) (leaf 99513654517813)) (leaf 105015105904807)) (.fork (.fork (leaf 4473267) (leaf 139104664461493)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456929)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4243829)) (leaf 56138415))) (.fork (.fork (.fork (leaf 42145980485) (leaf 140202699579599)) (leaf 4555181)) (.fork (.fork (leaf 25840603750407) (leaf 69827109511223)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 134702322573365)) (leaf 4473315)) (.fork (.fork (leaf 96210421899303) (leaf 130306960629963)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4342021)) (leaf 95111849811981)) (.fork (.fork (leaf 53330676293663) (leaf 4473303)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 812149115899473287231209766920)) (leaf 4210967)) (.fork (.fork (leaf 123709622509781) (leaf 130306155323469)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4489647)) (leaf 46843117578)) (.fork (.fork (leaf 95117218521101) (leaf 66528305913909)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4325687)) (.fork (leaf 96218744217647) (leaf 4555255))) (.fork (.fork (leaf 122) (leaf 1238016210762704572061983604852)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4538829)) (leaf 96217938911367)) (.fork (.fork (leaf 4522423) (leaf 48933166964805)) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 136904298930389)) (leaf 35738356211759)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 118209782145159)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 58384681) (leaf 66527500738633)) (leaf 56171187)) (.fork (.fork (leaf 96214716899371) (leaf 119311441272983)) (leaf 18144022437911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 106115288703145)) (.fork (leaf 4555177) (leaf 55531042086981))) (.fork (.fork (leaf 44964896879) (leaf 55237185)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 4538837) (leaf 69825498701903)) (leaf 464718308107)) (.fork (.fork (leaf 134706081079523) (leaf 5021876)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 87421577519247)) (leaf 54532587)) (.fork (.fork (leaf 53205321) (leaf 454113813233)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 476933612333) (leaf 100615985504407)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 130303739076653) (leaf 135805726941411)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 140200551833775)) (.fork (leaf 101716972740661) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 40132468775) (leaf 451026428647)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 54893079)) (leaf 4456887)) (.fork (.fork (leaf 99515801968661) (leaf 1109271653573455062323789299776)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 51272843340)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1218209169838954549289179250796)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 57285435) (leaf 4489709)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 53332555767837) (leaf 120406926254107)) (leaf 4456919))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 55530236715013)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 17043571204103) (leaf 57730333745221)) (leaf 55056939))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 679)) (leaf 134702322458677)) (.fork (.fork (leaf 4407767) (leaf 106115557138605)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 125906229502117)) (leaf 139103053652125)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4555241)) (leaf 4522465))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53331750363153)) (leaf 58384685)) (.fork (.fork (leaf 4407711) (leaf 89619258433539)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fac70c4e59953a1ffc3398e4d0dc6153c72c8e131b8e39241f4855f074e1124360858d065a05f472b4e59872e129c1d34e578c4609d2726ca731b8e393272ac321122a36cc6db8a7c9ca70b9c13a4e519b92393e5398e4d95ea09d2724ce0f1846345c68a830f03be213470a4e4b9c6232cc6588cab1c9632c46558e41068635c46ba8e490f15392e5e38d731af20d0c3c5886901d13926710886905be391e5d58e458db62faa721caeb0a053906718843301d2246c43486db0f162fac6bd8e3f85be388271ecb310efa0d1a710cb651c4231bc6388ac50bde029c2c34e219c1a29ac0978965014e2b1463a85ee9c7738dc7188e3b0cc22eac36d8a1b01d238645f582df014e38842f78ca51aea0d0a710c7e90cc22eac36d80e91436388271dce311c6e286c33080e9195232bc71cc3431ae21e2a71bc7e91c630a2c71ac9e905be2d947198e3518e231d47184e359c6a0db446a89e907ee0b7c5e380a71a7e17ba71ac12f0b0e29ac7068c6f158a34dc69c85ef178e1ec41fb88d49c6731cc63b8e31981e38345628e2f92ca29aa716c397094e153a715c5470866054447c8c170e0204245a3812514b138a62a38d7d1aee38a2711ca730e5a2bd44b68e229c53310401d87711c4f1e2c65283429c4b140c2f74e23895a370413a4e218f1638646bd8beb0bde0b7c0534e1f85c201e270dcb5f1c3538763d48e1b91ee147270cce19194a32b41a18d73178d38663c58d711af20d0c6538bc69c2f14e4689890c9c2b14e46f4890c9c272e3c708cb0f1c1f308c20e4e0d90821bea705c8510d09382650486849c0f19443424e0583c61a12701cb150d0938063ac86849bff0c4c3424dfd92061a126fdc5310d0937e636486849bef09b43424df5808a1a126f9cbd90d0937c640986849bdf0afc3424ded8d0a0d5410f4deb8d0a293410f4de98d0a118c10f4de78de61e5a6f2c2a10f2d378e45387969bc309e44a34ddf809a251a6eecbdf128d376e40c89469bb30fac4a34dd793ba251a6eac60b128d374e1af89469ba3255c4a34dcf8af2251a6e6c121128d372e44089469b93251c3c6856c9b8f251c1a2856c9b8b251c082856c9b87251c5e5856c9b83251c4e4856c9b7f1a1412181149b7b1a1423d81149b771a1400c81149b731a1462981149b6f251c4a9845c9b6b251c2ba845c9b67251c08e845c9b63251c52b845c9b5f2dfc3cb4dad89521e5a6d5c79700860d4a6d4c79717aa0d4a6d3c79710220d4a6d2c79707be0d4a6d1c79713aa0d4a6d0c797057a0d4a6cfc797116e0d4a6cec797010a0d4a6cdc45d0192251a6ccc45d171a251a6cbc45d0f9e251a6cac45d072a251a6c9c621022936460de81149b1f2bcc08a4d8d8e5604526c5c2e50229362646f81149b0f120408a4d85803e04526c1c55d0229360608a8bbf149135fe08a83cd149135f608a85e7149135ee08a8ac1149135e608a86f5149135de08a82a3149135d608a84d3149135ce08a806f149135c608a8c07149135be08a895908b935b608a857b08b935ae08a812308b935a608a8a5d08b9359e43387969acb10c43cb4d6394321e5a6b0c45d0cbe04526afc45d03f604526aec45d164e04526adc45d0ede04526acc12d08b9355e534845c9aab1a7422e4d53803611726a8cc5508b9353e43a845c9a9b110c22e4d4b945211726a4c45d030a00026a3c45d157200026a2c45d0dd600026a1c45d053200026a0c45d1142000269fc45d099e000269ec45d00d2000269dc45d17fe000269cc45d1066000269bc45d0812000269ac5b7043d34ce54c821e9a6309cc10f4d2f808e087a696cbdd043d34ae1f3821e9a53023410f4d2796a6087a692c79d043d348e1ac821e9a43253c10f4d1f8ae6087a68ec21f18ce1a1268dc21f11121a1268cc455043d345e10f83490d09345610f8bcf0d09344e10f89cf0d09344628a83529a1f02d41a94d0d96ea0d4a685c6790ad93426107856c9a0f2d042b64d058f1215b2681c3410ad9340649d856c99ff15b437c894699fb0aac2b64cfb843e05fc5244cf9843e2ac45244cf7843e1b945244cf5843e0a4c5244cf398760d4a678c73306a533be472835299db143c1a94ceb8f7a0d4a674c37d06a5339e4ba835299cb0d4c044879699c71e6c1a94ce186a60d5c3cb4cdf86a6252c3cb4cdd86a615bc3cb4cdb86a6293c3cb4cd986a608943cb4cd786a6221c3cb4cd586a6042c3cb4cd38a920d4a668cb371491333e3c18a48999b24d45244ccb8ab22922664c0f91491331e5dd8a48998b1fe45244cc398022922660c835149132fe2058a48997b29244758114997729240598114997329245b88114996f1f045244cb5949225e408a4cb39492051408a4cb194921aac08a4caf9492123c08a4cad949200ac08a4cab949230bc08a4ca99492109408a4ca79492282c08a4ca59492194c08a4ca3949217ac0004ca1949206340004c9f94922b0c0004c9d86a60fbc3cb4c9b835a0d4a64ccae106a5325e38d8352992b0b541a94c9391920d4a648c4f706a5323e0008363149132363128000991707040004c8985d20002643c8e30001321624280009907008c0004c81984a000263fc0011522117263ec0010d86117263dc269000131e600089d308b931de0008ad108b931d6000870b08b931ce00084e708b931c6000808308b931be0008b4f08b9) (q (ReplayFast.packedGroup 6 0x40162a786e29f3b3d7c1838c170e023e740844f9b9f362d1a801cf0115293e867198fa1089d38ce7668e32a003122c1bf4fff871a065403d874c9c37065403d8b089c3b3c8c70e4d3597823022698cd311a6a387627e88d11c3a060470d4ffd98b23fee1b98ff9837e3f467e88e1306593fb606e8a131fda2a0a7fbc85d12213f8e7f1874c9feb217426a8ff38e82167a7f8ce4f1466012a7f7c31d012538462538e1101ad3fb63a08b030b3e069c42e8fe9063a0d6c0494feb8cda20e27f4cbdb1dce20527f3c93f13953f965d586610b4a2c247f1c07b14b206544ad867f0ac93f862b2819500f53f7e24581c29fbb37ac29c8e2d953a383c71686e29f3f3e7c1834d6f9ade36dc6de82269fb704ec59e4fd99c860ac27ebcb471fab23e40848701182d3f4e4b686729fa305f454e4fcf891611327e6c26b1b593eee04b8c031f76230a7e5c09b08e63f263c88fc7979a0acc42285211ebd3f166078ac49f873d3c2d288f9182e1c040848b47024a231c13e86cf0e3215f44ad84530cfe24fc2b289cb032a137c03d81d70e9a2e1c1c6803b10d2151c5d581750db638645758e25178e2fac16f8f9106b93f060d38093160614f47dfca8314253ef633682209f77264c1e54fb99d9a086a7dbc3011f6b2964118895b147d3eb67d68c6f158a161c71d85a511f2305c3808109168e049452c4fb39a3613b27d8cecf1b8a370c226887b078e2ee44dc86c51d76356c6af8dac9f5f1a0c6a7834e998f074c66382fe9f5b3834535812f1c76169447c8c170e0204245a3812514b13eae71b8bc69f532eac33085a51f4f23e452c8c17024a1c045a381089efb3c9c6d78c6308e22ee419b86c5001a3df27d2cd370bdd3e8e36d891b06853e861838f9f982e1c040848f9d968e3e6e0928a589ed33da46364f999e6e0d6c55b8ec703453e5e22f8f8f04293e562358193158d38ce77c8a469c4b31e47128e329c3310cc41184bd0db62eac48d88691c313e0e7938f829f271d4c5234f919a7a350c7104f8f966a08da7c6cd6507b23e2c7bc8b449f1735946f3858307b226c27c4c45718d93e1e6b28db51b622d147bc8aac9f0b264c5d64f8383aa28da7c0c24914e22ee4457863a9eff122c2914f7d946e19346d64f7b966a11aa7bccbad1326318a7bbc66d0d213dd66f3828e9ee70f2c7b8c99304e13dbe13889930d013db64578ac717722cd4538846b04923b743c34f6b8ff63da622b80129ecf11c42ea800c9ecb31b422b8c5c9c83351c6a18bc718f232b471985ef1c82140c70c8aeb10d23d8c4114e47994a329c3c58bc710d2391a7b1cbab0db53d860a884331c62246c33088690db616943c58211195a34ec5e38e211c6f2fac16f4f5f8d723d7c54481fd1c6d3d7e72b821105be3d7669d8d411c413d6e29c83a71c1e3d661cb84a69eaf3d444864f55861e0e5c253854f0dc62a727a9c5ad0eaa14e27a8cc231099383e70781de9c2338440654f4f943638da718c0e91c6138d65558e349e9b21045834f4b81822e0a7a4c7c907113d1e4bf85a09e8b1ad412f4f43893a00d27a0cc3910c53cfe2178a169e7b196c0fb4f3b964a1daa79cc32112293cde2a080e49e6b2e8c3f14f33876226aa798c5c502dd3cbe25a80549e5b2f9440e4f2b87e6278a794c613035d3c9e571871c9e4b0b644674f2389f60282790c12914c53c7e34b823e9e3b313c4384f1b887a288a78ccb310ef93c5e198892c9e2b198c70d4f138406386a788cb2f1c353c3e3ba8e1a9e1b0cac70d4f0b924a386a784c8410e293c1e42082c89e0b210445e4f03908213c2780ce1b0a361e5a77fce1b017a1e5a6d7cdaf1c353bf63588e1a9df7096c70d4ef98932386a77bc0311c353bd661a8e1a9de7217c70d4ef1885a386a777ca151c353bb632c8e1a9dd707cc70d4ee986ca386a773ce1b12ba3872772ce1b0afe3872771ce1b024e3872770ce1b0d2a387276fce1b0476387276ece1b08ea387276dce1b002a387276cce1b1896387276bce1b10de387276ace1b08723872769ce1b14423872768ce1b0cce3872767ce1b11fe1e5a766ce1b0a521e5a765c84101313b265ad8e1a9d8f1e8c70d4ec586c2386a761c841187d3b064208aa89d7f210436c4ebd908212ea75dc8410bbe117275cc8951c393ade2608e1c9d6b017470e4eb397de3872758c8271c393abe1fd8e1c9d5b387401b835299e733cc70e4eab9c3a21941a94ea9974a3872753c7e51c393a961d98e1c9d4726b470e4ea18b8e387274fc1711c393a765528e1c9d371b5470e4e99850a387274bc4b71c393a5670d88731c393a4e70d843f1c393a465128e1c9d1f38743358e1a9d1b38745998e1a9d1738743bf8e1a9d1338741998e1a9d0f38744978e1a9d0b386c2aa8e1c9d0738740798e1a9d0338745db8e1a9cff38743f98e1a9cfb38741e18e1a9cf738742ed8e1a9cf338745fd8e1a9cef387419283529ceb387448e835299a7334c70e4e739c3a0cfc70d4e718ac23872737c0ff1c3939b65e18e1c9cd7200470e4e6987a23872733c9c31c393996420824c9cc72e8c3f1810e9cc31f7c32b86af11ea0bf454181a714262adc29e80929cbf38ac0ba4e5d934a0d7272dc0131c87115c3194e139c261b041d34e418866351c6a18d3d1c82246c5e386db18f238cc4118e430bdd395e71b8e310cc2286c5d580e90db6) (ReplayFast.packedGroup 6 0x388416f8d45178e2fac6cb8e2b1f3a17342278e33127944363d284529eab345c68a8f549ca331cc638883d07320bcc65b50e39e462b92713cf4b11d138c671883429e9f35746af872e9ec33c7417d510599fe39d474391049f533aac0a68ce9055d3e7e69e835d0d9e231c78e8d3b04223e7c7d48ae9089d38fe0a884330a8e05d46c08e3f1a7608446c08d7f1afa35dc2d28f611e9e389a71fce191c7d418e6a4835d20c605ac68a8d171222438c7aa8e50a1c7438c42e4fc7824a3f1a6b7cf3514a235ba885ccb9053544264798edd16f5441e5f58724a20b28e4742822f1cca192c1ba5103972222e46715101959217dc1cc852d05e6271c15780791992330465b50ff8e0a17da87ec5f70e0a271a87dcf230e3d43e667181970e2222e287bc9df0a3143d64e08c08a1e7392c52c8fd702a143c647a8a82a1df334c15a4e119c220e9a876c84105113efe06e88f51f7d436e3ff84d50e82167c42e89111bda31f41ae816b04221c647d688c70d9e03745098a8311ea30245e083e91c96436c52c50eb9e6236cc6da838ea1d316e474287d8a18f3c8486350e7874e344c4868f51061e0e5c2538927134143966548caf1c72054447c8c170e0204245a3812514b13936396858d089203f415281d1070e00bc3b38aa1134a24441ae885d1c9a438e2cf86730e821ffc26a50e1825e161c5358ac518de38327aacf551c9f38b47ab50639a923724831835d089205ac488885d0b3e1d0426a87ff0abe19cc1f48fdd1c9d437e46d84d6a1bb1b3c1694e1599fe3c8473a8c19032e2e4453a887d1cca3a3c51c4e498b5a33d467c8d151a2e392470a87d106a2035c7598222a1b7256c1c690d98cfe3f867f0874ca1af3cb46018d510ddd38e62198bab123621a471c50d59b5e3c9c51b4f599c923d641d34e459a7a3eb41084e479b5e3c9c59f4e199b0235fc6be8d77086638647238aeb0686389448d8e45178d385e6f68deb1c1f0c3c7078f511c2d434e78c816d12ce27da7ebc1251fad43467e48a58a19f175423850cd99261ecc4fb50cb9e32365c6ca878f21933da452350c793ce38ca862c07514621cba70fccf31e4e33a475185971c3d430e2b48edf169143066698c8d0e0542fe79089e7217142ee7938eab217542f64cd879f02c142ee5368ea10df942e67668a47216f3da471e4fcf9f9e148a85ad0a91ed638f27c7c46b1f1e38f27d0cf371b6e36c47f48c131f4209c2859cf1919d61b440e950b195be2552857c30f0fa142b60f78a03169542ae6d78787031e28da854cdb11b660a72853cacb20a542961e38c611b95428e78d89a2a143075c5c3509f9e4e36bc51b4ff588ae291272ec3e91ffa0a940e88387005e1d9c5508e5d122239647fa4e2d9bd214e471683a6a13b31c4809509b89ae236c1ea509989160ffa84bd00913e942560ea9068a12716947a7878aa1230bec847ce4318b9423655b8ec708b22234001845f078e2ee419b8b35023209c44fa80fb1fd202e414e8f3503ca35ba845c02d0f42300a829cf271b5e18ac2c19052a11335e46bd81d520d2113462e83c70aae26e46368ebb0ea638ca824c1ef20913f7654e86e31fba153a70dc5651c36113a835cf2320d5421e5809085891603827eecded1fb9420e7638ab70f893f767ee8d13121a0e9c7a89081894e0c3c1cb507f9d6e31a2729ce53049541f62d6852b0eaa281470b5075953a371c83a824aa0f73cbc14f5079936e2dea83bce030e5d41d61d38c4904ea2ec4839c89b05cd41c647a814a9c47388c339506f8732002468c506d94e619ca834cdaf20d141ae4ef89a8a0d33c9c51b5067a082153c3718a9ca0cb3cdc2304fbb8f423eea831cdc90b1a3f4413a50619e6e31a282fcc4901d94176336822ca0b7183c4aa50599c9a19ca82bcf4711f941563a0897d059540168028a9ca0a718ec7ca8786a0a329644ad867ea09f035c29c8e0f0fa13eee786885b1f7541364658ee8a0971d042cf885d063a024c06e8c33117e284c5418b031fda069c365835b0aae03ac81f5049874601aa823ce510ce541162d6890d2087281429550418c920c3c1cb84a7074d40ae2c6902b0e5940a67aa872d0b1a11243ff855f0ce60fa4539902911c140fe2e88dab02f13f263498fc89f8f085c7e34ffb9ff60082709ce130eed3d7e1838f5e9ffb3ff419e4ff99ff21eda7e8cfd10c4539063fd8457056138563248e14a04b40945474fe5976231241d34f9f84fa1c642be8453127e272c26f863f1f3e3f941c688c70db61b3c1ae8f911c6e390281ec35d20771b3c463503988ae1b2a81bcef90f8a291c81ac9f520671754001503181ba284c54188f51812270459e824b015a37ac8148539074e2a74470875500c229cc1de8673146610dc3ff804b131a135406b87410bba167c7f7502f9e822184696825ca05b148c24584dca0570e9c54e84a7200940a66f58539074e2a743aa889b0b5a31245d85027942614f2812c90d20472814480502181f6407e0c9845ea03b3cd46b74f9f9f3e3d7a80dc5810e8e0a0a80cc4570ff5405e2d68e158a561d545028e14a02b2fd417382749f773b3c7dd50139e5e2292808c45716dd3b0e6ad8ec29eab3d541d3500f924e2682806c38d10d13f767ee83a6a01718d42cf4fa1932622ba7f7c85d1fdd3ea67af8fa91c6a3e8449e5009866e2ef2803c89b11c1))) (q (ReplayFast.packedGroup 6 0x486650980dca42f297c33f521582a210ca909c54702e93d7e60b8f5e9c5f1864717509195d638be2818e2ea20b3c643fd8557002619f285acf2d216938568828e14a14f3d0485350539e82414a818d0311fad3e3678c8f8ca2773c8489d4fa19e823e82845cf2d211541e678e90789f0f3c647c350d99d66436284acf1d1dce3b7c84890949f773cb467f8de51f7542f678e90bca19b3c648664cc79e32331a908cf411825420e78e9082a0ff3cdc83f520f9e7216c2906cf391321482e79c86c6a4133cdc00252079e7603d2902cf3b1261480e7a08414a4033cc42d351ff9e62261a8fecf31151547ee78e8b9aa3f33cec19a51f79e8616728facf190cf947ce78c8b44a3e33c643c751ef9e3228f28f6cce5157d47ae7a187c2a3d33ccc38351e79e6601f28f2cf430709478e79d8628a3c33cec17551df997627aa8eecf1913ed476e7918aa2a3b33c8c36951d79e3a266a8eacf490c85474e79b8602a3a33bfc12451cf9e92250a8e6cf3713b1472e79b81a2a3933cdc1f251c79e82210a8e2cf4113f5470e78e8518a3833c7405c51bf9e8218ea8decf41182546ee79c8a7ca3733ce424651b79e72050a8dacf3904a546ce79684d0a3633cb460151af9e5a0a728d6cf2d00d546ae78e87c4a3533cb43774c7d98fa16128d3cf49183946966cd80eea3473c8c0d851a19e96144a8cfcf43141946767a48792a3373d2408851999e8230da8cbcf1d02c1465678e83a0a3273d0412e51919e821aca8c7cf410935463679b8222a3173d2420b51899e9221228c3cf2d016d46167968516a3073cb45bb51819e5a0bda8bfce95143d45f6798854ca2f73d2c26451799e9601928bbcf4b156545d67a08860a2e73d0401951719e320bfa8b7cf2d0e7945b679688eea2d733fc51c51699e322c128b3cc7d13d9459665d8a2aa2c73c6431b51619e321d0a8afcf1903a5457668e8998a2b73ccc52051599e621dca8abcf31065145567988922a2a73b3c04b51519e5a228a8a7cf190429453668e8c2a9c333aac70c514b9b723cf457350999976183477a851f03aa42544f590990899383e6d78e0ea29336ec79f89169f533c9c7d450c19e424302885ccf32215392679b8e48a1df3c8487750699dea41a2854cf2d215142ae79390aa9a633c8c6984e339e4238ca7f4cf371fd1430e7a490c2a28f3c748844ecb9ad23b2a732ce751cc93ece7568fb2a1d33c7487451459e6e292c74786869f0736bc7c151439dea425288dd11b09b14506796852504262dda89fcf3719ea33e42288e710d0d44f66d78ef51c1d44ee6698ea5183144e678c8db51b621f347c65137834e2c0c54151358baa1d3a899cf1d0f1e004c23884570baa18cc37f8b7b1b1a27ea86ccf371686164c6344fff9e0209c44c9887b1c1d3866793807906061bf27bccf79207d444676391109c73389436d8d491c720e341084e299b8e415a71bcf231351447679185c09faf3f5c4638a5904fa1b3c38c911d1c6e38a44ad82df02ea19fc70c85651ffe08427c9cecd1e420b747c94e2994b238a44ad90d9130944c662e912f88ae244a896ca8519d242ea895c961207d392e176837b1f85385e3038a83115223d2870cd731aea38f485a8fc591063aec24589b898eb3cc40a94fa58f620db42c38fa518ea31c47e24fa59f4a4382850c93f1396137c850502b854a3ff67fe80fd089240ac1cb8e170b1a392c3964fc99f922962894c4490abd3f5e52c8fd71c7d40ee81d882b153940ee5b5903aa24f20ec892c0bb1f971abc72ec65721a31f7c71dce3b09ea4342726c1ab1caf395c7268f551cb9392e7aa83e89caf3f74726503b89061e1481d818b107602ec35786570fbe395c69d8e3b09ea08e45a381090e02305c47c81511c9540ee0c5883b01761abc32b87df1c7613d411c8b4702121c0460b88f91c7e0fa40c5883b01761abc32b87df00a2231c81d8fcb075a07c412c8b7d0bd210427e5cbe31f95395e1088e3b09ea08e45a381090e02305c47c85a51cae0b7c71b8a591f9212cc27a4e3b80a2231c259903a9f5b3eb446386cf1a8e0d72891d1231a7238ea7d6d1231a723eb2891cd45042140ee722835c9c6f3e441ae4c7f98fe40ec71b4c7f9a860d72706ce0d1a6e38ee87085a51c7538de7068d371f5938366a082109c5f38bc70650e5a242439436d5121a24238dc63f8c71223d448663c911b178d447e6078e20a23b35241ae4e459a92391288dd11b223a045457e845ca23b44745248a0f022944760008b1d08b9446e88d911d00021d7c22e511d9492109c08a511b822a072c22e51198eb60c444e6911799ce3c846698b291d321c0a83acf49069938967c882df1a8e350c4118beb15d638945e34f519a7a438471d8d490b4a0842729cf4316f1383e79387869f87352472288c700a21f7c32b86af017620ec6bb8fc307d20f3c54e8e0f072e2cf46e38e5311360e9c253892713413f0e6b88d491a2a14e472288c700a21f7c32b86af017620ec68b8a59121a3f0c7a88b3d0eaa16b483a4fc39aee35d46b989c1079e30241f488f519620844541878b142603747e151159b6a36cc889cf310d75444679b8db71b62060c78789d8a21f358c6bb8ecd1e32443c2978c27147a220c63183c717721c343628dad1be637ba887c59121913e764c1875321933c847668f19219228f2715cd3b1a82) (q (ReplayFast.packedGroup 6 0x1a229d5cdb31e561d729d4cf271b5e19da9d3cf271b5e2cfa9d2cf2505514e8e7938daf04194e867a2847ea73f3cfc6dd876ca73b3cfc6dd8542a7373c5c6ae863ca7333b347908a469f733c847dc4faf9e423b347d753979e423b341a753959e423b3434153939e7a36e416d53919e7a36e40d94f2f9b6a3cbc6df8936a71f36d47978dbf0671328e79a8ca317a13b0e64e85d50d6e3b0a765ce7308ae0b44765538d80ee17bc562882321214e2e7398993118a3b2a731cca31cc53c167948db11e093c267948db11e113c0e7948db11e053c1e7948db11e0d427667d909ca713339446d81c911d94e1e6728b810c6223b29c2cce50e221cec476538399ca2bec476538199ca0bd4476537f9d2a1c140bd8290a6fb3a543888aaf05214dee74a85d30521454e67f819315ba454a9bcccff0baa1c5c8a9537799fe115c1679152a6eb33fc4c988c322a54dce67f81a922a5393652c82311c9a1e944424fc794b23f1c118510d94b239348864fe7889e3f9c26f863e9ebf113c7af81090e014036108900d0f15424e8498210a1434284108537184220e34219536f84221694330536d8462297c51f536b868624f43b885cc9c6b0d0c49e891b1c6940ee1a1877102e9408e1d3853901ae2434811903b02b2199281dc9b32075417e1d3905f13414da61d389a1207610dc3f65081a1020e9a7e4c3a7086e0ef2894c4ad009625b45194ff9895a0fa47fc91289cbb12b40258ff910f13f4e7e984ac9fb73f6c256512587d2181c8928bc100e13fee1f4804b1ff6157a815c3e90b1a44a269acd3507d1449e89383cf07d13f2e7e582fd034d402e0d3902b201541c616590711cb943761ae895521ba3f227fbc35d1fee05aa9b3c78b02a221a29b2c03b0f154d8e29c80d70eaa2632812d0250a71410e06b890d20862632857d0af01ad3ff67fe86f70c0d4d864548606a6bf22fc0498e3b186614f29aec8bf18660372868d0d1085622fa813c093204e38ea839ca9d20e609d2709ca9d1342384c3715007a00e2a729adca9d00c202b29accaf504e93f467e88274a6af012c2c68878a0b7012c5398a329caf395c82d4cfd91b62f1467e4ce391b61c3c671516791b62fdc8b34e6591b6163c732535591b60f6a9a9c8db09e54d4646d8c04a69f236c4e6534d8e0a200c67e4e918e0a11e4748534b8e0a04f473253498e0a0ae29a3c70517f14d163828836a6871c1404a53418e0a0c5a99fc705058d37be0c989d71bdd372e0c9868f1b9541360c9904c9b5b064c2d78daca67b064c3f8533b832631aa99cc193183d4cde0c98afea66b064c3b45333832620b2998c5d5046a372a997c5d502b636b263ec5d516c631f275dc5d512663aea996c5d5026d4cae2ea873ea653175463253278baa28b2992c5d509214c8e2ea8048a6431754201531f8baa151298ec5d50a954c6e22b83a902cd4c6622b846f1b953ba622b809d1dd14c5e22b87af18f94c5622b80f71d754c4e22b8418a623115c17c530f88ae289a986c45712994c2e22b831aa613115c07353078206299474853058206131c8b3510b82060f24885530382060dd4732530182062f2297fc10310114bf608181e8a5f7040c1534d199702294c68c52f99702040467e52f797021a6474852f597022b546714fb3970218147d952f39702124a978cb8117cd4bbe5c08198a5db2e0440352eb97020f5a974c68d05ae3ba2973c68d131e36b28efc68d1132477a6c1c68d0ce2360a972c68d0a0231f2971c68d16454536245802722994b86245870d1bdd4b7e24585bd02cd4b7624583ff23bd4b6e24589391b054b66245896318f94b5e2458644a5ab122c12352d3891607e2968c48b02314b3e2458b38a59b122c42a52cb891617b2964c48b0bf94b1e245853aa58b122c60a52c38fae271467e51658fae11148b24cb78fae0bcc65b52c18fae10048b352bf8fae00fa95ec7d713c14aee3eb8b92a5731f5c21a52b78fae2af295ac7d70fb94ace3eb84eea5631f5c4a052af8fae1852956c71108ce3462955c71107a633f2954c711002e3a42953c7110e7232da63dc7110fa631ea952c711058a3eca951c7111576442a950c71114ea399294fc71118994a763888948a5371c441a552998e2220a294bc71116b14a5649e832307714a4e49e85470b994a4649e8bab1c69441e5e38805097a06da7d2cbc7100a441c7d2528f93262b4c6f7528d932600446e5528b93262d74774528993261b146d6528793260cec6c1528593261fdc75d528393262792940c9930ae149fe4c98204a4fb264c40b515d9732457293dc9db1f6549e60d28fb2a4ef223c7d9527582363462939c2291a3149c63458d18a4df158c67e526d84823a42935cc511d2149a61ee8e90a4cf0b0467152658bfe338a931cc5722c9498600e9164a4bf11f48b2525d959e459292dc187221549662f0910aa4af26ec88552558dda442a929c7092215494657b8cb6a49f071c65b524d8c5e32da925c06322cd49262729166a48f25bc73252458d463992921c0811cc949062ca914ca47f29ec8a6523d834237ba91dc3e11bdd48e63008deea46f03640b3523594b6372a919c7a71dd148c627c8ee8a45f2a4c6d6522d8986477a915cbf323bd48a602f91dea44f08246c152259676360a911c0a518f948861b58c7ca43f1e0475d521d97ea238290dc24b1679) (ReplayFast.packedGroup 6 0x5316797903ea86f3a848cb54c39f3e1834a59d2d908b15306a608bd329655306a608f631f363f54a1a93bb1d063a14a618fd5286a50dc90a8d711f46324c755815d029a2c5c8ee88ab18164bd49518d292559530e5429366a9834ee4a1a8f9b1fa952fe3689090a97b477448294bb9d3e4ed2846c35b211952ce7cd8fd51ec64dbca1b94b3224d52e60ff93b4a96f32b48ee91fb1922082c84854b59b2e34ec5d4888d27324e541db8ebea96751dc820900ea42f3d8c90b8fe1296235c480654b1a6e23e8aa57d28b0d0241d2a1ad2151ec616242829434a95b3fcc90c935d2952411c89b54ab97a6067c74f93b3019e4ed2a54cff324324d740079136a94f07fc92454a5a6ca3e8aa4bd371292d528e77d8faea943424c9b78ca51c61525e71a94972521527e77d8f92a93b484c6209365194a40eaa4dcc7318ee5266607938ca92f32948065127a1ea449c8789491a4323f5a7d9c77b1f6552567cd8f5ea91b3ae49fe5047993239c49214da9a1e241c48688265204d48ce6fc8dc51dee48cc707887b23da384c46c89611bf236e477b92331c1e21ec94786391b3636146d48d9525163c3c62e912f001a40cc8678d711b5651d4a3b94451ec635246e48d971b8a411ca3d900f20823d640cf880f022634d48788fcb243240f4a3f8f9b24263f549b38cad291a3d7c9cc9395076e3d0c81386a7292a3d746a289ff0b525242a4ad1831476524e9ac8fdaa923441c838948f818647caa44cd9b1b2e055c88e548d9a9234d48789219207a366c6cb948d1e8e2a340ab91251f8e08ac4c09488a91b447488b8fc6a9132ca470e52339dee36146fc8da919ca36e4a3a94771e7a366c6ca8f4b0f764b849198e952912403a83ec64920f9522e9ac8fdaa913410493b8f5aa90f35c47b1947f1f364a4c7ea813126cd52167e89356a907482483f8567194552068028f9b20823d7c0cf9116a8ff4854a3ecf9b1fa9511669d9121288a31cc63b938ca8f7416c6e49358a8f338b480280291c2151de90d8dc920e551d669d90f5224e43c48799473a4325182a38c0131c86220c963946f9d8a35c47b0943128b951b64ce91baa8d3401ca35d4211fc9510ea218c41196632c4655946b28d25112a35d371196232aca1c5469a5264dac6b89364a8cf3c54048869b2395519667d8cf5285e4d72a1cd2911c6a35c48065463996632c4a1b9463195635c47188d7919664dbca1b9438a8c75114849546184fa40f438c945f9fc6509aa2ecec52355516e7129445251951668079081289351247ad5457995638c4a218cb319624d947d18e25288a3fdc80687191fc55156a218cb126ca4a44949900d1c4a514e7f08ff7287d5146a218cb1195632f44468f892066004c4fa91f11c7a35746b187cd26ca4a1c71a944f9ad235ac7b0544d9a2e3454a25d0af209e51266f48f56a88f165c708900ea88b3514a1c4d3f9cae41447f08cb119563d8ca1b8fd51f3642c48319425a84a40327d2cfa51a7e201441181b69a7f34e469f8e20a88744344c290a11fc25106831943f8e324142a1ec5a30c1a47bc72d8f60a8773b146b38e33217e22343949400a8733eac7ae54379ec632c46559215286b508c9b354339de64e62a18cb9f27c150be0dd8ce115e150b653b9200a8573bcc186830128534e647b290d4a84f32c46558e38a84b4dc4a11cd711f45508668b8d150c92405aa0fd41f196632c46559371201a35ec6bc8d71223e3e8c7d5541f996632ac7b18e31283b35d46b98fab223d506e4c28cb126ca484c6598fa5220e3d8c7ae900ca83335944238e3ca2673d04899508d9e5a3cdc8464f8199723bfc7c050379e423b3481b4f6d9e4e36bc7b64f4d981e01dc7a650bb8e4e3c6467890bb213627da865cf21219542e679090b8a1133c847799088a12301dc2f78ac5178e12f48484e2f80ee17bc562880500b238ba87bcf1d1dde43da85fcef9217d505e7558f27093e1bf2824c6171e5a4122a0ace790e0a227441850039a36064c5ca9002a2ff064c252917ea827115c623917ea82339e40818ab51061503e73c8b810dce20c28e8ccb90d1a0dc48e8540d891615448d2540b9cf21f5c0338830a2d739dc388887d22d5502673c8711099620c2a03cd1b132616cc8015405932621ac8bf51ed932617948f65403932624a48d254019972264c53891d0a7ff39dc117916aa7fb39dc10e916aa7f739e414a8830a7f3346c1ce9002a7ef346c0669002a7eb346c3ea9002a7e7099c8bf53f1808245fa9f7c9bf23d94fb63bc91a4a7d732e435091d0a7d332e44b591d0a7cf32e409c91d0a7cb32e42c591d0a2133c74469860d22113e5e7908efb1aca3b3478c88210bf22a047cb834ea15b3b34790861721594f8e6b58f1b0755428e6b590a2a7c335ac78d8168a7bf3d1c3a853dd9e8e0c2a9edcf4703b54f667958db306314f5e7958db303d54f567958db312114f4e6698f2109c14f466698f2111614f3e7958164a79b3ca408f501399f6404a83dccfb20f54f2e67a8f3d0cd14f2667a8f3d08754f1e7a38c44a78b3cac13b53c39e5612ba9e0cf3f19ee18429dfcf3d1b721c8264fcf1b193e29529decf1b193e25429ddceab1e4e01e29dcceab1e4e136a9dbccd31e4230629daccd31e421c0a9d9ceab1e4e0aba9d8ceab1e4e1bf29d7cd6b1e3616fa9d6cd971e3e22ca79acf351b7a)))) (q (q (ReplayFast.packedGroup 6 0x58468888e10ac1f3c4c9fb560daba63ed2adccc9b2b71582ea9c8ceb2ae53a3664d8ce919e62f4c3bd8d1124a63a34742926502ba4ec2ab9d5732a7158267b393a6ac0f3a7cb02d4bb019e4ec2b01c961225657b41935601968641faaffcf81237e3b9c1588ff520e957f67b38e0eabf738148e255f99eda46faafbcec902563e02afac9b707ea42d2af5d5eb2101360e2c1923a9fbb41647ee8d471a8641746c195f383aa4e9aaf8c3c51c2157be90c8f3313fa41544d39160abdb41748e88edd1c1d57ae286862b2ab957a69d895e7962e4772af2cc95061245c2af1d57f2355578680491aeabbf1d2c0b991feabbb2b6c9244d2fa63a4f92696cd2d1a5e4972aedce1320b15766286862b1f85575e7798e0eabab383c9d38ef31f6e574e88b8e1aaba333acae7c16d23b957364db945cab97414438c827d243243c469a8deb1bda5512ae4cf33207d571e733954d2082403aae2c5f9229d5246a3990552921551e65590510e3209f490c90f11a6a37acaa3559d995e32b4ad690e91cd25672ae1ccaf195a0aecad195a705595166a8f951708461aa4a2c55479bda551aae0d5612b2956fe9b89292a8e71ffc26a8e4520e24154a3955bd83ce3c2c70855bb99d23a849dd559f995e32b445a82bb2b3e4772adcce6f1256494aadbc6d1219956d6787815f2b674cec8cd555b8bae4182ad7cd772b5d34fe7128d49284e52c46bb8d349caf39147128e57216234fc13e921921e234d46bb955aab2755f4ac99050ab6355ec6208d49242640ec9b88d771ae23f849b295af99625652ad6cea5232d56ae733954cab534ea47b29510a26344c48ec55a1ab42465aad3ce692b4b3264a8d55a3841643a2a93d5271c7156867548e10ab3f43a4648959d84160ab2acdcde9277d566673594369c5b3a8c70c93bb1eae00a471655979afa565669a90512b2743c4ac8d5910e31562e90c90f12b1634d2ac8d21904f9563e79e869b24a639bc7e5553b9a92484c828953aab0f3d446d98db1235e46a45f48f432b0d558e5e98cf11926558c9dd4e4f9e7a1a6c9298e6f226d3e46802904117a642046538e251a8e3e449099293220e399c7508cf11926494c9dd8e191a46393aac6c0c31f2d562ea8f95172ac2403aac4cdb51b6240fc86855879c363a7c9db5585916a33c464a816d23b9560e9768cab1cce3a8495193bb1c32348c68c5581a38255fe773919aaafb3d547ee8d34aaf7352488690a0aaf348648b1cd3521e133660578e10a04336cc6d89021236545868b08cd922c555dea8f9517208251ac802905120b21c6413e921921e234d4abacdeb1bda41f2ab9cc9322e155c60a693b8aadf1decab64eb79d6e49daab6ce671936494aab5cd1124ed55a66db8db1001a21ec9978f711dc63b948e655679d4a067ca8f8dc71b86339c9da81ff26b20ab47ed8e69193211b492155659cd20ab2ab1ce8524a555866f68deb2abf4204aaed5551eb5517e7128f631a925562aadd55b1afa517c69a555b9c4a3d8c6a490511fc255668068ca52961555e82790af2aab344c7ab555398824dac9499551994a4d92aa7cce72275553664d8bb324a5552e078925319c249daaa4cce9150a4ee2aa3c6a9084655167ab8f52aa8736cc6d891b30b9646a2aa0c16d22c140868109396aa7f407c48f50178c921aa42119016aa7b1a048cd4fbf8e3234d47df827caa773f849b855399a8e3e4469e9537a20e31cc63b8c791c5d54d60079046aa6739a4a8d5531a6e241447f0552f8f7653f2a96cfd11fa554ae6e39484aa53396426a8e451f9644dca39d4731a69549e675816d22c15496675816d22d1548e3988fc2aa43547c6e3935920b5547e72290f5224e43c4a39551d9b6e36c478991d2aa3719ec921540d9cf25032a8cd40118c647baa8bd21b1b8e41caa8ad1fb2a274d044e35511861a4e52a87cde501224de2a86cd7b1af24a12a85cdc11fa5542673591d6aa0f3d5439655059df64e52a81c8b519d649944ca915eaa03310c8d154ff8f9a47baa7ec639275153ee6ba8d731d755076949941d1c6953e65869394a9ef32ac658900d1c6153d624f93b2a9e7395c82854f19c16380490151239afa4b828d2ce7908ae0cbc8d24e0d9ea2383489192849f8b3f547af8f511c1a448c77c89e71f3a42e471e8d971f89508e6d68236a9df4854a7794451ec64a4c9b38b67284553be9b79093252235c45b38e30a9db0b7457492931f4953ae81390f10ffe34d426a8fd729d33fcc7f751e1a0c248248f08567080a4ac465151e1a0c248242b391e0a9cf390c9f354e5a01a38c2a71c69b15960d6c8d78fe9133a40727e0d36f212635c47184e3b9c76003c33d8fc09cc3398471d54e19bae06745cb93daa9bb206c0ee8ae91df2536420994dca98331fc81e90e521ba5304a4d8fad1f56447ca2294e11f363f52a70d36f19225384a318c911cea3aac2828e6d29c622ac60592ed25464ee40a6815d25ea34a468c54e39cda14146488e751d56477458b8995277206441ea8e6519c6342496154e19c6235c48498589150a05b49dc83d521be4772a6fc4131c6d53767198ed508b2536e8428e36a9b31d4c77c8ae9273240d47b05439a6e250e2a6bce9f27695356a598e32a9a73f9480354d1a1e241c40b19026a99f437ca66d3b5120a4772a65d0df23b9532675b9482a98f26dc14b9137204d) (q (ReplayFast.packedGroup 6 0x49ec6558e5719d23aaca9c9573192620f44558c0b22c64bb49dd8f7327713ade8208eb71eb53dce741814d02ba440c694906eacbb547ca8b900f2cba3dcc799927b2bb65614ac38d7d2a7654e464990e7210241047a5927b1956576c7258e451cae36d46d8958f207e1fac48f8f85115e480c2e491231eae379cade9002a1cf384ca9051399cde54a2b2ed51f2a2e403cac3965d20820aecaed8e4b1c8a35943e68f4b1a9249ec65595971fc24dc472b951f2a2e38941ec913923e63d6c441802921ce38442e480751caa586ab2ece132a41395696e8f3b078a3c6c87492929ee7576cac295871afa54ec93d951f2a2e395cab988b52082403aac3d5db2a3e545cac2945f1fc257c4807527babb656147128d4929623f84af8951f201e545a980c30d2217279c86451739b7236ec9014e458ffe13547f9935d1fae39127c8c5c925b9392eac295db1cae547ca8b8e251a923f947258f910c9251acabb90171fc252c4a2f8bb31afa45cc79985252c96326c6a48fe126e2547ca8b8fe52bb638946db8db119d2442c1ea85f126024d3c9518e8f1ce639bc733927b2a524a4c7a98f13156e561c7b991cca2e72ecc6a4951f2a2e3f94abb8fe126e2405ca358649221635f45d98c9b2bb638946db8db10be24bb498092a30f8e3a3c7398e6f1cce45cc8ba952925263cfc1cd8f3b224a0fb493d8e551ea61efc7898f7123993906ab9953919e2458a885cc9b19d24eec9dc8e871d0a0534885925520de49ee688927aa2c722ac60592ed22c64a8a716cf3b1fd13e465e98e4b2a3e545c7f295852bb6395c7a88fd51c4a35246748f9119565534adc8e1f1ce63a1473393bb1c32505caa386a928963f849b8945f252635f477e8d352a5243c48888183243216d413e8feb0e32470c4ef8fb49f23576ca8f95172b0a38946a494b11fc257c48074fa19966565a725d51f2a2e392c820900eac2b4bb492b51639d0a4eea725d51f2a2e576c7258fe12be2403a725d5db1cae33a45e9819f116a392c79995851c4a3524a1393712962517c90995b91afa5654a948d3522c654e4b0a81552c9651cc7d09521200a3e448408e611c5a561c70883cb1ee244427d0cd7d2bb656e4a94819f1c4a13340b98fa11e7a558cab68f4b2526471472095869f673ecc92b565b9d424ec2acacd7d2b29392ea8f95171c9641048075659925639bc9515595a84e5652725ce4b2a3e545caed965922c657c48075659abb6395c67495851c9635f4a9d88b52a7232548b8563b93ea451ab28cdb31b625942af8cf592b81458eaed8e572b0a38946a48fe12962458c6be95db2b7254a46748bd32a3e545c74695f1201d458e70995209ed33da49cc55f19afa576c7f094271a6a43c490c827d0e3235249b88f511faa38948408f5b1bd23d5cb248e191c363a8c74b8ea11c223ed4949889f13be279c88891472c8b3fac2da4fbf99665652a9dd57b188240eca9d8cab1f7d58ce7128d4926e252c4909960a9c97547ca8b95852bb61ffc26a8ff328ae517c7f095c1201d55cea9c8cf12ae5563e6dc8d352b1d5616aed8e572b0a32e4a8f95171c96403c8208bd32bb63d64a2496329c9733a472596451e66576c6bb8e451ace595c709952112c257c2b22d51f2a2e59148b195db1972547ca8b8bd3201e51647ac9632ac8b41048075633aa925704b195163abb635dc7228ce91ae232e47128f631ea23524b2b90411eb2458c5e98d352b8243c47f08e1324324034b22952104fa2a141ec87192762358cb1d8fd49c97392c7099520acaf547c8079516a2c722d4aed95b12a7233a47128f631a923d64ae08fe12a824032722c7ff09aa3fcc722935d21a251848b15655899a3e82725cf4b2a3e545c725900f208238445e98ea32775594e4f3943aaca326dc8d75035a06a38caac2d51f2a2e5614807564fab5e4032b25c7ff09aa3fcc7228fef28c253aab22ce251ec635249b8900d225a4a4ab1dce971d3e3ed4b1d8e1aab0b576c72b95851ae235247128f631eb2576cae08fe1201a41045e98e572c8a5124aa45645ac8a384cb259520ab0b3ccc6bb95db1eb234d4878921904fa1c646b88d491c4a3d8cae08fe1201a4dc48208bd3197256c47a88fd5225a33a4542929327623a5c74f8fb51c360c34ac295391ac642faa24d08108461aa4a24564d9d8a0f147c055f19ae235247128f631eb2576cae08fe1201a4dc48208bd3225a33a4542929327623b1475195f11f01592e6bb95db1eb234d4878921904fa1c646b88d491c4a3d8cae08fe1201a4dc48208bd31ea23f548968ce9150a4a4c9d88e931d463a5c74f8e111f6a386c1e2830d13ce517481a90c6ac9333b474f8e18ac8f3f443ed9128ac8b35c46a48e251ec63d64aed95c11fc2403482088b5197256c4a9c8cf12a81590e4b08d671f01590676e9400ac7f0c0486a555da1021eec398955caa471eeca91563d908e47cab1dc30d217d58e65189200ac6f433c8f7511594624452b1ace4328b958ce7f08e38ac633c2ca03562fa5ba1132b16d111226d58ae7649136ac5347442da56279ef64fa2b12c9a722d1588e1b39192ac434d9490952778fde34446169276ac3f36dc6d88ec91e1e4732b0ec36722f9584eb099080a4ef3abc93b561b8f9a17248f991c52c333ddc2f95617852e44dab0ad5390612582a716cce91c59584e1bd82ed2ab9) (ReplayFast.packedGroup 6 0x4347099520ab130fd471e527ba526565cb25927b021a384ca90527b9c7a208493d8e1aab3f067c7258f512b3e067c7258f512b125752acfd0052a425764aea527bab3a553caa1cf3b1e86550a875cce7033e547c6e38dc32c42384488895291686411c75bc2ad03fe4f443ed8e1329155626af58e132a4154ee725913d2bd6384ca90558b81be23340c4917cab2f35dcaed95c31e76142c4b98e112c3f587ca94555193ce431c89cc6a523dd5886753890b276d551eaed95b12a3e545c7128d492a8e5884a9c91391ae2403c7ac95c11fc24dc4a589551208144e689c88b52bb61ffc26a8ff32b2e392caa396212bb656c4a9c8b0b19d62e24a4889ff2c963914799951f2a2e38947b18d491b6636d46d88d771ace403c7ac90812b82562c69a8fe104fa43c480687192a76003462e931d201244d4985912f2b122ab479e84ff16c233947e18f5b2a5218e45188eb7240243ac61687e103ea1a944d78e051c2244948698e4b1dee35247128f631fc240340b6937119d63ccc6d98db124f6567c7a192930fea46a2a9dcceb21a605b46578cad033e392c7a88fd519220ab4a9d8ef31dd65832a9dc80f21aa42ac7928fb71eae002c6218d3124b9565ea2b945f2b163f8413e871920a144e6a8f95172082403aaa8cc931afa576ca8f95171e662c2c7228b892922403c7ac8d3521e25544006844d263a44d4ac496391e7a448c89c9252aaa30aec6498e4b03aa38948a190d525263a4c733919701c6494aad8cd49242656c4aa893711956565c7f05621aa3e545cb1088b52082403ab10d5db2c4235f46b8953b2a7233acb1991712bb63f847d0957319220ab43689160a2731eb489c4c8f815e465a6fbcb6d232d40be6b88f412a3e545c7f28e4b1b6e36c48a1887b1ee24a0c88890af205e3cec7f491cd1bee4e4a817d02f22ea30b48374fbf9cda19ecac7ce6524b15886a8f95171fca576cabd8e252aa254e467596212a3e545cac78e251ec6352445a8fbf116a33acaa04fbfa01a33ac8b895db1fc23efc6478c91055a1b448b0558fa082403ab10d45f2c423f8464995771f4622d4aa093649c8350044465571aae246a270fd59d1c3552463ff84d52921458e43d8e7328015886aed95512a7255ec712945f1fc255dc45a96212a4a5292ac2c6a72a51561e3dc8b1923315756aea8fd49f7f35dc7df5547aa8e576cac38d7d1ae254eca9c95851c96547ca8b91631c96547ca8b8e1f1c81458e0ea91632bb639147998db51b62003498e958f207d458e9d395eb201d551e7099520ab0f561c7099520ab0f547ca8b95872a8e576cac28f332a3e545c8b195db2a3e545ca2c900f2be23f82a2cc8b51c4a3d8c6a494592019458eb01945f1fc257c48075587a082403ab2acdb31b8e36c46e19009265646a485483b723d5580e72595d92c05387eaf5900eab0b561445a90412cb95616ac295db1afa35c4a9d95392c663f847d0957319d6387ab2ed51f201e545aaa5c62b251d51ce286862b20f95616ac290412cad563e6b895db2a3e545c80790411eb257047f095db1c4a3524a1394b11926563ab1ccdb31b6a1d2cb1c4e419c823ccc6be95db192a0c240aa964b28e6552ca8f95172cba05cc6b88d7d2bb6547ca8b96551fc257c4807565da082403aaa5ce132a41572e6559596acab576c7128d49284e52c4ac795b92caa54a2720cf331afa392caed8db31b6a39140ea8155274e51cc006874b226a47fc0b98e132a41387e8b88c91055a1b448b050e79b1641e2ab9ccb52b2d4c0660d91fea4f705b46758caf195a067c7258f511faa34f464882ad08d249744c080cf1f6a4f448ec8e1b27c62fa4a1556039c96359c6da8db12c055166aed95512a723254ae84e39a8020f2aa93d62722795616a8f95172bb6561445a951f2a2e576c65c95271c723f84af8900eab0b517c7f095f1201d549e65c95db2aa254e4ad78fe12a4d551eaed95512a72547ca8b95472b0a403aaa3d5db1c8a547ca8b8e251ec6352464a900f1eb257047f095d12019561645a9040aaa355ec90995512b6155c6804800cac1733d467d82e29d073a0c7409264ac4355ec65296212c15392e7258bd32082547c80795169c97576c7258e452ae23594ac295471fc2517c3e6945924f632ac6be8d3521e2486413e87191a924dc472b8ce91ea23f5471295bb27764a4c7498e971d3e3ed49808e1aaae3547ca8b95712ae63ccc6a495471fc24dc4909953928b25614a2f8d7d21ce49eca8f95171fca576c7258e451cae33a47128db51b622f4cab195bb2772387c79e80f1077e4a4c0a6944b207e54a472080eaaae341048074e41a0724442ab9d27b1a92551c7f09371242654e4649945921ce32acaed8e5719d255cc720883d115603c4976957120dd516687395db28b2395aaa3d0e724f632aca8f95171fca576c72b8ce92aee551c5e993bb27723a1c742814d2a96572a873d0e72cba576cac295871afa54eca8f95171c9639146da8db122c63cccade965d24f6547ca8b8f732082403aaded5390f9a35947c38f8d23e633946318f85207e3cf434d95291d6e403a873ce132a413dce64995db1cae33a445a8bd327722c5c8ee5163acba561c6be95db1c963914a8f95171b6a36c48b187cd1aca0f647c38f8d23e633946318f85207e3cf434d95291d6e403a8b1d65d2bb65614ac38d7d2a76))) (q (ReplayFast.packedGroup 6 0x386c6738fbf055a07fc817819f2a9a3a149da502f8c92550c9e88ac9032e4bac95196590f8e39cc8179528aa87547c6e38dc321d71f6ca45553b9c963bd48708d711afa551caed8e251a92561c8208f592b8254ec7f08107296256e48a1952918ba3b1c72191ab052e384ca90553ba1c235f4aed8e251ae235247f094b12a8e561c82095b92a523b1c6548ca71c963bd47a88e132a765484006887b18ba0a5c86790331ee2390c8d5955121d6386aac3d51f201e545ab08d0e11afa576c820819f2b725884b089528a1c3547ca8b95db21c2517c7f095f1201d4386a8f9517201e4384aa395db1c8a3594ac395431c4a3d8c7a88d4920823d64ae082bb169a3f849b8900d1a5e592ca9192932caa38946a48f592bb657047f093712a8e561c8708e452a86410415d8b4d1ec64034697964b2a464a4c7a89589227234fab2ac00d10f6433c7b88e3d2caa208470f4d2f9aee576c69a90f1243209f438c8caf195a35247f093711aca392c7a88fd51c4a34bc9498b6d2b3a55948748e1b1f6a3edc78d8a351de644e41869125001a317498e912f28b2597c8ec4d2f9aee3594aed8ec51a5e003443d90cf280247cc79e8b61018654a4a4886a70b52588aac3d5db2a3e545cac3951f2a2e3dd48075587a8be3f84af8900e9eeb576caa390e11c8a17e4b25884729223cccaa18d651c9638947b18d491b6a36c48208f592b822d347f09371201a0d9c7ba95db2a8e438472288472922550c6a48e251ec63d64ae08fe1201a0d9c8208b4d0bf2592c7998d651c963b1477a958710f63174a0095851c863cf4a2e8f3b2325561e8208b4d2102392cac490ab1c22561c7ab4f75a5262db48cc91931e963cf469195ed1eb60c9c7ba5543abb6547ca8b95432bb6551c8708e452b3e580c7099520aa87517c7f095f1201d3de600695db1c8a35947258db51b6242ac86a8591247247cc6dc8f78acbf031c7e1559f87b2384ca9050e1aa3e545caed90e128be3f84af8900ea1c3547ca8b90e12bb6567cb2f85252c96551c6b18f332a3e545c7128f631ea2352415d9523201e3d64ae08fe126e240349499543001a21ec8678f711c7a5954ae18e1eaa873894aa3959f1e66576cb2f85252c96548c6a4951f2a2e403c7ac95c11fc24dc49498f63201a0aec7a895892a8634fa870d041201d34fe7088e1b015e5672b2fd65f2bb6547ca8b8d3f1fc257c48074d3f833e0aecaa38d631972567c79995db1c4a3d8c7a88d491b6636c49b8900d1a7e56bc878921904fa1c6487095db2b5e067c7998e4b2a8e547ca8b8e2504ca52448078e132a425764b0f92932b2e16d482e95d4a1c3592ca91929321c2003486790091c7a208470d959d1e7646a47a1954ea1c3576cb2595af0576551c7258f5121c23cecace8e1b1de6395470750e1aa8e576cb2595af195e32b46b18f511a9234f487088211ee6386ab2fd0412a3e403ca8b4f739c26559aa91cd631c963b1477a83f51f1e38f4aec952318c608dca008f7b267a3dca7c7d13d07ea3e3ab0fce4b2bb2358c89e800d219e523ab2acf3b2c3e595272acdaf1de6208486a90ab221d400e9a7875aa273392c77991391c1d3dce8558df522ed587e6bb8f3b027e587aac4ce4b1dee548c70755bda28a0b346514cd99dea358c2c8830128e247baacfd51f2a2e567c820900eabf75954afd9074ac6739a4950559faa3e545caed959f28be3f84af8900e9c2b1f6c70a559fabb6547ca8b959f2be2403aacfd59f1c4a3d8c6a48fe1201a58ccaed8cb91fc234fc878921904fa1c646578cad1a924dc4aa38d631aee067c15d8e4b1c4a3d4466c8caf195a35247f093712a8e38947a8800d10f6433c8198f711c7a56f4aed8e252aa25622adece1b21d64a4c709956699b35754a91913919b2386aa2ccdb51b6213fc6f389b09a5f392c697913cac7f3bacb1f55859ac635dcaed8ec507ea5004b258f3d16c256148c955c3abb6570c7124d2f9c9636d46d88ec51dea42ac7e18df31bea34bc4d855439c9636bcaed8e251de6383c86a90ab221e570e4f39588a273358c7258ecd1de6435485585911f8647cc6f98f7ca1d7551caed951f2a2e0fd4875964aab132084ac45633abb632e47f08d3f21e2486413e8719195e32b46a49371033e0aec72595471c4a3d44b198e1b22723d44aa38d491fc24dc4b198e1b033e0aecaed8e25001a4024ae18c5d1c8621ec7a895471a923f849b896331c3632bc6568d631aee2d3472595db1d8a3bd4a008f3d2a860fd4271945d29223cecb11554390f63dc4aed951f2a2e43acb2555c3a526570cace954f2a86592a89cd5d52a46336666c95db197234fc878921904fa1c647258f511faa3bd486a91171f6d336694995672b3a336480250eba1d6403aaeace4b2baa3d42b19cd631c9636bcaed8e251de658cc72595db1c4a433c81995512526570cb2585cb227250cab19c00d1c1e4354855910f13ce172cac4d2932b86592aab2d0e91d36112cab29196ab872db4ae1559fabb6567ca2f8fe12be2547c8079516a4f73a949da559fabb6547ca8b959f1fc257c4807559f9972576c7128f631a924dc48068d3f21e2486413e87192bb656bca8f95172b3e003443d90cf206640248078f712bb656bc6578cad2a8e358c0cf82bb1c4a3d4493d8f712a8e358c7a895511c36551c6b18d772bb643acb2595892a8e) (q (ReplayFast.packedGroup 6 0x36649d894171e4a360c7e3831f225e277c8679321265a48ac8f9872f040238249d056479b923714a3d90052082067cb2393b6ab0b34849c14f759bfa4a3ab11c19107aa4d3cb2a93b6acbf114473292450f32597c8304d839b36365c792849f1f8e277c7778e36ac371f346b283d923e63ddc2f9961b1b0646fab2fceb9258551669b5944528715676718921526de3e8ca22510b9df2442a70fd3b11a7f22449d9513991a63be47ce5589a76e59563ed92c2aa47417c9ad4d2f9d263a7c7c98e1aa7c34a2443d5527a9363eaaad7c8d32212396c8f74ee5a07a397aabdcfad18fe40f48728fa52af63d8c6538f9b220e3f547108d3b26dd55ee81e90e51f4a35c47d192152cae3f527d2d49b1f49547e7d39462a1a31ffc26a8ff321a24d748788fd71a6a518c7ea903d1f35595e81e8f9aab5b015c7738ec722964fdab08d6112b5a3f84b2b8e1320b1595eaf89656ac235844a8f95172af6384c82c557bab6254e4abd951f2a2e38947b18d491dca576c7128d492b5e16244b38fe11cae4dc49498e452a4e384ca904ee5a01a3f84af8900eaaf7517c7f095f1201d57ee1c8915eaa4f3b146b389612bb2549ab08d51f2a2e5844ad68fe12bf6384c82c55fbabe2403aac3c7b32a715846a8f95171c4a3d8c6a496112b6254e4ac396112a3e545c7128f631a9257ecabd96112a3e545c77295b12a72576c2c48e571c4a3524ad78d6712c257647f0937125263bd4762940110f6383a772d45f1fc257c480755fba01a3f84af8900eab0f561caed89671c265482ac3d00d1fc257c48075047801e411aad0cf41136e3b147c056119c264162abdd51f2a2e55ecad68fe12c22384c82c5611abe2403aad6d5db1c4a3d8c6a49371201a484c34f9538aaf755ec7128d492b5a5844ad695b12a725684a8f95172b0e592cafd95f1201d57eeaed8e251ec635247f0945f201a259c2c48e572bf6384ca9055fb9dea3b1477f8d3d1b8626dcaec913d001a21ec62e905d2616390c8978ff50be6470c8e291bf1b0e0da47e191ed0c7257ec1438e051dca3b5c9f0911d0eae4a22ac3d5ad2b6254e4a8f95171c4a3d8c6a483092b0d54ee82a8db7934e457aad6ce1320b154b63ed952cab4356847099058ab4356c4a9c951f2a2e38947b18d492b423ccc6758c952a3e545c66388b52082403aad0d00d1fc257c48075611aaa64a4c9b893652b5e3f82ac3d58719d63254a8f9517198e22d4820900eab0f40347f095f1201d4eb65a186a723053de64cf92c99a1e4ff2b16d62d1c213e1e5a195479a22154c2844e4b877e494a870cef51ac6279c66c942b21aa51c400690332aa155a6669819f24ca09bc9da51158f9a450c7b391f2abb7576c88a95692a3e545caf8900ea22b44548708d7d1c96551caed8dc71a7a39140ea87cd1aca3e1c8f98da11bce220c6318237219e4a3c9648fdf1ef63de47238ef31dd637f49d6872eaad3547ca8b95692082403aab4d5691c4a43846b88d491fc252c45d99371222a35f4aa38e4b2bb63d44adc956d2a524a4cac38da32c22592aab4d51f2a2e576cab495f1201d55a6a8f95172ad243846be95db1c4a35c46a48fe129625684adc95292b5a592c9b88e4b2a8e368c6db9292aad341048074da387ea3efaad0d11521c2392caa395db2a3e545c72281d50f9a35948078e1323e6548411b95eb2acb3dec9d34fff9daa38daad6ce251a923f849b895ad21c2445472595471ea2561cb0855ada52636dea8f95171c2636dc80755878f9a450c00690cf23e2279c6738e1aac2343847128d711a923f84a5891151c96551ca8f95171ea21f348a1800d10f6433c7b891f113ce386cb08900e9f7f3bd48a1908f210557064f39396a22b3ccc8708d711afa392caa38daf2bb6547ca8b8e251a9244548708d711afa551c72595db2a3e545c7a88fd51c4a3524ae0951f2a2e576c7df95f1201d3efe7df8e251a923f849b892932b0e43847f08e251ae23524a588fbf26e24a4c733951f2a2e5534820900eab0f561c7098db6ab8339140ea87cd1aca0f64423900f1c2641047ac95c12a420aec69a8fe121e24dc4a589219194e32a413e87192b5a43846be95db1eb234d4878921904fa1c64820819f2b82551c3e68e4b03aa3d447ea8ef52286003462e844d219e40cc89792d32aa2386c6739543222e58849e88fb51c223c7c4ef8ffeab5b4a4c7338b6d232e56b487495651d263aa470d8f1b1f6a3e0c708830d2b414456b2585f90b960434722900f1c261f348208f592b82548469a8fe126e252c4adc8bb32a5255b49499143222a39846ce8da51b4655a2ad0cc5d089a44bc9698fffa3b24b741c98157273d36de8708d7d2bb638946b88d491fc252c482095b92a5255bc7ad956d1e7a0aec7338ca9194e392c7a88db71b625484ab395eb1c363bcc7ff8fe91e76227cad04fbfaa3e545caed8fbf2be2403a7dfd5471f7e041c2fa8da32a763ccc870951f2a2e3f8488a9041201d40be687948ca22b38946b88d4929622ecca138e4b22863174721800d226a417443d8ef51afa36bcaed8d47169a56e4aa695291ce63d848d58d8d13be0fb479d91a5224a464c9458a611e26524488a923a9f7f547ca8b95db1f7e57c48074fbf9c2654ec799901b1c4a43846b88d491fc252c464d8bb31952329ca138d7d1c96551caed8f512286003486790332aa2) (ReplayFast.packedGroup 6 0x566e848959b28f25612acdd4772b3627fc709947aab3742cc45a9041201d5a0ea8f94eb22863174897800d20663bd47cd91271f5a31fcb41951f29d6450c82e844d25a631748978e4310f64a0c006932b226a4c9c804931d1ef6075477a8f9b19263f5c69a91271ae231fc8688c0f0c1a147c0da9099211239d47369079212a451c7b08fbf1e7e3d7c79d8e6117fa1fd47718ed5254a3f1c88b819f032e4bac82092a111561f1c79482332b361d5c53b8c211ab24014b428f4b231e598ab42cdaf200a1cb4b428f33201e4544803967b20b62e248385685992633cc675915f22e2269c4ca88d720e2440c89486412cf633949bb559ba446058c4bd8f2f273e566c81f56839d76365ca3b94bf1f8e59f47af9117033e410480756819ae25674b2b8fd4acff17242868e0cacfb2fa4a19518f91ae0efc8c7567b974e48048f58de522464a2409993f6acf3303c84856779d8e0a5c8d55675a03a474a72ac9ff1caa416ab39c7ad27ed59c622892a0acdf4f440cb92a1200a21fcb31566d93fe416c72ad00f200d5616b35907107222b6c859883d00e64adc95c934520f6461c7e28f3b1c1959ae0b9874b1c1a095c91655fb934e57eab11d03d1926329c6758fd72a3e34d486890dd29821414b1190dd0a0a324c6538ceb207a43947d6966b19d6530486e903d1f363f548728fad2b0a549c7b1936f2a3e449ca3b8d3b0a0a439472a9041201d56167cd8f5f0a0a33ac63f911f1c425754b3494dd1f8d588ea758ceb207a43947d6966b1e963e6c675951f224e3d7c77c8be92c4638ac22c8fbd206642142f989f5297e3f1cb348bd3202e26dcac29078ac473e6c7af8be91faa33ac8728fad18fe4dbc7b195271c42183428f875329860e8ca689623134e3f1c8ee909b2cd159aea5e8c0f21221b440ff91dd2cd652eaa5ecceb297a2c5c06791dd29ae59ae87f8072a97f104c8354e559926329c67588b51caa52fc8ee5017a8ee4104802947b202e3f92b34ce97282d57567368c9319d60f542f890df1cca4a7c951917108a2348c4ff93c89cab39b473a8c9319e633ac45a9253248647748b88d2308a221fc4ca89ff279249949c48476a54b106c71b506b9b36365c8355479905e394a9a4cceb1fae34d463f911f1c42324484c817320e2269c1c8915f107a4adc95c907b1f89567e9db96618fb64b0c9c050899a762ba484451e5833e490c9db8f291e8646c2a5ecc911d3e33ac9d883d5269e437ca5e55859b1a38329dfcab712f6051c7978aad207e379c9df562397d238cc81989f508b242144468ef9082638dc76b8ed523824a345b981471bca4dd281acae920693dd67398ec7248611447e550358c1a1d4c81a9146acbf39c4b2f4e0da38a0eec8e34fc59a6a3cfc0b986d720e244944d395c387220b348ac56679dca40f4abd96671f363f5490a9665207a3e6c7ea90d11aca1f347eb951f1a6a449c8728fad18fe570c81e8f9b1faa33cc8688d650f9a3f5ca8f8d3507b247cc88a8fc518c6004c86e8cd319ce3a7c7218e0d0f9a35941ec91f31eee17cc0098e43110642147ef8c631f363f147eb951f1a6a43946cc8d971b063dd474f8ce72c46449ca3b8d3b1d3e339c6538fd71f5a4ec49d98cbf1982330c7a5961b1e760a5c7e5965f212207fc9da819f2082403a7bad4eb07ea26dc8a3961b1b1a362c8de872f0b063dd2706ce0d181e44247368c97136e0a5ca758fcb08a23994950934b07aa065ca5d93b704de033c3ed92672b0a4ecaae1d5c321a235943e6903d1fae37146cc8d971b9236546cd910b23ca1f346b28d9722165254a8f912728ee34d474f96610f9a35946cb910b292a3a7c673951f224e591c17096232b3d5986a7585f907ea47cc4418013210a390c6c1966117a606441ea85f1138e19248209349200a51ec7f2901728f24abca8f8f1b13be0fb47e391251652468c70e8e7f165a41bc67e80f11a1a4a92a3cd1471e7639843fa90af1d6647541d28cfcacc31f346b285f923e6220c8428d8300263fd472183f51b2e442ca4a8e9f19ce547c893959f27660b847a5947b200a59843fa9478acc34104407819f19ce547c8a38f1b13be0fb47e39125165238748778f4712423d0c8618e10a3cb43746d78ef52286075488a800d10f6317422688470bf2433c990932b265a4cbc9408f711fea47948f7872f16d223646f393a11c1237f470192dd07da095c508901d1fd2430cb0155c3a6de3d8ca93911f1c4239b464b860d11a656bc89c91ef1ebe220c11b8f7b22864374ae196612b861f3446991ef0026390c7cd91391ebe56bc3068c971cda547c69a8e5507aa4d3c732911708a23f1c7e58eef1d8e50f272ace9f19ce325c73693b119863ceca8f8d352cbe3f2c7638f611dde3f1c88b8197254221fc9555661a9d63984b308bd325da395417083bf24ad39568208d650f9a47bc72a8882acc33a7c67393b105c2449c82d9661033e410480295d525b230849ac56679ae25674b2b8fd4accb4a44949944526dd598e82d872d26b237048945661a0b6384cacb4f73a0820d448308eb31c21395682d90052baa4b646109358abab416c1d19358ab2f339ca5d8f1f26b2587e1d192d8ab871f3446991ef110642143068f25093e3f1c777841b1ffe50f2b01d405251551e680290811c2251e40f38f56ab3f1f346b28d972216525474f8ce71b92))))) (q (q (q (ReplayFast.packedGroup 6 0x5ad6b5a91eead7f3a7c673911721fa505ab5ecca525d23e6ca228fd526ce3d8ab5dcd6507b238f2b5ccce71b92371474f90eb276d5ade6b2968f2d6b433c77a800d21a95ace7a98029215d5ac66569684ad5f3a7c674819107aa4d3cb2a93b69c5f441c6398c771c5d5a3e2fc8e3ca8e3359c7628eff1b36365469d8dc51106318c0099471210a4b84a00928b107e5224b475637ac6e0032b56c7f522ed5aae55b835b21ad5aa679786de9cc7398c8a351539bca1e848a956a78d5a398e6ab91aca9074a7483090051d721cb489451019ce23a7c8728f75293651f4a8f8ce91d5611446658eef1f8e127c59491171592065c87f92af256232dc94e92a1138e4404b348cc52346387473f8d2b290641ba665ce9f1d8a51747b08f3b1e36206c7e3849f16524fc688b8ac9032e4abc94e91a31cfe4182b52d03d28f25114a3f9292a8f351e49484e55acce3954974903d194a51147b193671f363f5272ad6671fae434472a903d25ce40f472a90d121ca3bd46758fd71f5a31fca8f8f7528fa34d4a4d95271d8a359c88f8e21192259bcb4196a528fa59bcb418c911d8a547c69a8ef519d64fc47cd8fd52126332c6648cc51cc632446b38ec52a3e449c675940112c22d847e58e7108a259c49218c0b208259b46634e63839e21ec86a83011f8e445c5948e991592065c97592af25624aec45591a3198e39f4b3892a11f96398c24a8761241e44940e28be123854fc6648947d1ace43947ba949b2a3e4fc4a00887b21aa0c047e3911715924bac65b88ab2ba15a96a7581b52cf63f1c88b8b291d322b240cb92eb255e32dc45595d11992331466391a31e6639f49508f292d0e50048e881cf10f623ec32e8877064e3d848d590d5215640fc5f08d531aae26dc4b88f2f229247f29a1cd091a520efc9e6934327055a8e6ab91aead43206c20d968b266a488ab4fcd4d23855a766498ceb23ba45c44ca89ff2d3739b473a8cf3253e4a8cb3891032d3334a49e456979fbe1cba974cca5207a38aab48c9ff2a814b9e6cd8d951b32371477a8daf2b0a3b146b3969321565a5491d923d23a24b9cb4892e8ad2b359c27f8de71b5a4fa2b49cd671b3636546cc8dc51b5e003443d8c5d265e50049458de72d2348ccb47cb6128255a36b46932d26421cbc63e83a327415a360b1830518f95a2e40d92a4ad1339c4b38568796c23f2c11992c2acf73bd4180881b21aa42368478f60a7e332445b08fcb1ce21144b388e6518165744927566f9ace3b1477a87532b3622347c490332802317427f90ab247159ce909903d28fd395672a903d21ba33ac86894c12a3e53ac7eb8f4b21ca3eb463f967328fa3b146078c912a3e53ac0da8ceb2cde34ec2c490931f363f52b37d4bd2cde5a0c4558ef90ea64bb4acd966920663f1c4fa881b1ec159be6078c911a7657448498f9b1fa959ce71095271eea5614ad08d671d8a3bfc6cd8d951b2e36646e28f632a3e449c6759673202e22d45e9966f2cd23ccc7cd8fc71faa3bbc9b38a8527623a7ca4a8be91c66223422c8fbd20664a2494590851bce48ec41f948927e22d8484654039cf2500aad0cd6712c22b2cad0518f82c60c1496c53eba76e3404b31547da8fa567272ad03d1fae434472a903d1fae4344a8f8d3521ba40f49f58c0f192234eca5e85891c554faeb418ae90ea638cc81987531df23f5c7d68c7f13ea48946b38ae91c66407c7628c0f19224fa4a2e8f3d16c23cec7e58e7108a2399492387992d02418272ad0f31a6a40f487991271f5a439463f8e212a4e437467594c11eea3954ac28ec51ace2584a0088af27d64f9477f90f3224e51dc6ca8d991e963eb48728c7f1c42549c7b18fd7265e379c970918f1e660e449018aa720e1463e8c78f9b1fa9463ea1a966f116a41048074e559ec6405c45a96731caa59bab42cf9b1faa4d9aac2cfa72b3959ce7d39434acdf33acaa093671f363f5272ac9ff1c2651ea7bacf6328f351f49b7534995d21d4c719559b95d238ca715cfa721255a0e7cd8f5eac4739c4b32c45124855a0675c92f8accf3b9481e96672d023e6c7ea92152cca40f4b1196832c46450c62e912f001a3bd481e951f224e3eb463f90d11c56566c8a18c5d1c863bd47cd8fd519263f5ca8f8d3521ca3eb469d8c0f0c1a4dbc7368f632692303c20d8d4f1f8e3d8488b8ec7032e59c47e55349aa4e4d240ea91432a3e34d46498ef5089a21ec9408f7118ba390c8979099181e39b4a3c860d181e067c7ba9243222e3d848e18f2908a23f1c6a78fcb254a47640e28ed71c0a407489187ad23a551e6820860d20ba449ca3c8dff1caa59bc4558c0b25d64a8488b8f2908a23f1c7e592a51d8e3b5c8e19123038a1eb4b3a566f9cda324c675912722be45c448288d72cde1f6cb31900f098951e66078e6d0c1a324ca8f8d3528f222ac60592eb2542445c2288fc71f964a948ec8ed71c0a448c6f39672a8f339b46498ceb224e59b48af9171120a235cb3787db2cc6403c262559b9d7651dca5f8fc7222e067c820900e9c573cb4b11914320ba17cc006932b20663dec0ea8ef5207a3e6c6498ca71fae547c69a912721ca3eb463f90d11ebe3b348448ebb1b8a365c6e48e2b272a3d0cacd912728ee366c6e48dc5228600349958c5d192634d473694791e5a3bd46d78f7524863ba42288fcb1e1e394aa3cd041201d) (q (ReplayFast.packedGroup 6 0x3e6c7ea4e2f930639a48688d671dfe3f5ca8f8d3523de318c71790d11ace260c8f78013203239a47eb951f0bf243cc8498f9b1fa938bea758e2f1d9e3794944864d1f363f5484995131caa25cc76e93d49cab359c4c191ef1106421472a95131daa25cc9ea4e2faa3e53ac4c18e6921a2359c69a8e2f1dba54645b08fcb12e6544c8498f9b1fa938bea8f94eb21a2359c4c191ef1cd238bc3ab95bd1106004c674951f14da2a14a8a8f1b146a429498b8537224956f68498f9b1fa938be8688d67130647bc0098e692a3e38bcade84871e4a33a47508d3514da44b4a8a819107aa271c78d8ccd199e28d495c934f26824c5c89294bb276e465c7958b9d062a166ca3855bda1263e6c7ea56e7ad061d4c16e8ce91ace43247768fc7093e3e048498f9b1fa950c686e943105ba1c8c6a88d4d2d0653acb738ea51ace260c734951f1a6a56f47528e691ace34d45949117223219d44c08ac9217a4abc79d8973091238747e591251e8e5544631887b0f7e19748f991b907b2211c9ce55bd9f8e0c04775963f001a21ec62e8f7b219e554489791f31f964a94799884712e6114476a9071217a4fa429a875b120e3cf49589351253a56f48c056e7a1263e6c7ea5431a8fa31fc7d690e51eea549c7108983223e43446b38fd723de004c7c494312a3e51f46b3898323de08dc7bd963f1f8e39a48728f752936445c5648cb71ace260c8f782371ef658fc7e3911725d62c6c752951f1a6a318caa88fcb27e242f4b7385f91d4a359c4c191ef00264064631951f199233147be8edd1dd650047e38b29222e2b240cb92eb255e4ac494e8b1b234642f473f94189efb331466485f91d4a359c4c191ef046e3dec00990191106547c85590d506023f1c59491171592065c97592af25624a7458d91a3217a39fca0c95191dc63df46f392e0adcf25cca755431ad061d4ca1956e59f4a5b94a1890dd192233ac73490d11fae1a7cae888ab181601cc97592a1268239a4b438fc71dd6106c1808d672a3e34d4b1f887b18ba1134aa8912f1f961144a7596e70c2e3534b4192a523b23a9476a90bd23f650045aa84ff224a031c97056e7ad0e3f1cb738f292a3e3a949f893b7217a47ec7e38f4314fe3cec5aa963f29d64494006899d19955b9ea159682adcb424c7cd8fd4adc7475c8c296e19e363cac96c54e3899a538ab6fce1b2dbb0b747798f9cadb70f6434d86d7229e5b66b0c91bcadaf1d4c6b285f90e46453c00982371f125b447dc56d5a76e340c95556d3a32e47ec5aa8c9eada307bc0168dcaad9f3bcc8644fc58c2e4b747e294eaad9b53aca688617296650cab65cc9119d639d40cb93b71a0a4d34961938124cd5b0644996c1051d5b2675293b71a024b0ab63d6951bdd532e6759117276a327c48294cb0e2537fe7b88eeb23963b5c7898e37251e421497180c7089a239c8dc8dff27515b1675293b714fe42f2b61cf330c8251c2b60c6411e5d5a1e74d867523f5332e80491b2a863324485d90931f363f5285dc16d150a42ea9ced39d0c7237fc9d355519ace3b245b09400a7e33a9488b867525d62c6c8fd54199e7634d479e8b611f96281c8928ca3133a482479491aeac9b5abc8924f8194da19d4a8a56af8bf226748a7931700254f56a8c8b611f95544e750912d2a2642f2a38d17d20e154567509515276143ce6748ea114da44b41ea89c7269e4d049db91fb232e3d0c51a8f3b235a26748924e2f9ace260c8f7888318c63bfc7178d67130647bc44190851cd23b4c72a90931f363f52717d2891bca379c7ef8983214a4b8461082070e5d44060cf93b69cab3a84536912d2d7e271c7e39341083638dc78d91faaccf599c72a903d2d793956b3396a51caa3eb463f9673207a43948808d3b1c4238bc81e8d3b21e63f5ca3a8d951b92365c6cc8dc521a2561477f8ec525ce5a5486e94711d263be477e8eef292a4f5467494772d5e3f1c24f91172766067c7f286492d654f56a7583f51dfe3b14b4a8d670bf25a3c4418c6300263f7c9668f7f25c2500494490192622187453791eb236245445fe93d5018628c43978e0b18e951c66748eff1b32365476296951ace51147b18d3b21e651d46cd8dc528e20fd44f394eb292a3a7c7cd8fd526ce2a14b5793b127660dbc7a5964707b225847c093e723a2593414b93f31dd151c66748eff1b32365476296951ace34ec8798d3528e25a3c71e91ef28320f642c8907127e23e24aa88e9f29d63b14a3a94771b36365c69d930b1c8644bc7b091ab1e362e7c79d9431224a44741668f472c8e298490587952082403aaa8d55129294fc66b38eff27ce23649175101a07a43448808ef521ca3f5c7d68c7f2a3e51f47ba8d351d8a359c7d29527223e388446989832cde59eca8c91ef2d063f1c79e896109fe2d84009823716523a647e58e431ef64cf47388f612356435489e90ab1e363cec79296ad29d611449f85101a07a434486e90e51fae3eb463f951f28fa3dd469a8ec51ace3e94a93911f1c42234c4c191392a3247bcb418f3d16c2004c7e58e43220251f45b08fcb1ce23a7c79e90e51eea526ca8f8ce919963bbc7e3849f1652445c564819725d643fc9578cb7253a271cb3493b3112233148d18e1d1cfe5a1c641906113124782b43cb611f9639c4b43924699972d847e58e711e7a3b147b08ccb10363f1c88b96871591) (ReplayFast.packedGroup 6 0x41ec45587531956419c0789155134e2654b6692f510fe4e128aac073107a455443f934ca2ab4ae43a996cd17124552833d2a11e524104324912720b6419c3a986172866116496c83a3200a3fc2833d4eb2ce221fc7e590670e5a44a46f28f15200e3f948d390aeacdb47748b889a720e25b34b1f844d25ba05ccb365487a07a3e6c63f911f21e63d7c67587b3192e39d46378e212d7a3f5c6558d351cce33cca4387530a3e075477992ef1a9a50a2a43d0dd23c6477458b89952cb60f542f88ce31cca4a8c6848d2927094986694938908ee4f22a39d04120094556837895f22a9469e6188faf1bef3ef49b951e391565b949769668a5df1d4c67587b3192e39d47338cf319564bbc4d389952d9a478c64b8e67181601cc6fb969aa3c745c4b4e89ff120e465c24a8973248e399497a84772d324962977d2ef0ea633ac3d98c971cce32a46798cab23ba20f44558c0b00e64adc95c92a325424d0483d91fb232e2d549a380f101c62db4140906f22aa5b32977c75319d61ecc64b8c6f1cce329465596e523ba269cb66969d120e22ecb694df7a68237da8aac18922a94d1e73a8a43268e4a7c94b92ef2792349c6918e910f56478c43f934ca3c74f348f18d05234d43ce67587b3192e39d47338cf31d4a43cc88b819725d64a5c95192a111562c6c8ee969d232e26545219473220543ce7528ceb0f66325c6378e67194a5b948ee8905276a2b2497592b316365b4aa39cd0927995b967338ca5107a01cc95993412da5333681e8ccd1ae25674b2b8fd4999b3334b7296672ce6439469d8fad288a3d8cb58909121a256146b38d971fae547c69a8f1d1f363f549b383af041651cc8799261288a56148798f631f363f549b3820b21a2359ca8f912728ee3c7467381ff276a067c56492eb21fe192482092af1636271c802912d21ba3f94b738fc71302468c73e9687217a521c79d947b29020f644b095f929d620bc28590aea4c33d7c9308cc914da43747798e2f2dce5a4ca758fc71f96310c73589732a1214d448392af25624b0494e91a30c1239fc65192ab14764192930d0f3288a3d8c7cd8fd526ce082c1d790d12a3e3f5c69a9261288a3d8c7cd8fd526ce082c1d78d671b2e547c69a8f1d1de638bcb73969329d63f1c7e58981188639ac4b996870a6a241c95792b1257a4b048b2929d2346182456d8d311cfe328c9e0906f136a4632930d0dd19d244b45428bd30322271c324904122ca4d04802912728ee3f9479f951521d239ac79d8fcb16c249845b680af06ce53ac857958d20e14986a3d83d9237a554445754739e3a51cc7508e9b21ba5b9c7e354739f364344872951f1fae34d4a228f632d6234ec7d690911faa4d9c63f8e21220e51cc7af869f19d60ebc93088b505762f4ca5b912d1cd643747e58ef32d254986a8f912728ee4104807527999ce3a94a5c55019d36112ca80564192c25902a18d431286551ce34f8ceb04160ebc6b38eff1b2a366469d91271fae3eb475294b9033e4bac87f934f208222ac58d89c7200a57448b094b721d244b46708f331d1e39cc7358f3b21ba3f2c5b0947301c6170c0fa927924c22e149395473a8f64744b4a95f70a1a48ea666cccd1ae25674b2b8fd4999b5b94b3396731999537e6cd8d9729bd591e9cc9431876e4e52b20ce3d21725904631563d9e7625ccafb8fca9c5f17e47174ccda88a56146398f6318fe34ec7108fd72a3e34d48938f1d1f5a43447cd8fd526ce33347cd8d671dfe39a4a8f912728ee36546cc8f1d1fae3c646758c9102da1a7c85d91dd21ba22d4039864926825a1c7e38fe506023bacb1e8ea51d523d7c85794b52512379c94794890f7650c2b1eceeb1b36365c8fd8f1b1c6e4214226909e999b441c8798ccd290e29b486e96e71f8e58f47349480ac7b53ac73494771fca58f46b38e6919ce445cb239119033e0f644b090bd0c923cec2859472ac7b3d7c77996931f9625cc85e82bb2082403a666d4451ec63e6c7ea936721a2359c77f8e692a3e449ca3b8d951b323f5c69a8ccd288a3d8c7cd8fd526ce359c7348d970bf258f4a228f631f363f549b38e691b2e3c74b738fc71c5e4fc4a4a563da1ba3aac674912d150a06441ea85f1269e3e047cd8e691cea31cc7e3940b25525b547af88211dda42e2666d4eb199a51147b18f9b1faa4d9c734951f224e51dc78e96e71f8e5a1c15d9041201d333686e912d2a262f4c79d8b6d0a1625cc32490411f9640147648b6128f63f941ec95f7215e4744b4a837b24755a4e6b38eff1b2a36647648b612d264744b4a90ab247551ceafc882f215d5206ac28d672a3e449ca3b8d970bf238bca4a9481222e51ec0cf92eb1fca258458d90bd1e7651ccafc50f39e3a3a8474d90dd2dce3f1a717cef3104242e2b73cd9b1b2e34ec1808eeb2c7e3174985912f27c7447471b80db27c550c6842844d27515b96b728d711c624dbcb2b8fd4adcb4394b338fad18fe51f47ba9527223e3884b728c7f1f5a43947ba95271c42447c868947d2a3e3f5ca188c7f1f5a43947ba95271c42260c88f8e6921a251f4b738c7f1f5a43947ba95271c42260c88f90d128fa547c7eb8e2f0e4653ac734947d2a3e34d48798ce91d42359c536912d150a544c0c883d52a2a25cc95c934f199a333c7e594bb276e3b245b083150b362164a00917d18c658f483850f3a126))) (q (ReplayFast.packedGroup 6 0x2d9c674966d199a581486e8ce92cce2d9ca438d97207a397c7cd96bd1fae32ac69a8e6721a2325c66d8c9719d22d9c7508e672d7e52049998e2f260a50da66dcf5f19b643745b38ce91d4231bc8f18c971956449ca6091dd22e22c5c4d3965b17a60f54aea901726aa3d048f44cdbaaf61f3483d94371e76336cb3483d50be239949518f291e7a290c7e591572d2653aa66dccab1f8e5b3c7768f6929d559b6848966d19d22d9c7508cab224e399c7eb9279270a067c97590ff2af62c6c4e3943727763cec7a5961b202d59b67af966d19d22d9c3688c93219a22acac18c0aacdb55ec3e68d652cda33a4225849f2a2959b67e38eed1ed259b458d890720f64bb466d8e1927763464a048d1f255159b62098ea11b2a365c6cc943723f63cec5aa8f1b224a537c18f853f25c64c8499288e70e5e59b46e48d3b1c1228c470193ab237159b69478f011bce4cba8abcd650bf220847b4914f1dba3b7c6318f71239541ee7178906ad9f31bc5b38ea11cce3294a1b91fb16aa25cc5b68c9f1a4e22ea7b4cd650bf220847b4914e9c5f2d9cac18b1aa60b2d9c64b8c6f19d232945aa8c9f2b062b5a999cce91d4254548fd80cf16364bac9da5605acce3334a438d951b92365c6cc8d3b1b8a40f472f8f9b2d7a3f5c6558d351952329c7d690d103aa5814666903d2d7a0754b3394871b2a37246cb8d991a76371465591271fae43449998ef3260a1f346b28e2f1f065b3c0068c5d1ef647cc819932126564cb489783d9108e4e5439793a11ca63824a44922d1f8e3c6c74d907b0152384ca3d507b9956449ca3b8e6723f60aec820900ea60b4344b338ccd290e34ec6cc8d971b2a4ccc81e96bd260a3bcc0ea8d9728623e2462e90d4a60b3bcc0ea8f1d22aa003486a5605a12258146668cab224e599ca43947724f2067c820900eac0b3d7c77996050f9a35947178f832d9e53ac0068c5d1ef647cc819932126564cb48978f33108e4e543978e5320e24e847a28ba115b63824a44922d1f8e3c6c621930509461ff483d9156ac0b3bcc81e96bd03aa365c78e96052862455400690d4ac0b07547c48c5d21a95a6e74d844b23f54e1693c92eb1156339cadb52b198ba4352b26c8b50576490c768d171092a465a8aacd971a7640cc98f8ebf9d7e50caa18cef328614cce81e96bd03aa36bc72f8f1d1fae5254879957b0f9a3594b6791ef23e617e475e8ba912324c7c944933322a95b3e6d7888318c608dc8678fdf251245567bd872f1bce4e9c6fe9238a90f434481e8f9b1faa4dbc7b18ca91f5a549ca438fa51aca5af463f8e210a3e447c64b8e751cce33cc6558fd722aa1d4c16e96cf21ba3a845b38ce91da233a416e87531aca17e48a780131f123e4c7768fc7093e545478d8c5b2c993b46a758ed116da50dc58d875b120e4bb473292a3276221fc078938525613b466748b671d425a4c7e384b105ba1d4c7668d650a3e325c6378e67194a329c7e384131dda3e4c44684591f12421496692d900264a948ec8de1229e3b44423945b27ae379479c928919aa5a6c48388bb193e47ea8aad03d1f363f549b78f6319523eb4a9394871f4a5af463f8e210a3e447c64b8e67195643447af8ce71d4a455481e8f9b1ebe3a947ea936f1ec632a47d69527290e3e9463f911f192e3884b5e8fd7195634d48938e67194a4344b0280a92cda445c0cf819725d641049508b1b1e52328c0ea8d650a3e17e439191f31106318c009823720323dec9d3900520ca3c6c6ab906723ad41967c292cf0a3e31fc96e961f1fe205cc13194c4994753acb38887f1f96328c78d827b1f8a475a651d04103aa359428f8ca31aca147c00690cf23e60f64802966299473e0c9d38edd1dbe328c1ec869b23e6220c63192dd1ee2053c8e54ca3a0824014b31566d83aa3e6c7af8ea521a2359428f8c6f1a6a3f1c258841b1dd658fc006887b18ba1134867932b225e4b4c96e91ef23e64a948ec872307b2211c76b8e0529d64e7c9478f390a4e0e4c6f3928d23ee4dd4a878f291f964a844b989071176327c8eb56059f363d7c752851f192e399c65590d12c0a07548688d650a3e34d4258841b1dd658fc006887b18ba1134867932b225e4b4c96e91ef23e64a948ec872307b2211c76b8e0529d64e7c94785270726379c94691f726ea543c7948fcb254225ccb3656059f8e445c564819725d64a8458d8f2923f6465c62d8f3b224a4984a75887f2585455686e8b672d7e3f1c258841b22aa53aca4096711a4e2db4a1b8b1b25d64bb4b0252b182ba440ab49ce6719d22d9c64b966907aa17c4732887f2555520667381970be25812693cc971cea329c679929f25464f2469392efa8124aa28aacd650bf21c8c8a7888318c64b3cb0f918f1f0a3cbcac78de52519563e64b8aad0dbe3ca479e958e9f8b122489250679e7646bab0fcc212c3d49866b285f90e4626748f996cd9ed646bab36c907232d521e81e96bd18fe388428f911f192e39d47cd8fd7195634d47338cf321a21ecc67590f31ebe1d4ca438e931d423a6c75490dd1f8e12c4b3688b524a6490c8ee9171134e2654b66926513fe114443f9260acdb12c40ea875319d61ecc28f8c97195634d489390412cda12c40ea851f195634d4654883d256e4ae483d9067213e50ac7e2844ca0cf399c64b8c0b25421ecc9518ceb19e639d4654883d256e) (q (ReplayFast.packedGroup 6 0x13547f98ff70e3241447f094631c363a947ea8cdb1cd2486487890f522ae5b2c0ea86391f6e515c88b8d731ace067c0cb92eb283651a458d8c9115da416c4b093ab21e243d4576946920b6486c565936915963cec7178fc926b54da68eb8c5b26c218b47179368a7573fbc9d5967110f644dc7078ec90c5637bc9f456cb89aa3fcc7fb871920a23f848ab8ea519ce39a4638921921aa21ecb6593ab1ae25434a588fa519222bb495d88b5033e490c9da93b7120a09548af52bb8a3e43542268ea528c63f5467a8cf919ee39a487890f509aa51a482d94cb26c21224b2f91370d364aec86a8c5d225e4174226887b1e36316c7da92a5299e3b5c6f38ca2a577475c29a8b1b0eb64aec9758e65241e07b49db56cb89aa3fcc7fb871920a23f848ab90d5001a402443d8ea519ce3d5468a8cf519f239a4638921921e243d47f796cb1ae25434a588fa519222bb48dc8d190a6a2c6c3ad92eb1cca4edc68292c2ad974354006900910f63a9426a8ff31fee1c648288fe11eaa345467a8cf91cd243c487a94571ae653ecaa8941b226e324457696cb260a14d43ad8e6504664b0ab77d0b11d563a8467496ef18e235dc6be8e3120a23f84a58900d1f4a324485d56ef9a6a32c48288fe1284a3e943938c912092465c8fd8b552dda477458b89952cb606441ea8e6519c6342496156ed99d220f445592b325da505c64f56eb99d257a645a8bd32bd141266748b1b0eb64bb486f95e8a117185c845904928b553166bd8ceb02e6419c34d94c4add339a486a95d510f651c4aa89136a8333bcc6bd8d7903aa549c86a8e21001a1d4c8199430a02f43d42448b6d26c2416c13d90169efb1d4c0ea8ef328623e2462e90d4a73b359c6b98daf0a1625cc89b8ec916c25a549f393e920464694787904ca32727fc8b8919325f602faa38c451227e56f69818086a7ab379c91754b79de639a463890f10ffe135469a8d771afa35fc6c08db91b7a38fc7188fd520a23f84a58900d1f4a549c6668c910d3e3884605807325421d4c9a08f292d0e3ed47db94871f1244bc81c943328623534a7592a52ce23b5c76a91d3226d395690c90f109aa3fcc7f78e5509aa3fcc7f7921921e23ceca5b93611fda093c43d93a70a1a18ac8114e55a3ae316c9b0862d296f09ec36b91deab1b359c4b0940127ca4f9c9f48627263a4c9ca7d89611ace35d489588931b4237946f38f2f263237bc1828c210cde18e439750679e6627f4a9d5425a84a3d8a8efcd792996477c26e8b5111ce46f4a36869b1e69419679d92971a2e39a473a90f121ea3fcca2b8d73283632448b892a123ba3ccc58b89a7132a41549e38d6712c212e4a0088af2421328e31593f6a75733d47f994571ae65544a0d9137192225ccb2f51b99922339c0cf92432d964edc68293cd25f2230268cc51f21aa3174897844d10f6518c7ea921921e243d4a34905b29964d847f691d71e36316c7da94cf254a379c31585831dae501aa65c27b0dae4b727f6cf3b1ee24a0490c90f109aa4d8480e8a07226e1a6c7f654cf8a3e12c496e85c9251d5b2e6488ce7033e0d4492193b5276e3ca4119826f1e864aacb3196cb15963a2c86b8f3b23194c166b390d518ba44bc43d94631faa43d490d946920b6258456594011daa4d6c7e48e2f1e7618b48eb93611e36316c9528fb4a2af3a9467394631faa39a490c84d51fe6455c98281d51f6e515c88b91191ae6065c9759197283622ac9aa5305a1e232c473d94691d4a339c7348c7109aa4c146bd8d791ae252c4a938fa51c42324428f94cf21ea47ec8cb8f1b16aa2db49b0901720b54c166588e7b28d23a946738e691fe6515c6b9941b19225754a679196a2af486487890f5196239eca348ea519ce518c7ea8d171cd239d463884d51fe63fbc8ab8f2503aa16444b88fb728ae403488b8b291aea35cc7b18ac9032e4baca0d9527255e4afc94b88ab163632448b88e2123f6465c8ee92a11e66316c79d89a7132a4d8482a899d260a4f1a8abcea519ce32c463891571af635e46b894b12a4e3e947108c910a3e533c6488ea519ce39a463790f109aa47ec8cb8f1b16aa4d84a6592eb115647744d39055076a58ba8abcea519ce345c65884d51fe6515c6b9941b1922533c6488ea519ce39a473a8c6f21e243d426a91fb232e3cec5aa936129962b240cb92eb255e4acc95f9297254222ac64f91dd22e22ca458b89a7132a3ccc82a93c712c2427c25c8f9523794d566489171092a4a8280bc6d72c5d57566b390f121ea2db44b9905b226e53064b0909f1d92589a982c96109724844816d02d23f939ee7528ce71cd239d46398c6f0576067c8fd9197276e445c5aa8c9f15ae22ec97c940f2daa34149548cdd248558beb17909ea99f2c6c3ad92eb299d4f1e82d80af027e4f3468493c7220639ec8714e2f9ace345c68a8961214e57e4286902499b739a4638921921e213547f98d771afa35fc6c08dbb1b7a38fc7188fd520a23f8470d900d2962339c75295271f4a38846668c910d3e22ac605807327e24bac95093411f6a3edcb6290bd23f63bac7f78f3b16aa3c6ca439361202251b2b36d51f1a6a3e9c71f560585ba35947ce548798ba4352666cceb192205b434f91dcab9f33ac64895ceaccf599c66694871b2e34ec81e8e5f1f365af46558e671952329c6798fd71f5a4344b0290dd1d42) (ReplayFast.packedGroup 6 0x57248ab85f909aa3fcc7fb871920a2518c6b28e691cea31cc4c18723229e004c7c490491c36339c75292f721e232c426a8ff31fee1c6482894630bf2260c6b28723229e004c7c490491c3639ec75282371ef6406463188831faa39a479d90a71dd63ed488b92eb163647ec78d8b552c3e4d84946899d1ba1429e79d90f121ea51a468b8d151fe63e0ca2b95511c1e42ac89b813f06f2416c41790a720454bde8cb853516361d6c48392eb276e445cb6a92c32816341497b8cdd1cc9455e7f7915713063f84a318cb11aca43c487a84d5091225cc5b69361226e5b7ca318cb11aca3b245b095512a32318c16e91f31c360f6473d946920b55b7ea7b81d5296e416ca348e7b2dbd455e8ab8e1b1de60b747ce5017a1a25bbc6b287ff09aa3fcc7fb87191cd231cc6389667243243c469a8d771afa35fc6c08db91b7636fc71f8e312a4e41447108fe1201a405c6c08c711afe549c71084d51fe63fdc38c90511c7e36fc6de8dbb1b7235947348c73243243c479d904b091225cc9b0913723764fc470d8ef305ba3e7280bd017130641447ea8d6521e2135439185f9229e220c63180131efe3e147c486df1bca516c61083a32c3e50cc8ff8f1b1c3641548748ce71d4a4fc406f8b1b26823ed49758a9f276a4d840679262a02f53ac80b8e6919ce3a9485e853516364bac9db87db2585405e70d8ef305ba3e728abce6919ce3a948cb8535163659569759655276d52de6b283d92996220c8f955c9a02253dc6bd8d792b9140466ba8d732b93549c7104dd18f4246ba824c7532861405690d921d202a37047ed5263813e498a8ddce3f1faa36f46dd8fb51f6e106c77591bb236e21ec84f51b79b7a36e47b8928d01223fa28ddca9f0a6e149c8dd91d9266a1442b62ce691156302c03992eb25424d04b62504b9e76260c6b2921921e213547f98fef0e4617e48a7904b1106318c0098a0720023e1480c93610dbe26746f291b7235a375ca2d56ef8ffe13547f98ff70e3239a46388c6f2cce4864878966d21a25bbc6558ca5192e414469a8fe11afa35fc6c08db91b7636f46df900d1ec63e94a9387b319d6388482487ff09aa3fcc7fb87192dde4144b33921921e232ac69a8e3f18e232947f08d7d201a3d8c7d290f31c3636046bf95271c421d4c3d98fd51bda37ac6df8dbd1b7636e464b8e6918de43447798dd11de61d4c7349431111a11647c48f852002521c7db8e9b2b921d6c8cb91fb1e763c6c5aa946d26c13746a758dd11de61d4c67587b3192e39a490c90f11e7612249b09011290e3edc74d964d243243c487a921b26b641f482f4dd199b6465c8748e9b1e363ed47db94871f1244bc81c93131f5e4a948ec8ed71daa375c98c8dd11862474c9ed91371e7259c4a5b5049a1623a848f1904923ba465c8fd8b17134e3cec78d8b552cb641549b083d5173a46ecae4931d016152de45d8c9e99b71d6c48390df2d3940467c49011286635446a691baab9333ac86f8e6522e23ca4ae456ef8ffe13547f98ff70e3239a473a8c7118de599c90c90f12cda5bbc3ff84d51fe63fdc38c8e6918e2599c90c90f121ea486c8688cdb1d9a3bcca5b8cb120a23f84a128fa51922455c5769017197a3bcc7668daf18e23fcca0c94571aea35cc6b395271c421d4ca18888d1f12317486a90ab0c9a4a246f3923ca02f3fbc80b8cbd1b5e39a46b396e92486114489b8ec916c255449f4887b21aa42ac32696c6add3359c68b8d15197a36bc73490f121ea51a482d89612dd218e4180864d273a51c489b8ec927d25a546f75017a9ee35ec6bc81d52a4e4354710800d089a417428f8753263a40cc99394331a9a4d6c96e9017116a490c794887f08a244dca628f5521e2598c87a50179a2e345473490f121ea1354a34905b202e3f242e49471204a44dc6f3862b0b06583a8abcc9119d613547f98ff70e3241447f08d151cd239d4638921922ae32446758d151de63b347f98e691cea31c46ba8d732a4e3884aea875328623ef47c48c5d1ace32f47668daf2bde18e432693d5247557be77990d4abab3fbcaea88b52c9a490c8ee8e8110fe2654932934d270557566488ceb28c63f5468b8d1519ea33dc65e8ff31fee1c64734921921e243d4a3495d50c720c043268fb71d364e74a389193232e44dc82d875b1d92437c73295ef1e525632aeacc911cd25754a389137213e554443d5157a9ee35ec6bc95271c423df47f79157116a593492191dd1d0221fc4ca9265269a4e0a8abc7530a3e07546488d171a2a33d467b8ef31cd243c487a921b09aa51a480b9471232644dc82d909f0d360034226905d206650cc6a6935b25ba3f242e490251bce18acb074cdb8ffe13547f98ff70e3239a46389667243243c487a90d119b634d46588d151a2e518c8288fd51fc2386c6738ea522ae3b7477b8eeb1f6a445c594819f1592065c9759469255e4afc4558b1b284a3e9464892a11e524d54576905b20ce5634a7b8d7b1af20754a938e210a3e3954b38887f226e3f6c34d90651e761224a339361299612aa832d1d718b64d8417786d729961374908535598e232c4a128fa51cd2486487884d523f6465c78d8c5b26c24d5483281d51e764a5c68b8e691cea31c490c90f121ea3fcc7f790651af635e46b894b12a4e3e947108c9122e2147c95091dd1e662c5c4d3899520aa0ed48ef93c6a2af)))) (q (q (ReplayFast.packedGroup 6 0x3d8ca938e21130638fc6f68deb1b7636e464b91bb1d365aa44c18dbd1b7239a4779875305ba3e4c446901f1ee246dc7f485371e52488c9508f1b120e47eab54ce1b2d52445c803819f20fa3f92b54d21120b55a4e8588ea12d265b3c6938906a02f4344b778d650ffe13547f98ff70e3239a46389667243243c4b3690f5214e405cb548d6509aa3fcc7fb87191cd231c490c90f121ea35dc6be8d7f1b0236e46dd8dbd1b7e37ac6f68e3f1c62549c8288e211fc2403453681312162400cb6e8e1b19ce3a946e890bd05762c6c83e92eb276e1f6c82f9014a007260c8288fd51aca39a463984d51fe63fbc82585f923e6004c11b8f891ef64124b1f8e1b1f6a3a948019116ad5334d47aa946320a23f547f095c91a6e260cb5484d51fe63fdc38c905128c632c46b28f19243243c479396dd1c36339c752920d09aa3fcc7fb871920a2518c6b296dd1c363a947938daf13063f546588f191cd217e439191f31106318c11b8f7b2c7e3ed488b92eb1636173c41280d323ae3c6c62d961f26c25abc3ab848721aa3b6cb6f520d9fde595441280d3241a445c0cf9421243243c487a921b20be4d6a906c4d51fe63fdc38c94631aca5b744c18fd519f233dc87890f524363ed47db841b1dd658fc0068c5d219e44bc8f791f31a9a211c9ad92a523b2415476b8f47241a43c487a921b26b64cac73483930a4e47dc998950f226e392482f520da6c20b3490687952842417ab54d0b11d563a8467481b92d52260c26a8ff31fee1c648288fe128c6359490c90f121ea3cecacb84890a1625cc9b0913724c233a47508eab130635947348e7518e64dec24f9117033e43fca3489c720b64ecc1ec869b1e96498c8f9537b930641447f094631faa34546b28fb526f6067ca34905b07b247cc4418c632aa253dc20994caa4c3386c3a982dd1f3a47bc76e8efb1106318ca268f712aa253dc13d92d90a6e3f94946900728ce416aacbcf3b19d23a844c1946309aa3fcc7fb871920a233d467c8d651cd2486487890f51fde17e439196d723e6386c4418c6300264064acb899d24c246b479487a106b63d0c89b93b7033e065ca34929d1fb63ae4904559789aa3fcc7f78f3b1eaa486487890f526c23fb4503905b226e51a41ad819f235e355cacb56a9ad523a844c1946309aa3fcc7fb871920a2359473490f10bf21c8cb6b91f31c36220c6318013046e4064a6789831aca17e48f980132032318c7b8888325a21c8ca318fd519ea33e487890f52dd23ed488b819f032e51a494e905b29c618b489b92611e524512a67d361299e445c62d92eb1636475aa67cf711f0a4b448288fe128c63f547aa90f121ea3ed420d94cf259e3a847558d3719ea33e47348e7518e65b8c0cf8ac9032e4bac9a7946928164a7458d926d228a475c75c8f291e363f6c8c78de51e5e2ab2b71cce91d423d5467a8cf9276e5b8c7508ce9276e3d0c15d835123ae45148c68f1b1a163a54acb91531fb55b8e90d935b1f923d0c90d946b28d241cc82d8dc107463f6c8d683a50bba410aa67d1372aa2538ca7b905b096251a40cf9596ad533fbcb548ce91d42260c8288fe128c63f546b28e6921e243d426a819f032e4bac87f9469253a2c6c4e3905b227e475c1ec91371e3647cc34d8c631eee55442f994f7299e3ed424f8c5b27664d847a586d724055aa6b548d151cea31cc88b9621276e4dec3ed913f19fa1e62b54ce1b0ea60b747ce91ef1dda220c63180131f6a4b3c7c28f891f723d0cb548e6908a244fc3cc808726a24bf4b7156a9a26e5aa479983d920b651a415d811323ae5b848c356a9ad520aec08991d71e36316c96c93611e5637645ce91851e5e3ca481f869b1fe15aa690d935b2842417a80bd0d12dde1ffc26a8ff31fee1c647349667243243c4b3690f52436405c85896a92a2633a47508eab1cd239d46398c711aee35f46bf8d811c7e38c4a938fd520a238847f0900d225a2a141ea85f1138e3e049a794151f6a4aa4b6a9604aa2734d4a898c7120a23f84ae4898328c63f546588ce91aca43c487a84d51e7612244b98b6d26c244dcb6d8ce91d423aac7348e7518e631bcb5f94812666502464f92a922ae2b5ab6dce1b05ba5b6c16e89831aca3b245b09518adb753dcb6d82dd1dda3e72b6dcfb52cd22f4ca3496db20b5544ea1b82bb2842417c9ad56a98ffe13547f98ff72cce4864878966d202e42c46748ea11d565bbc38c8e691cea31cc63890d11fde5aa46bb8d7d1afe36046dc8dbb1b7a36fc718952720a238847f0904b2a264032b54cd3528c641447ea8fe12b925b5c70d96bf29025aa439189831aca5afc9998fb51e362d5420d96af26c15aa6a0494372552455c58d54cf930635941ec91f318c63e1444192cf1a6e104ca6792dd1bce05ccb5456e99306106c9b15263ac3246fa9bdd3b70fb633f4961937b27f649aa9b1c7231aca2a7cb5750438c92345c68a90431bd24d8ab2ac28d2caa173ab6fd2891bca4a326e8c4d51fe63fdc38c90511c7e3594b6e8e1b130637b46f58dbb1b7243c487a8f3b091225cc9089361226e416c8dd9117033e41f4a6952119aca0f64908961923e5400e80190bca14f4bdc69a8cb120a23f84a1252f79aee3f8ca5856059c363bb4b025157a5d65b52b6bc9832dad405e86896ef1aca1ffc26a8ff31fee1c6463896672432405ca3190511fc2) (q (ReplayFast.packedGroup 6 0x563e0da8ceb1fe63fdc38c90511fc2518c7ea8d171a2a33d467c90f121ea400cac78ef91dfa3bbc70d8fb5093e445c0cf819721fe51a494e89c720b64ecc5658f4b2b4253dc306914713ea073c7f5900925023dc42f994e3237e471489b85830b9239c497e918cab1f06d47f090f121ea486cb38946920b64844a7b851f0c1a41e4580961f28d641cab6bd6d71e762adc3fa913721e243d490d935b1ce2392482f56d798e23fcc7fb871920a23f84ae481b5192233aca3196d7116a412c8b891dd1d263a1479989a7248641547948163235e156c7de905d1fd6563c8588e9f240d5b5e87890f52842486c82f935aa9033e946b288d31306520426a8ff31fee1c648288fe118e257244c188d31aca518c7ea90f121ea5b5c2fc914f1106318c0098f852506390c7c496e31e7626dc55b91371ce244fc7c790b11a5e43f498b513f9eaa33d467c905b28d20d448c68eb92cc552068f791391fde220c0098e1b210a390c7c48ce72dc63ceca408d6523de08dc7bd8c6328c63f547f996b522863edca2b91172aa2065c89b929d227d52068588d2f2caa520402d90fd1f6a3bbc40d8f611daa3b14b45841329ed5206a318fd529025afc94e8fb5227e3bbc40d93be9a7f127c69f9416a77f44dc7638f60a62f3ed47779316a1fb5afc44890fca62f26dc72192cf1a6e206c20d918f1ec24c5c76293bea1fb339c24f911721fa4eca7c7c9b711a6260c6b285f9229e08dc99e8f7b219e3bd47c791432156515c76293e509fe5ab2b71c8d328c63f5438c90f5243613547f9910928ae51748a38ef51dfa3bbc78d8be121623ed49b0935b093e445c594819f15925ba495789211c395ba68218fc8a99f58844858ac925d601b48c1887f2585498e7389470a6f740cc4fa91c0a4c349847558c9119d643c487a84d51fe65624acf913728d23b1c82d95c323561a6c8a38edf17c21834a2b8d6727ce4c3481c950ea4c3386cacbcef90ea64e6481a903328ae27d4a2e550fa03a4722ae1c1cf1fd63dc4aa885f329ee33ac67d8cf721e243d426a905b0d36519c7ed87db276e2b2497590ff257222ac4e39067237e46f47a581730dae4ecc82a9361162e570aacfcd15033e567cab44edb892a490ab6fcae91df2484481a94f6ad5f3cec87884d508421a9c9b0913717c2349e76391c0ad5341447f0946319ea33e488c8ae91a9a386cb548ef51d8e470c0e7840f2aa23dec8a194f6ad5344dc2288e712b12399474387992411562622896891ce249140cb9588a5fb3acc8115003a8c63f5482891b99d3e3a5c70d8fb5206a206ca2b8ec529b159c675581b5192233ac7f094631eaa345467a8cf921e243d40cf9671036a43c487a8d6728ba58d44fa8b612066402489b8e712372481ab38d4f70c1a40d48a38e1b13ea073cab4900925023dc49f594e3237239c489b520d8c9e4d82908cd6712c258d288ccff31dea423ca2b8d6728ba58d42078e4309fe3dec855923ca40f386cb2fc7532731563e8a1945d28ad423e3069143211e451ab1acec52c6a4f9a825cceb1fee1c648289463116a067cb7591dd216224149da8e1b202f4224b3794569f571ffc26a8ff3283e34d46bf8d81223e549c6e88ff70e314bde97b8ff70e31549ea938c791f55507ea0f8fe120a23fdc38c56ef8ffe13547f98ff70e3239a46398c711e3a599c90c90f12cda43d486896ef1aca405c6558ca5192e414469a8fe11afa35fc6c08db91b7636f46df8deb1bda38fc8068fd51ec6549c71089832096563c6618b67015242c4b6e8e1b1d4a597c4c18d651cd217e4391914f18c608dc7c28f7b207e58fc7948fb52542065c88b565fa9d6597c89b9207222e44640cf91d720fa316c7f29361200e416c1779210a40f260c6b28fb51f6e106c775963f001a21ec62e90cf1ee244bc98791f323de0f646a68e3723b23b5c76a91c923a60244a2d85271316481aac7c7ff21a2599c90c90f12cda5bbc80b8cab1a6a412c6c08d7f18e2329426a8ff31fee1c648288fe11afa40347b195271c42260c71f8fd51bda37ac6df8db91aca563ca75920d1e8259c47498ea11d4a3a6c8588e1b1f6a3edc3a982dd1f2611647de8f89176a004c62e914f27523ccc4238f4b22ee41548018f1b153e43a49b092fd14c202fc8cc56719c7e36fc6de8db9192e359473490f121ea465c15d8b1b0eb6241c9758e652ce23ca443f91372d523f6c6f28f15051e0c9c0758fbd20724ddc8e98f431dba3e4c8db8e1aa41b325c7f98ff71cd248346528ff31fee1c648288fe11afa40347b18d811afe31c4a938e211c7e35946938ea52dba386a693cc971cd2465c58d890725d659c469391172dba386a906d0b119d250dc58d9583120d5b5e38c946320a23f8470d96d72b9137467b190a7195632948288d351fc235f48065003a10a47641c99692a36f339c9db56a99bd637b483e8fe5200d46ee6739620ad274b3484292d923b237849eb558f9306325c6b28e6918e617e4391914f1106318c7c2958f207e3794794945b2542587c4838f1b21d1412e6c08d7f18e2329426a8ff31fee1c648288fe11afa40347b195271c42260c71f8ded1bd636fc6de8dbb1b723594639921921e243d479d904b091225cc5b69361226e5a4c5b390b123765b749088e1b20b6445c0cf907d29a55a4e38c8e692d2636046bf8c71194a41447f08d7d201a) (ReplayFast.packedGroup 6 0x4312b21cec52c855bbe7558c9119d6067c74f9569276e4d646808fdaa3272ca487750d1a90236046bf9667243243c43ff84d51fe63fdc38c8dd12a4e38848288e3f1faa567cb3690d123263594b77819f2d52234c8288e3f1f3a574cae156a9a1625aa4674898311a6359488b94bb1f6a3c7c40d91ef1106318c009908525b2390c7b08ee31dc23b54b4591db0c9a37849448de526315aa689c8e1aaddf43c487a8deb1bda41f490d905f26b5464ea408d811afe599c90c90f11aee35f43ff84d51fe63fdc38c8dd12a4e38848288fe11f5631c471f8dbf1b72567cb3690d11f4a32448c99667243243c43ff84d51fe652047d58d771afa3fdc38c8dd118e23e946488d811afe549c71090511fc232f46df8dbb1b72567c86896ef15d21d4c719888d08b23e248198f851efe31744fa96a9116a43542c8897118ea22d46488ceb0ffe1354799953b198e457ca75900d134e38c482a8e6d2226490c6ab8451277d31d681f8c751e52415492195fb1ce23d547f756a9a43243c487a921b26b637ac6f6907d20bd5bbe6d794811c7e3f5465e8ded1bd636fc6dd8d811afe599c90c90f12b3e43443ff84d51fe63eac6388ff70e32374482895271f4a386c7108ceb19225bbc83e88b5033e445c7da8fb71036106cae1963f2d5206d46a88d4b001a3174a759135225e57ecb10968b23b24154aab8ed31dae262c87d9113033a4cc44278de52dbe4ddab77d6ef2ccd464e8589193297a533c70d8edb15d21d4ca9f8e32a99f43c487a921b26b637ac6f6907d20bd405e170836f29c9464e2c4850529c93d5684191369db722d46488ceb2b9e45c48068f331c6240fc7368f292485412e4b388d7254d5b7e055932ea1f70c1471f8fd51b7e36ec7da95c32c7e3544006913523fd57ee67595faa77b08cc950553b99d63ccc320953aab8738fc7ea8fb51f6e58fcb3d8c5d1daa44bcb4556efadde486278bcdbf1b763c5c4d3905502c64b940ec91fead5f22ac9758c0b1cea4ed49db826f25f2340468292f51d124a82b77d0f121ea486c82f935aa903599c90c90f10ffe13547f98d352902507aacfd6672b3e599c90c90f11f561ffc26a8ff32dde52047fb8d771afa5aba9f1cfb51f6e4b1c84293e2ab3f567cab0921921e243d48079476ab3f48648788d35243243c487a8f59201e51daac4cd951b323c0483bcde725115a5677f8d951b32379cb4a932f1dce4fd2a84c9732a11537e6cd8d971b323f7c84294df223a362483b554b9c1e42acaa551559b2e40cca189154a4c3465c5aa91faa0073a949db93591a0a3f6ab57c7191fc6525ab54cef51f6a3edcb1f958f98ba390c89791c31daa5a2ab6bd0f520b63f9480354cd99d6065c60594cca903599c90c90f10ffe13547f98ff70e323744b77966d21a234d463884d51fe63fdc38c90511fc25724a2194631faa32c4655921921e2520463884d51fe63fdc38c90511fc25724a2194631a2a33d467b921921e243d490d8ceb19225b5cac78c9119d613547f98ff70e3241447f0944328c63cecb5490b12d5e186c801926109aa3fcc8288fe128863cec8018eab192233aca318fd51a2e34546588c6f21e243d45748d4d1c36562489b8ec72b3e51a482d869b2b86470c76f8eef1f6a127c88b8ac9032e4bac97f90ff255e4acc45589f1138e419c9d98f4b237e22bc9408f712392472c80e8f291e724a8471393bd1cfa262487d56af89aa3fcc7fb871919d6324479d96a9216241447f0946321e243d4a5e8e1b1df22ba43a99399206627d4b5796df20b651a445a904b22e23a1476d558fab1e498c89b81831eaa27fc8c9861b2162405c70d935b299e5ba445a819f22be24144ca93b527a259847414f559fe63fdc38c90511fc2510c6489263226e0a5c7aa90f121ea416ca3493c31d0a490c43f9662a7873fcc7fb871920a23f84a218ec728c64f0c6488ceb1fe63fdc38c90511fc2510c6588cab21e243d4b2a9589226e0a5c82d94692096567c7558beca787386c77c8ae90ea64e64a6c888d0c1a5544a2b558f992233ac67a8cf709aa3fcc7fb87192d5242c4ac78eab192233ac8288fe128c63f5463790f121ea13545748d4d1c363a7ca5e95892b3e186c89b94691d8e416cae1869b23863b7c7778fb5093e445c56492eb21fe4ad4455806d138e419c9d98f4b237e22bc9408f7128ce47248e58fdb203a3ca43ed8f39230646141c893c2ab1f563ca318fd520a23a4c7428e9f1d2e51c470d8fb5226e1d4c9cc881b1d8e4deaac7d58f0c36464aac7c4d51fe63fdc38c8ceb19225aa485890511fc24984a3156d798e213547f98ff70e3241447f095c92886486487890f51fde5b5cac781b528c63f5426a8ff31fee1c648288f3b223242c430d91b91e7606d467584d51fe63fdc38c90511fc2518c7ea8d171a2a43c487a96711df23bf47778e1b1f6a127c88b819f21fe51a44e3905b27662b2c7a595a129ee18348a389f5039e3fac80492811ee217cca7191bf238a44dc2c186d70b92483481156719e763f8426a967121e243d490d935b1e7606d426a946920b63f24565921129ee147c306907913ea073c580900925023dc4b0f94e3266244dc3d08fbb235e410c4ce920cab1f563c8288fe1288606d488c8ab70fea44dc87890f524364d6c7388e4920bd563e858861b2b1e26dc55b87f520b644dc7388e4929a5))) (q (q (ReplayFast.packedGroup 6 0x445c0cb92a108da4aaa716ce691fae40f4a8f8d35224e31fc7d690432a4e3884b338c9928f2384ca3e8d631c5a53ac33d92a10be249b486e91571cd2326433d92a1120e065c6738ea51c2a445c8cb8fc7202a2db44b98eeb1e2e598a8abd6dd2d053c5e7e5812b1d924fa47bd8e0f0c5641f482f4e2da07a51f47349667193238b46b196dd1e2e5a0a716d0dd24da06441ea8e6508da4b0a936d12d1f4e424a977ce691cea31cc1ea85f1269e5b549774f179e2e1c8c6b18e6927e258dc7e34f17a1263e6c7ea5637930658dcb1f5479a8f232ac78b921921e234d46f5907d243249b48784f17a5d251e28f1c16323fd58a67368c9b1956302cb14877b2545502665490f10ffe13547f98ff70e3237447d28ceb20a23f847369667193632e465594970f665024b338ca9194a43c43ff84d51fe63fdc38c8dd11f4a41447f08cb9292e33ac3d98cab1a6a36046bf95271c42424cb028e1b0ea636fc6de8dbb1b7259b47ea8e6d18de326c30b91e30ea61ffc26a8ff31fee1c648288fe1292e599c77996e5209242b47db859112e2116454b8e9b1efe3c5c60580731e0e4a849a091371e5238b48cb4f179b6e4ccc82a51e3a1623a848f1917123ba3ccc58b8f171e365452a04d4eb2bcb19ecaf2934b00e54cce0b19112adb706d44db9146adcb3bcca188f89290d5a8677796a0ac0b33ac7368e75193633cc3d98ea52c0a3a9463788ab2dca4bac88b5605a3ba24144ca93b52b4356847c0d2a1032d51e6a3c8f81243243c487a94212a453e06a3c921921e234d46f5907d243243c487a921b20be4d6a931d263226d544e777881b2d11548ea91921aad0332649a5924717e2237468792f8a413326473892471cca1e64b409208ad5711b496156e198164a6445592eb036a33ac762871928c63f5467d8cf51932445c7838fb5226e3bbc40d8ab7238227d480496e121623a7c9db92f91e86343c23688dd0c3e3cccb5556e19d8a59eab69d6692da5342e88b96d29ca3108c354906ea4db43d490d905f26b551e663f8fad2086549c88f9479207a3f5c6388fa51c42384cb33926d2036599a936d09721ba547c69a904b2d063be45748753273240cc4fa91d329d649b433d8c991156302c97692a11d0a4bf4728526da40e424c7cd8fd4ad5b00b491a50ada06642b47d7802d26614c5e70a92c29a5f435498cc00d18ba40cc8568faf005a4c62b14c83d11564bb470c906e9c2b19ec64c8d0f1c293e666b38ec516c258a47cc51d3a3a6481c8498f9b1fa9474e6058f0721063f2a783cc99001e39c4950504ba136424c7cd8fd4ad1306d48c78b011ec136de67581551b6d425ea3e8ef51d8a3bfc84b947d19d63b14a8f8d3519325a24a6894eb0cf6412c9bb90931f363f52b44d47d1dea33ac762951f1a6a32647c78fc71036106cb3d83012c7e06d4006887b18ba4174a75932325023dc4721912f26260c248e1968b23b245c476b8c0b24765a247e58183038a028c9ed901d1b823c1a84bd6831d9a2ba43a9942b273222347c4903328063174918913d1be248e2825cef519d6449c6398c711156302c97596892542445c7e58e851f8e4edc40d963f0fb6317472191c320960a5cb3154d1a8fa3bd46758ec52a3e32646398c711e5a06d4b3d8fc71d322ca488b8ac925d64abc65b88ab1302331466391a31e66055473e94d1248e3ca40078fcb1cc2420c84b91ae9e0f3c1c8e94f8f98e631c488b8ac925d632dc45595cea27f223483b920ca42326dc90852078b12573a97ecceb150a46362c493b0a1373a7c6758a850b124ec484d95cea08740f47ba5479a07a51e463896711f4a410c7ea903d1f35410e63f8fad2ce2549c7108fd7207a547c73496671932384c849959d199a1a7c85d8c0b00e6437495093410cf65a1ca758fc725e65a0c30b942aa04719ec732520d9f1248f2a7bd03d1f355686675917123ba111c482926721fe4ed2979ceeb0602106c69a8c991cd2333460592a1001e3f2c764867b29d611b47948073268222ac97992eb0d3e33ac8938ea5276e42f493091fb1e76449478d899d2b4202bc8cf55a1acc604ac84f8dff10f559c681e8f74a373402486b51198c1a01d428f8ef922721d4c7c98d9f08b23f7c96e8e090e5d51c67368f3b1cc21fd4495800f1ee55956469860d2cce3bd48a18c5d1c863d8476390471f954f0ea758bfd09c64e7aa67c8b51936533ab30d5a7033e147c6b8903d1f363f54ace8e6d193632ec6738ea5222e490c9da93b71f8e39ec2368f1f0962104c5b392c321ba215cb1f8eeb233e003462e844d1e9231f489793132c3e2674a9fd3db23b13b6e45a8e6d19361ecc6759243299f494c5179170a6ef32541848cc6adbf3b147aa90fa98eb3bbc63a50fb9dea42aa7aacd67001a21ec86794010e5238f2668d1dd19a24ec29dfcf3b0fea418475995569aa7354c7b0563596c2060cb1a4c7590363d82771c5892a4935be6318f7111064b448e98d6f239543467348c990f66490c4b49252a9033bcc85555d390da4012acfcef31f5d599eb33921921e243d4acf94772ba65584807559facce567c3ff84d51fe6520471f8fd51fee1c6482890d11df23bbc70d8fb51dc6067c88b4ee39bda37ac90c90f121ea486c83e905f26b5522e1d2948aa3273a648c955d3a43243c487a94771a6a3d6480756a983fe43ac9e850c58e96) (ReplayFast.packedGroup 6 0x31c47d28ceb2cda40f4b338c9928f215ac45a901b1d1a599c80d87ff09aa3fcc7fb871926d237446388fa523be35fcb36903d28f206d49638ef90ea638cc81989f5210652b2963d01b243232640cf88b50ffe13547f992c71932067c45a87ff09aa35dc7628d3528c641447ea8e1b222e36dc7da968d20a94b1ea2b8d351c7e3f548288e1b222e36dca568fb520aa3b1cb464e8d9fde0c2433d937728ca490c69a8e6d1aee38c48288fe120195a36777881b08365a228efd3692cda31c43ff84d51fe63fdc38c8dd11afe43d4a3c940923be1ffc26a8ff326d259b481e966728f235dc7fb871920a23f84a4b95a71fde38fc7ea8deb1b7a36e4a048c711ba235fc64c8bd320365a3470d8e8d258e4052746c7ff09aa3fcc7fb871920a238fca3c966719324da4b36903d18e237446bf94091aee36e46de8fd51fc2525cad38fef20365a3470d87231cd237ac5e98e8d18e24da43ff84d51fe63fdc38c8dd11afe414471f94792cce3264b36903d281235dc6dc8dbd1faa3f84a4b95a71fde406cb468e1b0ea6260c39190491de6223422c8f7124413a368588ea119d244b4a0b8e19201a3ed47ab8e312d8e3a34aa68f891ea6004ca9a96d6a3bf34d467c8cb119ea518ca2b945521471ffc26a8ff3207a599cad38fef1ac63fdc38c9051278e32640cf8e132036428c85891df1c5e33a47508eab033e52aca568e7b2ad2224409593ea9c5f38bc70d50a39faa4144b6e96371c36445c7da52c79d9a1c8c69c8daf20923bcca15888d08b23ef47c4903328063dc4963855b000e2ed40098c5d273a383c08691771502428c93e938b246227447868f03214a0e8c8d95535821a4e72851d53f0dd23c3c8518fe9239e2d5c2d590a4aa7f3dc43a989830e464b64b0f928d1e2a00b45ab93751fd236ac4bd914ea3931ba478791c8a4434b5c8428e690576135492194ad1e523fa49108f3b0e6a1ba474d90e91f6a3edc78d961f2a7d5a364c187231cd21c648288fe117a6067c15d84d519ce3a9488b927b248652b47da8f1f1e52488480a89830e463edcb1f9637001a21ec6cf8f711fd23cecb468f1b23ad40568588b67225a5392910d1fb232e498478d8f3b26c23fa44ce8f7124415026b36903d24321ffc26a8ff31fee1c646e88c71116a3e94a0490152cda40f490c8c710ffe13547f98ff70e3237446bf90f52cce326445a8e131aee34d4658946328aa39a4ad395351fde44dc6db924320aa11b4675871917a622d4af381631cd2490c7948ec91faa414477f8d3905761cb484b8e1b1d9a185c3a990491de6223422c8fbd20664b1c8c7855b1e3650ac7da940321463a6c918873523ae47ec78a91af01a6306c89455e7a1621c9caf3965aa02b38c48288fe1292e333480650979cd2490c7948ceb033e22d4752911724f639ec9db8fb5120a2bb47a1963f22be598c0068f33099a46e29b4d0f12432599c81e92e928fa31fc7d696712a4e38849b496a5212e234c6b18fd7130644e48f790152d054a9e95386dcaa273264921920f88da598a715ca851c55425e878921925d259c46388fa5207a51f49b496a52a3e31fc7d695271c42599ca3c88b51c2633ac84b90dd241e53ac9bb90931f363f52907cbd3033e22d46758ec5241e33ac64c94bb222e36dc78f8fc72a2641c2907d68329b2206c7e396690b123e9c84952bb861245c2a62ce85276149b60da918f08b2566ab12cceb02aa589284bd0f124323f5c7d6901b212d4da687892192ce240f4a3c8c7126d23e945e9926d25d240f4a8f966728f2569ca758c7f1f5a59c4a938e2128fa53148ab9682a4db49b486e4e2f8e46260c8f78013046e3e243a996d11f714da68789219207a22d466690931f363f52a3cd4791f5643c490c8c7f1f5a410cb65d527223d342e64c867b1f0151e6a3c8d0b25d232ac69a8deb20fa5b2c90c4d0ba8f243c490c92e8a67f43fc9a0933f18de3a94685542985ba1d4c7799428ac33234c4db96189b7f49f46f58dbf1b76456c8bb91131aae0354a6c914728b63b9c763880d27573c249ba4f819f02445aa0dd0f121ea486c82f935aa8f351e490c941b28f2486487890f524364d6ca10905ea83743c487a921b1a6a37ac83e905f26b5586608691bd2c324e72b65d0f121ea486c82f935aa413003c90453c785ba1c8c70d8e551fdd477e4c1901b1ac64864a8c8ec9226e52a490450659dce4fda72ac67b1cd23264673931724893606a329303112d35fe3ff84d51fe64044a2b8d351afe36049aad5271c415ab60098f771f123ee40f796aca04739a464c9022a5df0f549a7911725dd4afe7348c990a6a1d6cb558e64a7ab3a8467693b4abdf3b9ca004e2da9a6416aa3cd47918fe3eb482195271c4238b481e947d1fae547c69a96671ac6234c4c191ef22724054b4155d59ac644e278bd04120b6403c80354e79d8a5b6c4b094e6a02b3b144418c63002650047218c751f8e445c0cb8f071f96028c9704d2f9de634bab07c983229d53166b196dc9c5b5a947168fd7207a31fc7d690432a4e3884b3394791c265314a3e8d632c1e51f46b18e692a3e34d48938c9918e631c46738ea522ae53ac33d8e1525424d2c0cb8907222e3f1c7759251202a04c485e966312e63c5ab07d6dd2d05531686e8a6d29de3e6c7ea539d930647c2b63c1dd1dda591a8abc7231ac639a464c96371f8e)) (q (ReplayFast.packedGroup 6 0x3f52ad0ce212a4e3d8c7d3936ea4db1d4c93654d7993233ac8ee8995120a39d474f95a129ad58a67368c99181658a478392a11d263a7c7e5867b1ebe3b1ca758e6115d21d4c9bd9646a3bf18347cd8e6d19d659b4878966719323bd4844914303aa3d7c62e8e43225e50640cb8c0b222e36dc7e3907108365a2c76a967b2d12477c8138cc32139506664c8f0725423f2c33d8ec71cc2470ab02d03d1f363f549b78f631cda33cc675951f2cce326473a8c711ae238bc94896051ebe5794a75941921ba3a84b1491dd162e2654b2d83d50be2338c73281352545579664c95e4a13b0c2464c867b2606225c3fe934b00e636dc84e861f1a1e49ba717d36f2b3a1ecc9485369a6d2410e7d590f1243231fc7d6911f2086549a746cf4326e94aee64c92baa3bf06d48b88309204d54fe9408d57133a4074a9f54799a1e49926bfcce92cd13e66aa881cf036a3e6476f9082a6d31ffc26a8ff31fee1c649b48dd118e235fc69c966d207a4864a3c811317a6477c74688d31c5e3b3477c8dbd1b7236ec6f58e3f1faa58644c187531f2644e444684591f7a3e24819901f1b3e36ac6d3927d1fbe421496592d525ae17cc00989f5273a36fcb3b810d056e44dca548f091fde41548ed8fb52806471c4698ef913061d4c7c9888d203e44e46d58459210a4b5c81989f523b63e24009939d1e66317478e9429227a25c43a4882f206e451c7738be11aae4d849ef81e1059a45bc7a193752dad471e85893a519d2127c74b872f27664e847a58dc11bbe471c96c83c52c0536fe7468e2f18e24da43ff84d51fe63fdc38c8dd11afe477c77c966d2c323e4c81989f508b24b5c842888d24fa44e46d5901f0ea6260c6de90511fc238fc7ea8d7711a651e45e98dbf216233a4b0394e1202e59a47da8c7523b63b1c78454e18ffe13547f9936923be3a347178c711fee1c646e88d7f1b7a43d482d9561201e401ab01c4292c05476e40d8c75228e488c7738ed523b653846f093752519581e63887ff09aa3fcc7fb87191ba235fc4698ef91f2640cc4fa966d207a420ca564dbf91a63be47c98f8900264e7481989f518ba3ef45da846508b23dfc89c8dab111a260c6f587ff09aa3fcc7fb87191ba231cca14913d12e236fc77c8f931f12317489e88d3285640cc4fa8fbd176a001c2ad845925ae223493e908322ee2a043fa914723562f846ab8ee72366473c7818dc120ad5b5e96f90a4ac33406cb334dbd9df2234c3ff84d51fe634d4a2b8d631f395a366188b21251938be8ef8c7126d21ffc26a8ff31fee1c646e88d7f1d1a234cb36903d243243d4b338c9928f2044c5e9819f1c2638bc8ef8c7126d21ffc26a8ff31fee1c646e88d7f1d1a59b481e921921ea51e44c1968d28ae34d46dc8dbb1b7a37ac71f961920a23f8470d96d72c0e5b5c9b487ff09aa3fcca2b8d351c7e3f547468c711fee1c646e88d7f23be36e46dd96191bd659b481e92192cce51e4709800f267a39c40078d351c7e3f546dc8dbb2c3237ac4c1901b11a659b487a8719198a3324ae18e71001e34d47968c9906a2203c3ff8e991652468c70e8e7f1cc63cec5fe906126c2175c2a98b2d12423d5c8184e63833e339c8c98f4311a6398c7a38d351bd636f446989450ad61ffc26a8f3309c6551c82a941b1ea63d5c596958b26c23cac5f091b52a6a451aae1cfb51036570c6648ce711a60d445e98e9f06de4ecc716905b277e260c580961f26b14efe8a387f5277e555c2a981e72a89570e77795c321614cf67198cf319864cf41a88e7109aa3fcc7fb871920a23f84a2b89831e5a234c87a8e9f202e38b482d93bf23c2260c469881b228e2c04b0f9358a3c33ed4594849f23c2451c580961f26b14cf68588ef52cce003c1a88e7119ce34d46dc8dbb2c3237ac6de8f2d11a659b481e92190ffe13547f98ff70e32203c0cf95c31e463a6459491931e864cf473a8c9919ce34d46f5815d071649947ab8d111ea6506a99ed1e1267a3cec5fe906126c239fc871808f23454cf64c188d3228e103c5808f7b26724cec99e90012c3e44f4a3690a520ae4052b03d1372c0e3b1c46991c8ac0f42c480b905b2ac2403c8034e2f9fde19ec71794571a6a36e46dd8e3f1faa414470d8ce72a3639cc7428e6d1ce2445c9da8e151c6644dc7da8f1f103631d44fa81cf081e2c047f590cf1ee23dec99e85f32c0e339c6f58dbd1b7245cc469913d273a5aec8bb850703063fa28b9d0b124422a141b793b32cc63d2c1ec9172ac0f260cb03967b273a4b648588f331e5652ac1b791811e96598c79d91c69c5f19ec469921921ea1c6464c856b033e1ffc26a8ff31aee358c7628d3519ea33eca3190511faa386c673951b1d0a39c488b91371f6a31d40e795512802519446e812b0a4a4faa8f0c3511e3a203c78d8be1234638749b08e7f124247845899060aa6b3fac47356d7a6d21ffc26a8ff328ae34d471f8fd51d1a31c47fb87191ba235fc8ef96672036234cb36903d2c0e51e28e4cef52106073c2078f711ef64cf48e49177227948866738e9f150a4ec2731d1f10026390c80c8e62a02b45dc78691ceac0f339c38c8bd3033e52b488b8ec71f6a59ecb0390b0ad1b234c38c819f1aee358c7628d3523de518c00990511faa390c70d8c75222e3ed2719ce311fc64032963cfeb23813a363ff84d51fe63fdc38c93691ba2) (ReplayFast.packedGroup 6 0x51aca348fdb1b8241caa91d0f121ea32ec73d94212a453f26907810d273a220c11b94cb1ef64d84b1f92611f6a2094a419116a13b3a947348c6f037243f493091fb2762327c067909d15ad520e9a781769efb326441e8c0b2d564a8278bcceb26d2568490c90f10ffe13547f98ff70e32384c88690a11882374478b54719616186c8b85145a28631747218ef50c1a32640da8fbf211e3d8489b8f3b1ce6003c8a2520f993236eca35920f24853c5e6bd8d792a4e38843ff84d51fe63fdc38c8d7d243243c469a90511fc235c465594632cda32ecb338f172cce406c3ff84d51fe63fdc38c8d7d243243c469a90511fc235ec6bc95271c42518c6558c99197635c4a38901b1fe63df480d90511fc235c46558cf519f2486464c8cbb2906075480d851f28c63f5468b8d15243243c487a921b197635ec7e48e692036486487890f5193232ec92194ad08da425a7e4d46926b63f24812935120b618ac9d3800d264e44d49c796c920aa058c0b99300a90751640da908f1f7e56f27becfef061219ec70a946525860ff2a38ce1b2112516473494711af635e4a938f7d1c413c5e8588f17203632ac65d8d711fe6530ca2c96550c1a486467c8cf5241244dc74f8eab2036147c87890f519323fcc0da921d190a4bec9f596db13ea2c04b0f9483033e55a4b7793b719ca3c545ab95e0a907486ca3590729e2f386c78b921921e243d490d8c991d421c9caf4942120be4d6a78bd4592cc3147c306875315d2566c22c92d91e56406c67d8cf7243232647f9915920aa058c7f783090cf651945f8934b1ce653628acc155134e36dc8ac92b910795bb6750807326824984b7691faacab3fbc184867b28ca555e98b83fcabc33d0c9bc52fb9616186ca32917125f6225a9f5ce9f1d5636eca35819f27d655a290eccf919ea482489b8ab7036a3aac80d8cfb21e243d464c96811e5211b490e8db729ae415430d8163228e3e7c4fa8c1b2bc14876961883c9f3f36eca89946aa9873aac734872729ae4cfe99f8072a8e33fbc184867b1b0156f679d9137295239c48a2d5bd22895b2664c81551b6e20f44558c0b25d64a64b64960aa6a339a464c8aed16164cfc0399170ada731bc94894ef1d425b4ab0ad6152761427697593d4ab434da481e8f9b2b4235ec6bc96712a4e388484e8ce919ce4374a148f5ea13b5684b33901b26d240f484e8f9b1faa4dbc7368d7b1af259c4a938e210b4659b4878951f224e3264709872d26a22f4c089835128e23c843a982dd28524374a9f90270cf6569c948860d22165364a6e903529863e7c6d58ee71d8e3f1c79d8f2b111a3e248198fcb1d2e127c69f927d002624ac9d98f09273a418486c8f4b1e663ae48b78f4326ea44a47ed87cb078a48749fa955720bd51c69a895a126d240f484e8f9b1faa4dbc7368d7b1af259c4a938e212a3e449cb369667193232ec7af951b29d61c8ca388723207a59b4b3396552cc24a42a38d0dd1d3e496c92b92910c1a4f0c7368e9f1932546c5e98dbb201e183439185a31afa51c484091091eae27d40e7840f16023ea4947933b2c3e3d2c0f393311c223c4477e8f16aa7f0b743a98f2117a6168ca8f91272a7e4a44a6e903529863f1c4db83a31d2e34fc7f8553f85ba1d4c5e985a31d422d9c92995b9282e3cf47e58fc709625b1c44684591f124b64009953ea7870434b6d8e5b27393c5e42d919aa6a35684b33901b26d240f484e8f9b1faa4dbc7368d7b1af259c4a938e210b4659b4878951f224e35c46be8e1320824d4482085a3207a547c8938cbb2cce3c5c736951f03aa36f4948860d11a63bd48a19099211e003462e844d219e390c89792d3273a3d845438ed52d163f1c68593c29e2f437474f925b25221834469925724aa53ac78b939d1106004cb0f8e432db64d6482d53519ebe1d4c16e942921ba4d4473690f12a3e32646378cbb1d422d9c92b948305ba1d4c2d1951f224e3c5c9ce888300263ddc7c485f31f263ee4b638edd1dbe07bc7e38ff1282e17c4b2c92a31f963cf46b784cd0b3246f46c692d8a9075b4c8135351a522183488594d929ba40d4a618f9f1b563b9c7638fc71e763cac44684591f7a3e247e58e97093e49f4009800f1256495c9ce8f331e2e409c78493510e921f2c9fb9122a6a34a0c8a5923d280e3d2c9d983d50be24d44a418e8d22dd5b4e81187130eb60f54b69542983aa50a292ace6d193219ec98b92449e2f043478b52579cda32641708bb324ae49549768e512775496e74f8e6d19e632645b392ef267e59249d8925b019e1dec93d906f159136f60ea901b1cda168cb3690f12a3e32646b88dbd239a43c473681d51b7a168ca8f9127193232ecb498e6d193204346dc900f2c3236eab49d0270cf63854685934b1f8e5864258841b1dd658fc2269663056e532cb4951cda73a220c631823725a23dc49418f7b2c7e43547238fc71dba3b7c6858f8129d63ca40078fcb1ade37d49c984cd299640748e6561981522ecc92d4dbba00e416a6dcce6d19324cfc9a580a9241d36f63918e55204d42769b4903d1ae256747cd8fd4a2673c6408689b722654dee7d3936eaaf739a492155a1a07a4da46bc8d7b2b424da4772957b19d640f4b36951f2cce32649bd8cf31cda3e6cb02860d23be437428296291b6e4aec83894eb29ae49b47af537ba6d240f46b8959d1f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1decb0a925902ba338a92dcce924b553de87892192ce231c4b028fa518fe3eb4a938e21207a599c64c90431c2653dc8ef96672b4243c482192192ce231c4b028fa529ee33cc4fc8c7f1f5a549c710903d193237a47098d2f262e339c7528dbd208255a46888f5aa3bf409ca99904123be339c6de54f7a43235c4ace96571fa9477ea149316ac0b33ac878921918fe3eb4b3895271c4240f4a8f96671932410cb02860d23be437475594f71cda14147cd96292c4a535c95d9071262e49b4a7554f7a1e248648218d712b3a595c7ea51dfa08643c490c8c7f1f5a59c4a938e212c0a40f48ef94f6ac0b43c490c90431ae25814ace96571fa94c5e7cd8f5ea9ef35c4ace96571fa94dee9bd9290a08743c490c9043207a59c463894f71f4a4c5cb419043207a4ba4a3e8c7f1f5a59c4a938e212cce3264aea96a51cd253441ea85f11cca11b495552ef9ac644e2a68d03d25d251f463f8fad2ce2549c71096dd21ba44b47d39092a62f56848789219208659c463894f71f4a31fc7d695271c42260c974903d28fa358cb33931729a243c490c90432ce231c4a7b8fa5262e339c63f8fad2a4e3884974903d28fa599c75292ef1cd2358c8ab9637204e342c7e352efa1ba3aac977912d21263e6c7ea54d1ad4a3b1481191ef002608dc7218f7b18ea43ec7e390dd1d3251f4a8f9127222e067c0cb90ff1e0e271c7e5812b29a14c5e673921918fe3eb482196712a4e3884b3388d30e465a948138e69262d44c6b1f8eeb22614c669d893b311224c62a68cce91a7e4c62825ce4318e953262a994c8a047358c4699518adbb358cb6e53178cf6326498b9244a9ef43c490c9043207a599ca7b902719d6408c86e8e2b298a16248498f9b1fa94c66820900f1b75531633d8c99257622ac60592ed298a4a82af2ce690e4e5792811d0f129ee409c90c8c7f1f5a568482196712a4e3884974903d2a3e599c8118ceb2cce43c4a7b90272432410c81e931919d64c5c41e5319a6ee424c7cd8fd4a0475a0c3a990232d4a43ec7b2959aa04733ac6398c711cd2408caf2869f249d53de878921918fe3eb4ad090432ce2549c710903d2cce53dcb5281b52632410c878921925d240f4a3e94f72d4a3b1463f8fad2ce2549c71081b52a3e599c82590dd29a259ec7c78fc6a6335a0c77c9319215a43744fa91d2a9ef40f4a7b968325e631fc7d695a1208659c4a938e212cce326485d90dd0c7234ba979d0931f363f52a7bd0431cd231fc7d695a12ce2549c71092e9207a51f4a8f9667193237b470994f71faa424c34f90bb27e243749798fc6a6333be498c90faab4356849b492191f5643c29b4d3691af235ecad0911f2a4e40f47ba4f179dce3d826e8cf2b02c6456482a55a1a6d21ffc26a8ff31fee1c64ad0921921e237446388f171f4a35f469a90511af635e4a938e2128c659b46fb8ce919ce42c4a148e1a9bef599c80d93690ffe13547f98ff70e32568490c90f11ba231c478b8fa51afa34d48288fe11af635e4a938e2128c632acb3690f5221a42846208c99197635c47098df72cce406c9b487ff09aa3fccad0921921e235f469a8cfb19ea326473494510ffe13547f996672b424da46bd8d791fee1c6490c90f11ba2549c7108d7d1a6a4144a318c711e2e3e949e38e692036345c7ab966d1c263f2470d875322521ffc26a8ff31fee4da4ad0921921e259b46bd8d790e323744a938e2118e23c5c7d28d7d1a6a518c82896671c263f2470d942921623a84734901b193206e498187ff09aa3fcc7fb93692b424864878966d1af635e438c8dd12a4e38846388f171f4a35f469a946320a2599c7098fc91c3650a485881b91d423aac7348d1521ea39d46398c6f1976003c23696d105762f4c930919723f634fc64f80af15ae22ec9be940f24d15b4690d942120be4d6a981d3032696399444b89c70eb65194add81f5232d44a6894810d273a004c11b8f892da23ee2a28cfef0cf64c0c44b88dd1a1e49ba6fbd4590c1a234c6fb88d30c1a406c28f871920a2518c67a8cf9243243c487a921b1fe6451485894511c3648247cf9137190a2adc88489f51602433cb0f939d1e6651942b5946b20e53e7e469860d2036147ca318fd519f633d490c90f121ea3a7cb4094a9156e4424ad789f51602367c8679321265a587c9ce810d09c63e7c9d090fd1f6a104c20d872e9bef3fbc33d8df71ce639c4a6c91371c364234858955728ca3ccc292939d27d6004c14b8e43221137de90c90f121ea486c64c951b2842417c9ad508d83aa41a477a908ca8a3234c306851f0ea63be4863903508b251444bd92d8a253345490c90f121ea32643968dbb1c5a51ac7a99243295a3c4c794846d225200b46f18df71f713f2626a8ff30e324144a3193c71cd2406c67d8cf5243243c487a8cbb1d4a4afc7e48eab2d024bbc79494a9213a3e7c08684cd273a220c631801325a23dc480c91af133a40747f48a6722453f2695f8ea509aa3fcc38c905128c64f1c734851f1faa32ac90c90f121ea32ec85881d51f924afc7528e692036147c90c8d7b2a46034c8eb8f1b1b023ccc35e939d20aa220c0b192cf1efe463c53b938f240136067348c991fe636047528e691a2e345467a8cf7243243c487a8c991cea31cc2369469033e15ac5a69117276e582c8c892c324de337c1789411234203149345469a436) (q (ReplayFast.packedGroup 6 0x4464a218e692cda40f4b338c9919f633d467c92092b4237b48218d3528c61ffc26a8ff3283e3fdc38c905121b6386c65a8cab214e3f84ae487532cc238cca2a8fa52232510c7508e6905ba168c7ea90f524364d6c7ac96ad23e2043482f82bb201e36ec0dc91fb1e3652ca82fd42120bd48267f7867b269649145f888dd1a1e4b0a67cd01b2ccd52ce7508ce905762f4c930966926c23ed44ce94b32d8d436eb3395a121b637b48218d350ffe13547f9941f1fee1c648288fe11c6632ac8538cb528aa3e94b308ce92b92168cb36903d243243d467a8cf91bd2384c90491372726168ca318cfb19ea32cc6588e69278e5afc72a81b91fde483c2e4810d099a5b64b4080751e5247c4441801325ba4064b515393a886183446993931fde19ec70a95572036519403a8f330a4a47c4b318f9111054e4e76388d30c1a168c6b88ab7221227d40e7840f1602433c7b8928323ea587c9e18dcb27262d5c78a91caa3eb35942fc91f4adb3359434d96d923e9598682195a10ffe13547f98ded1a6a32ac7fb8719214e32d4a2a8fa51c6641447f095c928c659b48589661208656843ff84d51fe637b469a941f19563fdc38c90a7196a51547d2966d216238cc4fc90511fc2572481e92192cce326467a8cf9228a410cad087ff09aa3fcc6f68d35283e32ac7fb8719214e32d4a2a966d216238cc8288fe12b92518c7ea8cb121ea599c95f92631d4a39a478d84b123f6475c7da80d3222e520c412526393f2518c7ea921b26b63d649318ce7033e445c93d8fb51e3e44c48078b8b20e5498ea10905ea28b510c30688d31dea41a462e8e4322123d848a28f3b1d8e498c7f75661a852386aa2acceb1c6656846f690431a6a32d43ff84d51fe6507c6558ff70e32429c8288fe12b9259b481e92192cce3264a318cfb196233dc87a90db1c26515428f80752cc21ffc26a96671c26568482190f52cda37b469a8ff3283e3fdc81e871920a232d465590a71fc25724719945524323264a318cfb19ea33e467b96e91c3645646759219193233ec6588cf71fe639a49a88e552d92483c7f790551ba2306c7e75159a88642648a287e7174e3fbc9b09055059a4562b30d0b12cc233ac6588ff32986510cb2a860d243233d467c9209226e01d428f8ceb19323fcc0da921d156e32148a392fb16023e449f556619c365984a218e692bca1c9cb768fef22e247746db8dd11e662c5c82a9515174e28c48fe8f1b226a48a2a2ad01b2ccd5ba671995a11bda410c69a8cb50ffe13547f9941f19563fdc38c90a720a23f84ae4966d207a4864b338c9921ea486c9ad89f91a5e3bcc7f790ab0612003443d8c5d2066390c7d78f432d1a5ba4a21860d15d23d848a38ec71e76498ab74c67b193239a4a9992a12dd210342859182a1473a5c69f540993061d4cb5691ee9c67410c3ff84d51fe656846f68d35283e3fdc38c8cb1195638cca048cb5214e41447f095c92cda40f490c8e132cce428ca2a8ec511a6358c38c90511932518c7ea8cf519f243d426a898325de47bc70d8013046e339c7218f7b18ea5b8c87d8fb521623a6487e92092c2e4faa959cb6d286d5afe7508ce91d5639a473a92bf2d7e47ec9308c9f15ae22ec95992eb281e5b5493550a38ffe13547f995a1208659b46f68d35283e32d46558ff70e32429c8288fe12b92518c87a921b26b633d46588cf92146508482f5409acce568482187ff09aa3fcc6f68d35283e3fdcb36903d0e3232c46558e33214e32d47d2940928aa581467590511fc2572490c8c9928c643d4709901b2dc2386c5748ef90ea6566c81989f528d656846f690431a6a518c3ff84d51fe6507c7fb871920a2599c70990f52cda40f465a8cab214e3f84ae48cb11c663e94a0494552c0a5b8470d87532b3640cc4fa8ef915d2406c90c8c9919ea33e4acb90832b7951ae7f783090cf6519497d856b17e251ac9a58dbb1ce259dc89b56e1a03633ac90c8ff32caa33d467c9209226e33ac64c8cfb19ee5b846e88ab71b6e51c482a93eb154e306c5188305025640b48de56059d8a37b469a8cb519561c6485390511fc25724b3687ff09aa42c477a905128c618e486a800d18ba40cc7219605203633ac64c94631faa3fcc90b8ef5243206d4841967b226e52a47da8e711f01485e7f783090cf6555ca325605a692386aa04c7ff09aa3fccad08ded208634d4a0f8f1d21ea486c9ad94092842417a7e7c50d154e28c41828639274e3f3c8fe5043ab42436c878921918fe3eb48218cbb2c0a447ca93903d181e439490b8ca71cbe4242b02d0f1243231fc7d695a12ce2549c710904318e258147d2903d2a3e599c6f48e1329ee5b4c878921918fe3eb4b3895271c42234c306903d13f23bd487d8c5d1c8644bc7b094291ce63b5498b94192d16065c88b8fc6ada743746749119262e477cb698e6d1d3e33a475588d30c1a449c64c8e7524ae4f0ca898e2d0c923d4c6889319019e057487c94baa6334c640c883d519325aac7325319aa263a7c6749318ada7495481354f7a1e2486463f8fad2b4259c4a938e21208631c4b028fa50b4640f4a8f91272cce326465d8d711bd2384c9bd8e6929ee43746748ea11f363f549b7959d29de5b4ca75872324b64c5c92b87532a7e5ab4b0a51df9ae23e9cace56158c9258547a98e2d19c704348f8561599d23aac64c8e751a22) (ReplayFast.packedGroup 6 0x3954456927903fe0ebc1058ac9032e4bac97f92b725824a6494f8b1b15b6404c9618d0f0fb6084c9ff8e8f1d6a3ae475890bd23f63d4c7e590af01a61954051873127965a54a175673a0c63f844c295a1224e5114b339673243243c4abe8d351aee38fcaba95532c66386ab39d1272b42599c7eb903d2d4a34d4a4a96732b4240f4aff819f222e5b9c7e355ffab06568481e96bd288a3d8c7cd8fd526ce51dca398fe50c923a946b196e71f8e260488b867516522b2497592af163638748d18f471cfa4fc48eb81311e7651ec08695ff1e760de45d78fcb208a1434afb55ffa15e3bdc77f8d951b3220bcaff8e0f24664f82b39d0dd269e5252b19c19f1b92371467392792a96400e64c8e692006490a9a7cced1d4a51147b196b121ca3e6c7ea9367225a06441ea85f1269e4edc93c92c3115a341464c9632a9eb3a5ca7a4f7da6ce3294ace5583ab42560cad08d411a7638846a296671efa59cc6be8d711a6a43c490c903d1dca4394a9b947f115a45546438f7d2b4259cc6be8d3521e2486481e90e51ae251fc4568d411a7638846a28ee52a6e50d4ad0912728ee22d4820900ea86b56846be8d3521e2486481e9667192a449c6cb90b316160c24a759435033e41a47e39117292a439c709947aa86b51dc820900ea2ab43746788c95288a1b448aa91dd286a3e6c7ea5583997a51d4a3b8f59201d45568939477116a410480750699dea1d148359085089a41a2783ce991e0d439e77a964717d23e248198c5d13ea439c8344c879efa5684b398d7d1a6a43c490c903d21ca35c4a3f88ad2cce350469d8e211a8a3b94a9b8c95197651147d38c872cce56848938f7d2ce635f469a90f1243240f46a08d3b1c423514772953722aa51146b88fa721ca51fc4568ceb0da24334ace96571fa9321e86e8cf10e4e321c872883d1156302cac18cb6990f477464390432b3a595c7ea50439d42399c83d91faa8ff329cac253659faa56728aad4451ae23e9c64a90e528ee22d4455807321be1924a3992eb26823e6c7f28fd52b3a329c3d98e67115a5a6c92c8fc717661dec775874528f63d4c31593a3001a455493c8f5eace75684b39903d243243c469a956126c959ceb39966d21e24864b5e5365a24e403ca3b554ba88a552c9b28fa3194e32a4456554b995a32bc45656739efa5684a228f631a8234ec7108d452cce35dc69a90f1243240f4b3990e52d6254dc4568c952a9622d4a3f90431d8a22d464a9127288a3d8c6cb8ceb0da242cc8ee8f3316160c24a758e1328f640dc65c8d7725cd40de81b94952d0a33144db8ef51d8a067c77f8d9b1b2a37246cb8dc5222e07fca538fc727a23cacb1f83011e86003443d8c5d20ba4c8c804928b1c8644bc98985f32352470c88e8f03009e04ac78793db0a1a46fab42d3671f363f52821d0dd20863e6c7ea547faa962f4c45a96672b42350469d8e211a8a35dc69a90f1243259cca9b8c95207a51147b196a528fe43747508cd12d09410e6788f6326ce50d48215037936e3c745f49036aa97568489394772082403a831d5a120c61c6482854b58d3e5742abad5a1224e51dc7f295751a6a43c490c903d2d7b5af4ac2547facce3df4ad09127288a3d8c6bb8cb91a6a43c490c903d21ca5ac4a3f88ad283a3254a228f6319d61b44a5a88b523ba1a7c9b38f9b1fa952d66d79477288a3d8c6cd8d950c9251cc7cd8fe51faa4d9c34f820b2ba222ac03992eb268249e4874949522aa3bcc00694b52a9651ec09f80af1f9653148574f07943a4ed2821c27f23b953167648f0f2461552e6bb954a9efb56847be921921e234d4893956129893df6ad094451efa40f48218d711f4e350469d8e211a8a3b94a9b8fd72cce33ac7838d351932366c6ca8d971b3236bc77a9143001a21ec99094cf116a411c6db8fcb20e23b1c86292152515533e89394772082403a783d0dd1e0e533c7cd8fd4a99f3264ace94351cda533a783d12728ee410480752ed99e232647368505299d531680794769f2b3e5490152159e264a3a7d3d2931f4e4852821d5a11efa350469d8e211a8a410cad0903d2d4a3f5c69a9667288a3d8cb5e95851dfe3b14a628ceb1a6a51147b18d9725da3bd47628eff19d634d464c9127288a3d8c6cd8d951b2e3e6c7ea93671e0e22d40cf904726ee331c86991171f9639847998fc72c7e0c0443d8c5d20ba4a2c89785f31e2644749478e051bf64714709947a9e0f449ca3b9041201d4bb6a4a92ed116a411c7e5967d29d64ddc9b38f9b1fa94bb689394772082403aa62d0dd298a22d490393671f363f52a62cceb224e51dca228f631b3636546cb86491f363f947ea9367286a481c84d8a851156302ca4a94c525da3c1c77c94eb25fa3f2cb238ea3111a37ac8574cd199e2162466854cfa99e490ab3ecef52cfa2fa481989f5210537ae787928a9efb5684893947720c61c646a08d3b1c4251146a296671efa48648788d351aee35f46f58ded1fca41f482888b51fc22614a4e94a52a6d3df6b3395a1224e51dc6a08d3b1c42351481e8f7d1ae23b94a9b8f9b1faa567476d9041201d3df6ad08d411a7638846a290432b4240f4a228e691ec6599c7be8ccd26ce3e6c7ea54a59db63334a525043ace654daad0c7ff09aa3fccad08ded208634d4a0f8ff70e3241447f08e331956429c65a95c928aa3e94a3190db1c36))) (q (ReplayFast.packedGroup 6 0x599c5b68c8b1e864e5444684591f124a3c62e807529be52049b290dc9f8b51ec98590dd19d259a4b2d8f251f8e3f1471b853f225e5acc947562f99d259a47e350c59eca4e52985c7cd1afa37246cb8d991a7637140ea8f83001a21ec62e844d20664c84995928f26163fd49ca90c529be17247a190712c5e4fd472993af1e7625cc6c78fcaa82f5684893934f20c651146b88d7d1a6a43c490c903d1f4e59cca0b92311c2651fc872966729d6569c45689450226560c65d949327b23c043e68d951b9235046cb8d991b8a07547c1800d10f641748199321264a4c9c89a932d0be64e649ca872f271e3d0c7a291412ae94f6686e94ef2cae3f52a49cde92b42449c7098d711afa34d48789219207a51fc872966729d6569c456894502262f4c15d94772b06524c78087cd1b2a37246a08d971b3207547c1800d10f641748199321264a4c9c89a932d0be64e649ca872f271e3d0c7a28c8b2ae9524e86e8ea119d238647ab9081201d45065b69141292555d6a3d862b2aea4a2408393d920e236a456d8ba127ea45f479d8f3f23895ace2e4922a9f8b35f478d86cd1f8a43a2918d5a1224e51dc820900ea7b3372469d817323fe58bc8e280d127b155d66f48dab2aea0adc9d05417ace653acad090631ae235f469a90f1243240f4a3f94451f4e439465d9583269e449ca3b9667282e437491896b31dda3bec7f28f532b4e22b4ae994ef2cae3f52ae9c2bb26ca142c827956f2b095ace91890631afa34d487892192b42599cac1934f207a51147d39673282e4374a758cbb224e5acca228d711f4e32ec6be8d972ba651ccab695531f360aec7a18fd5272a5674a77888d08b2399cab7928f210a50dc68e8c0d2912142ca2556b3ad6645d4a7796571fa945d615d8d7d1a6a43c490c95a12cce560c81e941721ba449c6e48d971b8a45d46be8d3521e248646b895a1224e51dcb3395c72b3a595c7ea5175a8f60f648ba9395288e17cc0e6923b1ca617241bd9203238a1a6c79d95991f955acea3b9041201d3d4e7d386491ea65acc8578f9b1a223abc7ea959d29de326c733877b1f654fd61328adb230d511e7bb9446a2eb3e2400994478f9a54266b283d923e548c68318d7d1a6a43c490c95a12cce560c9a7903d288a35c47d39673282e4374a758cbb224e48c476f8eed1df6554ca848b4d288e56848318d711afa34d48789219207a599cb3994eb288a3e9cac19127269e505c86e8d652b1248c465d8eed2aa6318c0dc947b07b21f348f954479aca56242ec8c631b3236547808de7265e511c1ec87cd23e5511e6f4947728f645ec2928b6d288e45d479e93f4a6cb43a4a1b844b1cce4db49b25553a8fe51147d390e528e63e6c15d95a71faa22b4ace8e672aa548c66b2958911e222346ca8d991e02379c917932f1ae251147d38cbb1b92365c6e293951e8655b4a8482bb1ca6379c7808d9b1b2a3c2c9188e731d961eb49fa82ed28f606e49594c8b8a4a2db48748c8b230d5426a3b9041201d55b6a228fa71d4251fc87294731f360aec08995a71faa22b4ace94ef1cce55b48fd824512d2322c8b654179aca505c7798dc91b2e37143a290d5001a21ec62e844d20664cacac4912f272a448ca448e52a82f35c4a3f90e529d6505cad388ad05763bcc6be8d351b2a37246cb8d991b8a3e6c7ea959d1cce3f1c74d844b2a12475c7e58f3b09124494abc8fcd2902003462e903326563fd49ca8e531b1f1eec7878a8d20e93f366d78d651afa4a3c8918c6310f63f3486a8aef1b1e47caa0bd12728ee410480755799de637246cb8dc52b12223443d88f1272a383c3988e52ace75684a2290631ae235f469a90f1243240f47d38cbb269e365cb33967321ba55e45e9941729de595c7ea541799d23a846cd8d97282e596c7928f9b1f8e3f54776959d2c8e326c82184591e36536aabcd12728ee410480756739de650c47b28f82aaa73e6c7e38fd529de5a6ab47cd652d1d418e8318fe1130a5684a2295532b42449ca3b9673207a48648788d352ac2403ab39d5a12ce63df47cd8fd4aaa7554cb528d772af159ceb399583269e5684b338d771a6a43c490c903d200635dc69a8d63224e365c77992b129d6395474d96e71f8d3956a228f631caa51147b196b121ca569c45683af04160aec40794af1b923714b738fc7130254046218e7f1cfa492485e8b1f10b24d649648fda9cab4d9c7cd8fd4a0074374a228f6317a644b49b38f9b1fa952bea578e9b2dce3f1aa57d4451ec63e6c7ea93670416401477f8d9b1b2a54247e58ec92dce3f1c4c09501188639f470e90bd1e8e3cec2858e112aba3c3ca575673ab424104893900f28ed59066b19640a5633bcc410943121923e242c892b0a69f4d3cad096731afa34d48789219207a5254a228fa7224e599c6b8947f21ca384c0cf8dc91b8a339c93c900311594d3ead091272082403ca3b55758f9a07546d78d7d23e6220c63182371fbe4a247bd872f1c8e37f46f9928eace74bfcb3994eb20c63f844c295a1288a599caba967329d6560cad096671aee34d48789219207a5a949a794451ec65ac48728e55033e569c93c88ac9cab51147b196b121ca358c89394770c923e6c7f28fd51caa4d9a9a7d34f21b955d6aba9553033e569c93c954a9efb51147be8f62a5ff418c70d94951c7e55e481e56bda07a5af272acea51972) (q (ReplayFast.packedGroup 6 0x38fc7ea8d9724323a9479091211f4a526c879924b22423e948798d971fe65b1471f8fd529364864ad08ff70e324e1473591211f4a43cc7528ce71e42445c9db93b51e3e241499f8f431cd232447968ccd0d3e3ed460580732c7e4a5c9509341001a3ca46829197263e40249e68f3b027e560c56594cca67f4cfc5768f431cd23244890949b20a23edc7da924f196e3f84775963f21be399429a900d001a31747bd953b1e5234147189009225e560c8088d6712c2435c9f48f3b1daa475c78d8e369cd742c47cd524b981e5264808927903fe51f47fb8ac925d642c438c92af196e2c6c45586d10d3e082c8b091fb21d2492c7998e7d1cd63cec795913706b6468c7db8fb51dd6521c98490191d8246ba8d1c98123454e1656492eb1156333465b533f9cd23244673933f23b943ce87993852931533686b8ec1236138fe7528f2d19ce568471f936f21263d8c6528caf1f4a567434f8d751ae640446b38c0f1922573c73494cd115601cc94b92a125d64d0479493b723f6465c9308f431a0a3c6c79d93cd1e6e04fcac18acb21ae0f2c4de927f1f0a4a048008f3512c22b2c81f88931bca3cbc7fc9361097251b26cbd5a118fe3eb4974903d21ba365c79690e51d4a339c6cc8f7528fa424c7d295272022447c64895cf1cd25334455807327e24a5c95092eb26823f1c79493b7232e58fc7a18d051e7600349e69009027e435c5659582ad8b43c490c8c7f1f5a5a9481e96c521e24864974903d21ba365c8728f2d1d4a43c490c8fad18fe339c7ba947d21263e94a9390110d3e05b488f8c6f1922573c73494cd107a22ac03993f125424ad495c92eb26823f1c79493b7276a42f48fd92612c7e3d0c18a8f3b199e4f1400696c323715b1681396c51b323e6c7ea56c5ad8a3e6c7ea56c5a1ca339c7ba90931f4a549c88f8c912d8a573a6ccd0e51eea424c34f8fa49b2f3e6c7ea55839cba4d5c65ecdc11fa15686ad08cbd2b0656846e48d971b32599c8939477269e59b46be8d711a6a43c490c903d1b36067c5e9856b06a2432c6cd95a12cda35f469a90f1243240f49a795831b2a365c6cc96671aca362477a8daf1aca36546cc8fcd2b1221ec8a14fcd9f9a43ec006932f15de44526c4d0dd1b12067c8938dc520d60fd46ca8d99284541ae1fa8d7d2d1e220c7bb908525c217cc8358fc719da3a7c5e98e13093e34fc9d9947b1e9626dca094dc5a9d6384c6e250cb8f9a432c6cb8ef52286003462e9033225e431ca5f9495222e3f1a865d0dd19d2432c674819f1ae251fc872912724aa1f345e98d7128ee0fd48ef8e131bd20fd43e68bd31ae251dc7eb8d831e96403c84094491eae51ec0f39132a3bf384c7eb8d831e96403c7ad9449005244cca3d5255a9d652ec0ff88ad24aa477a865d4951df2431c4f3910b219611648198c9d1e663f7c84292d513ea52fc7e38e971a7e59a49738ef913ce418c709947aa5cf53ac709947b201e0adcb3b8fcb1f363e1c7ea8f5b2b3a37a465f8cc3274243643978e111b164b9a65eccbd28ea51dc7ac900ea5cf0f148a35133a2663bf470856bd993639b4a8d4d8399da3a7c9d993bb1b065af27ebd59d1f363f52a09c5c91c1941ae7778c0d20d5508e6f38f011aca508cb474d9bab42449ca3b9041201d3626a4a8ef9218e279c88590b9111a40cc6c48aef251227d4770cee11ec15af6170947a9b07360c24f90851f8e2c044ef8eef20f159b6ad0912728ee59b481e921921e234d4ab0900eacdb59b487892191b365af2875d26504de43ba6e2cdc91b8a3a7c67690eb276d366eb3690f124324d3c89395832b42366c6ca8d971b323bfc7628d63282653ac7eb92e721ba50ec97f819f1c265ae297fd2ff1df2431c4f39653217d50eead0912728ee41048075653911a40cc941940125124a2c4fa8df9235613ac3e59390a5cf560c7eb95a1269e358c7628eff224e36546cc8d3b1b8a438497f92e7033e445c7e3963f001a21ec99794011bf247b2973d4772082403a7ebd41329d656849a795832cda43c490c8fd7224e365cb3392e721ba594c97f8ced1d3e37246e2943b033e4edc3ed8fdb1c264d62a1dd4772082403aa09d34f2b06358c7628eff2b4236546cb8d991b8a599c1fa9413218e50ec9f75413acda43c490c934f224e560cad092ff2826067c5e98cd921ba4d9c77791171f8d4d9ea228f6326ce48cc910836f1c2651ea9b3d3671f363f529f7c88d1f1250049448df927dd48ce1fa8d631d8a48ca973ccb925cd504ead0912728ee41048075233821a26dc71e8e5b235533661fa8d631d8a3bfc6cd8d951b3234ec6e28ef519b24354006887b18ba4cbca00928b1c8637e491990832825418e08690caa69f568489394772cce4d3c8318d7d1ae232ec69a90f1243240f4b3994eb24623bcc7768efb21ba33a47f28fa717a658bca7796571fa93e9ea228fa70c9242bc7cd850b1faa5674a778c9b1cce41eca1b5231ace653acad090631ae235f469a90f1243240f4a3f94451f4e439465d9583269e449cb3392310226569c4568e13282e3f1498595a11b92365c6e296670372450486e8f43218a3e0a985d47b26164374a7796571fa93f16a0b934f20c65684a228d711afa34d48789219207a3e9cb3992311c2651fc872966729d6569c456811317a60aecac187cd224e366c6cb8fc52b4240f46b88d7d1b2e) (ReplayFast.packedGroup 6 0x156c80c8fbd2d054f3e9e787b319e63a6c6488e691cea3cb46759267116a0aec92991dd22e2465c0718995148649946948d092d49499e3d98cf31d3632447348e7519d641b4a39926728e6192479490f119e63a6c7348e7518de3cb441e88ab181601cc94b92a3268247ec9309197268e3cec08b80f105024f348148d0926c24d6488185bb03de26541cf92b92351499ea9d91dd134e265482a8e231e5234249ac926703de2a6c9a091a91e76465a9e7d2a11cca302c48385fb24b247748b8919701c6269c8f44cb79fee1c64718900d20a23f82b4dcc0f293240448498ff71faa1c6495a96e525ed4ad67fb87190da233ac95a8e310f66399c866969b268201ca95ad00d20a23f82b52d3c926a74f349a98476ad07521c2439430adcb424c7ea90512dca386a978cf2d22423e9467594671fe6329434f816d25e244847d2869f194a519c7f995a11cd232446668ff7116a302c039947325424d04b43968322423e94734869f199a01cc9a096871fe63fdc38c9051194a5684b529219256a32447348ccd18164a8445a94730e5a01cc9a086490d3e35dc8158d7721e239a4652906d196e4d6471190bd21d208cca698e931d5228d489b90af26c255443b185ab1e1e1ba434091cea56b56747ea96e51c355a0e85890dd2d0651f47e3921920225b1c4469551226e08cc71152f1981e5264808820b28fa56747fb90b11faa1c648288e1b2dca3a6c4c08c4325e214d43ad92af256a4b048b290df1c3a2f5caa086e1279d4bc687496871cfa468c40f92f124be236c0a0525fa1be459c029925f296a55042748cd70dc2170c1288d3327815b967da8fb7061a5b92b52cc7f1f5a40f4a9396831f8e388430b942aa8cf3fcca338ff32d4a3fccb628d97243238fc7ea924b25ee514ca6656a5a5225a9490c8ff726f61c648589531252644847d292a925264484a4d929126de3f547f98ff70e32568465296c11c6a5074662896720223244b57819f1592065c9759473255e22ac396953b277a4d5ab57cd671aee41b488b8fb71f6a3bacb1f841b001a21ec62e905d1ef6554489785f3226e5abc753933f1ce24c9c990931d192222d4921953b1e5208cc6b38d752b06258489588931e5e36846f283050e5e3f4c3378fd0a67f1924a39872d26ae2b2c4b093e91daa447499f85dd215e534a99fd053251e14347028e0cad5f58fc43d9551226e39c4006900908363244673906d276e5abc7a1933f2a7635346ab9151235a3ca4921864928e61cb47119357074a177480390af1fc9519ea338ff31e6e3d8c7c08ff31ec650fc7b18ff32b4259c49b78ff724323fbc7ea87192a623e8c954543fa87e3dd465294531e9a2b240cb92eb11562c6c7fb871920a23f84a588d751ae6447c81e8fef195a339c63d9531075e07fc10592c12426441c34f95410caa568a7a6ccad24f2446c7a64f81a5ee3f549b75467a5225a947f78ff726f61c648589531252644847d2946725264484a4d929126de3f547f98ff70e32486467395a1194a38d4a0e8c911f02067c564819725d651cc95788ab0e5a573c66390d326ae331479993bc9f03324490c91171f6a3e04b1f887b2aa2502a7c0d06d2082403c8035467a01a41447f0540bac4644da7d1ce691d4a32947d18d672816067c564819725d651cc9578b1b0e5a42f479d897316da44dc9ab8ec916c24f9ca00903910f6519cb1f8fd31f6a1f6c43f86751652468c7c08e7f19c245aaa05cd671cd23a946738cd3276e445ca0587db1f6e3ed485e8eeb12e62db489b94c12b053cde8908fa5293643cc79b958d1d4a339c7348c91270a424c93d93b71faa2414b57915f24a23e6c9a5903d04aa3fbaac6cc0f202238c47fb871925513cde89090f31d4a3cdc64896af19993cde0b6869f2242339c6079499202249e40ff820b28fa2b24975903d258222ac58d8fef2a82195487453bd92c2568471193bd10f658fc7da8b291e6e35dc79482332c56563279bce99234639f492353bd9ace5544a0091371ce64ef2760cecf1bca4cbab60cce7194a05b48288fe126e2507464891dd116a22ac605947325d65abc7408e852542388c6738cd31a0a34249e8826f22055abe67396aea8a732a4657945328494bde7cd8ff721615336a668f631fe650fc6078ea51fe656846568ca525ee5b040cf8ac925d61924a3992af16363fdc38c90511fc252c4a7d800d2c7e3ed433a8b29234639f465b90bcad83303c93c911700ee446c8488ebb242600349b8963f1c9a3f82a66cf631d4a3fccad08e691fee1c64a66819f25d61924a3992a91636329485e905125ee3f8465b94b0a99b3fcc7fb87191ec63a946739117276e4ed478f92a91e8656846698ea51cd2502c7f98ff70e32329485e90511f6e3ed479d8fe12c7e52c4006887b201253ecaa89137027e4cfc6a694cc996f359c6ba8f3b0e5a41b48038fe5196e44dc764835b16c255449f493e527ce21ec98e932720725b048e58de71dbe42ac6f74cb79ace3cec09f837926ae42bc5658961105e57e2a66cd57236746cc56c91aca67f58fc62e912f1ace21ec7758e371daa50044b08e6aa55340348288fe0a87f40347f08ff7287d37fe77585271bfe14fc8ec540b98e60aec29a875b120e51cc7118d031a0a502c7328cdd255139ae9ab8e130e594ae679692b525724f14799864122fa4152925cff32d8a)))) (q (q (ReplayFast.packedGroup 6 0x3232732ce652b2a384c82c55f9abb638946a495f8ab6b3bf4ada91109ccb39947099058aa5b371c6e1952cac9f593c9e482ac9a6b3c7c9e84e659cca545cab08f591a6a43c490c827d0e3241447f09041033e0fd4b258e251ec6352475b8ca7194a32a48068ce729e24edc9e88e9f03fe395c8b19114a8c35584aaf9460a9175584a3050f5a91643d2b54d6a921e94836ab0920ca93b5104a4e5459a14251627f8cff121e9586eab0961aaa535584a944ffbaac21ffc7fd950726ad3fe6ab08ff8aa2f403ca8b5295a1424a52912d56124494b6eab092daa21b44347f34defaac237ba91cd561247148f6ab0923ca477558491d52e1aac24b828fdd561251d489eab09226a077428481d5125aac24492943d561250d40aeab0902aa6d742849b54fe59fca545a97ad5611a693966ab08e58a79338946a48ca7195a5092b27ce251a9232a46579424aa373264a8d5163855a3594b5e8e44a9e3384caa14eb79fc238946a49425195a32bc87a819f1b8e370c6738eb71b8e4d2c7ed8e1326b1323674f8ced276d4f4e75387b927a632348c355f985c20dbca124f6daa2e403caae8e10ab7f56fcaecd5db1c4a35240548131284939967328e1320b14966aed8e251a922d9c53694249ccb565470995172bb638947b18d491b6a36c4732937125263a9492c8d652bb249647128d491cca4dc494995db1ae252c40548b672a42559c72b55d9a8be403465c813114da548472b89612bb257b47b695f9064e3cec8078f8b20823f0c15d94f1217a458c9d35595a21a38947b18f511a92386c7f395952c9e517aab3d5171aca1f340ea91f3201e08dcaf58f7b1c8d4966a8b8e251a9239949b892931c8a49646b894b1194e32a4ab39041201d4966a8b8e451c4a3524732937125263d8c8068cad195e559c820900e9ccb545c7f095f1201d5586a8b9561201d40be62f902eaceb4d647ed4e4f99223a84b754f398f424dd2b0ec0df2c39469e77d8f0d234d327e7508e34991f3aa45768c8ead3b0c049d44e239d620e9423693fca0733414684903899b7339c8c9524793161d8c861503999ce3a02641ce6924853a0673a819f276e4f447438e8104de4ff46419264a75749f49d5530d8e46260c8d68f6b229d4c2677c9396aab739c4007955aa90f569c7f7555b9d6629e4aad4ee9a3e6352c71e51a5a0ea375c8cd534b90fe067c67387db276e3a1c7428d77a7fa3384921562784264b22a4dc8d323e149860dc95baa56b234c9ce538d9dee20bc7074fa5a2423e9263ccf6325ee3f549b75461a056401439651279aca358c9ae947da5d240f4a3e50079de6500443d90aa9fb743d483695a11b863f6aa8bd0f52a2e5684803906ca1433104a20c9851fc2510488690a0a1eb43d48789219224e547ea30951eab6356c4ad04c7798ee31cc6078c79271954067029148a5e3519c7f991211f4a4bc4a8092b52a024bc4a338ff321263f5497b8ff322423e9493090932242526cb138f231972359c6b98d771b5e3fcc7fb87191faa324473492511f3641449a5903d1c3648647f78ecd1de6114489b8ec916c255448e893e710f646948558e0f1dd237c491d5627a242526c8498fd51972359c7f98ff70e32324473492511f363ed49a5903d24323fbc22891371d922d84b135261a4c23fcc7fb871921263f546488e692b4241b47cd90511f6a3edc81e8fe11c363bac186948724323fbc80693091f1244bc98690391c6250cca888d4d1c6e476476b8ed51bae491c3d98cdb192231bc675906d1e5221fc22891371c465a748b888bb13fe12548748c9f26b2560c79c94731c9e59d2923d24328e64d6295acc0f2932404495a90931fee3f5438c92f721263f5482893091c354a8663f8fad2d95498674d8ff70e32424c7ea8c911cd239d46758f9b20a240f47f08fef201a38c467987b319b6465c5b6897324c24a849238e65181611dc92c91dd2792265469492f4a4c339a474d87b319b6465c5b6926123f633cc6488ceb1da222ac6058073268e4a8a957cd29270d388e45a94731c453b466488e691da1589eb13963eaa034bc48908fa519d6519c7f98ca50d3e05b4a8092f122423e94a338ff32b4239a46488ccd116a302ca3992a1255e44847d28e690d3e333403993411922302c9508ff3116a51cc3248ca519d6568495e8e692d0e4a8439691211fe656846bb901120564b048b28ef31d9a359c6bb8daf1cea41b47408ea91c4634249ac910319aa401c7f290af1642528c7c4913f18ba54ba8b2d16506021d4c6bb8f291cd2568483691fb217a498478d8f3b2d36409c87893611c4608cc9ac91370a6e3b245b08dfea2cb3f1c81e8fef10fe388a960ce6925423fccad09317207a3fbc43f8e22a57b51f481e8fef10fe388a957d0dd1fde21fc7115501981e5264808820b28fa56747fb90b1207a3f5438c8fef20a2386c98489811886540429a875b255e4af4960916521be2b6c3048d312d224f02a80d68721d239f4a80881f21be459c32a9540a6133bcc7da8fb7061a521c9848f891d7d5a6ead0887f1c454bc68908fa528ce3fcc978969b25e2519c7f990931faa4bdc7f98ff70e32424c8908fa5192239a47968ceb2b425b947f98ff70e32424c6b39121202235dc6d790511c363b3477990491f12317486a90ab0c9a44fab72d6e51d3632dc97487b320a2486470d93cf1de6) (q (ReplayFast.packedGroup 6 0x3d6497a90f1243209f438c90b52be23f84b168e572b2a56c4a9c96112b0e41040cf8cef2a56592c7a88fd5276e3a9c74c8fb50e8a3bd4708955d0fea34d462e93a29a6b3bbc69a51018be647148df85c90b0648eaabfcc5d1c863fd4abf91c2aa573f7485a96111ae238946a4952b2b6254e464a830922023f84a588e1528e622d485996389c2b576c85a96111ae2352471291011fc252c465f952b2b2a56c4a9c8cef1fba325470a8fdd2a56565485a95b12a7258446b88d491c4a44047f094b12a8640ec32490f52a42509c97a90f1243209f438c962d1cae561c6778309192a42bc87f8073216542be7f295431dea3d447ea96211e0e42bc7da8fb722860f146654e15ac9e385433d92c3248940ee6778309192a22d40cf903b2c714406a959595216a56c4a9c8cef1fba0c2464a8f2d2c224404ab98fa11fca564c74295772a86546c45a819f27a20ab4644915eaa5754ac828959120b251cc0cf88b51fba42d4b088d711c4a4eb4ac3910d2a5a396485a905928e64eb4ac3910d2a5a067caa792949cb354e464a830919de457c9db93d11d4a3224b1c936aaa574164a39819f116a3f7485a96111ae2576c7a88e251a923f8470d9371296254b49098cc12c7254e41848cef2077457c64493d0ab0f58446b895db1c4a35249b894b12426561c94953ada0b251cc45a8fdd216a58446b895db1c4a35249d6903b2a564164a39819f1e5a3f7485a96111cb213546e38d3d1b86339ca969193191a3934a7984131dde43540068c5d263e390c8769677226e3f448178fd2a75b44349d6562dac2235c4aed8e251a924dc4a5892130a0a54e29d6d3712962484c660953906124f4e85996bd2c9d40ee82c94730226067c8028fdd216a58446b88e5909aa43d4292910d2a5a3234a7981d51dea435443d8f71207654b4292905928e6044c0cf90051cb213549e993ad2c5940eeb1c903b2a7233bc9d696212c5958e6aed8cbf2a3658e29e4c3c51c1a36348a34fdd9c4a352485a96111ae2396426a8ff32bb63d446d98db51fba42d49e48e1320b13f7670d910d2b2a4dc4a5890f520b2484c8288cc12a5651cc80295390e3222d467587b30a0a09f494994f324324d74af58fdd03b2414c7f790672bf6577c82a50538be63bd456589b720a6504ab1ccca719520ab29e4d3c92c2235c4aed8e251a9256c4b2595392c724f24a78964aac73384cb1c8fe52b62339c6a38dc71a7a370cabb95731f42067cb54935921224d2c7ed56399fc252c4b1c85051cad58e6ad895391c8a58446b895db1c4a35249b89427296243d466087b32a424a4cb1c89fd292257ec45a90412cb958e68a18f7b158e003489a931d20ba39146da8db1207e160c91d850d0b9258e470694911e76101c1c895fb224a01cc1669345230d4f26b088d712bb638946a48db31b624f2470990591fca56c4a9c8e651c26416487a8fe12be2545a732d521159639947a195711ae2576c7128d490a0a52c47f095f12a2d55c672b957120b257c4a8b55719fc24dc4a5887b3252626dcab84e659ae2576c7128d491cca2b2c6b895db1c4a352489e819f2aee3f849b894b10f664a4c4db8ef52286414c7bd907d158e59fa89ec1d519ce3d447ea8e251a92464c89e81d51ae23894ae58e4d22763bacb1f936b18ba26dc69a513d9fc24dc4a1392f5227643c494992191dea450c13e8c5d0e3244bc721913c9ccb395c28294b11fc255dc0cf8c8caae355c48a14ccb98ba34d68978e431a6943d6b088d712bb638946a493712962484c87a4d3593be34d287ac8d72a71504ea09923a9a6b34d48e153c99c8a384c82c513d936e339c8c98fb513be43dc69aced51a6a38da85ad0b51c26416285ad0b5227a56549e48e931d0a3a9c74c8ea51c26395c6e390f52a86592c08685cb19963fc287ace571e663d447ea8e251a92371ca8b8f6d20823d64af88e111c1e044c97a8fe110f6317487893711ee2390c90c9293222209f4a9487191f6a43d4b258e6507b2211c7f894910d4e461c8c18adb08a2593a732ce651c8943d62e587f5228e51744ef945ea79344f485a95951cae4f24aca94f121ea067c67393b6a1eb4104a8b53c9ac9604342fc8e451c26339c7128d491b8e370c7f893c91e86545c82095f1033e3f849da90f526e257640ff8f6d1c224a4cb2787f5208e56d4a944ccb9c4a35246d98dc71b62370c7a195172be23f8487a93712bb23db47088ef72526383c3fa8ccb00194f2667393b7033e4104a8b4e6599ce371c6e1819f2a365aa4b2750b5a16a57e4732913d021a4f22732ce132a4142d67f090b51c26416285ad5f12a2d49667128d4926e249649495101ac96564c7f29543220255da89ed13d216a39947128d492a2e384caf88fe126e257e492c92932a424f24b28855b1eee3ada89ece1320b1388e6878e229a87351c6a182371c7a47c46b187cd244d42d6a8b8e1320823d6482c8e572be23f846a493712b2a067c7328e251d6e08dc86790b5227a53ac94994f12a9d44f67bd8ef51f0644f487d945f1bde358c7628df527c93ade71e91f11ac63ada85ad0b51ac639946d98d471b8e350c6d88dc31106004c11b92db20324c447bd81d522a242a48b18e46a16b39946d98dc71b62370c71e90b50026406498891510bc647aa8b1c80d23d53ade3e6945ea793545c709904120b2067caca964b2a86) (ReplayFast.packedGroup 6 0x39147a88fd5061a3ed4a7a8f871c26416499593c91cae545c7ac92f521e2486413e87191ea23f54aca830d1f6a127c674904117a653d42438f1f2b0e56c44f3880f03ce34ac7088e1d078a3c6c96e8b01228d3e1e7ab8de91eb63e1c0148fcb1c224444b229676997f576caf88fe11a9238946b894b11986330465f8fdd1b66545c7ac8e1320b24bd4ac395b12b2a279cb288da92c963be482083510ad639146e390c7221611648198d9f1fbe4b544fa96772a523e1c86c8f5b1c2237a41e293a12626451aafcd45f1dfe385476291ef22165464631875723d95486aca95872b62279c6d98ef92a2e3d64709905925ea43c490c827d0e32410422d95f11fc23f747a88fd52a4257e48328e5728be50ac9e48fb5001a31747bd90332652390c6a195c122b63d0c8108da313e63844a9491471d3a3acc53c83ed2316248489251ed86d247b494453139b161cba995d5db2be23f846a48e251ae252c46608fdd1b66545c7ac8e1320b24bd4ac395b12b2a279cb288da92c963be4820856b1c8a371c6e1800d18ba1134819932b1c864c4c7fa90c72b8259dc18684871ca654a496e9613078a3e1c1f691ab1eb63b9c6f48e2920e956c66d99517208222d470990592b62391473b95389b67384c82c95b12be23f84a8b90411c4a35246d98dc71b6a5844aca95871df257c47f08e132a2e41647ee8db31b8e36d46e189e701863adc15b84e32a4257e48328e5728be4f240ea800d10f65ad4819913526563dc49418dab218e570453b8e53222655748888ba71b1a452c8fd9095280d3ade06195952b0e279caf88fe11b6636d46a18eb7203e220c8638f7f28595846b0890b521ea54e46b8874b001a3fc4a58913502e647fc7998c1b27a6592aac3d5f11fc2384c82c95172b2a36cc6e38db52b0e56fc92c8ff11cae57acaeb800d219e44d4a4895f11fc2545c8208e251a924dc49498e451c264164aca92591cae3bcc6e395bf1fe257acaeb800d2066593c6e38e132be23f84adf8ff11c4a35249b892932b0e545c7ac905925ea43c490c827d0e32410472295951ea23f5478f830d1f6a48048389533021a592cad395dcaa67545c7ac8e1320b24bd4900907121e2486413e87191ea23f54aca830d1f6a1a9478f8dc72be23f84adf8ff124b2395caf595d7001a433c7bd8e251a924dc49499587208239146a191f310423274b2595332bb9593eb23964b2b4e593c9ca8f430226099456d916d04264d647ed5491a9220adc061948f23fe38540b9945eabbb593c22595dca4031a9453b95952a2e384c6e395f11fc256fc7f8905924b2395caf595d7001a44d4ac38db31b6a0adc90055ddaa2e41045d095dca7a7576c66088b527a6391299bcc5d1fea466a7d4cea303ce3ea2920ca8d0fce4902a88ceed2a2139167ee8e451c2641627eecfdd1c4a352470995172be241647ac8fe125ea3dd4878921904fa4cdc85b8e571a7a56fc7e196df28bd34f67099059216e395c99b8d492be23f849b8951720820d447ac92f51a7a3f746b295951c4a371c6da8db11fe257acaeb800d10f6433c98e8e3d1f16279c4108f5b2526592c8e88fdd1a7a384c82c90b72ace395a8e8d45f12c24744b1e94012a5239cc2a99600a16f4cdcaf88fe11c2634f47ee8d652b2a371c6e192592bf23be44f38ff1216e5aec88095f51106004ca2f93111ca6004c7218f77078a3834176951ca66f545c7ac8e1320b24bd4878921904fa38946a48f752be23f8469e8fdd1aca56546e38db51b62370c99b95f11fc2384ca8b8d3d2b2a3f746e38db51b6244acaf88fe11c2641647ee95bf20ca3f0ca2f512b9fe2559caf5945f2bae44ac98e800ca66f42c492c95f91df2279c7f890b72d7642e46a196512202318c00990cf0d4a407c99b945f1c861bfc7c6910e9a7b3f74aca8d3d07b2384caf890592a423f84afc95bf1cae3f0c870945e9fbb3f747f095f19c26545c82c95f09fbb371c87a8fdd2c5a56d4ac396112286003462e844d1ef64174819932b1c863d545639053261259ac7099058acd7561cb0891431ef611347aa81d5158e59ac6a4905d20a64dc490995392c96524478395db1ae2352471294b1198222d4afd4f07a082545aadace571c2641627eece131fe1443e9848e5306f647ea7aac62b0a1a448aa8ec37b22454f26aca8ef303aa4352b28c10d2ca23dac75b4fc39f865652832cd712c22565469e95bf2bf2438472b55edabda4fda880c9612b2a35c4b088e151d8a50044f38c632d7538362f995951df2383488085c91b1a1284577923b20ca470a984d5951b8e370c98493c91ca53f0e4f39006a9ff3594a7f500783aa35943e696b4a3a33854aca8b611d92474480385b52a3a3f0ab6fcd712c223bfcaca95bf2bf23be44f38ec521625b7c7aa95d7221e4352adfce251a9256faa95cea327654086aca8efb1502208481093970fea40cc92c800d1cae5574aeb50b5ac2258b4ac391431cad59d65f493089c2b35c46b196109cef32546db9490a16f5654b1692591aca57044f390b6a8f339dca3c5595aa2e384c82c95951b8e3854b3a8e151e86384c82c8f5925ea43c490c827d0e3242d4af88fe12c5a395c87a95212bd6561ca95964b136e3bd4aca95b12a725844820819f19de3f747a88fd52b6a54a4823964f1e0e3ed44ef87452afe4e8ab3ace11074a59d270ace1320b2))) (q (ReplayFast.packedGroup 6 0x41040cf960ca2173fdc9b787191faa5836828960cac8b41040cf8ce71d4e4ed2888d04117a633a47508b6724a6348c9dd4fcb9cd203c40548c9724a53876778815723393e1e6bd8d791d75357e6af8d5b25113d4631c93a6a51f3bcca18940d890e4ea2912cd371a724892b3dcec91d8e38d2788cf110b06501a637cc6f26de3d8caa24d618ec6358480254c9a0a241040cf8fd51c36336c7da4d7fa0822f4c6bf56239a7234dca2e91472b3a18346aa8e1b250e22349cc518d9d2e09848c64e419ace258472050f19a76303c9b78d712126518c64888b520561354878935719d633349038cc72522588c86e903d2b364c5ab11cec51fe6303c6488fef06124d74b1194c8ab373bd47628d731dfe3b343a98ae92b3659ec446845920665034006928b1c1e43ec6f8928ea99325846b38ff31fee34eca0093e5039e532490c9137052e522c77c8ef521624c5a878cd3b181e35c48498c91116a434aa64d0dd207a59bc98b5041a082545a94ecddd23394dce0489372a5374a6c94e94c89ecb3bcca7e8f6529f14c361d1930c9caf003470755198e463b244c19518a39f466c6fd91cea993003c73894c8a793160c7124fdba6762b1a8becfeb000d44964418013210a390ca69532b91a6260c6b191ee997f3beca7c4cc19dee53f2a87d2811ee2543a6e3d1d51a56462a6a4cec528f93c4e7898a67280d56868199432a24f370c89356ad9b865ab2978cdc325e1514e6e19452a8fb370ca3e5583ab065682735ce6b2b4131e66e18c78a5ef370c97b54679b86519ab46cdc32d1959c66e196709a5f370c69750ad9b8642b2844cdc321114ba66e192e8acaf370cb2b550d9b865432a7dcdc329f5397672e95a0a62b370c98a5357a6ae56827fbcdc31fed48d66e19234a14b370c852528d9b864a32998cdc32661372e6e18dcaa43f370c90f4fd39fa6568275dcdc31d754a166e19284a07b370c81e50dd9b864372712cde7280d576e84c8a87211d39167cd8fd51f8141c6a01928aac970b74b2050239ec63e944c18f632522408c7d24e419d8a3904acd54d595d25352a6dceef29b536a66b29138aa13359428f83d92a12220c63182371f3a4b3c7bf8f851db22ab46d68f2f0c9a213c0b992dd1aae47f2b28c7232d1d47e66f19374a4834904861914d233a17247738f0f1ec247e2a6dc41b082618346b288d329b653fa97acd652b5d534e2098c751daa5a2a82cd4d320b1536ea1e88831daa536a82cce9f276d36ce1769630adb71834b6d51edab4232ec28282e129de3e949ab860d27853856a728f7c9f633b3c7d84f399bca3c3479c4fb190f63ec46b6cd691ada4a2aa2fc2c31e0957e66e1950d10f6450a9b9cde51e2a4dcaa90c5052b9156c667494d3297154de6bd95371c41561e1b79548991b534c64656098c1a4232ab2c99526864992aa6ce6d05c2553265ecf591979542ea8595a09eb356847ac950aa7d3359c4b0956527d1364e4fc93a69b2338d49499010a38b329c65695c8a6b34d648e28d911b2658248f853598dfe22bc8678d449ebb370c97b4d459b865434391939ca90b5214ad0549d9b863fdaaaccfa52ab2527469d8d452a6e3d726b0cfd11eb240aaa0ad51729423d6481554459af235cc7f1cfe32ab141367678883046e4b847808f1120995726a1290111c624034a72cd7b1af24d52b65cc0f284a5b2c80894e49b933724709548b9b863b14a7d969f28b9534e0cf90412a2d347e7438d1f2765551660796cb20223df2b65cd7b1af25b2aa85d5612a16401268bd0d31f495186a308d159a2a345caa24cf599de0e9475393b6ac1f1c8cb074cf799ee33d48c8506da0da534c708944d291539be4958e6f20c1446e88b8fb4ac9b3244b2654b78b4652daa1ec8d32879532668a94c8a2630c0489853c391a64f0ab21cf412c854d0e4ff8a2f26853e7616e8f9ca97b3244a5e4f799d62084c7bc50a399d2428aae0cef92b8159e688d9678996b32d4a2295c8a7db39e49f64ca199425052a01cd6d28054e3e6b0938e9e5f35847974e13a0da384c9ac5005a0da40149ac54a19c261cb2ab0d0050e59422e63b908aa0cf33ac83355e999d257a2ab4cce72ad15a9e24b96a6ab5b3b14ad655199ac65462b20c3d92c81408e7629022a9cf359ca73528faac24a3ab45ceef2d1556be2d195aeacdf5584b3750d399d6434a879cca921e5393e3938e4e9c9739bc72556b787ea5ada6dbcc951b6d589664a9624aac71414ab154ab99da52aaa7acce929e955ee648957aa97733b4a5d4f7d9efa5282a4cd121293140468909010abe3235c9294fff9ffe4702aacd5591ec53fe66b58d6d1c6d32f68158cbd1ff13f76815872d1eb64012acad5952b3a414470d5595994a414470d9092a0db41b4ad0d5a11b87370caca8ecd1fba57c47f095872b625484afc87cd0d4a107ca2f90c71dfe3854762888d23da5002afcd5952b0e56c44f395f11fc23f747668dc32bf23f746d995171eb2384c82c92f52b0e56c4aca89e72be23f84b288da92c9641c4820894521023914aed8e251a92371c6b894b119e6330465f932b1e7e1b5c2e491251eae0b340c4917d07c62654a3c93591fb54cae7ee8e1320b24cac9e48e5719d2576caf88fe11a9238946b894b1198236cca8b8f5925ea561cad8959513ce59446d4964b1df243c490c827d0e3241042b58bd32102) (q (ReplayFast.packedGroup 6 0x41046488bb31cda57c2a9ccd671d9254e2a43d041290e4d727b9ce711ee55476b5e90409c1b42047bbd0f51ead51867cd87191de63bb485894611f6957d667995849fc737247f151019b9235d46b99284a23b262c88e538b9b9235a49c58d7525095806785919cac7b37248208f7526f655ec7d255679aca260c1ec914ea3a3116c8204db1969a4102b6fc79520813f0e1a890409a7b251482050b78ad641028b6c113208157765e99040aa67203c8205201833e4102b27c2bb2081524645a9040a4b335a46b591c0a5c717e497155bf878a470a704cdc926de38547b18ee91f494b8e6b2960eabdf13fc6b38e0f2bda57bc43d55ed9bce359c27f95eca14b3724a7d800d2c7d38566e48e14aabb3bccaae8dc9214a3bcc4469033001a4b8c70491faa14b528c6188b212149557622c94a316421134802955d1c1d3826819800d0e62383a971c7bb29f950b6819800d111a3c2ca16830120e15a866e48f87001a3e0a7cbcdc91df62a047cb93971aba4a144464db3a8525392b4ccd2927114d0e6798ceb116a45c48ee9253132a49949a196989c73372434f87b31f814636678918caccb39c46489664aba357447d254e7836a359c762921129ce258471c96a6a3ff106c8984ddb9dea383aa90cd6727cd4d566e493549d5f37247518cf11d5e3324a9052419d7635a48d54ebb9b92433c75d92a79ab635748f753d39f6a4bdca30c5051afd4c3e6e48e75208222d4ace936f19e6325c7b18fa51c5e33ac932899523b942366e48de3266133de7fb87192c1931c66e495f920822d3428f9143001a433c84c8c5d1c864424a4d8a871e663cec78c8c0f18e631c479f8cbb1e3a3c9c7fd8cf71b9257e48a18c5d1c86442483687f52132147c00690cf29362a1c469900723de36ac306908d1fea4c3c994905d089a3bd47a595ad28c234545d3915aa8c33d2c0ea902b0a3e518267bd19919ee4f4c95384bea8c33f44a3082070d7e376c92053d3a332330c8c84f319ff63d2c61695ad1fb941be90c8ff3226e52a49ae8eb31cdd42b66e48ef3215a48be0068e0e9b0b55849ab4d8789aa3fcc97b514b883e1d5c96c4ff19e023c347678dc11df6469c6188faf111a11648198f892506501c7f892d71116466c8ce8753011625dc9d590570bba051c30b914b1b0e3614917928b083e0fc496c4ff187f2389284ad01b193241042b58c1124ba34b468794a11fa637047094d2d9a5a1422a63d04117a642047088fa91ead49767a58eab08da4974a638cbd09a9531ea72860d278619ec0078c9920823fcca638e3b1fde4424ad79035207a073c6d593171e264254ab4525da9424d5a696c6f111b955166e4936f1ec6551464c90411a5a49745428fc11cda1dec929525d9b9234b46bf936f1ec6551464c904119d22f4c9dc965b2762348c9488e931d0a3a7c929959d1f82404406f88d31d8a35c49958e7700263d7c7218f6118ea3c6c5f08fb524ba1c6404f8ff71ffa3fca696cd2d1b923fc46bf936f1ec6551473a8c9920823aac6748c7728c62f4c652954d1cda56e4849925320de37249b78f6329ca3cf479894631d263a8c74f8ea127a64a42837d3bb1c3249d4837927128220bc49348e271d6233f2696cdc920822f4c6748fc1150a4ec4749959d26de4c4c9488f632022234c76294631a5a3c6c7b089f5219e4caa696d04117a633a454293b11d46037c6969548a7a7234c30685a327a6234c30691fea7a74e748f78d9f1b564f4c4fa81cf081e40cc990932d266a57047af8db309aa3fcc7fb87191f6a106c20991d918fa1cbc7018de1274136ce7fd906d1b663f729e9c8d30c1a168c8848f611daa3b1c9e9860d0836104ca6996a1063e4b8c8979321187a48ac3978a871c12265c9cf53d39f8e40f490c913709aa3fec1e2906ca3ff004c8928e431f123d84ae08ec71ebe402c7da8fe59fee1c627f8cdc926de3d8c8208ce928c62f4c7f88dc926de3d8caa28c9920823294aa68e6d2126494c79e8fe49fe356747e0901126262a14aa480df25224ec476288d31d263a8c6968f1b1ec227d4867932a9a5b34b492e906f06ce0bc471350f59bd23d6a7f2cdc91ec653942d18ce920822f4ca8b90811eb637a4a508f5726ae05347d493b92cb638447a592911e160f1430688d32212073c5808feb280e376c6e692349a2b34547f25461a8c23f92827d04f1fc9512ea258fe4a89b51347f24e499c923f929cdd39b0e5d42d61709458ab5702a4ad5542d8e624ea27caceeb2d393abe7518cf1277555ae3bd8eaf2ad5364e6c985c91f29394e6608ef718ba3fd48e74d3ba08222d46078d3b26de424c7b18e5325214ade766922ea17317e485c5013a08215ac64c8c710a1223743789013256e066c8f350959a1e3d6ca854d8da08232646419047207244dc65e84d49d6f3fec70b5611836a31d26dac98323dd52e667594b8aa732d849f2535598fe3eb4b3893549cef4d2497790332449332666493ba9c533bf40c1919a999333249d95075a20e3882729cccd1f49368e27f8e24a3971ba48cd4f6fa3363dbc8e555d19922259cae84e15a6de3d8c8088e14ab530c04ad450219d8a234c8d54ddb9bb6376496c4d439b9a3ec2832cc95061242caac7c81b0602563cb1f4d5391a63b146b18e0f001a31748678e431aa647ba989d04117a644b2a94d041033e339c9da560d9faa) (ReplayFast.packedGroup 6 0x490cab4934d24ba4e0a813d02726be497484a850920aa343c15b95829a933f04ace912d26f6412e469932b1d8a412c00953a1a94240aa875d2c310ae467a683d0412402341c68190ea994341040ae8ce91cea3aac7228c9724ca39b40a68d2124e632849348d0726993946aee9041221e40f49aa8e7521ba3aac6c2951f19d2428c7e38f8d1c3e05340ae8e451cda325caa682e124ca494c9dd8d291ca249cc9c08ca11a0e49a27c6cdc91d423a7c9bd931729ba39da70fd5dd1c3d437690090dd1b0a4d5481e8f8d28524c5c9d0903d1f1a36149aa9429262e352462e912f001a4cb49908f7b03aa526c4c1841b09623bac8ec922d1c0a38dc6cf81070e5e58fc63e4e379b924104887935508363e342588eeb03aa40f46c29429262e352462e912f1c6e3b5465d943d26f63e6c7ea8fc12652480481e8c7f1dd6445c7e34c7f9b9248048208c7f1f5a3dd4a938e2113063174897844d254240f464b8e6d1972329c6798f2719a63d049558dc9001a433c7ba8c7f1f5a549c71088d3256a576c97452aba6f63a94641903928fa075488b91b72a523f1c78f8315019e12c4a8592c324de4aac8ec92dd21020bc4a088f471c0a3cfc7ab926922ba344c0628f4b07014ca673d80a91cd54e8688b8fc6ad6b234cb5a52d5a5aa587c8c793a0ac7f377c59593a09f1b48046e4949b1f1a36bc6c29355130640f4a3e8d632dba4c5cb1f800d10f63174226905d219e4c849939135265244bc99591ef271e4dec2e58d4f1a9a35447529117236e3f1c7a18eeb0602476471b8ed31dae3b54a008df91c0a2e2c7019113251a1cbc8ad8da102564eaa6fccdc9264e4e3c9699329226a4b846fc836901464cbc8ad93ab109e444c91a8527229158fe90096dd262e58fc88b8fc6a93748046e48d85221e4d544c1903d293651f46b196dd23e64c5c11b8f7b2c7e445c7e3549ba08248046e489832852075498b8d49001a21ec62e90cf264244bca4d8ee9273a4dec6cf8dab193a353c6a68ea5222e1cbc64191b71f8e3ca47a18eeb23b238dc6ee8ed726f24a326a4d2011a913e366e492011b0a4d544c1903d1aca3e349008dc91b0a35948879355130640f4b22920128524c5c6a4920120823724a14931703aa32ec42383d91306003443d8c5d089a433c89792d329fe234c6a78d4d222e4dec96e8fc71d4a3bac8ec8e37236e381476b8f43273e4b84293908d251a4dd47cd8f291faa320c64b8fc0ac8b51f4b6e93172c8a003443d8c5d20ba433c897932b23de4dec6a78d4d1d4a445c8db8fc71e863bac18091d91c6e3b5c76a940111b213fc3da91fb26f22e2c91a5645a40240f46c293552dba4c5cb1f91171f8d3e367c692011aca260cb6e931723e608dc7bd963f222e3f1a7c6d47d285247cc98b8237222e3decb1f8fc69a9358fc88b8fc69b0b40f46c28d49262d36166e494912402410488796711f4a33ac6c28c91207a4d547c6911723ba3f1c48289951dde4ed4b2293d129763a0c7428f431a024374672924306023db4794969d001a3174897968b29423b5c9bc8fd29a9337246c2903d26aa3e346a48fc71afe4374844959b28f939166e48a851c89500eaee93b127723a8c6ac935708461aa4a254d499b924d547c69349206627d457494dd1a9231d26c2cdc92ce240f49aa8f8d1b0a43746d78ef528064804a488dc92082443cb388fa51f1a4d5481e8ceb1b0a437488b8fc70836206c898963f001a0c0462e912f2d1633d46488f9b1faa364c76b8ef52b1e39d4b188f4326a648046e490411f1a443cb389355207a3e946758d8521ba3bd488b8fc72b1e32447cd8fd51b26106c40d91312c7e003443d830126423174721912f2d163b5463a8d4b19ea58c47a196111dae417422693f7208233ac64896311e8647e46728f432a2e52849ab8fd3052e57ac9f493aaa3f347e4ab48cbd2a16560c7448ead09aa0a5caf592431eb63fcc71d95ed04aa4d7a9fbd47d2bea567484c8e6d1c0a490c9708f2927ee47e46729379213d4fde8208c912ad2542cac18ce52bd600e49fb5353998e457c7e08905132a33cc736964524ca490c6728f2926f23f4c72e83c51ab1500e98b8ecd26922ba4844888d20663e24a15947d001a500c76290fb1c1e4a2c6f8923ca13f52847e94cf59b92480467f8cf52662262c7089516a3f341046e48e831d0a3354921872f1e52380c6ee92e123f24a32b18d201236e3a9ca859583078a38426c9d4911b92434c46b8fc09b0b37247d285050b123f047cd8fd49f1b4d5481e8f9b1faa34ec6e4904129225774887903d26f659c47d28f9b1faa38e49b7963d1e5239a49aa8f8d262e1d4c6488d710a3e38c4ab29253261e33ac79e8ce51a1245c48ee8f33162e596c86e81d52c9a36148d38e5d271a20bc43d8d932c6247ea6c2ce111ab2361484f8fd2ac9b593c8208ceb1db639a46488e751d5259348cb837926a64d0a84fcef3213e003443d844d20ba40cc9ca94331b9e353496e85c9194647ea887cf7525413e3690094911b9259c481e8fa526f63244677927b1f363f5471c890523b93dd66e4903d1ee95596a4890411cda325c9218e7519e6235c9298ceb22e255948ee512b9ab24d5a8d6c10d0e4646b26acce112ac13ace7e1907f20c23acca25516fa2da19ec8b74cb19b9232ac65894249f733ee46ac9150991f593c7348c8eabe3))))) (q (q (q (ReplayFast.packedGroup 6 0x59c48208dc91d8e31bc9b78f632932518c5a6835120de13547fd935d1ff62d3493b8bb31fba46447a595aca6bb4d7480583bf1e6246427e1d6711f8641ba85bd0b71a5936366c692189f973f2c8204cc9abba3322a5cd20129713b8ea488ee2aa575774a955137a43244dc09f8a071d6d44de89b84d51ffa30a47fd548b9b92522a8e8cdc918dd3e1e6e48f86a0cb524483253b7a4024edaad5d5ab208156dea4895b6a36f48048db4dc7a3a2371aacacdc92b2953d6aee94f4a88b3724a224d35a40234d26a2cdc91a894d666e49358abf33724afc55f3abd657ca88dd2012235385e70b92189cdf3f0c73751a39b92522a8e2cdc92389347eaee8d1e9a2f524468b55c99b9257227e0cdc91f815b2e6e496ca9f5357747d45587abba561aaa6d54d208151e6a3c90409907320c820555b9f86556a9a5d34b20814b2696490409c47388c820502fa05e41027bccf792081449e6e49126ad7b5af482056ad9b925ab26e1d5dd24c150266e48dc328114bc66e492f0aa6754cc8d15039a0724102a98cdc92a61587669e961cac4f589c8204cd1abba524466852eda5da4102727ce4f20814dee6e4937a99b7480466d568d9b925a32833d2192922419a851d5dd2145405e6e490169c97392c82053d5a4024f5293dd20124f5445e9009116a37748048dd56cfac9e5b3a717cdc91c5d34be6e48d2e9fdb3fb4b38551baa36410297ed5dd25f9481ea489206999b52446665377a9224ddaafdd4912bf536dea488db6aa774864a48953a9cf739ec82054979b92525aabdd57b2081434686890409db73b6c82054259b925092b12d4912c494886aee9220abd357a482056ebadd6410293cd20124f138ae9009116acb75774b2d50b3a92242ca8f2d1e52081588690096209d073a0c8205547a16e551aab4d56920815696ad29040ab4f569c820550d9b925432b24d5dd2c91540ea819040aa935774aa45525a92254926a4d2772081558eab19040ab7356e482054fb9b9253eaad1d64f2b4556eeaee95baaadf55bc82054bba40252ea9fcd201222d4c566e49314a487490c8205047a08e4102a46d48d20814ff69fe9040a1b33f0c86c5253a4a641029d0d137243152aea5590409c33577470c545ba6ba59c2849cdc9212531de63b945aa46b372491a528d9b924a32998cdc92661372e6e48dcaa43f372490f5055a0aa48628f8cfef2ce14a166e49284a01b3724806523d9b924dba9b8cdc926e15b7e6e494b0a8733724a1c5437ac9e50da85ed64f217949a69349040a4cb499482054a9a95259c2a56d671295a4102869d49121a5331ea488cc6a183480486050efa40243ba83fcfc320fd482eb6f920aa7a348049e853bbabba4eea8c3d5dd27714776a4891dc9b6348049db51d7ac9e475a8ead1d123a94eceaee93b2a76357749d850619f8641828cccdb1233143a6b2790e8a32f593c8cb5195ac9e46528c5d1d1231546268e89188a2db45b48c35185a2da46128c1d16d230546068b69180a2e352448b84ca1a16e14228b4d49122d14586a489160a2bf52448af551fabba36149305119a23239da65accb1196955ae8208f49298e43d4014956aa8fb410465d8d71181e06d49218e691cda5162a74d0412ce24d5c7fd95831ab213547bc94e8a6d739a4736936aa447183457492229b170b749ce4fb9805a3ee47d783cb1dbe4dd26bbd0411d6239a443f899f1aed3ee630b8fb89d173a1c7458d06a21f3f0c7438e8520c13e3642d8f38a07b42c498b5355a5da410286ecdc90ec6216c6e55219a43259c26c2d4492a2d56168208c9908da490c7369584ace357746e496711e4a361486e9355207a3e3467493b127663d2c88793171b16372481e910f262e59c46c2935508263bb4a3e8d631f39362e7e38d8b1ac6547a6c5d47d197601d46c5951f1b56359465090331f7a3e244fa923d05ba260c00991f119764e8481a94d91e2e56b43e593f8a74353bc7cd8fd499434d24a778f9b1fa9443eaee8dc92ce23c946c290dd26aa40f47c68ce92762443c9009116a21f3f1c209947d20964dec98994ef1f363f52b38cd8521ba4d5481e8f8d2ce2367c887951f262e2ca4a94551f9b9235fc89c937b262653bc7cd8fd4a21f443c81e8fc71b0a43749aa8f8d2ce2367ca8f8ca1274235246e489831c5639145b3937b11a644948f74ca1abba33a47c693bb19424ec29d0cce91c3e0b847224f8d9d2e3e347e35671a07a4374b3893a12ce2361481e93551dc2183473b92e9262d3b867708d8526aa40f4b3889831ca24f0c9a494d508b2377cb4b53c3a5d24c5a728ce5129424d5c6c2935527863b8481e967113064ed498b93491cee40d4a6a8459080e3f7c96692dd27ae00f439753a19b9235fc9bd931329de3e6c7ea53b5a40243746748b2927693b8690090dd26aa40f478f8753262e33b49da4f179dbe3c5a76cced91dc138367069560a5d3480488b5671a21e40f4728935521ba547c6a48dc92bba48046748fc7019e2a147158f9b1faa32849dd94ef29ba52ec98b4d49abba372486e903d1f8e4d546c28f9b1faa3524aee8dc9216e443c81e8f9b1faa437467493b127663f1c6c29355130659c4a8f8ca525d239b464b8cc329de234ca6d912529ba47c498b8f33274241047558d212ad14e869d094a123d94e869d084d51fe6409c820934b2bba410467493b31d56) (q (ReplayFast.packedGroup 6 0x303c6b8959d192e339ca50902b09aa3ccc0da860d0a3e367ca8b90232a2e551c70883a52619408e66d8fc71dde104c20d90230fea52a48848d3513ea103c58089ef18fa4cec3978383239e4b52ad7d5af0fea408a892d39d224a4fe47e35023aa2e3844711930da61a3f4aaa3c1b50c1a147c3fa91091602587c70954a99e1e3c2c9d094a92a8e3d6a6bccff7247a3d8c8498f7d1af2408c7d296312d123854607923d1ec6408c7d28c911efa35e476290931fee359c9f28d79209648f47b190231f4a58c47be9093294257429f2d1f126de481c86990b1262e4fe49a58fc72b0632f477789612a4213549f28e4327420a5ca455689a8b64ddc8f88e15247a3d8c7d28c0f2d12481c85856899c2a48f47b18fa51d8a4c5c9fc8db71f8e3bbc40d841b2d124154a0a84d4aba33854607923d1ec63e9464895d1198e4d5c79994e6ac6333c4677960ea0973fdc84990231e86412c749903d1efa35e491e8f631f4a3a14b1891f11a2e073c7fb909320463d0c825903d1d2648f47b18fa51c2a35e47be8d67181e3b14a00955112c2505426a93a126de47c40da90dd19221fd46ac90d326ad43768d5840f21ba3844a8b563199d638546078c912486481c8698cc710fe42c479993172c62542cac196432c26384268bd093247a3d8c8118fa51c2a303c6488f7d1af206d4908945d0fea356468b9356a7db206c3fa91c0a09748f47b18fa519d64bf48588db1262d50166e79404a0473df46bc8ec51e3a3bfc70a8d39247a3c646b1932b2046412c4418c63002608dc8678f3d27da390c98890b71af23df470a932b00263fd47218c632506220c9658fdf1a72433c82593ed1e3a3c6491e90231306234c7628eff1ec6406c86c8efd1ec240846aa8183078a4e446f48f0b1bea4e94826928b18ee36743978dd52539436680d8d791efa385478e8f19247a436481150b7a8b613fc4b08b61216e454c8fb92e11a3a58747bf92cf1fbe38544c188d3181e518c2fc936309aa4e84738914b1aae35545f08e1722fe355c76787a11b9e5b343569070a2ff45fc7598f850d5a2be49458d9d1b4a1cbc5568e0b25353aceb668f291d66193c589912aa2a73c7470a8f7d1e3248f481184ff2656220c77f8ec51ac6234c4c1904b18c63f7c0098e4325c242dc11b961d16c2454c7be8e152656220c78e8f19247a408c27f8b6112c23cf460792e11a3a505426a93a108a239c475985930d4e44aa8a9d1f10bf2454c80c923d1ec638546ab8d552d4e45443d0917f18ee41c498d8d9d1c0e1cba8a9d61f1e2e454c946529ba3fa3cba8a5d61f228e4a345b9914b1b5942de7be8e1526563c7478c923d204613fc5b080131c863cf477e90211e761fd48f88e15181e505426a93a108a239c483f90611eb63ae4a85561d909e4b84103928d1b5b3b3c6f28daca1b3436470a8c0f19323cf4a3194a12a2e40ac26a961d02560da4a548f5b1a2242da86cce15181e326479e8f1928c65284a8b902b1c221354b0e8f4102560da49d094a91eb639c486c929b0bf6479caa3561daa2e3844a50935722f2556c05193a0a26f3f4c986cdc11c2547de8fb8dc11e8605229b1d4a12055583e97b8f5ea3a33614774d4a126ad45e6a50951726ae38446a48f5a9af3424c91e92911af23d7c98992f69af33df47fb8d791ac63854607923d252239a48498ea5217a4c4c8588e2b1f8e45e47a18ee91e5a38546078ea52a523c7c6738e69217a3cec8e883152c1e38544c18f2d1e76518c2fc92e326c64c3463180131fa2406481590d71fda0d6c89b560fa8b63264641846d197a1354b078f3309c6043482a95831852587497c890f2789583e3918c0f2c1e3dac8f24ee99ac6385460791f12ce24d2c4b98b6d197a560c26a83d91dd24e828bcd313216245e498b4ee99dd2433ca9c4d799a7638526bdd23d1ec63e9470a8c0f1fee1c646b8860d096256749488edb21e64f4c7af51799d4a46dab66c7230bf25b34971517ba2f637a48bc503d9d4e3a8c81e505794021a048cd919d12ee415a75aceb51af635e483a4eb5aab235d46b99074a2c31b448b04e53ad1a567a9c6cf0d1d9e4e34006903310f63bdc6d78c311f26279ca888e5320e2227c9c54db39a7234dc7798db32dba3e4c80f92269a2b1eec3988d14ac4f3ad4b134f319e1a3ec28c8ce691d52142c85e4e09a47a3d8c7d28d651c115936738964ca1d31c647dcd0511fc156c674f95b0ac9b154c83f4e538f76394a717cc9115da45c28c1c87f23054b2623692c8aa4b259ca925461a52248f47ea937b1d263bcca3090b125fa50e2ad0ccb9194a3fcc6078ff71922185c3a98ceb1e324bdc8588fd52126147cad0937b2c7a4c3c7178f2919ca34248ee953b2c9a269c82a81631f7211647de92d90ab63c6c8d78f3b21d13ee6b238fb91df635647e955a18a3e303c30b8ef92692183422c90332aca49dc4fa9079290948be3a98ef32bd6568491756999cda490c6798ceb1cea47c497b887f26de14149a1925323ba11dc4ca969924c93f767d2931328493346607937115d231cc9218e851cd239b4a768cd1287157d675590b12be949de30b961ea6bb531c01490f4a90f4dc494993132b762d9ca124cb1a88632c4abd8fa4ace3521cb38506f8c2e40cc4fa8ef928b94d0e9a19040a31b57748c6536facca4102ae8d4912ba13abeaee8eae98df) (ReplayFast.packedGroup 6 0x4d24a6a8f8912f6004c9ce55f19c2a303c64c95f1161654947e0543785ba1d4cb5692e2a9df48f49488ea11c2a303c73490bd29de50da6bccff70e3238546078d791ae2567464b8e6d224a38acb078f3b25da3d7cb078f3b1c5638546078d791ae256747368c97247a490c81c8ffb1c2a303c6bc8d712b3a325c736924325da38ac8928ff729b6339c9fc8e5b1f8e42c4a5d8e9f21a13fee9488ea5232e02a4ac14f5f9ebe4bdc9218ffb1c2a303c6b8959d1cda48f417094371afe40f49484ffb9ff64d5c26a8ff70e323854607913529b63ed4a7a956126ba060c3fa93a108a247c281ed4db1f6953a655b818329d14d769ae8d58add7418475c95829ee73cec3fa8ab71ee543460678e1ea5db48f47b18fa51c5638546078d791ae256747368c972486559472d8f5f25ee4bb46bc8d712b3a48f497b85051c563854607956526ae4344948960f192e3fdcb4c87f52dd640f46ac4e5ba072560ab07ce2b1c2a303c6bc8d712b3a39b464b923d1ec6583c8f88e5b224a35e4b0791f11c563fdc70a8c0f1ae256747368c97197648f480d92f5252243cc8589243262e21fcac180a91cf5396e7d292432aca21fcac1560f9c56449470a8c0f1af235c4ace8c971fee57d491e960f0bf2396c94896511af24494b078e2b0bf2385439185a3181e35c4ace8e6d192e48f49218f2923ea004c72190192212435c8d792911bb256aca425651aca2454491e9291197633a4a7791351d424eec6c29356a2a342c498b91511905396e39185a32212396c8fa560fa47a3d8c70a8fa521a24a440da960f1c5635e46b8959d1c2a303c91e8f631f4a55947fd84d5224a325ca9d8e15181e35e46b8959d247a3d8c7d28d7b1c5639b464b92432aca3ca4a4283a300fe46bc2ad851f25c9583e91e8f631f4a38ac70a8c0f1af235c4ace8e6d192e3fdc38c93d31ebe490cab290392b0543468928d791ae2567470a8c0f21a2583a715d1251c2a35e428f8e2b0c1a561456581b5136e5b6c2078b01266a4ce4b0f96311dde104c20d92dd23b2532c2e493db1f76372ab18d23d1ec635e47158e15224a56144db92f51f4a58c4b6d89f5201206d45658c0f1ae256747368c971fee1c649e98f5f222e47947e38e9f216156166bc8e2b1c2a1834ac2851f224a303c6b8959d192e3fdcafa8719247a3d8c8f896212162419c7af92cf1fee35e46b895f51c2a303cace8c972b0a47c48928e2b2c4242c48338f5f247a3d8ca6d96991f494b3e7da93d329ea3e947a58d6507b2234c97a8e09078a101c14b888318c6004c11b90cf259e49f47c28e431db24f746e08c211e0a4b6406a8f2f207e3e2c01c8fd922454f7696b928d27ba37947888dad2246587432685c9247d3f6603a92dc9ee73dcc9d0506799d23854607934b29763a7c067956925864e0469093b2ac4338546078d712b3a39b464b923d1ec64c5c673934b2c42490c9fc84511f8e32f4a8594db09aa38447d2906727420f14b098ec70d3646fc7ec90f69c57561470a8c0f1af235c4ace8e6d192e3fdcafa8e7518e648f49488e2b247a3d8cac292912c1e3e948928e150e465a3c91e8f632b0a4a44b078fa51c2a303c6bc8d712b3a325c6418e15181e318c8928acb1e5a48f494895851af235c4ace8e6d192e3fdcafa8cbb28c645447af92f719d253bc89a8ea12cb6465c8158f25296e3fb2715d1f1248621fc87990b1262e3a94715956924de4b0ca0893811a4a49a2879d23d252235c4ace8cbb1c2a303cb678ce929de127cb2d560f9af235c4ace923d1ec638546078e4f21e6583a8a8cd650e463ca4009901918c63e1444192cf19ce3a946d895691e8633948a88aad02c63cbaac2d1251c2a303c6bc8d712b3a39b464b923d1ec65614a8d91f125a238546078d791ae256747368ff723c642c498b951b23e24494ac28c97247a3d8c0da89b72db627d40e790cf20124a047b88d4529c63e94b189047248647949d08f29207a13548d88d6120d94b4694890d119063e94823846d0b461c8c6b291f5220a220c63192d11ee2538c9d08cbd09a9478e6bc8d712b3a4494ac28e15181e48f47b192ed1f4a478cb5e91f0a3c7359470a85a31ae2567465d94630e4647d4882888318c6004c9688f711c86538cb6d94ef2b724e8426a94a120554bb670a8c0f1af235c4976959cab0b38546078acb2a3a47c2892ce15181e35e46b8959d28b64494b5e91f0a24b516c6bc8d712b3a3fdc91e8f631c2a303c89292911db63e94ac2810d1c2a48f47b18d791ae25674a2d8c0f224a4a4476d8fa50e46147c65d9463273a220c00992cf1efe40649c791e32b5e3d7c97b94ef226a55148158d9eab0b35c4ace923d252256ac70a8c0f26ae44d485895852b05367e26a9054ab5f39b464b8ea519ce363426691e4a26b48f49488e15181e35c4ace8e6d192e32ec75094ef19d2444470c8e0ca24b38540da8d790c1a147c89296db1602587c89a810d18363f44ad751359af2449470a96db13ea4c9c9c781b50c1a147c580961f226a433c0e78d4523c63f44ad7d23d1ec63e94a2d9463205613546db9054a3c705cc8f151259c2a06d4a2d8d791fee48f47b1912528b63fdc6bc8d712b3a385460795af25da42c2ad7ce15181e5674af895852b0544967d291251c2a35c4ace8c0f2a9a52849ab5125a1624c5c8928e15181e5284ad794631c2a))) (q (ReplayFast.packedGroup 6 0x5714a7c91f11e86589ca508fd29af338547fb871920a23f8465c95591926344c8408f570c723f0462e8e43001a4c7c82e8f7b10f636bca2d8d79292e3bd47d88ef51a2642047ab8639001a40cc22695eb20de4cc4ae2820729f2375c8f8914d282a57ec5538d9e9f63583499092351d9e37946af92271a7235a46b58fb123863c5c4db90eca6433174897800d26423dec103884b1e9e3fe4913506f9b82384a6bccceb192650b46548ca719e6399c3d995b724a659e46948e7524ca26548ee4fc1abd6344c8408f511ead3d067f293709ec73a845b38e18a47b3fdc38c90511fc24dc2a16d213285a414438c8ff71fe6505426a542d9fc24dc2ae2cef3161a591a7f2cfe51fc1356e6ae8d5b2b8948366d7942d24193efe7ea8e149fcb3f948284e159c2a303c7df923d1ec63d047d295651f8232448694f419f7e3d046bc906f1dea385460788d321f64e747998f7d21f63854995906e9efb3df4ace85a3200e582484c8ccd2d6a3e0c8478ec71e7e36ac82e8f3b18de31c426a94aca1f741bc6bc8ef51106318c11b8f7b1bb643ec86a8ccd1efa3b146b194011bea4b82666c1d51af13efe7df8ccd29424d5a666ce1520de234c6bc8ef5199a383c6a9800d1efa433caed939c9f7f3efca0a84d49f7f48f47b18fa51f7e3df46bc906f1dea38547f992111fe648f47b18fa51f7e424ca9c8d7920de3bd47cc840f22863dec6668e0e9f333e646bc8e1520de06d46078ef5210652b2a9cd1f119d64dda908d45b24223efc7be8ff328b633ac6bc90931c2a303c648906f1dea4dbcafd93a1198e4154aa895391e660c140e7887b11f619748d190fb21aa071414b9485229225c406a91fca42347c40da921129424d5ab26c00f2c993e668378e15247a3d8c7d28fbf1efa303c7cc90472741450ea5093569f7f3efc8378d791c2a42646078c911ae2567463e94152bf621fc26a905502e6560a7dfcfbf20de35e48a18c5d1c863854607936f2db638546078c911ae2567463e823319795b6e26a8ff323e25b6ca5093569f7f3efca0a84d49f7f41bc6bc8e151fe64e848f881b51f7d41be70a8c0f1cea48f47b192911cd241bcace8c971c7252848f74e399f4a38e4abd8ceb1db6494cab2917123ba4c3c69d89a71a524e1c405823d23d24dbc9a151ef9af247bc7b6906f1efa3854607959d192e48f49488e6928c640ac26a8ff3274e02a4ad58fcb24a6392ca2d8f3d27420754723887b2a2e38447ad8f0f1c494e9ea31902b09aa3fcc9ab95171af247bc7b6906f1efa385470893a70bba1c8c0869358a3df528491e92911d5238548378f7d0b46303cace8e6928c640ac26a8ff323de4d5c05495ab2c9602bc8ca945b23e23c6c97187231106587c70951efa8c640ac26a9517199a3fcc8378f7d1af2567470a8c0f274e1c8c08691ef26b235942668f3b1f8547be70a85a31af247bc11b8f7b2be54e9e8378f7d1af23c6491e92911c2a303cb3881d5274d3336af78d78a0df48f49488f6320de32e47e08e15181e48f46669290a0df3e948378e15181e32e47e08ea91cd25284a8c90bcabdf57aca8b5519a8c640ac26a8ff31c2a303c65c8fc1232247c41bc80af27424d5c0959518a0df358c6bc8e151eda41bc6bc8ef71c22545a837ce0f001a433ca50951720de1c8c684506fa8c640ac26a8ff31af2383c00690cf10f638546078e6923e259c4aa8906f2bde4e849ab8f5b12e611444da907e9c1318ac28691faac972db4b25506f9e3241ba9d3d23d1ec63e946bc95eb07b24e9c7b38e08a34f3bec8d38dab1f3941be1ec8e08ac9738546078e69232e42f40548fc09af335e47f984d528c652848154d09930647ba63ece6d248554864b09520ac77183428f8c7d2c7534ee91e8f631f4a385460792911a7655ec6b88d09261d41e67628efd0fea46aa6bcd23d1ec638546bc94a120f2516cb2591f10c2e41bc9488edb1f4a260caf8939d23de04346b193572b565672af8c6170ea65ab2837d23d1ec6385483793572be23e9497794d52b39592e790923d1ec6385460795a72522592c87892ef1f49592e70a8c0f2a3a567283ccd7928c6528481584d51fee3854607923d20f24d5cb2592911cd253bc91e8d79294241e4b2592911c2a50dcad08d711a7553be8f88b6d29de42c495782dd1e2a38546b28c0f16da39a465c8fc1217a3a4c7ce4f15ab3a325c0548fcb2486494c72591971e5221fc79e93a11d263aa47e98f152cbe37944469033234e0f048bd8e25209d592e9ab8e15181e48f47b18da91f4a55947e08c9121a543c670a8f2d21e2410283ccd791c2a1d4ca3194a12056135491e8f63181e41e48f8964b1efa449470a8c0f1af21d4c83c91f12c9656747368c971efa52847668ff71e3a569c879924321623ca443f92af2a1237947e95125a52236a43068fa529b24dbc76393a0ac9738546b88e412c9634ea83ccd791c2a1d4ca1b90791ae2390469d50799af248f470a8f7d2b424a444db9034ab43567491e8f631c2a35e4a1b8fa528c6528481584d5181e393cad052af9c2a303cad38e691e3a39d491e8f631f4a34ecb1e8c91199a38e49b78d7110fe3f049299343261e4abc11e506f9c2a4d2481989f515d23be44db906f0c1a41e2837ce15269241bc7be4edb9c2a303c6668edb1f81535670a89830c2e1d4c91e8ca52b56424c948860d206a) (q (ReplayFast.packedGroup 6 0x3bdc8b68e0ea7173fcc7a18ff70e324e2cad4928f1f723fcc8f88cc12aaa3fcc7668ef728a636bc78590571ada378c6f3928d20e2516c65f8ddb20664be444595051ec95556a8590812aaa3d6aad4cf431c8e56a27b2d6712389415e4468cbf20ad33067f98ef71b5e33047b2800d10f6317499890331fea3cc4ae090c328b64be479d95a723894a3e77b8daf251e3e5c64d8cc0a7174e2cac18ecd1dee514c7a18daf1c1e003443d905d206632fc9cb9331271a38a29c5cf431c8e56a274dcf6d1b9a3a6c7f98ff70e323bdca29959527165264590916d2bad52669c58cff20e2575a74dce112a2d48366f98df11ad95586ab093569ad332448b8516d99fe3292838c00d206632fc998538ba716391c5908c311fa23f4a9c5d38b164230c4838538ba85a3bdcad4928f2bae3fcc656912123e2516c006887b18ba40cc7fa8cbf2b824be4b3896792716505478690c3233a3cec4bb916d0c12385a9c5cfd11fa541c67e88fd2a51f56a477b8821272e40cc00695d6aa0b48b479d813f2a0938a6786923b1bc635b2ad4cff3195a448477b95a928b63b34a168ff70e32514ca988fe31b5e3e947148ef72b5236bc94780072bae3b34006887b206632fcb3a933121863c34374938b20e138a68f88e2920ca59e2652d33100194be67f98ff70e324be46524f979d9a3bdc41093971f2e35a49064c9b801a3cc48198cbf266154168cd8f0f274138a6916936f2b4e54749d08e291c69391e7238ef71b5e40cca828cbf090e4ea479893309c8f0034aeb4f319bca3cc2714cf0f1d8e38a48388680a45f3e349174f939fe63fdc38c932725f341447f04dcd9d023732737d22d1e761fd43748e6f1c6949368908cad2d7a4be49264e819eda3a047c98ff31c2a391c77b8c5d225e07547908c9a9f273844a8b4e819d02489c7bd8ef71c1d3a0670895169f5f3c3c7144c9b993633da861d19b21863c2c78691fb0d7e4cc26bcd22d0dd252b264dc41b0962326c8ec4dcd9b9a3d0c6bc8e151fe637347a18ff70e3207548288e1b1de63ebc819800d21a935e67f98ff70e324894aca90332b3d5326a8d8e85276d373e4c5807f23b139be73793a09b9b37346e74e8b99ce326473a8e8b259137367b68ff31fee1c646e690511fc137366e694c9244e3dec70754c999ce3c8460781d5275253246bc8ce11d0241026e6ce93236d53267f98e1503aa3c846078ff70e324ea4006844d1af233fc9a5903923e251f4a64851f0962587c9984d799fe6385462e912f03aa3fdc38c94c9083612c48ec8e771937262c7094e779c22542a6e7cdcf1c2a3fcc7fb87191cee36cc8288e1a9cef406c7b68ff31e4e3fdc38c8e7719363bcc0ea93a91af23844a8b4c9ba44a40cc9a4932720a23f826e7cff328b6373c7b68c9aac4f0034aeb4dcf9fe638547fb871920a2386a64dcc9b244e3decaeb4e779fe638547fb871920a2386a64dcff30ea63bcc6078ff70e32075484493a9001a40cc82896471fc247c49b895a728535af471a4db39fe63fdc38c8db328523f8a679d2252b2a40cc9a453279fe648b47fb87191fc64bc4a4b4d79801a21ec8198e52995b3fcc6565121a2423fce7f9922da82a1352723c1d51c8d48be786905790f63bdc7ca8cc120ad57f66b283d92bfa38f268dd3132d9656ea657c589195d5376a6e9185a03e489a657c5052b91568e34f95c89ab74584b3c4f699dda0c347b48d5b0b223fe49425453aa1a21ec7074d6da202357c6b69286994f19bc54d92dea51f41747de928ead972d9cae451698da245a27f8cde31fe13e6e7cd8fbe995b32b47fb8718995b32b48288fe0995b32b46398ca72d9544868908dc928a532a646b900b92ce5722830cfbf1cce2d9c66192f720c2402a8e2d3712426303c8e28ca92cf256acb6581312b4532969b88d9125264a4465294e5201932a66548caf2d9545b68b6857723093e1e4258e1d1de220fc76b911cabd707fc9e84fc1a19e489275cce710466418675c90609a27344c8408f571f8200347bd95eb13f217247c38d1b0a3e48bc6a6922c9a373f0400695eb1f0e344c8408f571ef63fdc38c8e150b9227e428f922d09625832af5ce1519723f0400695eb1a2642047ab8d1b1af24c9c6798c9b1dea00348198daf1cee57046e796269937326c6e08e1299374cc47758cf699e732e47fb871920a23f84a4b8d791fc633cc64d8d111b9a3efc7338fc1001a40ccaf58d1321023d5c6d78ff70e323bcc7c996271b9e4e5cad48821271a3ed48f88e111d36569c2858d4329313736aca8ea52ad1489e69b92269d9f3b3c7bd887b1b9a373c6af92279a72489a993ce151ef62b1c0069327264640cc98e90cf10f636bc7fb87191972516c89383d91c7a47cca478d5d083e1a9479792271d8235a49988eeb2c1a3b347798821272a41c4b4694050d3646fca2f903e9dd718e477593209a87112c8eb4d799fee1c648288fe1197255646bc8d431af234447fb871920a23f8465c95591926344c8408f570c723f8c7e0800d206657ac6d78ef51f624d24b138dcf2cea47c4b5e8309216652627d8ce151fee1c648288fe11972556462e8ff5001a56547d88ecf19e633bc6498cd324ca335465c901b2a0655a41378ec306123a9c9e8932f23e238447a18dd3136e466a7d8d331264258326a1d4970f6655ba6e7cdcf1a85589e00690332662) (ReplayFast.packedGroup 6 0x36a481a9223273a516c79d87f51e563ccc8b791f09bc33784784945b1932343c817846d25924e847438e952396442c9bd90b119d251e40ae8f41276238d46618d8b1e6632826f0d49f1f12004c819888b1a6e34e4446928724fa0b7460794ff28b64bdc6f08c0f1a6e34e4a4f888d250e32ec819888b1df64e2c38c8a811f72547a6f0d10b1e825a3471a954d2942469a785ce112a2d472e77d8a8123953c26a4f8f8900260b74a7f51a79df63f4c9ab8f0d2336469c44f8f08aa3f52847e98f0d233617749ab954d2a3e5162a30d38b0e32414470d551d9c22545aad3d5a72a3a38d29b8d2f70ea64dc4607938b0e32406c7278f2928c238d4a4b964727a6147c22c84b124ed34369c5871920a2386aa46cc0f15d24d2481989f50c1a222cac091f110fe1d4c22c851f25b22234b46888b1dfa33fc7d793a1291a3434a8b8f5b251a3c2c6f0919cadd7303c9c587192b2a5bac607938b2bea4bdc7a08ce92cf6303c7a092f727161c6480d8f5d0ea63bec28f8cff0c2e2a04b23888d08b23ef42ad94a1251a0e8c93b91b3096217747da90a326ad3d768f88f2910fe3e947f2936b2d3159eea2d8c99259232aca3c8e871f4a05749d88fe516ce4a4ab4ccc9724855bae9c5871920a2386a693c60d1dfa414497b8e1b15d24d2481989f5111656046938c0f23e219ec6e48e711256553481a8f3b078a5baa693d3a10306349aac0cefd0fea2a04ac04e4b85c2392a78ed1f11dfa3c74648936f2d324e84b3d8183238156569128fe32b2a54c47ae90331f4a3bec3a9964719563ca273acc991cea4e2c74d95f525ee3d046748cab1f4a3f949b5929322223a847b18b6724ea49cc6bf95b928224dfc7484cab99324d5471a8ea10e4e57a2794ce4f19225a6471a53759e1a37949b9937527423ca46e48e71192e490a79cc7531df62a04b23888d1f7a3ce491a8d158ea63becb238fbd0ab62a044468f3908b2185c28f83a324ee46cc25885dd1f6a428c72e4e9ba7161c6474d905128ae513468a8cab1fca53947298e811c35394eb1395d72066394c43d4e9b9d363844a8b512fa25e465a74dcf6d1dee3a6c6e68cdb19de54a46818d050fb647c49208ea4aa5333bc6e68e9b19b63d0ca168ef71e4254a46778dcd1d36336c7a1942d27161c6492092f9245e49e4af596790dd23632a94d1f12a52460477b8daf238a3cc46ed51c5a7161c648288fe123e24be48e295831c1e57f4006931f1d7946066738e151f2a003443d8c5d1fea430c79d90bd25f20f140c19583274252b42928b430bae59e48c0910f218154a677b8daf28b638547988f94a25f32648974ea5a85a4e2c38c945325f23a946698f2127f249e4a9496791e3e39a46418cdd192e49a47188e7924024f8c2268f94a17b569c8cbd2792cf13cc679894a11fa548be752938b0e32516c93c922f2bd659e479d85dd1cd241448cb90bd1cba3f8405495c899df373474d8cdb1e864e2c38c8ef728a63f8c7d28cef19123a6ca16938b0e32373477b94531fc63e9466d9531233e340c682929124f639bc7b952919dee514c793945b28ce1fd47b9519f9e5a3a6c6e6919f19b532268f887db20a23f846448c95061245c466395c9201a383c3d988d72522003443d8c5d2b063fd41e290c299134e2c38c8ef71b5e516c88d8f951e6252847e9527ba7161c646778c9520a23f8493d912f2cf23224ad194912199568ead191dc9ee74e2c38c93f919b63d0c7b955eba7f23dca8cfd19f2586215a66dd42d19b657ac820924119ee4be2af5d1f1269659e467395eaa25f11b46414cdba08250b466d912f23e2532667394c92bd659e2897d041248233dc97c522f9b8248ba920cef71bb60fd43fa800d18ba390c9204cdba7161c6477b8daf28b6339c66d8cf725f2376c0068c5d1e6244bc7fa8fd31f6e3ed49e88fd11e3e262c88e8ff923b23b5c75d8257234933de75291b6a08350b49c587191dee514c7f18fa519de4f446d88e85208233dc0ff9678a08350b49c587191dee514c7f18fa519de36c474293d120824e2c38c8ef728a63f8c7d28cef1b623a9497c8e991b5e1fd47db8f7327523b3c3b18fd11fa541068f89041192a5694184915ea08333bc6d88e991dee36bc9c5871928b63edc9d48f3129423f4a67bcc912072490a8afd6791912457a7b9cef71f6e4ea4006887b18ba3fd486151c5ab4e2db48e24f419fe63d0291ecff324793f967f98fe52dbd48b69168f729d6b32b475a56999fe65a647df53d39f7e3fcc9e94e159c2a3fcc67b4dc99fe637248208ff70e3241447f08d712b3a52c47ea8fa52cae59947f7510b9fe659c2b06d60d1c2948067f992011b92442aa4ecff32939446e88d8fbe9c2f505470b4f5d9f7e3fcc7ae51279fe6449a978d22d25e131e67f98dc918f14bde7f992f71f7d519e9168dc928cd4f8e9f18fbeaa7748b4a9d5411995a50429d0d22d2741516e7f9945aa4a332b48909250a20f32b4883538b9fe63fda70dce1b1c29515e7f99456a0ab48b482a51f19fe647c2b3cd121195a59e27dacfb51f7d4fee65693faa95b48b4a56524fa24232b49274fb79f6e3efaad4cff31c2a3fdc38c90511c353a6e70a8ff31fee1c6474d95a91d3637347b68ff31dee3d0c7fb871928a656549c58ef722da32fc8198e56ab53414470d8f6d1de638447a1900529f240cc00695d6a2db)))) (q (q (ReplayFast.packedGroup 6 0x2d9cb6f4d159d364bdaa4fd38b1d36527c7cd90b12b5234547a5871919d253d49dd938b1f3642c477d968d1e9633a49c5871920a23f846579549230e572458b8c9323b95a36b469444a77741447f08fb51dda5a34a228caf2a924eec8c395c902ba05346499563289634a4741501fa18e279c8198f89203e27d400992a6ad1b3d2ca7a938b0e3241447da8fe1061a346c97c90c713ce40cc7c4901f13ea004c953549f9a2a527cb468e9b2c8e3844a8b549f9a2a3d2c74d938b0e32516ca4f94a31aca4bdca7a8fb51dda3e72a51d4a31c22545aa4fd38b0e32414470d5647a5ee591c16e8efb1a7234dc3a9949f111a1164819928713ea42149c5871920a23f847a594f51f6a104c2588fff23b237eca8b94a12102584c9ab8f57029a57746748cbb1ae2498485a93b8ac8f4bdc69b8d391df63d04b23888d250e40cc4fa8459210a1d4c7a5938b0e3232ac574860d1ffe53d47da4cab981e3d2c6554fff882647645668ffe99574e2c38c90511fc23d046559486ac8f1d4c60793492c8e569c8f8568da7161c648288e1aa947303c7a5938b1d361c6497b94a3150241447a0968d1fc222349a48f28a9473d2c74d938b25ee53d4a2d8d391a6e1c64a51888d250e528c22c90851f7a223477d8c0f1f6a104c2588dcf251a3e349ba54dd9e5253749a44f299e52521ea438fa49a2b3454ad493552a2235fc6638b211c25331e9c5871920a23f8477d8e9b1f3642c466392f913ce57048198f89203e27d400992a69aff3844a8b5511a6aa4e2c74d8d151f3642c4ad495171c2254445908e12aa234e2c38c90511fc254447da8d7f2942405ab65ca6d2d954a9e953944f243d331e6638cb519d23a8498995bb1c325724ab795ab1c4e4ab439b55e3878a578a80bd45b198e4be44f395c1111a3e24a868013202e5aec9ab4cc7a6265b2a9aad3551c22545a9aacd1526aa56a2678ccf10612331c1848cf127a5331e66395c8a88b50b49c587191f4a3f8ca229536a7a714148b85355a85a4e2c74d8f9b21621c649aa93d3150247c483290511fc14f4ea16938b1f3642c438c90511fc23ad49e990651dc647c4585815520aa384ca50864713164d5c2ee9247194e08629aace9b26aa2c847095355a85a4e2c38c90512a223f849e94ee3992a33a477195c926aa14148b49678a0cb3ad41849065192a3b8cb3c8f0da6aa5722a88d45b1df63b34a88888d08b240cc842888b1e1a4a344c58f872c013c36a868f0d1bca38746b68f0123f54f4e9c58f9b21621c6475a8fb527a64634ae44ec79f5e060c76392c7000d345668a8f0b2222303c69c8d371d363414693949f111a4a1cb5e949f1f12004c16e94fead7b5af4a2d8d371a72527c4469287206627d44458de113060b747c4801319c6303c64c938b2bea4bdc7a08ce928f2057464f94a126ad5af68f8910b2d7a527c7de888d206a446489c860d078a53646d595ad23f55af67a0945b2d7a38d2693d38b0e32414470d4d159c22545a64fd54d193e387a682cd051e86303c69c8d3727161c6468a94a3111a4a1c6938f431a0a587c80d8d371a72528c44692872066222c607936b1f5e4e847388dc9192e490a9b5d38b0e3241447f08f4125ee3ca47d2936b2d325b7a693d45b1a4e32649c595f50e3258f48588ce928f205748288f411fc232ac7d296df25262d9cb2d5601ac0247eab0fd4a32066222c4fa8d371a7222349438de127161c648288fe11e824bdc30b8d371a72528c44692870a3e3e240098fbd0ab6116467f928d2c3e0e8c9b884b123663e947da8c731e761ba4b6f90611afd31ce6078c73252653b4a7f8fa49a2b4e2c38c90511c3544468888d151e163d0c74d946124fa34dc69c8d1528c2527c44692871a1a1fd481a4d0d9a2a260ca3082dd1a6e34e4a4f888d250e3e240098ce31a1a516c65d903311163c2c607938b1d361c6482892f71fc2397477d8f43181e3c348cd91cb1e764e84b26950b1eb643d47f84e5d9cba542caa694491b86516293ecc0f1a1a442ca2d8d371a72527c4469287197640cc4fa8459210a0b749c5871920a24bdc7f0927d2a9a428ca2c94d31f6949f6819888b111a49f4a5091a6a2233844a854d0da93e3e240098d371a72223494382dd29fd345668a8e9b1e163434888945b1a6e34e47a194a3111a4a1c7ac8c0f27161c646938e749a2b3844a8551119a6e34e47a194a3111a4a1c819888b1f7a303c9c58719203644447c692f71a2a48d2888d1f122223ebc9d08e7108a2372464b9242a2234bdc674938b0e3241447a093751fc23ca47e98fa526d64a4cb6f8c9722223d8c7064f0b9d363c2ca8e9457289a3d649c5871920a2386ca4696eaaa3b547469c8d371d365654b758cf326922234a46928699e74e2c38c90511c3556569c587192b2a33cc9c58e9b0e3236a474d901b0c1a303c9c5871920a24bdc7a08e1b15d24d2479c903313ea3c747d28fe52d9e303c64b93491f7a40cc4458efd1e1a30c48cd9373078a4e84a508e4b26ad5b3ea508fd29b53349ca2d5595981e3a6c9c587192b2a303c74d8da92036303c9c5871920a24bdc7a08e1b1e7247c47948fa525263f94b678b671afd36a673a945a9bc32ba430695809e173c2c6078d391a6e4e2c74d95f528c2527c44690331f124a1c44580131bc2527c7c480131a6e34e44469287203e0b743a98983181e) (q (ReplayFast.packedGroup 6 0x3bcca299127275247c4a2d8e0f07b200342268ca5219e40cc8f98ed72a2e0ddc6f38f3f25c153e6a188c2d1eee545aacfd627288a567c819800d2bad567eacf91f11d36267ca16938b0e3241447f096271de63ac4a5095171c2653e46eb8dd522c22c348408ef328a6516c6d78ecd1d364e2c38c95d710f6460c79f8f5723f634ac6f38d5f1e264a149d08d6b0b2644c49f1918aa30721eca2d8daf1d364e2c38c9183089a3a6c9c587190c723bac8a68fb5050e3a7470b802523a9460e8fd8de71abe3c4c94293a11ad6164c89893e323a945869ab916113fe1ee48c196789eef3ddc8405431a9424d5a9d4d45b1de63b3441085f927525714a188ca528195596675916113fe59e4ab2900b1ad13cfe226938b0e3241447f08e9b0c723bac87a914d1f6a3cfc7f98d129e7f3cfc55382872b92415470b822b004a0b34490920aab3f33fcaeb800d2066571465256279d363ac460796272066567c82493491e8647c443f8d7727fa33849218e6d1e8238d29d4cd651b5e22348198fbd1f12003400993a929fa453c91d8b1120ed376e7798ddb13ce003462e8f7b219e390c9534d6d9abe35b49428df124b22adc9f94cbba88a32d4a2d92f919764c9a8b0c9ff1952458265dccbb2b6e57229f1ce9d1f6937066e094a11fa53b5e9c5871920a23f846d78ef31d9a3a6c43d844d194a35b45868ed7218e4f8c97c8e9d1886142c22591d71cfa399ca9995c89b83370470954bd9a7234dc824888d250e07546974e9b9d3652f47a5949f1d3e33b49d980cf29753a6e74d92f6a97b52f47089516a97b52f4a16938b0e3241447f08e9b217a3e6c858949f1e1a52e4aac4f0da85a4e2ca4f8e9b1f3642c478694bd285a4e2c38c90511fc2527c74d90bd1f3642c474f8f212bea3264b6592f91dfa532479690eb1d3e46daa64d1f11c2a5324a8d924d2a163d0c7398e7124420dbc9d0958303063c3c7d780070d023facadf804f2a1e299cab48d111eb53c36ad89678a97352e4786912f25f20fd48be4f0dab6259e2a5cd1f10fb65322aacce9f285a5114aac94b92cf15566a2295591e195b2eb6593131cf552f6a16938b0e3241447f0949f1d3642f47cd90b1297a51147358cd327161c648288fe127aa4be482c934b23e2516c7918e3d019e52ea791ce9f236d4166708951699a756c4b3c4e6ba85a527c9c58e9b1f3642c47358e77217a527c9c58e9b1f3642c438c90511fc24f5497c945b19da3a7c6698f212bea3bf470a90591e463d0ca5d80cf1c3e560c1e292c3190249ba735d5b12cf138f67a18efd07ea17e46b28ced1d3e387c71e80131cd6390c7fa95e2a4df387cac1950b19fa49bc9fd93071d2a347c8cd8f5b27921a02961cced1d3e52ec06792c327654f566768e9f27aa5b2c06793b0a97b3a7ca5c8caf297a59e285ed0bd1b62527c6079083269647c439192f51a2a3bf43fa94791e86426c88491ab244e3b9cad954799d16303a68ad49f181e420c9a591f1285a4bd48978c991a2a33b49c58e9b2bea51e468790391b623c6438c90511fc23d0474f94971c6a168caa68ec71a0639bc6618f43181e4d2c8f887231aca17e47359105235a0e8c7094cc382ba4ec46619012a17b3844a8b4ec79d16303a841ce771b62420c46992f5293e34546768c0f1e423bf482c8e151e86411c40d8ec72741420e6078f41293e4bd4841942d217a50a2841d49f1a2a3a7c87591b6a2fb3bf464690471e864e847d7917d210536c668a8c0f25ea32646d88c0f293e4bd464c95a71dfa4eec9a5903923e21fd40da909b223647047399242a7774e2c38c90511fc2527c6078d152ab24bd49268d15293e3a7c87591b69b6339dc687949f1d3e4e2c74d95f52ad1446e9c587191036446a84dd34b23e21fd477e89f5039e103c99d8e8b1e86430aaacccbb21365562ad3d42d181e3d04a4f8d1519da4bd464c8e9f2b4e36c481c912f248639b471a4db1a1d636c2926cf5924994bd697a93bb28b6527c68a8c0f1e42510c4698fc125b647c470a934b29b648948678d852ace560aa21d3bb27161c648288fe1181e3d04a4f8d151d3e3a6cafa944327764e2c38c90511fc2303ca4f8d1519da3a7c9ea931319ee38c4b2795dd19ce44b484e4e31819e4ec45b38e31201a4d34a2d961b1cd54d368f887db1eb24d349285443a92e38d4a218c971cda5a34b2488911a42516ca50961b26ad34868f8934b25855a366768e9f2766033ca5d52f59c22545a96dd45b1a7234dc97187f511064bd496d4fc191a6516c6b2938b0e3253d47da8d0929b63f02b0dc5dd2c354eee9c5871920a23f846078f411a2a527c7908e9b2bea4eecb468d21293e303c68a8f4127161c648288fe127765a347908e9b2bea51348c38fe32dbe38546078e6d192e33b43068efd27161c648288fe11d3e334c2099381269640e468391f128fa49a43fa8e79228e421c952544da93e34546768e9f2766033ca5d4d219a42461c7f196df1c2a303c7368c97289a38446ac841b2c9222449ab8e77269640e480291f128fa58ea690d49f19da3a7c9d980cf297558ee1d189b72c754e0674f92c3a58655a46909380ac9333b474f8cd32c924ec492980cf02ba348c877926524e234049c451879d3e3e946488c8d2ad2348468092c327015a3674f8e352526325c7d285052bd14eee6768e9f27aa393c0678fa52762) (ReplayFast.packedGroup 6 0x3ef4607955125ee32e46078c9127161c648288fe1240e50942ad945b2a76422c79d87f5156e4e8473892431c9208cc67e924eaaa347c49b79551274147468e892f69dd3324c97b8a8519d23b149c587191dd23a5c63a8fb49dd34bdc70f8ee89c9f393c7518e971c224fb47da4e4fa5ee324c664952b20f23842949cc0f27161c647ee90511fc13f7665c92f727161c64a988fdd252650e49038fa49fbb4bdc65c8e4f1fb93aae75592f69e4f3c9c97bcc9327161c6497b9011251a3c84852960ca5ef4bdc607928d1ae23dbc8f88c932a363a1482393a11d124d2c64c938b0e3246ec9fc95691eda3ed473b8ce51a22542c7ca8f0f1eb621ec05194069ae3324c6b88e13251a303c81c91f1269646ec73b8f211c2a262c7ac945b1ace47fc6a6881b2c6e519a7b7cc0f1ede3d2471191369e933844a8b4f6d9eda388c89b4f6f9ede303c7a48f6d1dee1d8c7e88f4310b63a2c7e94ef79dee4e2c38c8f211af252b4b068f0f266e3e527b7cf6f1e923db47644f6f981e3dbc71191369edf3844a8b4ec99926384c3b18ef7181e411c9d08b611d920d6c3748f0f1edd40e6946913720723db475383a5236d40e66498c0f251a44dc81c945b1ace4b8c7dc8ec51dea06d4707887b18ba500472195171e7a48b4a2e4fb99ae2516c9c58719251a519c7dc8cb0a5c7324c9718c63046e3dec7078f511dbe368c8fd528da51a56a48088c931de644044468eff1c2657148f88c791eda3de489b4c79992653ec0068e0ea023324c63c90109dff35cc6ba8eff1926516c6b394fb001a4c5477990d5256e379c8559238a51b4bdc65c928d181e59bc80d8ecd27161c648284ecd9fc23b34649901b2092223493f938f08b2185c6078c990ea65b74aae938b0e3254c470981ef1c124b4c82a8d771b6e50c4aad86bd274254947d2967d0d7a0d9c6a480af02624664a8b8b191eed59f6b3e92929b6f32e4a128db71f493b368f8910b1d9a33ac9bb959b28713b3664996dd27161c64a988fa52b364a4ab37cc93251a5b74aae8ef3181e4e2c38c945b2cde3b348f88d7725e2324c9c587192a6246449498fa519224dbc86993a127fa554443d8e0ea5e34bc48288fe0ab37566c64952d39ae24b4c7bf83050cde463c653933310a654026bbce112a2d4bc665c8d7128b65094a1c92f11aee3d62766d45b1d9a324c70481ef0c2e0e8c8248fbd0ab646cc819844108b22234b3787532aba34bcaa889710b22481491b853324ed3826824888d1c1242b2946d38b0e32414470d50d599263bcca7d800d0c9a4352766ceff192641244468ecd28b6359c9468de5251219346974d719ae2324a65cccb9192535ce6b98c929dff3bfc6494d759aea324e6498e9b1b823a9c8db4c939b823a6c1d29137a94244da6e0ce9b1b82324ca9595169927324cad48eaf1a363702649ce9b1b82324ca959516992756a46498dc11d3634e475795a91b8235949cc4d39a8b634e47bc91f09d5f370474d8eaf1b82511474d8c931a6e3de48f895a91a723702757d52b2a2d511675794449a6f56a46e08d3729b9324e6e08c9327161c648288e1aaa5700a40f38f769927324ca958e9b1f52346c0148f772a2d346e9c5871929ea3ed48288eed061a3f8468d901f25f1324e74d8fa9192600a47bb9516992754ac6748c931d363a8c664956aa7330b749c5871929ea3ed477681dd21924e642d1918499270b7474d8fa928b61d4c4c18d65192600a47bb951699274e2c38c94f51f6a3bb4864552b9d3654aca228eaf1f5200a47bb950a995f4bf4ae48caf192657a2a95ce9b19d23a8ca958f251d363ea40148f772a153c96664956aaa5754ac74d8fa929ba00a47bb9516a9bb303c793938b0e3253d48288fb51e823f84a6e552b9d363ea469b94451d5e00a47bb95169d5f3a6c9c587191d5e41447f0556b9d363d6467e950b2ad6493a69bce9b1f5234e40148f772a2d34e63a986171a7234dc6748e9b1e924e2c38c952b29ea3c947da8eed2d8e223422c8f89250e421496b851f0962476493b92d9245638144ce93da9b833704ad492f72c4e4b14aeb8e9b1ef247c47798daf1d9a3d246d996a12bde384cae291791119589ea2d9627297a50b47a58e9b1d624e2c38c93fd1d3a359477988212d6e17e4410938b0e323bccb508fe31aca3a6c7588cff1d5202bc8ea91891e863d1c9cb888d08b23e24842801318ee453c7b48b0d06ee3ed496f89210b76385ab5bd2f92d6e121c85c4e9da3e2267c3dc91d51d3a3aa47da92f913ce50aaa16d627297a5114a16938b0e3241447f0956527161c648288fe12c4e52f474d8f492bde57e4a168cb5288a33aca2d8e9b25f23e4c65d950d2cf2223464795c5290955968f8956527f945e69069178a58b575c74d8f7923e233fc7a4942d27fa4b146528ef31a6e34e4824888d250e075486a52c5a88a33ac58592c5195a44845768e2f1ab54b16afc92f8abaf3a6c7bc91f119fe575c652c00d2066571465255f997d257e4af78ef31b5e3b3467f8e13161a07bcae2888d08b240cc7de92c51fbe27d41e08d6d1b4237cc8bb8dfd1bf63804653939aa7fb57bca509356a97b3a6c7588c0f297a47c44cf8d7710fe4ff46708c7d269242248c24c7d981e3d0463e8e34ac4f589c74d8eb119fe50b4acf8ddb25f23aa49d491f11aee142cb3c899f23aa371c8c58f4729f2))) (q (q (ReplayFast.packedGroup 5 0x5a7c77e8ec52956359c6078c752c6a073c99d93a128023cec79e8eb92b0552ee97b8fbd019e52ea755d34b2b0552aea5592f71e423aac74f8fbd28b6303c64c95a927161c647a594492a563844646960d295a55a47a18ef11e1e33946888d0f1eb6560c789889f2a7956a6607945b1932542ab4fcc931d8a3bf41e2933b2d3e56a299dce9f19da3ef44fa81cf081e4cec8618f43276d52ae97b94ab1f7931d66498f211d8a31d470a550b9d563a7c7de95691a1e542aad4cc931e423b1463a8e1499db3ef467692f69d3f3ef474f92f69e433c847decfbd2b523ef49c587192202324c9c587191f7a4bbc8288e1aa203440464992f705ba1d4c9c587191306358c80d945b2c824744a7a8fb51dda4322880d0511c3556a6ad492f722024be49898cb9997243a2880cc9322022234a7d89f50eca3be486389e7061a51ba80dd01b192632e4b568c0f27161c648288fe105ba358ca1c8c9325ee33a416e87531306358c74990c8a87350e4a04910a9d274bdc7498efb1c823322b56d01b192632e4607938b0e3241447f082dd0ea6358cb5692f7192633a416e87531306358c542956125ee324c7938ce905ba358c6da8f9d18c63b747498efb280233241b48fbf2a2e3d6c70894150052361aab0d5611c3e3a4c86456ada872442cb568ff3181e59c43918d089f7b3ef4ad48d7519724bdc9c58719243e388491e949d20a236447f08ea1195d487e6b98d75192632e4880888d262a487c710949d2a4259d40f7802d1b9554868f895211aea4bdc710949d192a441c6785521a8b6548487492f70b124744aa450e9a71643a4ae45107a71643a2a4ecd73293a441c38c9531242554866498ec52a413ef665c92f71f7a303cae691f10cf633a464c929327161c648288fe11c3633449a48ef9206627d49b78fa5284a3ba4b3b962327423cec1e2964d2a2e43d4a634ee9a5ee40cc4fa8c0f23e219ec64c938b0e3241447f08cd11dd14dbe97b8cb91c364d2481989f51df2303c33d8c991fc233449b793a122e259dca749622ab9b32e46499293036a3ef49c5871920a23f8470d93491df240cc4fa888b2b9a324c97b9349206627d477c81b527161c64b0892f727161c64851861b1f6a589440d926d20a95846b088fb529ea41e4a2e89b71c825582ae6cfa5284a573497b8ce91df2393cab092f7150a06d4674938b0e32428cac3836f1f6a3d2ca01881b2b01393e64992f7036a3b149c587191c9d3906a958e10ac23324c9a4903313ea3b14b085171a5ee27fc30d91709f7b32e4a2d929327161c648288fe11c363ef46499349206627d43a98e4115d23ba27ded4251f4a324c9a4945b111a) (ReplayFast.packedGroup 3 0x35d47a5945b2a1654ac70894b9295a560c0958c92aa17516c64c950aaa2f545c65c52f9aa2e4be2a95d52b25ed52e697b951729723ef2989d31325ed3ad6a8b8eb49d3f4bdc74f8ced199156c67de95b125ed4bf674f92fd25ed48867de922125ed4f9e6498d7327cd35d644892f69ac7358c649531592c2324a762cec5192535cea8b8d731aea4c52a8bce9f19da4bdca8b94bb2765545e97b8c932a2e52ac607952b23a238444b08d8507b23c847de91d11e964e2c38c960d226e384c9a591f10bba46fc7ed92469b0b4bdca8b952b1c2236147de8f4b181e4e2c38c90511fc23f74b4f8efd036a3aac8f84efd9926)) (q (ReplayFast.packedGroup 1 0x4be47628f4124263a7c91092fd1aea3ad46b193e71e964c54a5093569e97545c910931325f23b149c5871920a23f847a0921325fa3ad46b193e71d3e) (ReplayFast.packedGroup 0 0x4e2c91e92132b6259e29c5d38b0e3241447f095172626)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180010000000000050440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180010000000000050440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  exact peel_all [8,34,47,58,66,102,106,112,114,160,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b56,b57,b80,b87,b88,b93,b117,b120,b121]) rfl
