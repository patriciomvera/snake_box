import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4505999)) (leaf 48934106505241)) (.fork (.fork (leaf 40132468775) (leaf 114912724066501)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 135805324288227)) (leaf 66526426865737)) (.fork (.fork (leaf 112707257344069) (leaf 118207768879239)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4473299)) (leaf 35737416605737)) (.fork (.fork (leaf 141304224751841) (leaf 23641312026627)) (leaf 57269049))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 55237185)) (leaf 436126442177)) (.fork (leaf 437334549187) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 476665144109)) (leaf 69826572574767)) (.fork (.fork (leaf 107211712913411) (leaf 15971647750865510403)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 53598585) (leaf 43891023967)) (leaf 53332555767885)) (.fork (.fork (leaf 122609976598687) (leaf 871577492225609516479219892256)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4571565)) (leaf 4497955)) (.fork (.fork (leaf 4440475) (leaf 693292363247137775041065943048)) (leaf 4522419))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 53286355050)) (leaf 861672762837928402911926845468)) (.fork (leaf 101716972740661) (leaf 1223161534459014884901141201006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 57252663)) (leaf 131407143526567)) (.fork (.fork (leaf 44535523156041) (leaf 16084304263614980227)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140200686117023)) (leaf 61026049810447)) (.fork (.fork (leaf 44535523123217) (leaf 140200551833759)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4538781)) (leaf 4227353)) (.fork (.fork (leaf 4391295) (leaf 1208304440598833875863278780520)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 70926621089889)) (leaf 931005867666333555936184696888)) (.fork (leaf 58399683) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 38521659407)) (leaf 4227373)) (.fork (.fork (leaf 4292909) (leaf 56875785)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4260137) (leaf 990405230067978467210733617168)) (leaf 114912724066449)) (.fork (.fork (leaf 114908697059465) (leaf 49259331630)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 123709622395033)) (leaf 70926889607285)) (.fork (.fork (leaf 95115071037453) (leaf 120406926254107)) (leaf 4571563))) (.fork (.fork (.fork (leaf 58384741) (leaf 4243741)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555177) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 24740957921293)) (leaf 665)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 130306155323469)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53332555735117)) (leaf 87420906365063)) (.fork (.fork (leaf 68727060930605) (leaf 4489631)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 69825498701903)) (leaf 53331750395977)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 112707257475149)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4325659) (leaf 911196409186092210183895384112)) (leaf 123709622509769)) (.fork (leaf 18143888236565) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 29140078338053)) (leaf 4424161)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 577)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 78624276406403)) (leaf 120407194820635)) (.fork (.fork (leaf 4432411) (leaf 138003542139035)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 455858856691)) (leaf 137997233119347)) (.fork (.fork (leaf 137997233119323) (leaf 4440525)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 48453926946) (leaf 970595771292620742025836265480)) (leaf 1109271653573455062324326301760)) (.fork (leaf 46734143692805) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 56335047)) (leaf 121509793341517)) (.fork (.fork (leaf 17043571204103) (leaf 985462537371051437238592258062)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 48934106603545)) (leaf 639)) (.fork (.fork (leaf 127007083520135) (leaf 7129)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 460154348287)) (leaf 53778831)) (.fork (.fork (leaf 55528894341157) (leaf 4260135)) (leaf 4555191))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 76424849481731)) (leaf 85214231765019)) (.fork (leaf 136901614297269) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4243755)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 623) (leaf 1049843277800703140339202981928)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 139105067032699)) (leaf 51944013910)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4473257)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 54712833)) (leaf 52822711)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 737863646672391243276268879882)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4571585) (leaf 123709085556937)) (leaf 452368769771)) (.fork (leaf 101716973494325) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243757)) (leaf 85214231748619)) (.fork (.fork (leaf 112706183635021) (leaf 625)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4506095) (leaf 92919001391241)) (leaf 44532435656719)) (.fork (.fork (leaf 66526426865689) (leaf 437468783299)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 128108474425541)) (leaf 139100905971885)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4505991)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 57285435) (leaf 139103322218709)) (leaf 122608365592731)) (.fork (leaf 4407711) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 55810695)) (leaf 4309265)) (.fork (.fork (leaf 120407060602907) (leaf 649)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4424193) (leaf 30239321546759)) (leaf 4325661)) (.fork (.fork (leaf 57613155) (leaf 473711993635)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 118210990497927)) (leaf 464718308107)) (.fork (.fork (leaf 48051224604) (leaf 66524279119897)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 43431850270727)) (leaf 52231030431771)) (.fork (leaf 30238247673863) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 950815326183454880137596502112)) (leaf 35737953558581)) (.fork (.fork (leaf 53017886822) (leaf 673482905652448238364382052364)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 4538837) (leaf 931005867666333557035696324664)) (leaf 127008023060679)) (.fork (.fork (leaf 53332690018391) (leaf 54499815)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 136905775325399)) (leaf 457066963705)) (.fork (.fork (leaf 4522423) (leaf 46173003905)) (leaf 4325657))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 443375084243)) (leaf 4399639)) (.fork (leaf 70927023611969) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4407707)) (leaf 24740152582149)) (.fork (.fork (leaf 47834058006599) (leaf 55040553)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4489723) (leaf 58384753)) (leaf 4522491)) (.fork (.fork (leaf 137997098901619) (leaf 95115071037483)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 56695539)) (leaf 134702322458677)) (.fork (.fork (leaf 50601672770) (leaf 47380054034)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 46574649350)) (leaf 47832446984199)) (.fork (leaf 4555201) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 53188935)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136901614280873) (leaf 851768033450251791294591041560)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 4227425) (leaf 4374811)) (leaf 136905775440087)) (.fork (.fork (leaf 45636067449) (leaf 1129071441495734758279226654792)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53328528793617)) (leaf 4301323)) (.fork (.fork (leaf 4489679) (leaf 4473303)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4243717)) (leaf 673482905652376172523805573128)) (.fork (leaf 35738356228129) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 139104933028021)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 123709085573265) (leaf 34636696870927)) (leaf 54680061))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 47830836387863)) (leaf 4260161)) (.fork (.fork (leaf 120406926319643) (leaf 56924943)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 66524816023605)) (leaf 98)) (.fork (.fork (leaf 58384725) (leaf 99509896421429)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4374827) (leaf 1267728283084220674327277469824)) (leaf 95111044505643)) (.fork (leaf 4497955) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 54319569)) (leaf 4243763)) (.fork (.fork (leaf 53565813) (leaf 53332287348821)) (leaf 4260129))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 16084238292916330507)) (leaf 439079592649)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 85218258296859)) (leaf 61028197523471)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 54155709)) (leaf 57645927)) (.fork (.fork (leaf 575) (leaf 4268551)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4522453)) (leaf 4456927)) (.fork (leaf 4211023) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 226)) (leaf 114912724033613)) (.fork (.fork (leaf 4358513) (leaf 97318389293101)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 42145980485) (leaf 124807791796355)) (leaf 454248047345)) (.fork (leaf 118208171548823) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 95118829920301)) (leaf 4555247)) (.fork (.fork (leaf 53008689) (leaf 141304224768237)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4506083) (leaf 4440571)) (leaf 123709890928845)) (.fork (leaf 70926084153425) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4260217)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 138003407790235) (leaf 454113813233)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 100617327796375)) (leaf 70926620958785)) (.fork (.fork (leaf 57105189) (leaf 633)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 124808731320451)) (leaf 4424169)) (.fork (.fork (leaf 123709622509781) (leaf 5021876)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 40266702889)) (leaf 67627683438675)) (.fork (leaf 121509793800269) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 66527500509225)) (leaf 86322065793051)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 457335431929)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 470893077275) (leaf 95118293082253)) (leaf 136904298930377)) (.fork (.fork (leaf 439213826761) (leaf 33538661785629)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 945862961526514563876414799934)) (leaf 4587977)) (.fork (.fork (leaf 99515801968661) (leaf 43433863536647)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4571523) (leaf 118209782145159)) (leaf 4456921)) (.fork (leaf 4210975) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 26941055115281)) (leaf 455456154355)) (.fork (.fork (leaf 4440533) (leaf 4424089)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 4506029) (leaf 985452865374135659451705769998)) (leaf 69827243532351)) (.fork (.fork (leaf 58022805) (leaf 1188490447982663666200514658400)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 48933972287513)) (leaf 62129453998121)) (.fork (.fork (leaf 4473239) (leaf 106115557138605)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 476933612333) (leaf 56154801)) (leaf 127005875314855)) (.fork (leaf 140204578824383) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4505987)) (leaf 4210967)) (.fork (.fork (leaf 4276503) (leaf 46734412161093)) (leaf 65426915254343))) (.fork (.fork (.fork (leaf 58384681) (leaf 4473337)) (leaf 58384685)) (.fork (.fork (leaf 4358441) (leaf 4407779)) (leaf 47834057990151)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4342045)) (leaf 98416693764227)) (.fork (.fork (leaf 70926889607261) (leaf 29139004465157)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4571561) (leaf 87421577420827)) (leaf 95115071070253)) (.fork (leaf 95111849844781) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 767577834835439091427274178582)) (leaf 123710025212113)) (.fork (.fork (leaf 70926889525313) (leaf 105014032031887)) (leaf 671))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 648721082183211673325238550535)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 56187573) (leaf 99517815234611)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4407687)) (leaf 99517413531813)) (.fork (.fork (leaf 70927023349823) (leaf 53332287234073)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4456857) (leaf 4440477)) (leaf 4473241)) (.fork (leaf 4538777) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66528440148023)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 54663675) (leaf 141303956119769)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 56679153) (leaf 51132727140421)) (leaf 4407743)) (.fork (.fork (leaf 4456905) (leaf 112705378295877)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1084492905179650891422031331382)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 57629541)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 97318390276241)) (leaf 990414901474535384244131266576)) (.fork (leaf 95111849812011) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 787387293610801321311109300254)) (leaf 4342093)) (.fork (.fork (leaf 140202833862871) (leaf 53331750395921)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70927023743041)) (leaf 140202833862815)) (.fork (.fork (leaf 53823291506) (leaf 1262776220732490710621275799678)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 679)) (leaf 4506061)) (.fork (.fork (leaf 136905641205941) (leaf 140204310323383)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1257824460501553204927940493436)) (leaf 101717107974313)) (.fork (leaf 112711552868493) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1247918824308831417896466317432)) (leaf 434515632827)) (.fork (.fork (leaf 53205321) (leaf 72018481422339)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 55450203) (leaf 4358523)) (leaf 131407277777123)) (.fork (leaf 52212482138) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 137997233135739)) (leaf 121509793849421)) (.fork (.fork (leaf 139103322218653) (leaf 836910939368709853920291733522)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 49796268086) (leaf 72019286745091)) (leaf 599)) (.fork (leaf 138003407855771) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4260119)) (leaf 101716973658265)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53221707)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 4276485) (leaf 713101823203226734181090525200)) (leaf 45501833335)) (.fork (.fork (leaf 35737416622125) (leaf 66528305913909)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 452637237995)) (leaf 54303183)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 35736342732825)) (leaf 4260225))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 52642485)) (leaf 39035280089091)) (.fork (leaf 123709622509721) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 43354087511)) (leaf 80814775779332)) (.fork (.fork (leaf 4374801) (leaf 30239724216359)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 39058595863)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 99509359501333) (leaf 585)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53689057392)) (leaf 54876693)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4456841)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 66524279136309)) (leaf 56892171)) (.fork (leaf 4227429) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 812149115899473287231209766920)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 135805190037703) (leaf 2163392811492445440261135065858036871672676356)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 127004935774343)) (leaf 4407783)) (.fork (.fork (leaf 4211071) (leaf 123709085573321)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 85218258280459)) (leaf 645)) (.fork (.fork (leaf 4571529) (leaf 113810124972175)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4374809) (leaf 140204444672215)) (leaf 140204578889919)) (.fork (leaf 70926621089897) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 47782756376)) (leaf 69825364418591)) (.fork (.fork (leaf 42334217707533) (leaf 137996964618331)) (leaf 4325655))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4407723)) (leaf 4358525)) (.fork (.fork (leaf 130303739076653) (leaf 841863304062557166928214392852)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4456895)) (leaf 139103322218701)) (.fork (.fork (leaf 99516339658901) (leaf 125909316690019)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4292987) (leaf 447939044063)) (leaf 4555235)) (.fork (leaf 4473315) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4334095)) (leaf 4424149)) (.fork (.fork (leaf 44964896879) (leaf 136903762043093)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4522393)) (leaf 4555181)) (.fork (.fork (leaf 443643552467) (leaf 56515293)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 911196409186092210184164016176)) (leaf 61026049777679)) (.fork (.fork (leaf 58203051) (leaf 68726792429613)) (leaf 4506063))) (.fork (.fork (.fork (leaf 54352341) (leaf 4260143)) (leaf 445254361817)) (.fork (leaf 931005867408065628105368862776) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4440499)) (leaf 72019286728707)) (.fork (.fork (leaf 58384665) (leaf 112706183602251)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4563499) (leaf 881482221023039860632889884708)) (leaf 448073278175)) (.fork (.fork (leaf 29138736029701) (leaf 4489665)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53614971)) (leaf 95111849811981)) (.fork (.fork (leaf 4555179) (leaf 18144022454287)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4424185) (leaf 119311307448473)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384761) (leaf 437737251523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 62127843418185)) (leaf 80823433846787)) (.fork (.fork (leaf 4325683) (leaf 70927023808609)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 101717107974297)) (leaf 4530727)) (.fork (.fork (leaf 641) (leaf 136904835899561)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 136905775440055)) (leaf 68725718556749)) (.fork (.fork (leaf 4530727) (leaf 61027123585063)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 127007486189767)) (leaf 134705544077493)) (.fork (leaf 99517816021045) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4243797)) (leaf 66526426767385)) (.fork (.fork (leaf 21441483431939) (leaf 48934106112023)) (leaf 4391281))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4588003)) (leaf 4210999)) (.fork (leaf 631) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1158785629216065251710269030484)) (leaf 57088803)) (.fork (.fork (leaf 112713566101581) (leaf 1158785629363652716749034913876)) (leaf 4227441))) (.fork (.fork (.fork (leaf 55220799) (leaf 4292989)) (leaf 18144022437905)) (.fork (leaf 57039645) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 732911281978507899821858521096)) (leaf 4432411)) (.fork (.fork (leaf 4325685) (leaf 43435608825863)) (leaf 4424093))) (.fork (.fork (.fork (leaf 52828443) (leaf 100615985504407)) (leaf 123710025179351)) (.fork (.fork (leaf 4571549) (leaf 135802505322663)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 70926889607277)) (leaf 68726792233005)) (.fork (.fork (leaf 62125695672361) (leaf 4440501)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 134702859460661)) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224742928) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 4260121)) (leaf 4391241)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 136904835915945)) (leaf 4358451))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 4489695)) (leaf 4456961)) (.fork (.fork (leaf 128106594902153) (leaf 657)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4465183)) (leaf 52229017165851)) (.fork (.fork (leaf 464852542219) (leaf 66528037642313)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4424153) (leaf 127008828350631)) (leaf 99513654485013)) (.fork (leaf 83022322917507) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 12645390409731)) (leaf 100615985488007)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 53332287299657)) (leaf 4440493))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1188499817268455151218130681952)) (leaf 4587989)) (.fork (.fork (leaf 136905775308983) (leaf 1105924)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4342021)) (leaf 127008023044231)) (.fork (.fork (leaf 4276505) (leaf 1010224360840251973481320742936)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 136904835670185)) (leaf 62128917192777)) (.fork (leaf 53332287348809) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 99513654517813)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4243837) (leaf 1109271653573455062323789299776)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4358521) (leaf 451026428647)) (leaf 4407719)) (.fork (.fork (leaf 448207512287) (leaf 55531042086981)) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4407683)) (leaf 124808194449539)) (.fork (.fork (leaf 4522451) (leaf 464584073995)) (leaf 4325717))) (.fork (.fork (.fork (leaf 122) (leaf 4211019)) (leaf 841863303177095435342177665044)) (.fork (leaf 140204713140347) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 41743278143)) (leaf 35738356211759)) (.fork (.fork (leaf 66526426882073) (leaf 67627817787491)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1025081454921766890906921844766)) (leaf 443509318355)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 4276569)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 123709890863261)) (leaf 135805189939383)) (.fork (.fork (leaf 124802288099427) (leaf 57219891)) (leaf 4506089))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 112705378295821)) (leaf 4342043)) (.fork (leaf 4260169) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4538829)) (leaf 54532587)) (.fork (.fork (leaf 4489697) (leaf 99509359386645)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4243787) (leaf 708149458509379421723259224078)) (leaf 45631544647683)) (.fork (.fork (leaf 4374813) (leaf 109410601984131)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 43433863553039)) (leaf 48934106603603)) (.fork (.fork (leaf 4243795) (leaf 69827109511223)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 438945358537)) (leaf 42336097181701)) (.fork (leaf 55073325) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 5014111)) (leaf 68727329169461)) (.fork (.fork (leaf 31339772813353) (leaf 445120127705)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 140204578824415)) (leaf 35737953542169)) (.fork (.fork (leaf 66527500738601) (leaf 53332287348761)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4292961)) (leaf 29140078370853)) (.fork (.fork (leaf 4587981) (leaf 66528440164409)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4489645)) (leaf 55958169)) (.fork (leaf 655) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4211027)) (leaf 139103053652125)) (.fork (.fork (leaf 92918464454791) (leaf 58384737)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 51809779796) (leaf 119311441764563)) (leaf 47833655336967)) (.fork (leaf 70927023825015) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4309289)) (leaf 35736342749201)) (.fork (.fork (leaf 53332689936415) (leaf 137997098901595)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4391269) (leaf 4325753)) (leaf 103915996749877)) (.fork (leaf 4276533) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4227453)) (leaf 101715094462601)) (.fork (.fork (leaf 4407791) (leaf 92919001325703)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4489629) (leaf 53385567)) (leaf 4260193)) (.fork (.fork (leaf 141304358969569) (leaf 112713163448397)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 116008879808643)) (leaf 5014110)) (.fork (.fork (leaf 4473321) (leaf 53025075)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 109411541508227)) (leaf 469282267927)) (.fork (leaf 4227417) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4473271)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 56548065) (leaf 85221748859011)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 62129856716879)) (leaf 136904835801289)) (.fork (.fork (leaf 4522497) (leaf 103916265447477)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 66527500738633)) (leaf 46732801122309)) (.fork (.fork (leaf 127008828317795) (leaf 140202699514015)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4538779) (leaf 1084509830141125496230477217846)) (leaf 4571547)) (.fork (leaf 4424129) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 120406925860891)) (leaf 123710025162959)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 140200686117047)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 53331750363153)) (leaf 62129454227497)) (.fork (.fork (leaf 4489725) (leaf 732911281978543932467369508872)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 70926084087873)) (leaf 4456887)) (.fork (.fork (leaf 647) (leaf 69823216607263)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 62127843434573)) (leaf 66526426882133)) (.fork (leaf 85214097530891) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 59930430972003)) (leaf 4522421)) (.fork (.fork (leaf 453979579121) (leaf 4358443)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4374829) (leaf 26)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 58384693) (leaf 140204577906811)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 29139004497941)) (leaf 53332690001951)) (.fork (.fork (leaf 51132995575877) (leaf 4374849)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4538849)) (leaf 4596271)) (.fork (leaf 55530505150469) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53328528777233)) (leaf 61026049810471)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 62126769446957)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4227401)) (leaf 58006419)) (.fork (.fork (leaf 113809185431687) (leaf 87421711769627)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 130305886871629)) (leaf 141304358985975)) (.fork (.fork (leaf 44535388905489) (leaf 86322064891931)) (leaf 54335955))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 66526963769429)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455153417153937504) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 472235418401)) (leaf 58384647)) (.fork (.fork (leaf 4276601) (leaf 70926084202601)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4227393) (leaf 1109252612881106658073752371264)) (leaf 4588001)) (.fork (.fork (leaf 464449839883) (leaf 47832447000599)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 140202699579599)) (leaf 4489643)) (.fork (.fork (leaf 44) (leaf 4465183)) (leaf 4309291))) (.fork (.fork (.fork (leaf 4342099) (leaf 4374835)) (leaf 4456953)) (.fork (leaf 4424105) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4456911)) (leaf 123709622493385)) (.fork (.fork (leaf 67626206978075) (leaf 140204578889967)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 42817151055) (leaf 55974555)) (leaf 4342049)) (.fork (.fork (leaf 25840603750407) (leaf 4456903)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 1143923699357457876775989264462)) (leaf 4407731)) (.fork (.fork (leaf 99509896388629) (leaf 4555261)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 53926305) (leaf 69827243663455)) (leaf 53942691)) (.fork (leaf 473577759523) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4506027)) (leaf 4309361)) (.fork (.fork (leaf 469013799703) (leaf 68727732084829)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 50064736314)) (leaf 629)) (.fork (leaf 95117218521101) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4555259)) (leaf 4522397)) (.fork (.fork (leaf 53330676293663) (leaf 34637770743847)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4538769) (leaf 4358445)) (leaf 91819355463811)) (.fork (leaf 121506572230797) (leaf 1104319288916514748262167855166))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 58384657)) (leaf 70926889525345)) (.fork (.fork (leaf 109411004637315) (leaf 42334217674757)) (leaf 4210991))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 42280214599)) (leaf 56171187)) (.fork (.fork (leaf 4374789) (leaf 110512261243017)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 50467438656)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4210971) (leaf 121510330736797)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4374837)) (leaf 822024830477183337389646970892)) (.fork (leaf 68727597867061) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 54628696190)) (leaf 56531679)) (.fork (.fork (leaf 130307497500845) (leaf 4571575)) (leaf 4227357))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 441898509007)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 123709890896077) (leaf 53975463)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 693292364427837482149534138376)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 64328477483107) (leaf 643)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 55630449)) (leaf 4596271)) (.fork (leaf 56908557) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4587991)) (leaf 635)) (.fork (.fork (leaf 69827243728991) (leaf 461630923525)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4424189) (leaf 123709085573325)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4235779) (leaf 4407695)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 26941189365801)) (leaf 54494462076)) (.fork (.fork (leaf 457201197817) (leaf 4366867)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 35738356146207)) (leaf 58383297)) (.fork (leaf 747768376060085868192602570766) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 112705109844037)) (leaf 55401045)) (.fork (.fork (leaf 51407077454) (leaf 990414902064898750246649167888)) (leaf 4407803))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 1049828770395719859609753681960)) (leaf 130304007577645)) (.fork (.fork (leaf 123709085556881) (leaf 4456849)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4424137)) (leaf 55253571)) (.fork (.fork (leaf 117111747322053) (leaf 4571583)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 14844950634499)) (leaf 4325755)) (.fork (leaf 4243835) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 84122371432583)) (leaf 473846227747)) (.fork (.fork (leaf 119307280507017) (leaf 469148033815)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 460020114175) (leaf 136904298930391)) (leaf 70926621139049)) (.fork (.fork (leaf 4325729) (leaf 51129505521691)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 432904823479)) (leaf 58186665)) (.fork (.fork (leaf 444985893593) (leaf 62125695688749)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 56367819) (leaf 57072417)) (leaf 461765157637)) (.fork (leaf 53331750035473) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 827006209981051255601953849358)) (leaf 114912858284177)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4563499)) (leaf 4522465))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 466060649233)) (leaf 46843117578)) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 1223157303181730225354450518126)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 42951385169)) (leaf 58384717)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 53332555702301)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 450892194535) (leaf 67626072694811)) (leaf 55056939)) (.fork (leaf 935920755438411884356153589818) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 24 7 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 113810124955783)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 58219437)) (leaf 53582199))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85214097530899)) (leaf 114912455172233)) (.fork (.fork (leaf 4473319) (leaf 70926889590881)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 34638307647519)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 57662313) (leaf 58039191)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 43756789853) (leaf 61027123585067)) (leaf 653)) (.fork (leaf 53959077) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 58384719)) (leaf 35736342732817)) (.fork (.fork (leaf 53330676293661) (leaf 4342101)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 688339999733990172990103502854)) (leaf 87421443301511)) (.fork (leaf 128108608643271) (leaf 4456863)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 72019286777859)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4456839) (leaf 58384705)) (leaf 4473223))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 103915728511021)) (leaf 4358453)) (.fork (leaf 91818818592899) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55417431)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 57056031) (leaf 53328528744465)) (leaf 56138415))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 67627683438643)) (leaf 69823350956063)) (.fork (.fork (leaf 4407767) (leaf 4292941)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 134702322327605)) (leaf 4407759)) (.fork (.fork (leaf 461496689413) (leaf 4260209)) (leaf 4243739))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 35736342749209)) (leaf 141304224555201)) (.fork (leaf 76425118900227) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 440556167885)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4571571)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4292893) (leaf 762606125262424593148619816980)) (leaf 4292939)) (.fork (.fork (leaf 136904298930329) (leaf 4227381)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 48934106505287)) (leaf 4210987)) (.fork (.fork (leaf 4292907) (leaf 53762445)) (leaf 56859399))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 140202833862863)) (leaf 30238650343447)) (.fork (leaf 48856629288) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1010224359954776731096469012504)) (leaf 437603017411)) (.fork (.fork (leaf 55614063) (leaf 4260159)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 478275953455)) (leaf 43432789811215)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 931005867666333557036501762104)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 62129722662957)) (leaf 4505993)) (.fork (.fork (leaf 53795217) (leaf 443777786579)) (leaf 55827081))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 57990033)) (leaf 70927023743073)) (.fork (leaf 16079734143533146123) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54893079)) (leaf 615)) (.fork (.fork (leaf 4571573) (leaf 1247920940039705221737177874552)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4325757) (leaf 841863304062557166928214507588)) (leaf 121510330736837)) (.fork (.fork (leaf 4588027) (leaf 4555257)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4292929)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 14844279480323) (leaf 54843921)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4227369)) (leaf 4571537)) (.fork (leaf 4506001) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 87421577519247)) (leaf 69827243729007)) (.fork (.fork (leaf 35738356211743) (leaf 4292891)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 54139323) (leaf 673482904471784551806394269704)) (leaf 4440573)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4260113)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 112706183602245)) (leaf 4325759)) (.fork (.fork (leaf 141304358985951) (leaf 812149115899509319876720754696)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4587983) (leaf 1163730740281207899548793618518)) (leaf 114912858317001)) (.fork (leaf 62127843385361) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 51132995575837)) (leaf 103915460059181)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4522395)) (leaf 58384669))) (.fork (.fork (.fork (leaf 54696447) (leaf 55531042054213)) (leaf 4276521)) (.fork (.fork (leaf 4325697) (leaf 4276581)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1138976170883411369896697168012)) (leaf 4440531)) (.fork (.fork (leaf 140204578660475) (leaf 4506057)) (leaf 172))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 107212249784323)) (leaf 250)) (.fork (leaf 130) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 125906229502117)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 123709622493337) (leaf 4342041)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 70925010280481)) (leaf 106114751766673)) (.fork (.fork (leaf 31339638497305) (leaf 106115288703129)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 475188568873)) (leaf 99509627953173)) (.fork (.fork (leaf 34636696870935) (leaf 135804250415303)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 66528037642341)) (leaf 103915996995637)) (.fork (leaf 583) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 95115071168557)) (leaf 141304358772929)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 117110136348821)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 435992208065) (leaf 85222151577731)) (leaf 110512261111943)) (.fork (leaf 110511187435657) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4391293)) (leaf 4309253)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 70927023824991)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4342039)) (leaf 911196409186092209084383756336)) (.fork (leaf 37934560485379) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1144d67932e359650b82289ac334945988c3f18760a740d2879b1a55358e6a38bb7176a2ebc6b18bb5175e355c1648c99193a358436a4d6395d2326c65082c90daa1ecc0634d619a721ecc13a8d5f959e357631b8b089ab7348c4c68b2317722edc035844d13d2155c5748897085e356650684749aaf351c1db80c7109e1ecc31b86d51612328c13a8d389aab1a0431d84b91832105c19a4d5394a21b141664d39951634e45b98b7513d2155c04584f09a73348c4c68103112e022c4f48b790aad35466a68d471aa216ec5678637128e031c6988b0904ea022c69c8557175232741644d398e6616ec5678637018e251c69c4d519a8e35344a385bb018e2eb45d98d4f8592326436a4d4d8e66351e11c8d4b921609d45458d491a962dd45bc8d469a97352c17c881912160e0413a8ae9011631ac2ab4d4b820613c44c68d2316e627a46328c670aae2ba437c8381103135265bb8b7b1a8f2c8c69189e91a8b225c4c64d43864a105c25c4d4189620edc08f88391652196406f8a6901ee25ea69fc4b1194a327c5a380390d7234f636a8ba9059134ee23a85569a731b546988ca31612155c13a808a9a6f09dc0364d33950a34ca69ac6f31a6720cc2454d319a622ea45d882c919362ba2698c6d5193232841648bab15d134be2538c37108d34b661c8c3d1a57129c68188469a532adc693ca371a4b2cc41d04d238f1a194a690c79f0bbd347e1d285de9a3b24cc2ef4d1b8b5a177a68cc1a90bbd345e51d85de9a2b1a8c2ef4d13853e177a688c49b0bbd343e01f85de9a1b2be42ef4d0b8eba177a684c25f0bbd341e2ef82df03c534162ef897103c5340e2ef83e303c5340632586de99ff091c36f4cfd938621e267dc62b10f133e6116887899ef108443c4cf58ece21e2679c37710f133c6480887899df15d443c4ced911221e2675c7cd10f133a643c82cb09b1339e43c8aed09b133962ef820501d1338e2ef83f501d133862ef801b01d1337e2ef8b5101d1337643c888507bd336e43c84e307bd336643c80f307bd335e43c897907bd335655286de99a714fc36f4cd193aa1b7a667c63d0dbd333620c86de99971b7c01e82da99931b7c1b682da998f1b7c47c82da998b1b7c2b382da99871b7c0b382da99831b7c4fb82da997f1b7c33182da997b1b7c22f82da99771b7c03d82da997316240744cb7830e03a265aca1501d132ce33f80e89963207c0744caf87f603a2656c02101d132ae26380e8995303a4570896a994f03a41ac896a994b03a42a8896a994703a44f2896a994303a4326896a993f03a4124896a993b03a4222896a993703a4032896a993303a458d896a992f03a444583de992b03a427283de992703a407a83de992303a44bf83de991f1ec436f4c8d876a1b7a645c9450dbd32261ef81b901d1321e1ef8a4b01d132161ef86b701d1320e08083de9903262c1ef4c7f8bf60f7a63ec20707bd31ee1fb83de98f300741ef4c7796a60f7a63ac7bf07bd31ce1e183de98e325441ef4c6f87be277c0004c6d87be09040004c6b87be10f40004c6987be01740004c6787be1e040004c6587be0e3c0004c638a4a078a630c12b03c5317e4dd81e298bb18a40f14c5b844e078a62cc41f03c5315e57f81e298ab1d840f14c5386e6078a628c08103c5313e53d81e2989b0b940f14c4b9106078a624c4e103c5311e0f18b6b0bbd31160f187d50bbd310e1eb81e29883078c53685de987f078c16885de987b078c26885de9877078c57985de9873078c1b485de986f078c47a85de986b078c48784d89867078c2c284d89863078c0c284d8985f078c50984d8985b120c16d4c2b81320b6a614ca9d05b5309e38582da984b0c4416d4c23915e0b6a610c6d309b1307e16384d8983b21ac26c4c1b89b2194443c4c1989b20a4c43c4c1783c6051c4b54c1583c6275c4b54c1383c618fc4b54c1183c608ec4b54c0f968a0b6a606c18d05b5302e50d82da98131a2416d4c0785060b6a602c82505b5300e24082da98032a5c16d4bff8e0a0b6a5fec30d05b52fee45382da97f30b6c03f86de97ef0b6c53c86de97eb1b9416d4bf385b60b8436f4bf185b621fc36f4bef85b6137436f4bed85b603b436f4beb85b6179436f4be985b607a436f4be785b60f9436f4be585b62da436f4be385b61f4c36f4be185b60f5436f4bdf85b6176436f4bdd85b6038436f4bdb89660b6a5ecc5c912d52f5e0e3896a97ab29644b54bd38d9a25aa5e8c2bf12d52f3e261896a979b034c4b54bcb95ba25aa5e4c74712d52f1e58b896a978b1e0c4b54bc3872225aa5e0c96b105603a25dfc96b012e03a25dec96b153603a25ddc70912d52ee64b588ad01d12ede4b5811501d12ed64b5860b01d12ece4b5840901d12ec64b5802b01d12ebe4b58b3901d12eb64b583ab01d12eae4b5893701d12ea64b585b101d12e9e4b5855300012e964b5815700012e8e4b589e700012e8616d837b0dbd2e7e0bb82da973b281c16d4b9b8ce20b6a5ccc26d05b52e5e40882da972b11a416d4b9380022a044b54b9180021bbc4b54b8f80020bbc4b54b8d8b1a00025c5c68300012e2613e8000970f208c0004b8587fe00025c1c00113620f7a5c0c0010c420f7a5bfc22300012df600088f707bd2dee00089f507bd2de6000866107bd2dde000845d07bd2dd6000807907bd2dce0008a7507bd) (q (ReplayFast.packedGroup 6 0x12e428d87b49e2b1f9c4104f13897218ea750cea114d13c4670a89b49d4b34ec75283ce9a77378469d4f0f88060c3a786c31d02be3c2e038869a9e13057c783c071146534d67168d349a672b8c58e4d3588e2205469a814b1a653c165ac8f03860a062476dcedb1a520ada779c0bd12763bcc4d24f018d2a3bfe09a85071dfb1e9c4244efb89620edc18e8ee79dce1a6a77cc7a7088e3bde34a85069acf359c4ab80449deb0a9c0414d27882e349c05c4ef38d2a289c28381730f4e3bb415382e701053bc670382d69ddf171c3c34eed95fa37ec3af4eeb90de23c2774cacf0b76144c5198ee780e225ec0af888d0bae1332772c4cd02be01c2771cd05094e350e4e08d251a8618ea751cea3052d325e64b8cdd19c607aa770cd7304a53b7e5348edd9072037c32c8b289db705144e04ed988060f2a76bc6d51d9a25ea76ac6d91da72bbc12a8ed18f2612346a64ecf964627a2766ce590a2620e4594865901be29a407b880f045e18b433784e7111a0f4c2eb886f099a23c40af845300e2067434d8aaf063a00e43d984b1159e050431b8d31141a35245748b0904ea3a541744ecb82e6020c51384a91d93269449d4ec78b8e0792762c8d304cd3b0e73c87c69d8337840ef4ebf92f607d444689629d673acc5b989e909e2354428988391652196406f8a6901ee25ea75ecc4508c53aee4c88beb05fd355e6a38d570f662ba465086d49d73177463a82d69d6f2e54711839f1d6b06645e582909d67348c4c681031aa2144c41c8b290cb2037c53480f712f53ac67338ae89d5f2b3c2dd85131d5b20e44bd8b2901ee196453480de9d5731942ab4ea99612357c753c637109e0b22752c2971d472ca432c80df14d23a8607b897a9ce739cc5b84e9f9c820b9c4ee8ddd02d93a761f08e9303a93a6e52b88529d330fa40ae89ea9a7738344b34d4996fa34ec6a44e979b860bec455844e9a630edc3b7842f0c6e2b3c42787b31a613a566348c6d1a713a4e52b81fa9d0332341b38e911d020b32748cc8d1a0213b41b388de9d1f3a0446f4e8d87b22dc2745c8c315a13a26106899515b61ffc2cd4e878f9e3a16201848e9d07295c1f44e8195a2230c5b34e7f8b8e17ba73ec799052139ee1aa8e799186089273bc7ff13d62b6c52b899507d208346f786d09ceb1d24739c3d9002539c61f7853d001539be5b883d916b935666378c6d15d22df45d88d490aae356423a8d31141a1ecc735876e9cdb2c245744d5f97522eac36a8ae90f66357a735cacf0c6d39a66a385bb0a260742733cb0904e935360e889a903763532732c4a7066a3494731c325082d398672d88469cbf0a741928417097218ec4e04e5d8a361a842534e5b96621e6a692cd250349349e69380ac9cb3251c6a64d47818e351a6a5c9d31a95395e3c68a2c9cab02945544e538e2a0c62728c8b50a19393e30a821c9c9b104401a4e4b96861eb2724c3b31281391e2db81b69c8b29243594e4385562132720c4ad018538fe563872c9c7b0cf446b4e3b8a6204ea71cc427009538de582876a9c6b0df44834e338af605e2718ca090ce538be13888129c5b11bc0434e2b81fa2612714c5f50401389e5a687b89c4b0efc4a64e2394a21b12710c2b910c1387e2de8d329c3b06fc6994e1b8d7a34ca70cc2b51a65385e42c8d329c2b34cc24486de9c2734cc05086de99ab33546994e118c2234ca707c2191a6538362068d329c1700c46994e09967e34ca703c7a91a6538161d88d329c0724f46994e018b6a34ca6ffc1b31a6537f61788d329bf734cc4478d349bf334cc2748d349bef34cc07c8d349beb34cc4c18d349be734cc2f98d349be334cc0ff8d349bdf34cc1f88d349bdb34cc00a8d349bd734cc5a58d349bd334cc3db8d349bcf34cc1de8d349bcb34cc2df8d349bc734cc41f86de9bc334cc24a86de9bbf29fc6994ddd8dd634ca6edc2ed1a6537663c689d09baf1e3431a4dd58f1a10b26e9c78d0a8e0f7a6e8c7e11a69373e2198d349b9b014c69a4dcb961a34d26e4c7731a69371e1c38d349b8b34d401b82da981f303c69a4dc39a6a1ebc16d4dc1959234d26dfc72f1a6936f619f8d349b77236469a4db98a6634d26dbc13d1a6936d64e68d349b6718cc69a4db1846634d26d7c4291a6936b669987bb1a6936ae69983c11a6936a64a78d349b4f34d42e18d329b4b34d40e08d329b4734d45298d329b4334d43638d329b3f34d415d8d329b3b34d44318d329b3734cc25f8d349b3334d40678d329b2f34d456c8d329b2b34d43a08d329b2734d41a68d329b2334d458a8d329b1f34d415882da9b1b34d442882da97b72f6c69a4d8b9a6a0b146994d89899634d26c3c0db1a6936165728d349b071d3c69a4d8186ba34d26bfc8eb1a6935f63c682109af71ca42d9860f10620a3c4d281731276277425480829a8335040a04d7991a20ba26bbc463094d35d60098d7387b21652694cd291a4a2cc401d861f064a0cd414e81a50f3634b26b8c8ab1a6a303c6058d369ab30edc6378c6d18d2355c4278ae90c6e2df46a4876f1ab2155a6b6cd4d1a8e16ec4a38acf018e18dc5848d309adf27043a685cd1aca18ec25c8d6f1a4a2cc46948ce9053a06946b0879b06ea34b42648335078e187c27e82b7028a35b26b7c325082e306419a4d6d8b1608a26b2c99719d235926b5c2ab109a336466e899e9ad3) (ReplayFast.packedGroup 6 0x1e2c1938287177534f672a88289a8f351c1644e599c4e0a32736cc1b1b1a36747364eaf9b86046c5fe82509d4731a4174862d101e389c0e88ea31d5e282c1e74e6983a2329464f85131cd2396469e5027888213da812cbfd1b8624d4220889d04a23e967d2847a9da703dc76950239ca6369c6cd8b2e992f38fc4b98c96a0432ef4121501f99be339446f501d905e37bc5514ea9984a1e8c4df85fe9a630edc25881411a623fe417c867702fe34e46358c9d19463aa4574501b90722ca432c80df14d203dc3378a05111a221c2eb8db71e11406660b8c11184e174c2c35017961219da736c95d1b3607cc6be85a9060d355e5ba8b7d17062eb45d98b231a9e34e46ab863704ea326c7364d57975a2ecc6ab82c8a02b2ae44048bf4a02727bc2af832709320a1c477825100da2f345e28bbaa023023c807c65d0abd40362af865d11dd402e4748b1ca013216c29588cca00f20c44d2500597b6095a693cd270669400e3c682369fdf384c6ed8c8f112608327e8cd4f1fa20b22764c0bd10623b226b1c74d088e1a5428387a71092341c5c082e9026a07443378eb3101e18b405e893b134a20c458e8ae306ea358c7f7897aa00338ec66c8cdb063d3ffe2938d9b0e453f667158fd89ffb2eb45d98d4f023e20e4594865901be29a407b897a9ff701342c0817f1a9210bc5744e9b999a237c74d851c9acb1a0427e83c701b2092c0cb8315005e1abc4e388d110920ba43d38d650a0e173434a874d088d3fe608184f1131a27a45b98d229fef306472fce5f1a5b350c7304f5b9a5a3d6a7fac81d08913fce316826a9fe32ca441c4d2b983638ac6c68b2b02c22ae44cc87c91afa369c4ae4d618a36304460a8c3b187e3584695871b05b202e46e581e69fdf223418e8f418bae3b96772869a98ef38dc58c8c770c91353e1db8acf109e1ecc6a74f9f9f3e3d046b24fed984a101c0834feb99aa38c44ad4fe999b6335c68086f511bd398e6208d611cc60cd27f3c22f0cdd3f966348eb303a1357666a8e3114c5357e6548ca7194a327c1db8d311abe28341648d49109e35745744fe380e636744944d2f9a0e3414692c29d1a4a396c6974fe19c4604dc44c891e9dbf03dc76f4fdf9daa25ea73ecc0d113239f27eec53d07dd3f6e73989669fb3242469d4d37981e38c45fe8dbb0a0a34da7ebc4d51be229ba7eace2b12123f327e7ce311b863f3a7e9c8c70dce04b27e8cc8f1c262ef444c85fd008a21b44498ddb04193f3e4c78db90ca93f366f089671f9739cc6a94ed99db2123a7e4cfb71cea354a749c3e91d26354a7e3ce4119ba335c7768b251e373c6c1124fc59c5211627e1ce2317fe18bc0cc4fc1940a221a7dfc5f91d3d3ef614e871a9f7706c44968a709f733354368815912b53ede66b8cd904893ed64f88f669f6738542768d0113693ec61a88b6519d53ebe66a847f1242073a7d6c19d155d3eae7188cd512b53be61ec89649af30dd4782824b032e0c5401786af138e35e44248d6f1df1350e68184a71a860cd27d4cb751c713e9e2248fa5903a0d7a7d1c2e71f222c647d0cf1912393e7e60c83349f3b13342ae4f9b8a26396436a4f999ae62d727cbc02d0dd22c627a2c1b11e893d9e7188cd50b1e13b47b34f6183623d8278bc9c10c763c5c25c4f959c7a28a2784c4cd1e120f3a7c9c40301813c5e6838f169f2337744ee870e9e2f3c5c61b8c39108e0cd472d8ee3882e0a741924f179e2e3b8a7c7c9dd1de53e366e78b6c9ad335a41074f898b4e3e227c5c51b092e3e26350892f1a5d3e164e08ce91f0a083a7c3c8e115453e1660c8335169208a456a8f838fce09ea7c0c831022d3dfe193800918853df64cb85cc9ef7386c74f4f7999aa38c44ad4f7799ae33643f84f759c822db27b9cb4901953dc62e381f09edf15e44434f6d9aca1732780cf0105d13bfe34a8eff05d13dae4938f698d2a22c41334f139e2627027b3c59b1d321b427b2c97b111a175a7b1c0b9094e349438d4f618662017a7afc51b108e3d7649784969eb7169c14e8325082e0cd279dce5f0d0213f41e3874d099217341ba89971e762082799ce411e653b562f88ed49da7075c7694ed193da3b42781cf03004534a669486be9a9b0a5c6a64f059e0a0b0a76dcedb0b153d6619a88cd082e216a7abc74907b2094a695c5a71a553cd679a89ae9dd32b545a483349d4708bc33784e707a621bc47884530b3a3a8c774831d101e18dc31682e91d2a399c6ac4f3f9e7e2c627aac0030a7a1f5a7a9c2e91ea318b44074f4f9c2a340470e89b51d3e0cac7a6c3d90c4d3d2e7068ccf0e1e259c7a4c91d1e8f14f40014ef58f4e151477a4c579c961eac62b821a9e8b26f402f4f43891e100c2284f41882e3c4a79fc4c51d8e29c279ece550c813cee68284a7066a270435087e70a362d2456a4f01888e3c0279cc93b09513cde2cb88b09e6b211c49788409e6730bc61980049e630354797c15d07c13cb671f8c969d473a8c6a64f2b87b21d2278bcc3d1a0a341c25388471e2e2702696c5a7092e1a844978d2c9e53146c695c4970d4224bc6954f27857a1c7a71cce390fe93c961ec8a989cbf397c19a4f2390b62332790c31d0f653c7e0b980830b2e0a9c28387a69dc73b8c19a4f1d8b2e141a78dc8c30ffd3a963d38ef49d5f35347578d4b1d4a21b278cc2bd15bd3c5e72d863b0d42))) (q (q (ReplayFast.packedGroup 6 0x36b42d0884501053bc61e78de1199e3bc464c8c6f18da396c1848d83118e04b45e486d51d9a074272dce13177a337466b8c6902e603fc7768ddf087608346458dd69de33bc46748ce719ba335c7268aa1195e05cc07f843b1dd9410e8198fe5101e012439485b30c1e027c3c48c9f205e0dd41ad8a611f0a146c7c487db07ba2bdc4e08d25064a3e7c2e68ae3163a20c44d2893b017a08bc502866f09520a3c38d8ce91ad21f9c684866706a210743018a25193231a47fc8d511d2a09d46378c6d110e370c8218fe5045e28144438f850a3627046748d690fce396c35084a718720cd420b885b1b86337466b88cd042a309481b903b189e12f40b98d771dda02e4722843b1b7616845618082a087211c61e833512f6105c446885b0bae13340af81d100e2144c77d8ecd0d36050436a831d1ff6143c6ac8b090a72410c7f28a05110e24d44665043a08636ac80d8db91b7621b405c8ddb069e23343878c0b1212113c2798750a087143c6e18bbd0ffa263c7f7886c9daf2f6c3ad81651292115428b8d34a07f31a47fc8d510a260742657cdcb0612168281ece4d154141065de90410ef602e46e08fef10d941066d58e13177a40e466783cf1b7a3fbc43650379c8e03fc75e8dcf02e540ce7f2880f00921ca42d9860f013e1e2464f902f06ea0d6c5308f850a363e243ed8af7138234941928f9f0b9a2b8c58e8831134a24ec05e822f140a255c6748d690fce32646378c6d008a40cc72390372082327c4e08fe5101e012439485b30c1e027c3c4902f06ea0d6c5308f850a3634941928f9f0b9a2b8c58e8831134a24ec05e822f1f1219bc74a8c6f18da40f47fd81411df6074281ece13193e34243338351079627046748fe5101e012439485b30c1e027c3c4902f06ea0d6c5308d690fce3e1428d8d250e360c947cf85cd15c62c7441889a5127602f44ab8045207a40cc81b8caf051e32646378c6d15ee29cc3ed903f094e1a8472d8847187a0cd420b885b119a074476b8c691ff235442898e47017a08bc3378e9504ea31bc5d88ae912f62c243788efb208614e444c903119a61d42821ce470d3e00ca820c8871b8641047f2822f140a221c4e08ce91ad21f9c6378c6d187a0cd44bd841710b6233460581d11d9a1b542878e96a083211c72d86a1094e30e419a897b082e216c4668c251816074475e8ecd1b3a1b5417d806c9f133e2424b503f9c8e30e46e28335082e216c4668c251d7a373c5438172a06b0bec604844f17b240d2818c6f1206240e47048e0b10da02e40828095081d40c63788fe5017a08bc502880f009212a44438dc305f6143c227840f00661ff46048e45144638f480d875101061db47e450399c621b4281bcd25064a40da819cfe5101e012439485b30c1e027c3c48c9f205e0dd41ad89c11a4a0c947cf8957008a29847c2851b19d235a43f39033206f40dc61e85af1eb140de4238e5b0d42129c61c84071eb140ce7f2880f00921ca42d9860f013e1e2464f902f06ea0d6c4e08d25064a3e7c4ab80450b9a2b8c58e8831134a24ec05e828f14c23e1428d8ce91ad21f9c684866706a210743019033207640dc423503b9cb640ec35084a7187230947ac503d9caa40f47239032a07b39547f2880f00921ca42d9860f013e1e2464f902f06ea0d6c4e08d25064a29847c2851b092e33a46b487e7207a40e46568c9f1a12199c1a881491caa1fac4ec8e0b1fca203c02487290b66183c04f8789205e0dd41ad89c11a4a0c947cf8957008a17345718b1d1062269449d80bd045e19bc254828f14c23e1428d8ce91ad21f9c20e8a2519323a5413a8c6f18da30dc61e84a7066a25ec3508417111a169c42d85d714e62334266815f03a201c477d8ecd0d36050436a831d1ff61bc46ac8b090a721a7c81a861300661d4472280b310da40b4387817306fe40c281ec8471cb624bc35087db094e30e46e28335082e216c4668c251b9a3af26bbccdd19ae05cc6ef8e1b0ad540e672a8fe5101e012439485b30c1e027c3c48c9f205e0dd41ad89c11a4a0c947cf8957008a17345718b1d1062269449d80bd051e29847c2851b092e34243338351083a180c66e8cd7206e211c72d892f0d421f6c2538dc5185a40e46bb503b892e337466b8e5b125e1a843ed84a71b8a3af481ccdad1b9e05cc6ef856aa06f08bc3378f850a3627046748d690fce384c64c8bbd1d2a09d46378c6d186e30f4253833512f61a8420b888d0b4e216c2eb8a73119a133434f815f03a201c477d8ecd0d36050436a831d1ff61bc46ac90350c2600cc5848751016614e4645820d1bb621b281ac899146a00ca819cfe5101e012439485b30c1e027c3c48c9f205e0dd41ad89c11a4a0c947cf8957008a17345718b1d1062269449d80bd045e19bc1478a611f0a146c684866706a210743018e1319322ef474a8cdd19ae31bc636873d1222150425381730d423bb46ef85a71cb63914539884712f6074477d8ecd02821b547fd86f1168222641068c8b0ea140c63028082a05f326461d84a71fca203c02487290b66183c04f8789187e25ec423902f1cb62984350851b1f0940be64f8c9d193623a41ad8b1d06ea20c45da81d1134a1b5449d80bd1d9940b67208cdd19ae053470d88fc9aab13f46aa89c09fb738ac6f08e231fb62582815c6ed07a5397e6208c3f1876397a814cb7716ea) (ReplayFast.packedGroup 6 0x35326a2c5811a89439e5068d4588ea3512695ce230e92130400985d49f9338dc7e44e6d9cda34aa7dace4b1f693d9e7258f669d03388c7404ec59c563b127e3ce4b1f8d3d1671b8f449f2f38dc7cb4f879c4e3e1a7a0cdcb1e813f4e7138fd2995f394c6574eb59c463ad2872ce4b16493e467138f909f1b39047c650e39c820012870ce4b00dd437e725839a9c7738ec18f50dd9c76145286dce3b117543667138ac0a1af388c2ea50d59c46299a869ce230dad43467118960a19f393438650cd9c9a0c4a865ce450d0943267228a18a18f391413f50c59c8a062a716ce2d0271430e5df8912a183388c48f50bf9c5a272a85ece2d0c6142ee71388c6a173394c2d050b79c8215aa85ace13041942ce7298874a163390447e50af9c8205b2856ce4106e142ae7258790a153392c49150a79c4e121a852ce270139428e725859aa143392c5924e439c86267a84fce43080942767218110a13738dc21f50999c6e2c6284bce370489425671b805ea127389c38750919c6e19225c0cb8109dd423e7298b2ea11b38b40bd508b9ca61b72844ce5301c9421e72286c8a10b392c5a050839c4e04b2840ce27065d41fe725821aa0fb392c309507b9c96103a83cce4103cd41de729839ca0eb394c3cb50739c6e026a838ce37153d41be71b8288a0db38ec25b506b9caa10da834ce5500ad419e72a89d8a0cb39543f550639c961eaa830ce4b0065417e7118290a0bb38dc348505b9c6e20b282ccc1b12b9415e7118a28a0ab2e0448a5053977e254a828ce230b31413e7118696a09b388c0cc504b988e2312824ce3b0d75411e71d8856a08b38dc3f850319c46075280dcc471669357e6e18d5e9aef321c7108924a073335481c4eaf9c623aba6aeccd31ab9408660790209ac339046b050059c5640127bcce091ef13dde71b8f769f6f38dc7db4fb99c623ee269dce2b1a7535c67188d709ddb39047764fd79ca63f5a81dce27203935f66c68d7c9d7b371475e4fe39ca63f8a7ffce271ffd40de720896f1b4e178a75bcc0d1d6d3f666688fd89e77306479d4f859f0a1132618ce370922074c54f4f599c82304460a83d11b12178a72dccd51c1240e27f7ce9b1bf23eca778ce3b158a280c11086ba9d8b2f6c6de8b2a9d3738546368cdb19ae34047488367191a13b41598e9b0bd62f7437085e09e4f05cc51389a49f67311466d8cd71d223ecc79384b49ff714f434e4f419c8229942808b6c9e1b311470a82250c4e230c1ec87c7065640e466289b49abf38c403682950ca940b66ee902c9a9f352431b8d4f063a074269fce2d11a93d4676f880f12f608bc316866f1ea234fc44682750282175c6af84cd1e1a074269fc97b1a7e22347a088b89f2b0f644254fd1934e2ff47e74ed785020c2c69250418ae226943fb88309ad3326c64e8d531f921f3c6abcdd30806238a755c7cf16ce100c461896d0c4633346448bdd0bc13b3e64485e09ff31be417c84f11ff22de45ba8ece9ff33aac7fc4fad90de23c42298fac9ab300bc18a8d2f832e35561258f059e0a03641e38d55064a34bc27e8d590d013b5676a897a9a630f1c2644edf92f63b7c7344d6d9ada1de44e04d6d952635b2766c7891df7027c6bcc60f1fbf16cc3948d239a46119c7ef4d6582ea410e8218d651cbe35e26acce5f06e9410e78b8d649adb0ff436781550f12027c30785b30e520744691846703fa29a406f8659165220e42898d6d04ea3d444bd8ed5084a119a691c049101e10946914eb39d66203c3168c6f05d135460e88c671aa13ace0e88c671d65348e7f282e89eb71ed47ad851a9ea33a541744b8397063d446914b8398da0ba2733c1d118ca35467fc85131aa1348e0e88c651d6535166a28d229ffb40cc7fe8636a06740cc7338b8316ea3e22819cb7d1f0a2ba27c4cb231a713e167c28f8901d228841ef4f899f1225ac49c80e89f13000452083de9f0b3e147c480010d560f7a7c4c96b075e03a27c2c0e903260f7a817cbfb1c562f6c5268db10cb53e7e72982d49a933a5413a8c6f18da1dbc5848a0d1a922ba2692c9c11a4a0c947cf85cd1fca203c02487290b66183c04f87891d2a09d464f8d090cce0d44817837506b629847c2851b0e36255c5718b1d10620a3c4d28117127602f4254822f0cde3e24819904312f622342eb84cd02be01c434d81d1063a35645848efb0a7208bc337897b111a175c266815f00e21a6c0e8831d076e3a5413a8d59161218dc4278c69193231b46378ecd0daa2ec46988d57207e28cc41c8b290aba196406f896307ba0974403841d0e6a0f2c3018e13177a336c66b8d6920823b5c5fb8cc3198a334c3a88b61026e2e6444988df1fa23e5276bce55176238c412e8cdd19ae40e45318def1be2381c704872b1c1638bc1e7886d03ea02e42e78ed7049e36044638e45061223f40b94d6992f608bc337903f1d2a31bc636888d1ad2175c7fd84cd0282057c2588071076e1a6c18e81d09ad308bc337888d0bae133439a83cb1c26336c66b8839165215746b48e0b0ef640e45fb8cc3198a334c3a88b611732224c46f8e3d124e3b140cc4d698c060f2c117866f111a175c266815f00e228cc82089c119d235a43f38485083a0f6c39880b91de2180c5de8fee9de321b47788cdd19ae396c6e583090b421e5c05b8c311eb1396e0b980ff1dda377c2b58e450876)) (q (ReplayFast.packedGroup 6 0xc0c85a526f880612ec066526d880625b4767526b9b221c8402c877ca4d32f7439084cf15e1499e6c7866b0f924162932cd910cd610e43be526397ba19ac4388af0a4c33114461851f1e21497e461885d0199497646180eb1d9d496e5de88c3132a42d292ccd8f03e6416292bcd8f079a416292acd8f03c24162929cd91047a1df2928cbdd059e2bc2927cc45024e3c42926cc4506563c42925cc4501623c42924cc450e3e3c42923c6c10199491626d8ecea4872ef430190b4a4832ef445090b4a47f2ef408590b4a47b2ef427d90b4a03b389c40b8577203932be6e08caea03320f45ce90189d3b33447158e0f191a3784711876d0ac2268c74e82d69f773784715857f1f753ebe7188fae9e9f311437a8f4ea477324c7128338a47338d466c81aea46f393c2a652359c9e0d5a919cbdb1c561152918cbdb1c56200a917cbdb1c562caa74bcc0b1c623a5a916ce4919c2031271ccc171c7148ae6088e470b8148a671a822aa44f38bc05352259c5e20d2911ce25174625da910cdc31c621ff290fcdc31c6201b290ecdc31c62113a90dcbdb1c562caa90ccbdb1c56196a90bcdc31c62094290acdc31c621952909ce4f16ad4846727801ea41f38a430c520d9c6233542e8520b9c62335453152099c5e112a903ce2f0ff548167188cd5039d480e7248ce10d6948067108c87146147fe6f08e2b12cd3b067158ec0a3fb37847158a709d7338ac6f08eb89f3b38ac6f082d6974f38ac6f085dc9c7f38fc5d38af4a1d301ac2ab89e90ede439a7d4cc171f5135964bd81f51aca1bb43e84ed392f63b4c0fa502b92f635948154f0796c20f3c8748f069a9b2d841e78f9d1a993c2e5b090e91e153fc65b08f9d1fe13b465b080df1da13bae1e78eeb08a616728fdc3cf1a9a037c32c4f2183a23c8436a4f9b9f3607427d6cfad03a147e60e8831d076d47de0e885130b7547d6164886d0d7214e26a5c2c910da213c6a54ed585921ae40a04f73866a3dcc4664d6d866a23346b683bb0e753b8e77183349fbf0cd41dd83489df70dd42b88efb15c6019a781c375008a3c0c2644d3186ea13f46984d339a660dd2766cecd06b60dd279bc17304ce355479b4d799af20a3c0b94f1d82e6355478e4d2f9a5e1c441334f8184ce3e047ef4d5985d2020c6ac8a4502693fce17488871fe63b5277ec2e91dfa04d28f9c0390da947c625380b90d4222fa79acf35094d3d7605c88471eba22fa7decfbd01713c16782864f0ae147be3fb85709e73020c79c8d229f0727047c182289a5327044668d290c753c5678a89c0a3db270402a8092a3d7285c1144edb9db608a28f4c04509fa1f0a821c045132e255a7b7d0431edd2fd640e866917e935f640e84ff1af9479e40e847aa3cb20744794da98cba0fcc6d44b7f8cba02bc5bf51e38cba04346be51e18cba096a8efc65d1625477632e8784a3b7197405451d98cba0a8a8ebc65d04c934260ae88fb1a1133ae0ae85ed19d533360ae851d199947560ae873ea3a705745b751d182ba1ac28e7c53d03f233aa8e6c53d024a33325c0c53d15122e026e9c53d10ca374a8e5c53d0211472629e8692a38f14f43ac51c58a7a20028e1c53d095d470629e84b4a37f0f6419b8132a37b0f641f68cea9bfb0f640428dfca3770f6437b8b80a3730f640688dd2a36f0f6414551b587b222028d9c3d9054946c606e89871b5146be06e816b17e92eee06e89191775408606e8353204146b606e83071af946ae06e8aeaa35303743aa51a781ba06b28d2c0dd0499310e55389751885468e55385f71b51468655389fb17e93af6553856d1d79467e5538278a33b2a9c0b1519b954e1d4a8cccaa706c9465e2f5826f1bf946562f588c11999464e2f587e5218532ae2f585cb195546462f581c51ba5463e2f58ae6a31b17ac156518b8bd6291a80dc403004e406a8c4c4030cce34228c3c4030a5a04ca8c2c4030712430a8c1c40310d232aa8c0c403112a2e028bfc403041545f620180eea2f7100c2aa51798806158a8bbc403164d412e390832d2095414e39083c520a545d63908287177545ce39083b8a2e31c844f1516f8e421c9a8b6c72108c945ae3908872a2d31c842be51678e42181a8b2c66b07ce310a8b1c66b003236a28b0c66b0d1e2eea8afc66b04c63af28aec66b13c240828adc66b133235f28acc66b10f9455e33582d2a2ab19ac3ba51538cd6054a8a8c86d055e0d128a7c86d096214e28a6c86d159e352a7fccae90ea210bc0bf501795d21d4480b8ff8a297230c4fc8d08a293230c0088ceaa28f230c5418dfca28b230c3118ccca287230c1608caaa283230c3a28dd2a27f230c26f513d8542412a89dc49f209544e647f8ebca26f27f475e513582de3af2899c80b1d7944c63ed8ebca25f03c4621512d83da310a895c5e7188544a61018da8a24f2d3c6d4512586d636a2891c26117e944862308bf4a23f15945fa511d829e408288dc549204144664729020a22f191c81051158cbe4082889ca1f177544460c88bbaa21f164c5dd505588b64152886c8a31af9442e03b8d7ca21305a4684510786de3422882c5691a11440e05d8132a20325f467550ff88d637f287ec9b3199943ee58890c2a1f3072c65550f794be32aa87ac2f7170143ce3658dd2a1e3083c53050ef927602f2876c9810bad43ae2588140a1d321bc1b14d4d9652) (ReplayFast.packedGroup 6 0x3bcc9c390e7046241429c3c00f25c94e165cc8bb31762201c8288231049e4e0e6c09364a6fb27c49be4fcf9fca19bc7e78fc0a70347e47b28ee49f9f2ef46a48c6f1d2a3c4c7b28f5b1dca201c57b91f91a9e43ac8a78bb11ff230245cc8fcf17aa415a9add35b1dd94dfe67492d8a6fb3c648e18cd919ae31a49bdcfb721220d0c6ec53779e263d6c403859f1ed24ddc6944fe7993e35bc2238ef7193235247b6937118323f9c9b593611dd2327c6b784471dee32647228fe519ba335c776937b257e4ad48778b33012a401c958935b23dd4dee7228cd719ba3bb45de8c9f1a9234cc80390ef045e19bc7b28ee523f2353c875914f1666025477d935b1d2a2ec46378ff926d64d847748d271f7a169c403936b26c22e6473e8f229fcf4de408792b5229e34cc8fc90071dca43bc7f38f64a6f335bc2238fe51af23c9c969d2d31a654d6e70d935aa6ef14bc6069056a6eb2ffc09b904ea4df2ffc664c13720ad4d6e20e8f0f0252474c7a685231c2631bc705935b064626b46928687249a3324937535b9c164d6c7cf8d1326e71a1c6925371a6d633a48f59042a6df301c25285fea6db352481f8ee51e1247e460384a51d8a453a9b5cfe520163b3480392d2a6d346545ee85eb0dc23b3a9b3ccdd19ae387485b53658ba6442a937d1971b2249ba9b1d25b16ce43429b0d0f119d23e0a9afcef712d243bc7528f690262074c75d925500c237347fb535da1b24764477535b99ba336484e53598bf2249c8705357994632848a05355a5522d1c5db8bb5175e4a348f98ca3194232647c491f51d614d4e60c8d430d014d4672f8680a69f301c605933b1e114d361c2934b88f24382982ce170dea28749309304a467059439292551b3a48ca9a4c73d0c1244c29a3ce0f174d4d1685a9308a6873c4c6808e64a683327464d8dd2a51b453c9468d4aa67f2ebc5da8f211a8d4cf62099216a6773dbc7b24d159a42345486f4d51994a4622733d03f1cce35448a053399b9641d299bd1f71f36453464c8a8d1a8d4cd649a82151a5933b67068e8f84e633441b38c8d1d2a3f346a9892d18f62d9c00991491d1a3a3c6768f9c9d1f388c6728cdf19fe32341b38e8f12c14cce1398a0b229e405a998cf39200e1d3469984471ea24cbe77b8ea4a65b2e545aa8eb4a18f3dd487190c709a60e2c8b58e3ea18f3dd487184d3218d4cae72c93299ae648fa993cf211a8d4c9666882731c1e2cf46a993239ce63e72990c5f913e20b9c84b8eed11923cb2765d1f71f363c7e64c8d469aab35540fb87cb1e3d348e691800f0ba63b2a6bdcd7b1a453d267a48e58a58b47e4962531f9dd23c5298ed0071f0204bc79c531b9b9e4b5a98cc8e1047e4c5e7938f38a62b1bc483d53139b72420a988cdb724314c3e0de9218a61b49a40489014a617323c92d50ed9cd643b4772930919323c82984d1f91d4d4c1e613911ea60b176c7cf530389e611dc97f5301801e3c9a97fd1f31d4d4be68fc92f8a5fb383c75c52fb9f3647dc5d48d46a5f3352c978914ca5ef43ac5a391f317523b5297acb7716f64bce59190e8a5e32ea47904ecda0163b3480392efa1de3d42976c9bf24a94bae57b8c2d0e7a160c8988d9d243d4ba63618ebca5cf374492a52e5973a4b8e6c4910aa5c3406c22890a8a5bf101c89852dd949a34d27c5c5a71f154b6e72e8c3d1cc14b6676d91e8a5af438c7c684d31c7d4b567508edca5a743bc95f52d195ee169c8d58e5d1f7a00a46e391389c87232472152cf9e2a4b369488c411dd14b2e8fc8bb5175e4b12964d14f23ea32648f952c79822304c83f87df20f94b168a68d4b19323c82961cc171822309c2c352c1976a3e6c5d78c9923ee351a95fc22f1ea619bc95ecee725294aee6ed9092a57335248a452ada55a399295bcbaf1a8e4aa45da91f31d4e352477e8f210cde3b9a95ad2a9176a47cc8a6914f1e423524953cee51dfa4a9a959cc9119263962958cc3f18764abe7de8f63255b340c73052ab8a0a22ac6938f2298d73dbc7b28ee5176a2ebc7359293a5263c8280bd01718d61d443b7817e98d7319c6358d38a55340ac7d652a78cde3d92952ccff1d554a8e3e7801322f235cc7e289031cb14a862888577253f434494ecd751cb13f566ed8cd1191e34ec7ea87d9253719ec92d5299991e384c64e8ce719fe3aac8688d5318f619ec6e9923ca52f381c8ff5295976a2ebc6a75293a3f232647534e5797722edc7c2824f1cad4a4661f8c3b0b4e3ca2947d28f176e2ed45d791f91e42328c6508c991f123a9c758528f976e2ebc7358d47251b327464d8eb11f114a2e64687951aa54a266678cd31e12399c6a88ff91f113e8e71b89dd1f453cfe71b8de11e7d3a265de8e131d113516035855713d22ba43a882af11ba1f746a250359c62392c81a4f4b9c5637847a54e779c62335473b4e57964601ac72b52878cf2388c6048fcf1f4e247a7e6ccd11c563f32873c06b0aae27a4574842f21cd4a16035855713d21d440268d449fab33447068fd4a507370c71884130ca93d862bf8e371ec141666c7881d001a4162940cbdd103a1b6c578527f9b1e19745af9058a4fb364432e87ed0ef93c46622815d15763c4293dc53d10f63b3a93ccd9101ba276c3be527797ba03740ec8af0a4eb364455386430ef949ce5ee8aa714d62bc2938c5eb149e033285acbbd0bd6)))) (q (q (ReplayFast.packedGroup 6 0x34149d7545395ee4ec46d38d9b243e48845f58c6328a34d24696544f8d86350aa26c5a3210a2f4c7ff54118b5e101c9d6542997662ec4a148fff1b025042a25cbb317620974a0b941b049d4ebe68393aea8934f0ca01544797662ec4a0b824f1b024c4aa22d1f9229d4b4e3a684471fca3e047b492d2a83f35248fc914f1b72353c94a9443287e487c910908517d6143c5e881190e2622cc7bf91d90e7a507c75e544382b6466c389908520c61bc4a20c73d1efd50fe6a491f91a9e453c5ec8db9244150f674390dca8772ff46dc921ea813421483186f12811310e6bf9313147e210c60c8c42a873361c42f9114a86f386c09491d3211150d62a08f74a85b327ca164ed99db24372a19cc13182241fa9dfcd49252a4c2464f8d3298d73f946a48f6f1f8231ac11790ef200e34cc64f93bea8634f9ca008f64a85f4f945a390eb1daa47e464f8c991dca47cca16cbb5280550ae4ee8f26a85336f484154279afe4ec2a12c43b1e4d508e9cb8f76a8433cc4822541f9b4e4202a09d413210550765d98bb104ba4f945a38c6f18d2505c6a2941b9b0250665ce9364a82f07347ff54159a0239929bad3751a9d504e6e08d26a8230734127540fa6763b92a06c43b0b22502e2a28f2723de349c6c189591b824202a04ce610e7a350aa03cdbb1abe487c73080291a85501665294039a663d94a00d0070cde43bc11753ff9c8e17e488a8d871af14e3e8758f65271d4fc681f8cd919ae425c8488b071c9a4fc29fecea5045d4f1e57b8c09172e4f1c90f53fb9c8e17e488a8d871e4d4e9e7898f5b15ee3b8c5d58d4918de3a54875914f1ff235fc6dc8c09172e445490f8d5f189a34b29fcc1b521de08bc33793f91eb62bdc7b28ee5274d4fe69b593610d3e3c8a9d3ce311c8a35248fc914f1b72043c04a93a7243d4d6e64f8d6f088e337466b90071e4e4d6c8f753f783423c8a9fac93527e708549d653f19e1236dc90d53e395ee201c6048b9921822f549f19215265a4fbe6cd910aa7db273c6924c43a3362ebc6bf8db922ba487c6af8c4d18854fae99a921ea7d337ec84453e79cbe3c5c69953e5a0563eb29f1cb9118de31a45d8823121cd4f862d7840713424aba828c7f3020d413e8278be920a14f7e9b593611eb64b347898f651eda19bc11790ef200e34cc6828d071f154f765cb905ea7b7309c27b53d98d864f4a9ebc4bd27ab373c89853d1a6d64d849e88ee8a7a735fc5cf9114a7a3487c6af8e611dc6397410a8f22a79f30b489853cd9b7a05945fd9219037a093c9e5cd81173a0fac88553c99b02093a9e3cd9b22294f1690f8c031eca3c229e1cd071a0a4f0677193b9a772399295ecd49277a39aa9dfd3bf194a4af469953bf9a9239ac7b28ee5277b3c845d49308a7773d8c7de93b9986e39829dbcb4723ea453c9dacba923e54ece5fd8ec4a7632e7c56b9114a31b2ff44d3921ca75f18241d493ad9cc239729bdc8ab1d2e2f6483052ab984e17fa9d5cfe51a924a548fc8d4f229e4eac94a8d6f088e3bdc7228fe5021e2a5404a92ab274e4cc47528f6d045e3c4c7e08f5b1b724e2c57b8a7326f64882955d36b26c23f9481f8cdd19ae4aac81f8fe51e263d6c57b93ad1e263d6c0b28d6f088e3bdc81f8cd919ba335c8778ea5200e3c9c6998eed13723c649d785370eda42447268ec51e12463499d53af8ac23eda9d6c22f0cde3f047b28fd11fe14aae7b68c191a664de49988ee9200e3bb487789b9045e3c643378fc11eca36e49d193a51c9a3b1478489a31f7a4aac2d38af7243d4eae9b8937f1a66401c877822f1f8236e469493a9a6e23c4c7ad8af71816357c90f82151fed4e9e6b784471fca337466b93a71eda3c4c60c8d2727524e941aa8e791dda3c9c877822f1f82302c69453a7a52a3f9481f8cd919ba335c6999379200e3bb487789b9045e3c643378fc11eca300c7848561274d4ea681f89a3269e34a29d3c76d212d4e9666c8cd7213614dc84853a382ca403c9ca88ef243d4e86613939f8fe613da9cece7b212d4e6e5cc8eb4a06b2ecc5cc8c091b8640d45d98bb1173230246e18bd517ae08c490e824f02b60d7c8cd8d8d24d22fd4389939aa06b415c3c587f9163e46948cd80a3243e40d46cc8a9126194e6e5489060a733304c6089060a72f3cc47ce5393a6d64d847748c09177a353c9c98137134e4e5490e835f1fea413a9cac5a70c120ea47945393900e302409b904ea72349842ed9088a6f74e2c7b6850f17b2418439e8ff6a31b4e2c7b68a7315ee48742878bd920c21cf47fb538b9eda18241d48ff6a70b327c7ad8f131eca3db4764c66f1a663b24117538f9dca47e27e7cc9f1ade111c77b8c991c8a3524789902b1eb63eb44038af7168e3f3c11790ef271e3f3c1178f131eb62bdc64f8d6f088e2ef472293851dca4cec6dc8d291816357c90f82151fed4e3e8a7915123f247cc9c48ee5267630249c78bb317624e247898f5b100e31bc634937d1d4a4e2c694538f8cae4e3c752938d1a514e3e66c8cd718d227c49c782b301924634795937aa71f302464f8d6f088e336c66b88df1a022e64692905717aa14bc90e8f691caa273c870538d97662ec46378c6927173adc8738231209d4e266378e9518d24a167fc8b7716f62df49425385900e3bdc6378cdd1d2a31a48fc8d4f21d62ec45d98ff917324e14752937d1372) (q (ReplayFast.packedGroup 6 0x482c0058fdd238a480486a53eba6fe224c1b38c271eda30647b2866f045e43bc6458f171ade111c7898ee31eb6336c66b8e89214637ec6ef86571f663c9c8e08e6511be373c25e8cc522624f2c99a933aa94b4c2477294a5290a4ceca578f0aa94b3db460c8d4926123b947b2866f045e43bc7898f5b12d23c5c6b7844720563b8c6748c691a52309c64683671e163004a528c011eda30646a493091dca3d94337822f1d4e3c4c7ad8af720563b8c9f28b47266a4faca4e940b243e47d48f98daf1b6e3594a548eeaa94b4cec66994a51c8a529c7f78e65186e398449085352416002c1e58f711fba3d1c8e191c72396156c6a990d521be2ab42fc92131ed23c9c80d89ab0fe6526427b8d271c9a382c2a2834f024652b46ea54a79a923a9c9848f6d1e263d6c12e902b1e2e4f945a38c6f18da43e48f98e831cb640e48fa8e0728523baaa52ccd306ce323460c8f6d1e263b8ca528cd31eda3c5c6378c6d18d243dc87c8fdd23863c647418d53294e396c81c8e071ba952be72a8f6d1e263d6c57b8c191dc62ff4a03921d1a4e046c1858e60a95b3f145d354ab9d3242a2a54c90319a2242481d8d751aa5529e6a493091eda3c4c7ad816520564f945a38fb7274a1db41bf8e4d1dd647d46de921aa94b3fbc7328c371cc214d449090a91d32482aa51ce712415528664590b51b16377c6ed8f27229e0c24a0e549f984e3db47898f5b12d230044df8dc924aa17fc44e8955088244c47fb549d984e3db478b8d6f088e3bdc7898f5b15ee306477193351816501c69385451d4a526e41e9480a933372c61384bd292f1e8c89854959b06524e5328f8ca81b3a248518dfb04a63be47cf547394ca41c2a37d03f1fe24dfc449948d06ce3db460c8f131eb62bdc6948ee31a923b948fc946f229e4fac64c8c8b1fca40fc66d8cd718d251cc7848cd1281a08bc7e094891cee381c15990df20723a440058d251fba4714a48c9cf24024352a39cf6d1e263d6c0b2852b276551be7b68d29184e322c9bf8f131eb625a460c903f19b6335c6ed836711263a2492d90b5069e2d9c3e382b31a4e3a4446f8e65198a1e8c6e38d531cb644c448482091e124d3c05b85fea91f3464854538d86fe35a2a05d33523194f2e73b90a2a81b32646a48e6b1dca3c845d98bb119164dfc7b68f171ade111c77b8f131eb6097460c90ef200e503475293cb1f92502c6458c691c6e16440718d68a817391421d940aa7973db47898f5b02ca40fc3b68f091b7a2fec90c81bd2796093aa06cf171ade111c7898f5b289639144528f2728c7377c07f8e88a8db23841bf8fc8a91b4dfc9f28b47291a51b4a318f6d1e263d6c57b8c191dc65034a358d2927d64ceaa06cf6d28c63c4c7ad8807281a2e646948c0d0342417aa36ced527122e647b68f131eb6201c6948c0d0342417aa46d3e5168e52349bf94631eda3c4c7ad8af718323b8ca368ed71a4e34a4a359477267551b67b68f1326fe518c7b2866f045e51b47ad8807271a34a4a478c27191e30647b68f131e2e35bc2238f650cde08bc877946f19323d6c57b8ee327ca2d1c875915123e6376c92d923d216a1f1c8e0852328e63db478b8d6f088e3bdc7898f5b12d240ac66d8cd71cb6331466788df1dd638f44f8936f1d4951ce99d8c0b280e487c90e8d271b3a143c8168e6128e63c9aa47d389173230340d0905ea91b3b549c48b991eda3c4c7ad88071a5230340d0905ea90b5214771548b8f460d3c69354899ee242d46f79038a90f308c09884f6a90b11fc2c793b8a83b3704841535b97320a6c82f540d9932389c7b68c191eca19bc11790ef200e3c5c6b784471dee3c4c7ad825d27ca4e2487591f31a52224ca068893191e4f9464c938921d647cc71390ef1eda3c5c6b784471dee3c4c7ad8e3d13e23a949ad941ca81b50344498c8f27ca32649c490eb23e6389c7b68f131eb6507441e935aa81b3a94a068fcfa6fa195c85153eb98164faa9add35b1f9d5036722940ca6b74f9464c938921d647cc7b68f171ade111c7898f5b1832507472288a5080211f47938d271bbe03fc9ad54838d4e1e8c69654819eda3c4c7ad8969026217faa3fcc271eda3c4c7ad8f171ade111c9af4f6b91a63daaa3ed3e9212551ee78c9096a8f304fc86d54779816501aa3acf57214551ce6a19471897a44c2a37cf5b1c8e0bd407f8e651e4e30b49ea546d9eda4dfca318f650cde08bc7898f5b100e39549c6946d173234a460681a120bd51b672a8f6d18323d94337822f21de3c5c6b784471dee3c4c7ad896920563b8c9f28b4719b6335c9c491511bb634a499a8c272676323c449923d24b647043e38e5b17ee331466788df1e163bac71e89f1124e3a947b4939f894a4e7a9bbd1c124794e3664c90ef1e2e35bc2238ef71e263d6c4038d491cd647e479090eb229e4e246ed8b991a5230340d0938d1d4a323c44988e126ee3a22a31cf6d1dca47e48759463271151ae23f858f1a4951a60de824ea8c73b946a494632611519e7039038a8cb40bc78454639dca35247358c991e423c4c7ad8807207e2e647f8946197fe517e09b90c0a8bb3dc481c545b8e6e3f8aa2ccf650cde08bc87790071a66341468393aca8af3d94337822f21de401c6998d051a0e5042a2ac5af080e34b29f5cdb927d54bbe9698f6925dd4ebe5d78f650cde08bc87790071a66) (ReplayFast.packedGroup 6 0x36e4a2394b71d12428c9bc8def1bf6362c4f5940d21063ecc68489ad12623beaa23ce45288d531e6ed834f1d114e366018db71abd514664c8d491cd6398ca6294491dca3c847ad8807177a50bc9c48c09273552b64498c8f1d1152a66f7925aa98b3db47898c19298a52a49dc8d271caa52b47ad896914e63b8c6948c270d3e52346a18e61137e37249768ebb113e317c83053b99dc61c0c34393b8a6e71c0c9b954a9a95a3db4a54869f1a5152a6a568f6d295252cc694543f8a1e3982a62d4ad1eda531434f8d28a0f750fc83d54c5a98a40ac7858c191eda3c4ca6294511a4e4e3481f94c7045e19bc7b28ff0a8a35144a298cd3271a53148158e0b20721f1c73c8f0b295a3db47898f5b1e2e35bc2238d49207e47e49848ad728724f4c8a7902d1e4e43bc117866f1eca3fc2a29d4c520563c2c9c694c5295a30647b68f131dc63d6c6a4903f26123fc499d938b28a54e369c6902b298a3c2a9c6d451298a52a46698c99295a3db47898f5b14e63c5c6b7844718323b8c6a48e6b207e47e4790938d28a25314a548cd3295a3db47898f5b14e63c5c6b7844718323b8c69694c928114e366938d2928aa50249c6822f0cde3d947f85415a82a237aa6ac2f320c152a67b6903f1a5252a499d8ff0a8a353147b68f131eb6201c8158d2928a23c2c9eecd4923f24c2487593dca8a353147b68d2920563c2c64c8f6d1e263d6c4038d491cd647e479090eb271230349cd54a9984e3db460c94ad1e263b8ca2a8f5b12d22bdc60594a9243e041c6ce8c6128a1534e37a9366a9a33b549c454c79eda3c4c60c8f5b295a523473290ef1e2e35bc2238ef714e63b8c6a491f926124ec456b94391afe531c793914f0e023d3c752545394e62b5ca299060a993322c6a48e45012a1c044cd94c91e4e43bc79c822f0ac219bc7e48f6506fe484aa67ce831cb553362b08fc8a71b43bc6458ef71c8a52dc7938605271a158475254cb9ae64aeaa64cc8f19ba335c54394890a463bb2a5dcd49152a1814a5d914e9a5b2cdc51e8d2ca98f315c8318e61166e350aa62d4ad1eda52cc69454c39c3a3fa437a91c1249153063229090a97f385c93054bd9be240e2a5dd02d1e4d52e67fd9000a96f377c54393fb296b42d4291538d991635246348605021e3a949c6914e9d873b0c81c54b39eda3c4c7ad896918323b8c34f94551802309c08385ff088239846a18c1f29631cf489854ab9e9e3c9a7f7ce832481472e4699056a95352b47b68f131eb62bdc9c5921ca7d747cc875548d8e7a30b459b948ca7f7337466b8ddf1c3642c2a57c2f320d952b67b68f131eb62bdc60c8ee3207e4dfca5694851a5252bca4e8d2728ee4cec7f8549da93a3b8aa46cdc7226152be60c8f6d1e264dfca5694851fca52bc7e0822f21de34a4a468f171ade111c7ad8cdd19ae2e7ca1c948327f64fac7938d271dda0c2c1408d09025152b6a46937f1eda3c5c6b784471e263d6c81f8d29295a52a4a1c91cb1fde3db47898f5b18321fbc69394a11cca38747d94fef9e4e43bc117866f1eca3fc28e5cf6d1a5252347898f5b100e472c7b68f131eb65234a549439295a39149bf825d1e2e35bc2238c1920563c9c3f7823f1a4e507478591f8a943309c36194979b8e525aa54d4ad1eda34a4a46937f1e2e35bc2238c191e263b8c7ad8d4919b6335ca1c94a9289e4fac66994831a4e382c3f7834f20723c9c00590ef238208bc748866f1cca3d949ec92139dca5112a41cc191eda3c4c7719483293d52b681f94ad26fe484c1b38f6d1a5252345de8c191e263b8c7ad8fe51a925284877822f0cde3d9477291f9257a513c7e08cd31fde399461b93d91cc2453c29a94aaa95b5284877822f0cde3d947f8501b9cfe156aa27cb9f18022bdc99a921f243a366c08d9115289e3982909cf6d1a5252347898f5b100e52848e5d0ef045e19bc9c793dda71230340d093dca9433db47898f5b291a50e45cf8bbd26fe3c5c6b7844718de33746368cd729424fec7938a111dda148c0948e7919561ffc85585351a12529e70e8f10a9533db47898f5b291a50e49bf88071e2e35bc2238d4929523914a46937f1eda3c5c6b784471dee3c4c7ad825d100e30649f28b470fde08fc21d8d27283a47e47728f650cde08bc752940b22a235fc6e09082a9533c9c877822f0cde4e3c7b2946f28163b94104931923f24f4c8a7540ba7120a6ca37541d9a92453c6bf941ca80f2ff4a0354aba956396aa50cf131eb650e45cf8f171ade111c66e8cd727f65284793549d86160a049dc53eb9c8a52349bf8f6d1e2e35bc2238f131eb6097460c8fe51a924cec7e08ee5045e47e48778f270fde08fc693914f1b8235fc84154a1a1463c6e78d8eeca8cb519475f5439973e50e2a37d38917fe52969ee9388a91b4dfc60c8f6d20563c4c6a4948d294a52349bf8f6d1e263d6c57b8c191dc651bc76b946b1a4e34a4a3b933b28d63f947b68c191e263b8c7ad8af71dae349c69494771f8208bc877889306ce326478b8d6f088e3bdc12e8d491cd6336c66b8ee523f23c84a5082b31d22349473293eb29323914793843b047e3a94a25914ea7d73db478b8d6f088e3c4c7ad8c191a86344ca4c8fc71e4d51bea468c8b19324dfc7b68cdb19ae31a4a378f650cde08bc694836711264faca4e933b19a639dca4490df05663a446928d15139e))) (q (q (ReplayFast.packedGroup 6 0x398c7718d27289252346dd8ee51cca48847908d03287d5036a628c6b28a253d4a068c8b1c9639545de936b26c23c8c731945327165124a04941ea81b5034a7ad451298a31ac81f8c6929ea489c6458c1929c638f441e8fe527525314635945129ea489c6058c1929c64dac9b08ee9184e395464c8d491cd63b5ca0a82092756169c966938529de3ef477292d11b763c8468189a71ebe26fc81253a9a6e24ea4a76943128ee36dc1bf87431e1233446b453ab95ee487c90e8d9d1b76046c89892aea9c753d472a8c99298a352473594e326d64d847748c0b184e395464f8ed706ce224c9d585a729de3ef41af91e7137e17faa71d3711e2650c47ad8ee515ee538c79053ab9816309c72a94c515ee25a490f921d020e17fc6ce8dbb18c24abc7de8e612262344c25e813126f23f94a6ec43b1f8d51de7898f5b1dc6349c57b9476a44f5314635945129ea302c6138e55177a50bc9b5936127122e640d092270b4e3d6c7898c1926e23ba476b8fbd29ba36ec3fc919b29d553d660c94f51a524dc2a7ad4c529ea2ff4a0a54f59caa4dac9b08ed71e463d6c6938af71b76487aa28cc19298a2ef4a178c9918d64dac9b08d491cd640fc7749451184e302ca7a8e4b11561a7c81a93892692169c96693851dca3c84a77835f2886479c9d585ff1c9a26fc29581311f7a3c247f28e1119a253caa7ad4c518d65144613936b26c23ba464f8d4929ea511c4d5883d04122d5496993e31bb653949b893a9296e3c4a9f1d4ed27c653942d392cd270a37ec6ef8ee51f664de48fc8e5d229e373c10a915f1b721564a7554479816309c9b593611dd232646a48e6b288e53146a494e915ee3264a628d491cd653849b88f1328623b8c772933529c63c82a74d3e329d1511e2d38f5b259a4e147898ee526e247e479094471eb63c4c9b883671126169c6478c0b184e327ca628cdb19ae376ca63923d1d123ef48e0823f1b76044c7489379243e4b4425e8e5ca88f453c6dc94eb02b60d7c47794df23ce47642ff89bf288e3ef2a7ad4c518d651446058c27177a50bc64c8dc326d64d846a48e6b27122e64a6e88070f161fe458f92cd270a466c7728f211766537c8c6921f24d2366480a54f3921253c62b09422a9df53149b59361259a32646a48e6b270a3b94790918d28294e4e4848fd4a6931a7c4558c0b184e4dac9b08ee9298a2bdc5398969243e48740838d9d18c24d249c98ee5273251629c9cc27181622ac57b921f1b3a4d2434f8969020e48746308d9914e6370c6a48e6b252a3c848978bb3231a4dec93b8091223d40d634f88ab184e32649b593611a9239ac5cc9227259a4e147728f21272640d2913cc0b1b86201c57b896920ae487c90e8107172236646d78bd518c21a9488f922724c628baa76d4c529d23522a75c5a71816487c6af82151e5153a69b893a9286236e490953e3a6d64d8477494c5282a0d9c57b8c8f181640ac64c94c527ca35249f18ee5285a47cc8a78db92876357c10a811328b24abc5db8bb9279a3bac66894e9182e304c43b84d704ba327ca6290191cae3bc496994e51b16377c84188a526f153a67f2854529cd40de5329036a9cf1db47e454e586ce224c6478cdb19ae496c91e87ff23824fb686f8e9127d9538e8c69414a9c3376c0738c8f193e531466d8cd711260d9c92d923d1d121ffc8e08e4511c208fc1c690df1d223f949bc8d2514ca273c969906f25ca09a45018e571df5537e10a89351efd53760d08b9920bd536e66c8cd713e253664709096a9af096407192d31fca1fcca435451a6d64d84a288f22a82b40ac64c8d491cd640fc7f88f0b299350b4790541f9dca507c9d5cd4923f2453c5de8c9f298a4eac0878a8726f15036a628bbd285e31ac9c48a3517324dac9b08ee919323524735940d1812201c82f540da59a4e149ca8ee51e424e4c81a4fe58e9a111c77b8fe51d4a4afc9985471837a4c429f1cd491cd647e47908fd1229d5146a628c9918d63524735903f1eb6398ca248af71dca3c84a2893e3255a46347f853e3991e38f4a628e631932352473594491dca3c848fc8f5b04ba336c66b93e31a5251c49b854519cc65314a248ee51eb631ac66d8cd728a2503464592ad28a64e2ca648ddb281242d469382b3291a5052a28d4c51cc632646a48e6b28923b9479091f91eb6097466d8cd728a2322c694937106ce51c29f1cc991a9239ac73194c528923b947908f5b177a50bc9f19388a96f389c6478c9f298a398c6998f5b05b236746cd8dbb218e349c9bc8d7b296d53267258bbd193e531463593ab283d4e2e7ad8c9f08e62a1c7329379185a4e2aa04cddb1eb6531464f8cdb19ae42d4159852311be40b45fc8d0126f239949c5cdcf2691514e6458c991a9239ac73194c528923b947908f5b14e6327c3ca856125a64cc41799061210a1504722870117a34de4a5b8d26a55b3b8c1d486092559503664c8d491cd6398ca6294491dca3c847ad8bbd285e4f8c9c454719126511c6939471229e50346dd8c8b15ee097464f94c5185a00a46e39131244212f45e893791bbe3a247228ffea81b39947488fb3056637ec85a54719cc63d6c12e94c528923b948fc8c991a9239ac7908c8b06ce224ca238d27193e336c66b8ddb1d1242d411f82b326f23a4446f8dcb1cca2fe40149470a88f224c1b38c8b193e53146a494c7229e) (ReplayFast.packedGroup 6 0x4ebc9bc914f1cba38744ee93f11cf642c2910cad726d64d8477493df1dca47e49ca92cd0b4e40fc9108ca515ae2e7ca628d4919ba335c2ac919b235645743898da71b16361c6bf906120c64de48a78e490652391477d8379275e35ac72e87071c3a39e48585221a06a3fc2a27d021014540d65cf8bfd243e48746ce8d9b0236408488b8f7f275f30b489c538b95ee507c9b593611dd25144a628c6b207e3b746a48bfd27162ebc9d894391a6e362c6cd8d7f243e357c94193af0c124abc77291f9257a453c6528e111a664de4803902d029a43bc291822f1dde19bc85389031d7d4e2ea62936b26c251446a493091dca533479153dd9732417aa71cbb72809507e9b593611dd25144a628c6b1a92336466d941f1c7a538c7ad93df1e263b949b891f926124af48758ca51e4626ac0d092d327122ab409f90db033e20ec73f8e8b298a20f47f293df1dca47e487581a127123ca46138b9f0b4e38f46a48cdb19ae08246468e9121ae39741bf92e9229e53ac6bf943fa3364462a71d4e3298a507ca1f883d1fca06844d58c6b1816309c57b8e3d26d64d8477493dd1dca50c49b8938b175e40d490f921d25d2046ca2c538b9dca2bdca2894c527ca2d1c6a48cd919b63a9c76a938927163294969902b155a04fc86d819f1cfe50145db8bb9191a435486b8cd106fe502a9eed4c5283e50fc41e8fe5135631ac60588071c7a51446a491f926124af49ee8ca520f64b4c556944f28725314652937902ca352466c8cdb027e10ec86d8fc70532391c79593d327e2453aa27d3711e26513c77154e3a9c640ac785540ba3ea4f34775538ba8a25314635874d088e3bdc9f292b723e640d48c6543fa87e4dac9b094c527163b94a668f22a71753146358bfd15ee0594403941f1c7a51446a4929523f24c2495e90eb2872329483d93791a664e2c9c4940b02423f94969922126e23c4c9d38ee31af6501c9f88d2725a20d52a1fd3f9287d535e3b68fe4a9c75144a62903f257a41ec7f852d19cf240b2910cca5298a50e49bc81651a9210ec09f8fc71c8e4f1c9e98e55229e42a47ab93f0a83f4dac9b08ee928a253146358d49207e507c91094c525a2538ca6b907b20563c2aa6bd451257a40ac78554e3a5a23fc481f5221a7be3b949848ff1173e4dac9b08ee91e524b346058c27188648840ad835f0ab2479c08385ff08823dfc60f86c322bd48865cf8f290b4e302ca75921d1b36046c88c8f5f0d86340c72e52e98d862e7c6ce8d9b25d24462621cf291816370c8cd919f29d648740838d99136e4682a04cdb924294b46a0f9451298a31ac6a492d126d64d847749409194a53146219221298a4dac9b08ee92812310c83d902b28a23294764896905b22bdc6358c0b184e4f945a38d4929c64e24a6b93d1298a3294605896929ae41ec26b8f650cde08bc87790071a66304c60b8c3b187e356c815887702ca302c740890928e23baa740ce8119a23bac6db93a89d03323465294c519b2336c66b8e811aa639743e780131cc23a14795853529b63f9477892d3155a436a6adcd5b20322e747f292c311c2003c9d59378a7a347d46dc943b242a4a0c6af8e55042a044c7178d6528b24abc60a8bb7177230449e68eeb1bc2334474d93d10a6a048c9708e450fde15149bc90371fc94b8685492e104a6393c77c84f71c9a3f5a968d3711e2650c47718ee5289e4c229d5c5f9244d4ea6295922ea9c753144038c6b18162e6482f507b994a41ea621d36b26c23ba4a048ca5100e53146358c0b28a23524772929523f24c249ee8b9f28724de49ff92271c8a08fc621914ea44f0d9c6528cdd19b6335c7768fc713723d3429a91c11d224422a04c96915ee53146358c0b184e51446e1874d088e3bdc9f28d49256e4af47729035231a487490f810723e636644db8ea7173e447a81ac215126a5162a0fd36b26c2507c81a940927f1507e7ad8f22a8a7217c6c3915ca7f340ac65294c527f23c2c83dd29528054fe67f8903ea81340d49b59361298a50249c594cd1e455026a628c6b17fa514481a8ca51d92201c9c48b9920bd48865d79402a9b3336466b94d8a99b398ca24538ba98a31aca288d491dca4c249c58ca5298a50e49bc8bfd26d64d841b385f91e463294a62943926f23b948fc8af71a923b8ca668c3727b239848a78535047e3f1a9c5cd2926e1503673991fea99b3294a628ee5252a34cc80390ef045e19bc8fc903f1dba35247718e651a0639849c68d5f1e1236ec6d78db91a4e3afc8a787ef12062424816903b1dde148aa77cbb728053b269f28b471daa4e3c5d78ec8a70b35248fc930921d651ba81ad36b26c25144a62874d088e3bdc95b92bd1dca5124791522d8a0648b2a1fd45120563c2c95e53ff99be34cc9ff54f592b23bea794c5a7042a24d47945451a98a31aca288e5529ea50fc60c869f1816309ca628bbd285e32649b593611a9239ac81f90352712322c9a492cd270a53bc772835f1e42479ca2185ff1c8a14ac0988f091fca33443b694cca87f53d4a2894c518d650fc60c936b26c250349b593611caa3c8c5398af7298a2ef4a178a352712322c2488fe5122238f464c8c9f1cc64e2c9108d33289250248038ee527f241eaa06cf5b1e4550fe60c936b26c250fca0694c518d65144a7a936b26c2395464c92211e4550fe7ad8f22a4432bdca628d491cd6)) (q (ReplayFast.packedGroup 6 0x93c0de872524614f7672a948526e64dc46938d29184e30044df85fea9bb40e47038dff1e1240bc75f5385a8c64de2764cc9f298a512c722847d114a349c9fdd3fb26f135ae6df884524354b46a6293b525a235ac51a9388a76b43aca1793b523f22ebca028ee49ad753146b58ca519323b249c492d126d64d847748d49207e2e649c288070f161fe458f8f5b259a4f7c8cf8ee526122b5c8ae8da71fe23c8c5ff8c27206e4e7ca6e5385a98a35ac9c2907b194a32648158f0b298a3b249c48bff27b94e166b58c99207e3b949c28ff0a9bb457c7bf53f19b0a174ca7acd7d22354fae83782691df535aea6293b527124b449b593611dd251446a48e6b207e336466b8d6b298a4ed49c48b9926d64d8477493eb298a4ed4a7a9388a7d74af49f5902b1e1535ae2d38f5b259a4f7c7898ee5257a3c8464f8f23181a309c6b5878b0ff201a48d2919f23b2028c9f887f9233e1e2c6138c0d25a24dac9b08ee928a25374a2894c5207e333ca0a8f09273e4eac9b754dda9ba39549b985ff15863ef29f8cfe5206e17fc72689bf0a563ef47848e0b199e4fc4a628e450c8a418c2a09378a7e34dcc81c93f1184e323c64f8e4b28a2531433d8a1129123f9c6fd8ddf24964de472e8541080e4b829f8d3f1212140de2d793aaa5c3373c75e53ab880e3dfa6b5cc0d273553768d280a300d247748ec8b1f22aa1e2c8b88bb3191e327c77291f91732392ca6294dd00d2476458f8c9f298a35246ef8ddb26f235ac8a754dd9fce391c2398a871cba4de46168a650c0a161c837907f028638e27f3cee523f251446a4903f24b61f1c81c8e5b1c0e453c7f394a7a8523c22977c74d088e4bbaa7acb99100e5314a7a9414a83b1f1c6c5925aa9eb2ffc82f53eba98a4ed49c493e51a924af477293df100e4fac93792fea73f16bc9d3c441020d4b4e3029378a7ef1c0451e9084a9df327ca7752d1a98a4b449fb8ca519323b249699388a7ef53149da938925a24dac9b093f7298a4ed49c492d126d64d840d093a71e46533477253a7900e352473592bd274e3c829fbcf5b27ed51c666c8ce919ae339c78c91c921223edc1a190ce9de3163c8a552d1a5a24dac9b08ee928a23bc4a3892d09de33d6c78993711de24dd623f94a58b1e3e2a740ce4d28454b46a6293b527124b4474094c5276a4e249b593611dd251446a48e6b207e52942d38f5b259a4f7c77292bd1e422ef4a358c8f11264dd479187f9163e01a46068c272332467c8ec85ff273e53d47f289bf0a563ef47848545199e4f2a740d37117323c4c7ad88071a52303482f52d1a98a4b446528c991d924e2496992d11caa4dac9b08ee91d023d6c7898ef126e14b4e71e8ca5298a2e640d0829b02423f94969941d26d64d84a53813f19323294a62936b26c2537477294cd1e45529e7ad8f22a83b34a49b85349975e5012a6ed4c51a924a5498493ff287253749bc4ef1a98a329464c8ec9271235249ef8ee526122e5c8fc85a719ba335c7788b1f00d24d24a2991d926f2507477681291cf21ffc85190ab142214d4a538f8a9de332649ef8ee5207e4e147f853a9a11a3afaa0ece450fde08fca0e8fbc9d034b44a38d4c5194a326476493891732201ca38907b1d02417aa38cc99100e40fc77293851fe13a068158bff1e15356e5dc9404a8c3272412752d1a6d64d84a6293b527124b44a3092d1298a4ed49c4936b26c2356c96894c5276a4e249b593611a9239ac7408807274d3a067908ee5299a06847914d5ba57a3b94a6681a11e4551867ad93f6a74f53149da9389173251849d353d1a4b60d52968d4c5276a4e246a48e6b25a253149da93891caa4dac9b08ee928a23524735903f1dba336c66b94a50b4e3d6c96693df1e463b9495e8f21193e323c44993751a661fe458f8069200e46648cf91d921de08bc337939f274e53d47f29407198a333c46f8f090566214c8178f71216a3afc6f78dfb240a3c445158d24a5a34dc478994311eb63b944038f211a5230349cd545d9c0e5172a03c893191e2ef472a945119b6335ca4493cb0566151446f8fbd1a021e8c72e54f59732224c6478bbd1dca47e4a288d4919b6335ca7a8cc5199e237c9b682b31bb64d129cfcc271732224c6478c9f1dca47e46069451298a40fc49389f125a63f94a7a8ccf282a4e7c78454f5993e51446a494890a4653d48a78ddb1a9f3fbc72d54a5a6d64d84a6293b527124f946a48807294a201c9b59361298a4ed49c48bbd26ea353c77294cd1e4630345cc905ea94b4af477294cd1e463034a528ea7273647ca9bacbbd298a4ed49c4942d1dca4dd49d3d4c5282953d6a628cdd19ae35ac9bc8eed1c8a0a14a7a8ffe9ad72ecc5d88a651b0622948ad9417049d4ed69f290eb276a50ba9f8cf1900154e66a6e8f26a8df36646cb911ea7d74f945d493eb28dd4f567ad93d51cc94d26a628e470bf245746c39378a71724247ed522199be338486f541f91a61fcc823545198325144a628c6b26d64d846a4903f1dd2507c910941f28a253146358d4915ee29cc9c58c0b11561a7c90f93491b364ec49848ee5273250129c5d36b26c253149c594cd1e454e2e9c58ff1207d48862d392cd27be4e547729309257a2b5c65292211c7a12447f28ff1173e3b948fc936b26c23ba4a628d4919ba335c5fe903506be15648d591e522ba369c6c58d871afe) (ReplayFast.packedGroup 6 0x3ba49df93df1dca4af46a48e6b1e4215847ad936b26c23c8c6ed92d1191653147f293f70f8e19ec92d53e3a29e4f8c9b59361152a51329f1c5611fc953eea7d914f27c63c8c613919d00161f1c7ee8e791aa61db47848c0727f650a425091a7276640dc051908520c6317ca2053e39a924dac9b08ee927be3b948fc94fb229e3d6c96694c51fca2a54a2653fb9c8a4feca3853b3894228fc81b919f020d4676968945119a64dac9b08ee9298a46747de8095282a322ca288cd319aa40fc9d98f091bc2381c3b68fb927c6354a9d9c0b728524ecc8f286a8a9f7392c9688c8b1eb6514466994c526d64d846348ddb1c123c8c61394fb1eb64dac9b08f231bb64b446458c9f1dd24f7c2d3945119a6531481f93f70262002c3e38fdd2382496c6a98e4712123c2460394e9150e39749bc84071b9e534c2ff54fb9fca0dfc6b48d530e862d9c0fd925b1d06475472d93ab9f72343c83354d3a3ce44d29fdcc9f1c8a043c9fd519da8a2382c9b99038a89b3c8c0988c311236110c8ee9037234e22cca2653f7a8a238242d392d119a64dac9b08ee91cb63ee472a93731ebe3ef437893f715861c04389919d233e3ffe7f18c591d75501e5559052a6db4b449b593611dd24efc9ef8ee5257a322c5de8c9f1a9239ac79091f91eb63c4c2d3945119a6531481f937128d64db41b392d0a6db4db4a288f1326e251ac9688c8b19a6376c72d87c71126496a9b6d14f1e464db49c2903900163f746a9876d1e12224ca0393cb1c8a151421d94291f7a4de451f80b7233a32ba9b6cf5b26d64d8479194511dd24f7c77292bd28d64b34a628c9f1a66401c877822f0cde35247358f2117662ec49688c8b0b4e334c66d8cd718d23f949b6903900163dc47ee91c1238a156c86a88931d22437c69289cf2401523ea38948f1f3d4e16a28946b193e531481f8e071c163c247de8c07016e3b148cc8a3f285239141849384a6db352477291f9229e514481f8edd1c0e382c6ff936d1f7a3afc8cc847d147e3ffa9dfd4c526d64d8477493bf29a61d342238ef7256e4af477294cd1e4651648158f0aa8b3309c4b48c01273e516439e8dcd25bd53e63928e6ca9a74efc539945125a2334c9b593611dd253149f28d491cd6327c645902b282a534ca7c800b0f8e3f748e08d5329d2349462393ab299a50b4a778f2323e63c846138c0129f64dac9b094c5299a3c8c613902b12d229cc9688ee925a653746099456a9f7453ca7d94c50eda3f9454a94331a66401c877822f0cde3d92a7dceeb17b64f345c98bb9171e53eca2c53ab98d253e400591c525a2322ca69945119a63f7486a92011aa63fec78c91c30f8e5314a0a93bf02ca09746a48e6b207e3b948fc8f2117622ecc9e48f092756453c9d28dd4a9f7371488f53ab97f639e464f896914e64b44a62936b26c20dfc9698fe51c924eac8008f231c9e309c25284f6a9f3534ca62941520564efc4b4816528a24b44669936b26c23ba46a48e6b26ee5334a168f231e42309c6009447273e39549b985ff137e307ca5892aea6ef51449688cd319164ddca6294151a9239ac81f8ee523f23c848a78bb1176653e49e68f08a9f3322ca288cd319aa378470393c91f72354c9f1cd251a023aaaa69d4c5282a4b4464593bf12d251446698d491cd619ec3ca856125de3f94a7b8ee523f23c84a6993e30f8e453c6ed925aa9a7327c5399451298a352473591f91e420bcc9f1914f1bb6382472d90b51f72395429194d2a9ef4dac9b094cd1e46309c60087f3026213daa74ccdb19ae11cc68088dea96f36f460384a524354ddea2893771cb54b4e6458c9f298a376c1bf925b1fca391c54392d320fd4f26a6293c91a914ddea288cdb19ae376c7048fb91a4a3434687937711bd4f26484876d2791534e692908529a64b4a9e4d14f27c63f927ffcfff1b660f249e49082a7c72a54a2553bf92d20594a2892d119a64dac9b08ee9298a31bc63693bf257a40ac7729431299a4dc478583671e46309ca7094470f8e3dc42ad92212285511e6008ee528a240e46d58e071bfe35947758a4d0a564012a79cdbd243148b6851922d21bd51de60380b7243553761bf89091fca4dbc77553dd8eda3ddaa70cc011caa1dec23f858f0bfe26fc9dd53bfa5a253149df8ee528624dc4a28946b27ca5314a1691f319162ef412e8cd31a92336c66b8c6906ce224ca7093cb291239dc86f914f1c8a0acc2818e911a4a345468c920b0f8e2d7492d91b31f2a37bc6c58de72476420c716ce2d1b663592a76cfdd24914efe9688c8b177a514466994c51a9239ac66d8cd718d247e479093bf285a401c877822f0cde5054a76800b0f8e3dc47ee91c1238a156c9ee8e791fba5314a168bb317624b446458c9f28a2334c6a4903f1d92453c6ed925b0cf6354c1bf89091fca4eac78453dd9e264dc41b3946b11263a4486a90df25c23492a76d2d119162ef4a288cd329da25a40b2945125a2334c81f8edd27ba5372a76cf1326e20d9ca358893241640e473b8d1529d94b864e792009d933f74a62942d25a2322c5de816504ba5144669903f1d923f942b08d530eda3c24a148e4525c251c469493731fce4dc2a76cdf11f663492970cc070a563b127f3c89327952f4672292d11916327ca62847d114a2f429d2d4292766391472693a4a7572fec0b28d6b1a4e40b49bc8a6525ca))))) (q (q (q (ReplayFast.packedGroup 6 0x326477293091eee47e48a78d7f173e20f461393f9194a5144669936b26c23ba4a628aad196a4bbc7f587f300164704a2993fb207e3fc4600883d12d2521aa29c5a7026213dc547945322ba4de43618fe91cb93c3695190d4a7ff3c24a5b84a513de05848d4915d0cfa1b0ca1ed0271efd4a8e5b381fb1d563a0c6808fb922953dde9fc93bf28a24b4466994c519d231a46738e09191a3ddca2892d1277e4fe464693fb184e40ac669936b26c23ba4a628cd919b620f495193df20f604c44b48f0b29ee300497784f7155a393ca1e90d4a547514496893bf27f2323470493fb19323294669936b26c23ba4a628d49207e3b947f8930918022e7c9518f0927fe25a4547808f0b4e514c80793791ad637747de814d205a26e42918fdd1dde3c3486a53ffa7f640fc6a493bf19323b9498492a31e121294a2892d127f23fc4600883d184e334ca628cd919b613dc9b78e4f0fe639549778ed91cb53dde7f2837f1f92354c3a187cf002607ec8bc8f2b236e3a0c7bb8feb219e1a647e28fcc9e1b32c48534ed9955a3b62951d45125a24efc9fc8c8d1c123294669936b26c23ba466a94c51bc224249518d531bba07ec75593791d063404a1c8fb91f154fee9b59361298a4feca668f22a7f74dac9b093fb25a232347868d49277e3264772930915ae3294a6292951a6647e49fc945119a640fc9d8943927a6362c8a78e0925463c249ff8d49277e326477293091e1a4ec481f8ff11b3605945fd8725245d4fee7ad8f22a7ff4ffc7f252a399d231a49514f0da6d64d84a628f0d299a3c8a6b4d1cd24f72f7493d53ff86fe35ec7e44f0da6d64d847868f5b1e453c366a48ee523f24dac9b0903f1e1a4efc65294c51a923264772930928724de45cf929525a234a49b893ff047e489a786d14f1fe234a47868f22a54724247e692a31aa54fe696894c527f215847f25413952a30c29fcd4c527f24b449b593611dd24f7c4b493bf20f638f4815879525de53dc78553f9a07e3fc46a493bf19323b9498493f915ae2e7c94a9413184e38f496894c50f2a4bbc3f98d690dfa2a3c8cf91e7206e457438990611b4e224489a8f7e9ad33004a4353f9a07e3fc4a098e3d25a2531460083670f2a4dc49778f130fe63d6c4b49486a6ef24247ce5413a5a25314a09936b26c253149bb94cd1e454dde9bb8d491dca47e48a793f9277e3b946a48c9926124ddc8fc914f1afe4dac9b093b11eb63c8a9fcd3f91ad234a478654138ac23f92786d3bf194a53146a48c991dca4c247ad943926f24f647328e1d27a6391c12e8d7f175a2eaca28903f19ba335c9b893cd290a3c247038f0d1dda39143f79412a0033dc49255377a98a4dac9b0903f26ee4b446469000a6ef3c8c73194491fe13e6661592e6a0034dac9b094c5200253347915001a0024efc64c936b26c2352481f8ee5261228447918f5b02ca4ec46c58d9b1f323c245fd8725245d3e66a288e09277e4b446698cd51bc2242475590d1196232d472c8f991ef140069688d2906ce4dc29fcd3f9277d35a69b58f2326c14e1671e83670f2a15849b892ef1fca3c4c69487f31eb630044b49486a77f4dac9b094c5277e4e1495e8ee5286253346b493710d3e3c8a9d5ceef1f2135a69b593611dd24e1495e8ee527be0594a6294cd20564efc71e945125a2334c9f28d491e4620f47f28d69276e4eaca6293bf270a4af477294cd26d64d8479189ab25de20f47f2945125a2334c3b6900100163f749455001a5a23234968945119a64efc71e94c5270a4af477294cd26d64d84791883d1fca26ac9778ce91c0e1db481c8fb91aa63f243e7811d1d0a45fc9089000a7573bac603852b1d8935a61bf88e1191a3f229c2d3bf26d64d849c2869f1ad253149df938509223f9434f92d1191638f4a288cd326d64d846a48e6b207e09749d58f231cc6512477291f91e42453c9bb800b0f8e3f7473c8d5327f64f24a535377a77e38f4a6293850d3e4dac9b08f231cc651249bb4d699eb63c8a9c2d2d119164efc71e945119a64dac9b08ee9298a35247358cdb19ae4e1481592d119164efc71e945119a653149f2936b26c235240b28d691dca50c4a66942d29de4dc48f9946b29f64db48a794031e4653940058fdd1aa61db477593cd2829539681594c5288e50526b4c16504ba4b4464593bf1c7a514466994c526d64d846a48e6b207e336466b91f91e4250b46b494c525a24dac9b08d49044220f49778f231a524dc4a72914f17a2512a6b4cfe52756453c6b4800b0f8e3f7478c8e791aa61db478494291c8a42447268ec5180e3b247914d69a98a3f94a16825d25a2322ca288cd319aa40fc6b48e4528523c246f08e070eda40e47dc8d531a4a34347554d69a8a24b4466994c51fca50b45d98bb1191640fc6348d690eda3c249e69414a70b169c7ad93df1e263b949b891f91e4251aca7d936d229e3c8c4d5938525de40e40058f71112647042ad93eca807327c5dc9402a9f753149b593611fca20f479153ab991651446698ddb1c120dfc9b68d5328d64dcc5b381fb24b63a0c8ea93aaa6db334c72d837f1d255396a28946b1bb653929dfd45125a2334c9b593611dd253146a48e6b207e4efc2d38f5b259a4f7c77291f9257a3c84645936d29f64db4968936b26c23ba49df93df1dca35247358f2123f23d6c96694c527c64db4968936b26c2) (q (ReplayFast.packedGroup 6 0x3b748fb5017a5ea405a9a2cead25814b267a98ea0a5534aa45a38bb5175e4b22951c32120993c366ed8c8f112651ac6a7536ba98a4dac9b08f0d1c4e4a8c7728c191dd24f7c4039345193e2ef4647942f1e1a4a8c7728c191eda3d94337822f21de3c5c6b784471dee3c4c9b593611dd24f7c4038e27298a4f946478ba31dca3db4a62898f1792041499d930126fd2e8e8f990eb2712283c33c8b9926fe4ceca42889326022e8c6948c0d034250548268ea517222e1c4f8824f1f9e4e1ca12542fa05650bca1894cd280653bc9c48a0f0cf22e649b88c6b112651ac7918c27181a06848268f6b1cee52241599461298a2e64772936b26c2306477493df100e30340d0904d01ce04c49c1824f171635140219072a8c33f944f88fcf21be53a421d8d2526f2273c9c3946125dd4d16a6293e51a924d14a6293e5168e2ea42fe94d0a68b47cc8758ea725cb1bec9c453019dca306478994851a52224c6478f650cde08bc8778f171ade111c77b936b26c23ba49ef825d2602389c4f88fcf1c8a10ec2a28f271a4e360c6e090baa6033a9441e94159dca30647b2866f045e43bc78b8d6f088e40ac9b593611dd24f7c07381651c4e31a471b94b71dd6381c667903900161f1c7a391c324b6375c6ef8f9d1e4e3934a39c8a528e53c36a6293e526d64d846a48e6b1e1a4ed49c48b99282a3c349da9389173253149f2936b26c2352473593011e1a4ed49c48b9926d64d8497293b5271253142798c6b17522ed45cc8d4919b6335c6348c9f285a323c449946b1dca47e48a78e091bb64d1492d82b30a462b340ca87c71eee40e49bc8bf7198a333c46f8e3d13e2249c7f2900325de3ad453292bb00d239141c691dd27d54b9695e8ee5183253347748f2327be30340d088071d694c068f98f21229e3b9460c94cd1e46309c0d0930126d64d8460c8ee927be039c40394cd1e4606846068b99193e500ca778c8f1126376c91f8f4d1eee4de476b8fe514ca04c482692e520b62e2c12753019d4e40ac5d58bad178611dc6358d451fca23844f88e091dca4dac9b08c191dd24f7c4b48807181a41349808fb528fe395423f877b0bfe26fc9dd547f91c23824772936b26c2306477493df12d2059466c8cd72072002c78c8fb721222c1c7268eeb09ee48c424e8f0aa82b50545cc94c511324dc47898f5b100e34a460681a11d6950568f98f21229e3b9460c9431299a4dc41cb8583103631ac7538c9f191e376c8158f23184e30347b5948124b62a1c9bc8b99298a0e5c77294ef28064dac9b08c191dd24f7c40394151f86093c836c00f25c93dae606902b1dca4dac9b08c191dd24f7c4039301209952063e387d91c123b949b5936118323ba49ef89691cb639542ff8e4d026214ac7f28eeb160e3e72980cee526d64d8460c8ee927be25a40b28ccf1e163bac2959231093a13da6a2cee526d64d8460c8ee927be201c0d08c0d173241349b2824f0c5e3c2a76bc893191e376c91e89f111c2514c76b94709e1b53146a48e6b1eda40ac7868d451e1a2e647b68f131eb6201c78b8d6f088e306481594c527ca35247358c6f18da34a461381a126023c347b68d29034230345cc8f131eb6201c75a5301a3e63c848a78ee51eca19bc11790ef26023db460c8ee51eca19bc11790ef181a3c5c6b784471e263d6c403902b1dc6336c66b8c8f1126376c92d90b50f8e0d5415994811caa4cd499d8e5b209a331446f8f6b1e1552067b68f171ade111c77b8f131eb625a466c8cd7290217fc7528e4d13e2238484853019d4e32ac5d58bad1786148c78594831f86349c127902d2602442a6a2d37f11323c8469494b31e15514e72588e11bb63a22786cf6d20564f945a3938921d645448fc8f0d1eda30649c490eb23f23b947b2866f045e43bc9f28b4723e62ea476a8c8f1bb63c5c6b784471e263d6c72588931a5248fc85a8f4d05663ddc79394531eda4e2487591f91dca3d94337822f21de3c5c6b7844727ca2d1c8f98ba91daa376c64794c5112648fc7a68f771e4e34a45e58bcf17662ec471e89f1124e3db478b8d6f088e3bdc9c490eb23f23b947b2866f045e3a9453290ef1ed23c4c7ad887701ce4f945a38c6f18d24b946a28a0320da416c52d947ea8a753a473294991a4e5274a634f0da6fe34a4a598f0a9db3201c5cc829b27063f0c1275447a09a234c97752a3a98a352473591f91e4243ac2fe9388a8a33da49fcc8d320994ffe6df8d26a87b2c1ca11540b94ca181483853fb91964b4661592549eef337466b80ff047e3bb29dfce791dd9531660c94c527ca2d1c9b593611a923ba49df8c9920563ddc96893fb27be41eca718d5b2692502c78553fba5a24fec81f8f090a5640fc9688f091a924efc64c8ee526123ddc8fc914f1afe2e7c9fd8ff118024a546138ec513de05848d4915d0cfa1b0c104943ca5a34b4464694c527fe3f949fc93bf194a51446698cd51bc2381c3b692a31aa54ffe7bb93fb184e4fe49df902b193251449688cd326d64d8477494c527ca2d1c6a48cd919b620f49ff943127be41ec9a4813102ca039c4b491f528264dc47858c0129ee538427b92ef288e393c76c53ffa7f620f47bb8c27277e32646a4903f1dca4a548fc9309229e2e7c6bf8ff118024ffc9688c8d27f24efc652945119a633546f08e071e1a4fec81f8ff118024b446468d49277e) (ReplayFast.packedGroup 6 0x32645df8511170e4f4c60791fb19a240c40fd8e832b0e5622ac1ce5f1e2e34cc80390ef17063acc7a98ea11dba47dc7358ba31f123c4c7ad941b2b064cc2ac0ce5f1e2e34cc80390ef1d662e0cac0958b1f163d4c7fe8ea11dba47dc735914d17463e2469c941b1e3e4cc480b8c8d0cea1584ac68c990a222e1c9e991fb19a23a7481893bb002637047468d291f1625a457b8c271802528472e8e6108821a9c44e8eaf1c9a53b47f9558da00e43bc5c18eb323ee39ac5d18d391ea63ff47c48f1f202e19d46468af7289a3e6c6a38fd11fe6334c8468b672a0241b46bc558b8f6a3c4aac4cff31b724cdc9ec94ef1a85561e6688e071f7156163da8f12a9db381c75c53d39ea63a8476e8c99170e32346c08b9d02ca40bc8858ed3113e4f4c54690d71fe607ec6698dff0d323a0c7f55583a00e43bc5c18eb323ee39ac5d18d391ea63ff47c48f1f202e19d46468af7289a3e6c6a38fd11fe6334c8468b672a0241b46bc4f1f9b02201c5cc8bff1e3d560672f8f171a66401c8778f531d423b748fb914d2b0234a278fd10b2a4a2d547cd905f19321bec5c355819cbe3c5c699900721de2e0c7598f531d423b748fb8e6b174634e47c48ffd1a023854ac08c01173a47dc0d0951f100e549482f8f9b0df63c7aac0d017191a547c57b941b266219d42b09581193214445c395831b1a309c5ce8c01181e447c4b48165191a36046808dbd243241b4885841b1af22d5437a8e1d020e3954a765583a3f637846688eab206153b6a7690d6ab032e0c75991f71cd62e8c69c8675191a340470a944d1f36351c7e884731fe6334c846957f96ce3aac6fb925aaaf330047c589692822168cabc557d925655ec82f939b172e4bfaabdc89910364bfaabccc230bfd55ce6d89572aaef06f43929230a7c7384c6ed8c8f27c555d627694bea95b376ca56548797fa402c8218c191e2a4f0c79187f3290d55ce5269004aae346ac051556f99f242faab6c27705f64c9aab5c4f308ee4c9a829c89910364582ab4cddd026e22dcab490a5031e47bc0f784eb20a555a67128b0120a613ac8f74f4b9bba389c11f8f4a9f5b40ac7d652a397fe4a8aab3c1f722b551465ff8e3d0b3e5142ab2cd9f22b5558e44c881b264d5586082808d25fd557e8f98a8d1d4d557668091449eb322947ac555b9b8255668418a7d21b1555e6838d051f16555680590431e2a3064774530188264c0494155539ba2438aaa8d4dd0fbe40365fd8413205e403490b51f1988247c47ef552d9b1254b2aa7cf2d215955367229007088e0e8c30291ef1e4e2c046ee90a4aa97323c44994caa83f3dcc7b4878b22e6507aaa4ce831f71532e6ed94cb247d551e3a684471dee55146998ca719523e245d195431dfa19ba5d1cba316fa3ac2aa2d28f1dca3d9477e866eaa8739aca9c8baf17523d946998ee5194a3c82aa0cbfb243554fe5fd8d6aaa7b485c8d59258a3e3169c61f8c3b1eba340c8f85539aa7234cc5da8f652a773b949495539993e3b9c9845535aa6e4cfc6518ca12a6954de64e8c9b2a6b2e8c69c553397fa1e2c3fc916d23364a0c9114f978afe3e5c7b092b8aa6324ac82f907f2a5f4694051552d87a23d648d6807caa57340487e55299c7a249ca285293a52639aa5f7cdbd17f636046c68b7716e609740b290d92106486c8178a7d244627fc40692752a1630848b18bef2215549e9a28d331d5a39a2a92cbff172a04dc2fe90c0a8bf2ffc5ca945e985f30bc61a9162aa4732342b0876d281b503481855159c0e5452a90d26522c5547e7ad8f12aa3b30bc61a8da8aa372fec6de930eaa33224ca545515aa2a4a5aa8bd1ff2a2b0d0c5d354a99aa63f34a548b66a8c7391445294631af1544e2b08e070eda3f32a88cd79264310ec990550f9a02419aa86d01b2141542e60f921aaa13420c86c8a7d2445541e7038fda983b36f460e921aaa0b36cc2e790d8aa073c6484d5287826e269c9435501991e377c543925aa9ff36f481785cf233228fc86c535d931e173c6dc935d242953f690d90d9210639344ac8e45274b42544648efaa867059490d52d7a5ae4342a6ecdb717f640bc8069282a5a732341b38d52a9a7323484692d79fba38246cac00b1fd534d672e80291f7942362b08d52a02727741738c76a88318346409094a5eb36246db8ffd1d924bd496a934517fa370c1e894411c063b4c2098a4d205e27bc0b0900f22d245ac8ba915922b623bc79990131eee2f248468d351b2a314c96b8f7ea88336dc6ed92bb1cb2391471287691da6104c526902f13de05848b49159211a36547ba51a79ea650a6a14914ca33b31cc853544d97523d4ca2553f7991e11cc68093e3999a49027dacd891f694fb67dc9104a4bf364492f5453991e224c4f89452a5ab4b545c34d0d9d5a2e1a764ce6b28534b548fb4bd1941634eaa25cead1f35539675091faa9f73624a53c3d1221548e655f9238a7932c1c94b4fe99646439aa3fcddd047e424a7dac3d122b54a8e46992a2a7d706ac7af4f779b5e4a0aa68c1652216486c7198e4d213150966c494249a8b42a41a390aaa8c33d6c16c8f331eea372c6934f6b97f64c4471491eb06624602a77cc2f186a4492a12c3d11afa1b8c6e88f74970f47dc6a3538b9c1a4e2aa0ad21526031f7c90b4ba3a5ea3ac29f2c817203a35d4868542f9ea63ff480b8e6b1d42))) (q (q (ReplayFast.packedGroup 6 0x56acac08e5f1e2e34cc80390ef2b2a3d4c7508edd23ee39ac7fe8eb31746547cad09017170634e440b8f8919322e1c6c28c0f12d22bdc0b28b9d1b1a56146818e2717f63c4cacc8cd31fe634a46db8c2729de447c6a1959f0d86528490b93d51a4e2bec4db8d791c2240140838e4d094a38f47d19330ab33401c8778b831d663d4c7508edd23ee39ac5d18d390a22205c6468f8919322e1c6c28c0f2a3e0b646c690d127ca07ec7228e832b3253bc6a186c32b5e3c4c7088d27294234a2ad7d2a11bba35e40078f8cab2747ec6f08e0d19a24e2c95090d1125a37ccad6c7cf254a3ec2ad0ce5f1e2e34cc80390ef1dba32645c38b831a7215dcad08ed0ab57397c78b8d33200e43bc5c18eb31ea63a8476e91f71cd62e8c69c8ffd2b0251346a38e131bb6323cad594e51bc2383450595ad1cbe3c5c699900721de3d4c7508ed11cbe3c5c699900721de3d4cad594e51d423b747cd951f100e2e0c75991f71cd62e8c7c48b9d2b26333c7f984f324de0684694559397fe560472f8f171a66401c8778b831d6656547a98ea11dba47dc7358ba31a7256aca728a0b1c1a3784a268d47191e376c7098f9b2a3e2bdc75180511ad224740058e5924821da47f995931da556b680b8cd11faa3a8c496929900a24da4880559389e63ddaad5ce5f1e2e34cc80390ef2b2a3d4c7508edd23ee51346a3958117063acc7358ba31a723ff4ad58ea12a3e564c76855aba02e205cad48ed1200e43bc7a98b831d663a8476e91f71cd62e8c7c48d392a3e0594a268d47102e4b6c7f9900721de2e0c7598ea11dba47dc7358ba31f123634a8f8bfb1b863e6c6db8af7134e485cac28d0329de567c69455a99bb6334cad39240a5b7376c6c48d79205e540476981952b1b380cac652419c123ee2ad3cc8f00161f1c7ee925b25bb19ec6a955959cbe3c5c699900721de3d4c75095951da156968608bd52429565672f8f171a66401c8778b831d663d4c7508edd23ee39ac5d18f891b1a34e47fe951f2b02565464c8577170e303c6c295a1202e56946688cd323f63fcc6db94ef25b95696aca95811cbe3c5c699900721de3d4c7508edd23ee39ac7fe951f1d662e8c5c18d390aee32645c395a1202e144440b8c8d1f1236144b482d921a24f940098e451ae63a34ad28e5f1e2e34cc80390ef17063acc7a98ea11dba47dc7358ba31a7256547fe95812a3e15dc64c8b872b42405c2888817191a43440fd8e83002635cc9f28e451f1236145ce8bfb2b32569c7228d85173a397c78b8d331c12490472c55a79fe65614ad3951f15ee37ac6f68e031da63aac2098d0125b6485aad3d2411cb156968fd8de11c1a4ddc72c8e4d1be637746bc95851e263aac42f800f17f234047c694611a52397474e8c011cc24cc441e9026a5bb3c4c6948ee32b47547c57b8e61266a3aba920cddd1af23c4c42f9425001e51843a19330ab333d4c6d88db71da63fcc34c8f78ab43397c78b8d33200e43bc5c18f891b0a2e7469c880717fe41b488593651af638cc5aa9331209a05f4469903b1f024c74a3dc91d0b3e51eaacace5f1e2e34cc80390ef17063acc7a98ea11dba47dc7358ba31a723ff4ac0944d1a8e565480b88172b42560472f8f171a66401c8778f531d423b748fb944d1a8e39ac7fe9595202e56146ed8f9b2a3e2bdc5fd9599198a334c7f989a71b6e485c92092daab332fecac08e5f1e2e34cc80390ef1ea63a8476e91f7289a351c7358ffd2b2a405cac28ddb1f36547c57b95991cbe3c5c699900721de2e0c7598ea11dba47dc7358ba31a72205c6ed8f892a3e0594704906d205e35e476995010ed2065472c55999fe6269c6db9215242e2f2472a8df92b322fec72f8f171a66401c8778b831d663a8476e91f71cd62e8c69c8817191e376c7c4951f02ca568c72f8f171a66401c8778b831d663a8476e91f71cd62e8c69c88172a3e1d6c84680131ae639648498b010ed21d0c77d8ed32776215496e55a3a66235ac83693bb2b2235e2ad0d4e51bc2383466893e2a5b74b6cacf8d28a5b730e496d559f842a4cd472e559d902e376c91e925b1fba065486b959b98f23962920ce55191e31142398d292482044c49a8f111c2e4abaaccce11277606ac01493acab2f2a1ca654df9991e340423993f7248237e47885595ab02397c78b8d33200e43bc7a98ea11dba47dc7cd951f17063acc7358ba31f122e74403959329ca56546678ff309e649bc0d08d28ab2b560472f8f171a66401c8778b831d663d4c7508edd23ee39ac5d18d392a3e564ca728a0b1c1a3784a268d4727c7323c6ed8e1327ee3a8c0289369220d3a8e6ed924124b63cbc0ca8ea318fe396293dcc8f1bb619ec508923d24f64f8a9fbcc8f1c2611cc9fb927b2479564e7508edd1f36201c72f8f171a66401c8778b831d6647dc7358ba31f122ffc9968b9d1a720594713906d22163ad48178d791b3638f414d8ed324364cc47018e4d02fa3e8aac8ca87029a532aac7ce09102e534c84687cf002645ec6b992092b1b1da472c558b89e649baac0d5811cbe3c5c699900721de3d4c7508ed0992f2d9c73c87cf22fa42dc64b90aeab1336045ce86fb2216227c88a5583980a4cb2ac0ce5f1e2e34cc80390ef1d662e0cac08f531ffa3a8476e91f71cd645345d18f891a7236346c08f131eb6506c78f9331202e323433a85612b06) (ReplayFast.packedGroup 6 0x582a7acd85173e08245aa94f4abd757ac87790072a8e57ac87790070e9a111c77b8b751dfa19bcaa190172c024b047b28ff10e9a111c77b92b7176a43bc8038efd0cde3d947728f212bda45345ba95432a6e549cafa829b173a2ffc803900b259e19bc7b292c1187630fc62092351e12468c58f905f141638348788c1d1bc2376c66793f71e6a3f7c8f64c1d9f82160cafe9042abeb2ed487790070e9a111c77b8efd0cde3d947728f21256e57b48a68b752a8654dcafa84471dee3a9460e90eeac0357ac87790070e9a111c77b8efd0cde34cc64f8d471eca3b94790960121de401c699874d088e3bdc77e866f1eca34147c58e691fe243bc803900b21e230648f68b750e9a111c77b8efd0cde550c80b8b9d17fe580c5ba90ef200e1d342238ef71dfa19bcaa190171a663d946548ca7174634e47348edd19c6337c5ce95270f161fe458f8069233657447939605163e57443fc919917fe19bc7d3902f1f823afca7c95aeac0b3c24b0290071a6632a43a684471dee3bf43379543194e2e8c69c8a0b22d239a476e8b75202e2e74ae193310ba6478c6c98d9b2c0e22645e68bc92aae3d2c71481a32751581e6678a0b1c1a37748038c191dd239a476e9607201643c4ab4892d1f0555a66678a0b1c1a1d345e88f4b1e8e555c48e9568ac0f3afc3b481a317a23d1c48e8e58ac0b3f04ae38d9b07d6456ab01ceb503423dcab00d0ef200e34cc64f8d470cde3d947728f211cd24be47f88b7521de401c3379543202e36045ce9525163e0fac8ad55ff973a36248f18b0f1856161aafed54b2bf7391411f8be1aa5a3c9a8d1c5d3182e30445ce91551856161a91acbff29f1489685a8523215d30765ce93f91ed204bc0be8ddb18223054647945107d657e479389dd05ce2a1c84b90b5098957e65ce8d891afa1b8c6e890e297e32ffc803900b191e572c8218a3507d656fc793959793ba565aadfcb9d1b12478c587858717ca2fc4adf55f596ea43bc803874d088e3bdc77e866f2a8654dc7528f6525822c7cafa8f092ba23bdc75290ef2bee3c9aaf9ce0d1bc23b1c777919723fa42944829270abef38340be8f912a020652afacb1f0ff246640be8ddb0cde4b0476e902f2ba23afc7938e030ed227748529501032957b63a684471dee3bf43378f6525823fc46c090ef0e9a111c77b8efd0cde3d9496792c1188230fc61d8c1718222ed45ce95ed2bea1d342238b75200e3bdc77e866f2a8654dca93900b21e257dc5ce93f92be657e46de8bff1b022e746c68b771c620fac8ad91e3221a35f406b899d02c228bc5878c1d205e486c2c3922524a606842848c1f246a468c5f087a0abf319e47e055f39b7a2e745ff8d8116e6417c5aa915b02c2210c40695eeabef3c24afb8679141e3f04af99042abef1d342238b9d17fe36045ba90071dee3bf433795432a6e2dcca93900b21e2417c51a904316aa456c2ac8843101a57cc7e08db92a1157d6752829b0ba6478c5878c2b0b0d54267bb9508abe757c479a8fdf23d957c66678e070b1e578c0059038abdf40bca8455ed9b022e7458f83eb22b556f64f888e1214156e647090a0a7c7402c8788c1923da06847b94f8fa1de3c9c77b8f8f1d49570e6678a0b1c1a578c48e8f90ab5f1da470490ef1e4e377477b8ea502fa277485281951cf23bcaaf5d5eb17063accada8ba31f1256bc5ba901717063accada8ba31f123d4c96a8f51268a34cc69c95c327c63a8476e53e39c123d446998b831d662e8c7c48d391f364f8cadb8e09191e2ffc5ce95b92b023ad49988e3d041204840be931d2b763624ade53e3a9ca37845058ccf27c5570e7f9958329ca570cae655eb9ea6575aaf4c4c5212a3d84af3c02d2201579651a9056abc73d1c7dd8eb9005a473aaf0d5d102c240baaefcfeb2bbb002c5ae8f471f763ae401691bca9f3174c5ce8c2b29f150965ce86050a825092aedcf532bad52d66478ddb150e52d474f55d982b60d7c9348bf4abaf3a8476855d5991e56f2ae9cb1f2ba23e446bc55d1973a003c6c4915aa7f32ffc09093f8ab9f3e447d0cfa1212d55767dd8d669f471f64aae8fa2ab9b4d14ae68b9d0ff22c7c8cd915b1b36571c81455cdab923e6c7508edcab972384aa555c989e6517aae3cbff134e57162799214ab87282c7068c8f0ba6003c6bd8d79150e532aac1cfa71f363a8476e4fa79b6e2ffc4d384f3242a3e9ca2f55c1ab8236dc5ff89a709e6560c7d39214ab833e6c7508edcab7f2e746c6910d18564682adecd791af6565aaddc17d191e376c5ce910d1afa4664371902f1da61da472c891d032a3c64a80925b1af20e1484b90451c8a39347ba8d9d243556e65ff87f9163e46648ad8d9b25b6486c0be8725266156de7048c8f0ba6003c9988d791af605f4acb55b59ea63b22ad7d5af29de3d4ca148b75202e3d4cada8ea11db956d67cd8d81173a549458f83eb22b556ce5ce8d8d16ea0c0499687f924e64682ad8c5d31af956be7a98ea11da13e8e7469108ab3f42bc85b868b1e5953be7a98ec8ab331f64746914b1a0256168a2959597ba4912ac9cd851c8a35ec3a1885f001e5182ad0c807173e44544aa905eab032e6414d8eb4ab57397c78b8d33200e43bc7a98ea11da256acac08e5f1e2e34cc80390ef1ea63a8476e91f71cd63ff47598ba32a3e568480b8b831a72144440b8c8d2b26)) (q (ReplayFast.packedGroup 6 0x549c80590f12bd630546088c3b187e31049609291256e4ad47b291ed19163f7c79a957f21de401ca93874d088e3bdc77e952d1f8237e43a684471dee3bf487790072a4e19bca968fc11916384c80590f123da3d9496086751a02583c7848de119a23aac8464df99d4a56c454a8491062e4b1aabfd3e305ea55fc17a8c8b19a6163ca448df91a025882abfcfc117fa588c68083672afe334478494f92bf23a9479382f51bbe3874173843b2449589e6998c9f1a0a351c7c58f651dca3c8497c96270e9a111c77b90ef200e34cc60c8e691dfa19bc7b2962319c2337caa18c6717463a3c6698cd50e9a111c77b90ef200e34cc7348efd0cde3d94b118c8d203604143a684471dee43bc8038d331cd23d94b118d811dba338c6708bfb1b7a587cb0894ff2ad23a947e98ebf1b663c94721501bac4a3c22747d5571d1e334c6c08dbd2c3e58447528fd301c6391480d4e8f9e12381c74756279f823f44b05835ea03736cc80d90e4ac4b53f4b048c7b21a13c967928012abf3003cafc557f9916384cabf8db2ac4709cc33a8f092c3e3a92b10cdfb2495583e0c0960eaa5b304460990ef173a3bdc669961d1d4a56c454a8491062e41f4a968e551e4e377c6fc561f97f653e2b0ec67519a6322c709908d08e63404abf561ba0d6492ab0cc74d088e3bdca9b92b71a66329c6549617974634e2b0ac73d275d584e81895e7802639fc7468ec10362579aad8cd81173a56c2617c35f23ca40bc61756119b022e7435483eb1af9390e7228b3323de2714721560f97fa36e46e1929118825374617943b11563dcab06ce3d0f2a3da47b98c2720a1582e6c08b9d07d635f2b04ce0719aa37843e78013254a3a347d8892d23fd55a66c09007201643c48f6874d088e38f42b0879526623da47b98a95184e1fcc9d99082983b30747b4522d9c420c6c7b4861b05e6535452e873d208e054479a5425973a2fe47b983eb2aa314ac7365235a08a421a8b4d1691ea6575a806cdb918064862af0cdfb24b54f8e98f9042a2d357ac5c18eb32b6a2e8c69c9169102e3d447a993451a663b3496a8c8b27c645a47a992d52bd62e0c75995b5174634e47a893451a66570caf094e4a7c74cc47a58bf719a2334ca728ff31b6e4f8c8068db71bb6322c40b83670f2a19ec7c0925b032a563476995512469403686b831b1f0240344498a871af2509491a500d9b6e376c645959d24b6380c2dc87ff1da64034aa88e55245a48d294dc385212d4d8e1d486091e694ea6613869f020d535630d94d49e973d4c96a8c8b102e3d449a28d331e963fcc9d48ddb1916205c9b1929b1bda49ea9b1c67b26c54ea66d992f5a5aa376c5b3925b1c8e004c6b98e13150e01446bc92f529ca37847554f4b9bb6205c7048f4b1c12376c6458817253619ec9b14f4b9b661f3c00981fb22f635cc741958d24123faa94dcddb1916205c63c8e5925360652b03cc790ac2376c64588171cb256740ca84732295570e6458e13102e37846688e0d24f6567484680511d55578664588171ea63d449f1856121ae31f47a18df11c0652d476995e11af13d0e2b08bfb1c6e322c40b959d2baa391c0078d892b7548d67ad904318323c547748f231ebe309c79489ab0fe63abc7d28106a653376caf6889326514f8e6ed87cf16ce004c92d8d732b1a3b4c81781612ba235e40449188abbf381caef560399a23b1c74695e9002631f481852458fb23a349229144a547322cb025169a34e45a47a88f5317063accada8ba31a7257ac95192d51916384c669960325aa4d145fd95af29f24cc2b01d4e504e6381cb0194fca5473fcc4c793371d423b726d9cc8d1aa54e960d18e012a2d580e0d18c7b2c064342ad7d5af17f6334c33a8dbd191636046998561211a2d9c00995011e5635e4ae881611086486c7e98e4d1c8a24c49d251699b023d447a993451a662e0c75995b5174634e45ce95eb25aa384c64591692662174c8ad8559108654847f98cd31b662feca7c4db3a9ca09cca7e81a318f63b4c8688db316ce420ca8088a51af153f67038de119a64a5c7e68e8d1422565487e51699ea64b546c08f51268a2e748b48c8b2c0a53f4a7251699fe654841af83eb1af954867e88ead1f3530be6c08d8d16ee0d7c2ac91e5185e542ca9054fd97f656bc6698675191636046998dbd0ac242345b380132a023cac6bc95d102c2210ca7e55af9f363a8476e560599a619d47039513211a068cb01c7cf03f645ec74192091fd557aeaf596032bd62ebc3a684471dee3bf4b0290ef200e34cc6828f8b2b5e2eb487790070e9a111c77b8efd0cde550c80b95f517fe2ebc76690f1183247b46c28b9f22d20a6c2e9915b23c62c7c587854f2546417c7d48bc70b0e309c7b9516997fe2ebc87790071a6632a4653874d088e3bdc77e866f2a862e8c69c8f651dca33946718ce119be549c6c28b9f177a3a940be91692ad6206c7e095571c124f8c4709235163e4fe48268f691c4204bc59690db1e8642828b4cbff29e956be3378f6517523fc47cd5605a89a57aab01d44d21de551c8035235aba248d479393aba756148a60ec12f21b548d6ae8915b1e4e38cc4ee8eecabeb2eb4803874d088e3bdc77e866f2a86405c7b28ee5177a4be45ff86fb29e94d6e2e9935b23c601a2af6c17d11c240eaa7acd85173e53d482f8b1f22b6227c8ae5601a2b6) (ReplayFast.packedGroup 6 0x4292afbc17d2a4e3d4c877874d088e3bdc77e866f05b2327c6998c1518224b047b28edd2bee323c0b2902f20da3afc7938e032b2d57de78495f71e4e003c6c49552a5073afc76e5443a6c6549c7a990ef16ea1d342238ef71dfa19bcaa196192aae57d4a21955726c657d4a938f5321de2dd43a684471dee3bf433795432c322bdc64f8d051cd23d9477292f928363a9494196270ac2323433a8d811eca3b745ce816519a658148468f09002607ec5fd8dbd205e3cac74191d520da3afca688f271bfe10ec322906720714a0e3a684471dee4d8ca938f532aae506c7528561191a2dd477e866f2a86586433a8d811eca3b947348edd1a0a338c66f8c9f21de2bdc9418ef728363a946c08b9d04ba2fec6de906d210639147798e7b29a14a0e784960b19a23f046dc8bfd1fa24a0c6af8f211d7e39846a393a527624f64a1c96031cba3c9c21d9554a88734cc96092b7256a3d94b118c8b28363a948b48f0919a242345b3950120da3c9a8b4c5611b02322c5ce816517f636f490d906d221639347938e332a022d9c1aa916921ad582e6f08561191a19d466a8cd32c1240c463e8c7b252e0f6c7638e8d098a565487e8cff0ee23ec4af7c1b120894a8e198909aa0a3309c6009050ab83115c86d4f4b8c8a386c85656279f822a347e89326abeb549c7a990ef0e9a111c77b8efd0cde550c5ba8807202e57d4b13874d088e3bdc5ce8c9f1a664ad46c083eb2215589e6a38f651dca4be4a928f20a6c7401c8778f532bae4d8c80390ef2c4e469c5c18eb3289a53bc5d18d391ea64b549a295571e964b5440b816525b6472a7a5d4e519a2570c7a59330a3972e741f5910aa897269ca255363a00e43bc7a995d7200e43bca2694ef16ea405c7a992d52c4e469c9a28ecd17063acc5d18d392aae201cad58bff26c63fcc8e593312b023e6c7508edca397376c57b880702fa472c5ce816525b6570488551cba9ca3834ae591cb09e63e6c7508edca39738340be8e3717fe2e747bb91cb1da64c743b4958d034624747a38b811f76388482b8a351acd472e5ff812123954d8e5ff92d5268a201c9b18e091c6e05f483695d4a6c74cc4ac08f9b1d423b72b13d00721de3d4caeb900721de53bc7a9955716ea589c80b8af726c651347a993452aae506c9988b831d6653bc5d18d3925aa3d4495195af29c94d8ea908ff2ac4f401c8778f532bae401c8778f53100e54947cd8ea11db9555eaab874d088e3bdc5ba8efd0cde589c9b18c192bde589c5d48f9b0e9a111c77b8efd0cde3d947f85363a89a43bc80395432c31555eaa3900721de2e0c75995b52bd72e8c7c453c59c5636dc9e255efabde319cb138ba91f362ebc3a684471dee3bf433795eb289a3d9487790072a8634cc5d18cdf19c23234aab8ced06ce54b4784933117f653e2aabd5eb173a1d342238ef71dfa589c6c295ef17523e6c76e8ea1289a43bc8038baf1a663b3487891ed1fbe34143378f651dca2ef4aab8ad726c6205cac793312c4a3c245fd94f8ac4b334c66a9624ac3b3004a7c53639f8255b49b1915d0ab240d2af7d6270e9a111c77b8efd0cde2ef45d48f9b2bd657bca268f651dca4be47f88baf1a663b3487891ed1fbe34147c5874d088e3bdc77e866f1eca549c6c28b9d1b1a2ddcb11961d1b0a2e740468ad72c16446ab0ed5572c3a0d9c6468ce519be2e746698db316ce58247458f0917f650947b988df184e38ccaa8561d9f822a34b0e960b06bd57beb13900721de51328ebd00f23b2475c5b98dbd2bdd48b67388feaac37334c64686752bbe42347848b6703f62fec74194251fd637b48a2561d97fa36e46078d5f28763ddc79a86c31892447493e8da8a2d331f482256278e9a111c77b8efd0cde3064b13916925823d947f85169a2d243bc8038c192c4e1d342238ef71dfa19bc6998e691eca3fc2a69cc27107a4dbab06cc27180e12949b790112435589eaf58b7522d243bc803874d088e3bdc77e866f2a865864b138817201643c4b068c3b187e4b0494892b71eca47b46458ddb1fbe3cd4239923d24b642d47ee85431ee64fdc78494d31d4a1584b0e90d718f24ca2b0ec4731a02322cb0e85612b3a37c4708961aac1b589c8b490ef200e1d342238ef71dfa19bcaa18b752c32319c5d195eb1a66337c6708e691eca5834646836719da3c245fd952d29f24cc2b06d16921de401c6998c9f1a8e1d342238ef71dfa19bc7b28ee51e42402c87891ed1fbe34147c58e6919ca338c6708cdf2bd62dd4aa196192c4e205ca9395572c1a45a487790071a661d342238ef71dfa19bc7b28e692bd62dd4aa196192c4e205c66a8cd3245a57ac8b490ef200e34cc3a684471dee3bf43378b752a865864b138bfb2b1e53e4998522dac4a3c22b06cfc117fa55b49b1918d02b60d7c8cd917323ce1c4c646960d245a435c3e78b6700263a1473c8d73288643bc71b8f8f0a82535460e5443a6621244a7c94431e123834aa653f79bc233449fb552d902e238485086570ab63f7477790d718f257b2a69cc0129f158966469624ab1f32346698e0919aa341440b958f29a61584846936d1bee379c3e781fb1cfe4a947c9917b23aa4404904807520ce1da445e90beaaff5804817562796ea45a487790070e9a111c77b8efd0cde550cb0c95272bd6589c5ba916921de401c3a684471dee3bf433795432c32)))) (q (q (q (ReplayFast.packedGroup 6 0x36dca9693e31e463d7c7de8c27016e046c8124c1da9f23ce2aaed1fb1bc23344139955d19463284a778ba31a7209cc6688de1191a3d4c7508edd1b0a14449a28ecd173a2efc2b090310f9e2d9c009901f22fa39e46b98e8d1e564e9476996091fe636bc2098c1d264235e442f943f266e15dc7068f86aabb3ce4a838ff32aba43440098e8d236e54249c58e0d27ca4a849bb892d069e37cc952903caabb09cc6688c8d1d423b748fb8d850a224d147668b9d177e55749c58e0d254237740d1892d1af23b4c42f8d671b5e104c13b943eaabb174c6c28b9d229a4cdc6dc95b127e2478c1af86c31832357c896550996e6453499b8db92a11541e1398cd11bc23234288950728f643444968cff237a004aa1fd43f2429307660e933704ee3834aae4c1da42a2bdc2ac8f8b22ba2b5c9f156098a2233441398c8d0ac25824818501f9c2a340475553ab9bda37dc95055559b6e36146078b9d1b1a2a3461791d7242a4474548889f2246443457d91992019543e2bb8e0927ca4db4af692a10e8637dca87947aa45b1a6491656078f4a4222a84d5b10cda1aa41af9508ab1f023456b911caa5b3c548215235ac323d4c64c8b871d423b72a3dcc8d19aa3aac86855118ba6003ca889330a537372492c4f79ac32328c65094ef174634e47a98f792bad4f8e60c93e29ef33de44039619285e2ffc7a99527268a2e7464c929b1b0a3a84885936520da4fe476e95a119da11dc7f98e0928f54a6eb0c8f5319322e1c7508edcab7b24740ca8f979e323e5a894cf091bc2282c6678e59123a0e547a38ffb1ad23a0c94b818305fa3fac6418cb921b551ee7c08d79266235ec98e817d1f220b9ca3d529d9b02442a7bccf532c3232846518f79253a50ba7bccd39174639ac75691f69de32f1ca435595973a57448ad8d790ba637746bd90a6a6b72e749ad529dac323d4c94e8c99170e3a8476e4fa98aee04fc493817d11c257b4097891d1dde3c642ad9097070a428294ed619253a2ffc7a99527200e2e74ad58d8529ea2f1c7d48bff29ea11dc7f98e0910363d4c7508577268a3b34652817d2b2a05f45ff94f508ee3fcc704881b1b0a303c2bb85a71ea64d147668b9d24a606541ca8e831de23b4c1f5957eab2b47ec66795951ef232e489489f111c257b448e8eef1e8e3c642ad95152b7a320c94d5129999e382481c955d22521f627d4cf390536174c8d691e30fc61d2c03493f91f5230ac2c34de5a1e247b42c78f8b18323dcaa43c29b173a174c8d687e30e96478c03493f91f5230ac2c3559582fa15dc0058b5d1e8e35cc7c3955c9de338246528699240a3bc4894ce551cf23d6c5ff8c1920864f8c78a914b1ebe3c8c6858d0f184e06842208e9f020e35e4ae88a8ea4a72e746c68b771f0e3e4481d8c191af21d0c9f1800f1f7a55fc6be8dbf1b96494c894529d97fe58647a98c992aae33b47508edc99db47dc5c386fb2299555e64c94f5170e4b2476e5619ac3256d6aa3900721de2e0c7598f892b6a2e8aacccc2b223d589e508818322893dde5fe8f76a0cf2bec8025443999e577a916ccd31bfe48b46a95363aa0206540be94b51be23e42b0cd61926c61d342238ef71dfa510ab09c5612c25510e33794431a6639a47b28ff0a88719bc9608f651fe158663a684471dee3bf433793632a862dd4b0c8c671746549c7a9944320ce589cacc8e691dba338c66f8e0d19a2378440b90ef2a4e402c337955712d22bdcad5874d088e3bdc6468ced2c4a3f045fe929d1c1a33446f081a31fb21f641ed8ec71d1a3d1c7c9917b098a1ef448e9594a53b3afc6d79301253a3a94a4380131d1a3f644968c7f237a4a946f98d731cb1521e3a684471b664a2c71e94871ed14a766468cd1211a39ccaae55999c1a33446f088170e9a111c77b8d33256e384c6458ddb2b3249ec63f929d1b6556666f0959917a1481e59e8a43229156560098e790ed2205c6469595240e34fc85e8de91bca379c8a290a5142233fc3b89031229242dc63e8cf1117a124c91a5627a8862dd49b1874d088e3bdc77e866f2a86586483395271ea6555cb1395570e9a111c77b8efd26c6510c8338b750cde550cb0c88172a4e3d4c877900b02ca38dc64685612a5a2dd433795432c32327c69992c11eca3b74784958f1bb6327c2b08c8d102e380cac6891d1fba581c86b558fa05e3afaa96d2b71a66337c6708ce31cd254b47b2958f1dca3c247e095552ada306482193c31e2a4eac0078c2b25ce14ac79153ab9e4e3e3c9d58ddd05ce26e46f88c97238236cc662901eaaab2fec3a684471dee4adc6998e691dba338c66f8af71eee57dc75f96031c0650e49d556279d4a589c95b8d331cd23d947848bfb29f1589e40b90ef0cde2e740b2874d088e327c6ed8d3325823d9476e8f0926ca36248178f271d7e5634a808194abef2fec6db89a72429419e9b195271ea62dd43a684471dee3bf43379543173a555c403901717fe419c3a684471dee3bf433793632a862dd4a2195271ea65864aab817d2bee4adc6998cdf19c639a476e8f652c4e3c24706906d2755419e752829b0ba656048858d8520ce580e6a38ee71e41419e5ce85d309ae327c6998c11182e30ac2c353ab9c6e43bc79393ab1f1d53465ff945f2c0b53d4993562782fa38dc8778165205e41b475f8f271f1e380c3b48ddd13ba554e29195979dde) (ReplayFast.packedGroup 6 0x45f473c8f2b1ed6060499090429fbf310461f8c3b21de401c80590f123da3f7c79a90ef200e402c87891ed25223234288866f1eca4b047f88ee5175e2efc77b935b191a14443378f651dca30445d78c1521de2efc33a856128564b043378f650a2219d42b095311e12340470a92cd191a3fc46088c1521de401c80590d70f9e2d9c009917d1cf23cacafc8f2705ce1bd470e9321192e54b46fb960f2be23aaaa15d2c521ae004c6b995f9285640729adcea526b6174c6208b9d1b02478c58790191ee54d6e962881726b62feca7c535b9e123784668901f21a157c66698fc0aa63340470a8c8d1bc233447559030ab7b57b44f888e12b79573eb0c874d088e3bdc77e866f194a3de487790071a663d949608ff11dca2ebc6518ca12a862e8c69c8c171822549c5ce8bbf2b9e3a9414d85d32a621d342238ef71ef2573c75285d30536586477e866f194a43bc8038d331eca4b047f88bff1dca328c6509543174634e460b8c11175e2e745df8cd52be2174c14d8bff2582310461f8c3b182e3044803900b21e22e746c0961f270656c49ad91e32a223c2496686e3141e2c3c6678e0723da3d64a9685871fbe3c9c6f28bf91e6a1bd470e9001207157c696285771c1257c440384d726ca4fe482685871b163da47108bf92b1e44a2af8ce092c32328c650874d088e3bdc77e866f1ef243bc8039543174634e42bb8ca51a663d949608c41187e30ec80590f1173a4b348f68fdf1e6a53e47848ccf141657c4a96954d123a3d1c8ff892d1f0554c67e09533258a54c426b8c2b0b0d54c62bb829b17fe4b046208c3f187630446099007201643c45ce8447259a4a448f68fdf1e6a3404a988bff29f154c67848a0b1c1a54c45ff8b9d09da57ec620915520323dcaafdcb1f27f254a47b4813f2bf63b82a98d52d0b063074a98954d234a1814380819501463c9c8f890610dea3954a5f4ee1a0763b84850558f97fe53e2aa6c4471cb255346ee8be0abe33404704858f09da396c3e38b5d24c235cca87cdfb1cb1573eb0c874d088e3bdc77e866f194a3de487790071a663d949608ff117fe3b945d78ca31942550c5d18d39182e304ca93900b173a2efc80495cf1e12543c7e09533258a15dc7068fa1259a57a4af8952f8b0654b2af4c57f2bda27c44708eef2bd157c66208c3f187630446099007201643c45ce92cd2a5a47b47ef8a35183a3cd458f91a52ba2028c79390611caa3d3aa99cdc317fe2e746c68b731b0236e433c95332182417c5aa860123c623bc89186252429543eb0c8ca319421d342238ef71dfa19bc7bc90ef200e550c5d18d39194a34cc9608f652a4e573c784857f173a304c60b8ff120123b946208baf201643c45df8ccf1c0e543cb0c8ca51ef243bc8038d3325821d342238ef71dfa19bc7b2952719463284aa18ba31a72573c7848b9d1fe22ffc80595f107d64a72af8ce07199e31046088c1321e24b3494891ed2bc63dcc0059105034240e4af88e552a5a283ca97905eaa1f4b142bb8fa12522543c8f695e31ee628d448e941f1cb2563c6c59510a81317e421d813f212e3d5c850552faa5e4182ae7cb9d1826305c3378f6525823fc48048bff1dca2ebc6088c15177e573c5ff8b9d1b1a2efc6c08dbd246a564ca04900720162ffc6c0955d173a3104ac993f91ed204fca288c3f1876305c60890f1297a36045ce83eb221552f694894bd23da33147ef8f731e6a06842c784ed21be1ffc9308e1d2bfd52f66208c3f187643c494891ed1fbe509479a858f09da437c2ad94bd0ffd50267e08dc30cf230bc82f90c12812475c30086252245573e962857702fa573c0be8b9d1826305c8048c411822401c80590f11c123e8494891ed2b7e06847b955cf9f8236dcafc8f2713ba0b9c81d891d1e32425c84d94511c9a1fe48cc921aab7f2ffc5ce941f2b1e56fc79389dd05ce573a804ce35025e41247b4558f9c66003c79389dd2b9d54465ce91ad0fc64b0aa0fd4510b3e507a7d0c17d173a201c83693f928a23c9c7b489dd05ce3e440978fa0aa1f38246208c3f187643c4966952d23da3f7c4f888e11ece3cd2a5ecf71297a49829e9d06d1e4d564e5ce8b1f07d6456a60eca350b06417aaffcf27001e57faaaecb9d2a5a4b341f5910aa093048446993f9209245cc3c555339b7201a48ec95592a6643628e5d52d23964b3291acd81173a283c51a91d700d2417a7bccf532bae58647a98ea11ef2328c65094ef174634e491a8bfd17f63fcca8391faa46b3de464696191ea648d47508edd23ee36146518ca129de2e8c69c85112a4e401c5df95ab2aba3de4b0c8f53246a3a8476e91f719463284a778ba31a72549c8039345177e30747bc8c8d2c323d4c91a8ea11dba47dc6518ca129de2e8c69c8511268a334ca7c93310cea1584846959327a6004c0fd914d1ae64754a87559399a632347508edd23ee1444a9393450cea158484687cf16ce004c0fd917d1ae63cac8ea922d1da6564c73c8d851d9a2e74817957f201e5444ac78f5b173a54b461583eb201239b2ac9d50f229930767f99555229a30746468d850a2238dc33a856121ae004c6b9901d1c8a564c6bd800f10be50fc16c8dd11ee950fe42f8675191a158428890d7002635cc80e87430aee57b46db8d85181e3b345ce8d8d287e09dc88e915d2a3a15649c68d711a6e3d746b6543f8b4e)) (q (ReplayFast.packedGroup 6 0x19bca9c8f651dca54d496095271f82382464795db17fe43bc3a684471dee539460b8c1102fa3e849678bf0a9cb53e475255dbabb63c22afacf791a0e56d4699874d088e3bdc77e866f1eca4b047f8874d088e3bdc7bc8d072b6a34ccaa28e27175e3bf433795391772405cafa92911ef2341cada8d330e9a111c77b95452016360487891ed18823dcc0d083eb2a213ff66b4800aab6b3de46b1900721de2e0c75995b5177e3ff480390ef1ea65394aeb4ffd9f122e8c7a98b231ffa43b45d58d4121cd539680390ef17063acc7bc94ef174634e4ada8b7529ca405c7a995071d5a401c8778b831d6653bc5d18d39102e1444669892125ae332c663947a9d5b3fcc5fe92a12b623ab4a848d851b6e2ff440b8511173a38dc646856121ae004c6b9901d1c8a35ec007885f2ba246b40b0807d2436307c7ba5509a9f23ce2a83d00721de2e0c75994ef174634e4ada8b7529ca405c2888f53268a2efc64c94291b02541c7f98bfd1d423b748fb8b872a124cc4aaa96132b613ab664c8ead170d4a8640b85111bc233447068c8d1fb64344950892d16ce37cc95292b8ac27334433a8c8d0ac2584c818892d16ce306c95c555597fa5552a83d00721de53bc5ba94e5202e2e0c7598ba31a723d4cada95071ef2401cada90ef29de2dd4a72901712422e0c7598ba31a723d4ca2195b10cea36045ce8c8d0ac248b476983eb2afd541e79c950717f653e2a83d5072b615396ada900721de2ffc64c94e51ef2401c87794ef1ea652a4ad88ef12b6a2e0c7598ba31a72555ca148577268a2484667944324823ce400583cb20523d1c8c28c7b1a7553967f994e5170e4b2476e54a9a00e43bcada8bff29523bc4ada900721de2e0c7598f7929de2e8c69c8f532aae50a45ff92f51c1224842bb8bff200e43bc7a993451d9a2e74a438c0f1b0a53d440d9253072a35cc74192051a2643ec41b8f812b264fe2929ce371c1240ec9298d7b20da169aa43d00721de32645c392c91db94bd679c92f51b0a53d45e39486a9533fcca72900721de4bd2a90cd7321f53bc6ada900721de3d4caab942917063acca778ba31a7205f479c8bff25ea361477894f4a9cb11dca7a55b19d4247ea97acc99170e4b2476e50298ba62e745df8acb1f024fe458f915b1b0a40a2aabcbff200e43bc64c8e272aae33b49648edcab8735ccac65287897a4c6aad6c56119a23784b099031125a56b2adad00721de3d4caeb95b51ef2401c877944d1ea64b54a778b75250e405c6458b831d662e8c69c95c31e724bd480390ef1ea62e0c75994ef174634e4ad8835f29ca2feca7c54e5a9ca09ccb1295211fe54bd68d388172b523fcc97a8bfd29f14bd6a728de119a249ec97a8db2ab873de480390ef2b6a53bc5ba9287202e3d4c9a28ecd17063acc5d18d39289a4b545ce95ab1c6e19d4ae1856117063acca778ba31a7219d4a268f5325aa322c70994a917063acc7bc95b529de2e8c69c944d1ea64b549a28d0717f636f47508edd1f3656bc7f98dc3185e3f42a54d4e51bc2334484680131d564a9402891bd125a52a2ae1d1a71bb6570cad494e526c63fcc5fd8d79289636dc0078d892ba25754abf81610ab23b4c90b8e030ed256343ef8f432b96289463e8f6b208557566db8bfb29ba485476985591c065744aea55dd946a0684aee5287a00e43bc7a995d7200e43bc7bc9287234e56d4a828f390ba62e0c75994ef174634e47a9944d2b9a4b546ed8c8f1c26560c96a8bff0ba656dc7048b9d0ff22c7c8cc95d122b640bc6bc92db1da6540463a8c73145612ac3e390bd1a224812adbd5811f363a8476e5583abb65392ae6d5cd1fe55776791952cabb73784667924100161f1c6b4805124b54a1eada90072a0a3ce42e990ef1ea62e746c095b122b62c7caeb95b5289a3d4c9a28b7716ea54948885505a00e43bc7a995051ef2401c877944d250e469caed95b51ea64b545c18eb329de2e8c69c817d2bba401c877944d250e469caed8bff17063accada94ef174634e40be8e371ea64b549a28b9d2b063fccadb8e092baa3624ae88b1f27f23ad498e8e3d041256eaaeed4e51c1a57747f995cd2b92003cae98d79123a06545128a871e8e39e47dd8e9f1c3e3ec2a82cf9b1d423b72aeece0d199e57749205287a00e43bc7a992871d423b72943d5b51b02401c8778b831d663de4a778ba31a723d4c9a28b9d1ac63e6c2fe8ea11da24a1ca928ff30f161fe458f806922de46648ad91d910ce54147698a2b1bfe577c5ff85fd1c6e341c6de94f32ab243648418e291df648a47128bd31c8a02ac4649049217a3e048c588db104e427aaefd4e5199e577a7bccf792c3243bcaa39006ac3358646508ca31ef23e245d18f531d913de63a684472b56586477b8efd1ef243bc8039527194a34cc6518ca10cde550c5d18d3916ea573c80b8fdf191a3d949608ff11dca30fc7308c4118762ebc8058b9d177e41b4793942b191a14443378f651dca2efc33a85611e6a158433a8af7191a14443378f651fe23b745f78f0919a25824a9890311f8239743e78b6700262ff46dc917d1cf23a347959321274a4f8c9808ebe9e6b4b144ee8f34a8573a949b293831b164b1440b935b1e12334470692a0a6b72feca7c4f35a1ae35d480e4bef8ac219d40b28c8d0a2219bc5df8bef205e3afc86b8423245a1f3c5b380131f82) (ReplayFast.packedGroup 6 0x513c62b51ed991a0d9c86a50f1984e302c41e94eb1e520d7c8f385fe9abb32348465513991a544a9f9cc0b1abe4fcc90f51959b722bdc5fe8fd123e63a9c54693d91abe4eb2aafc98f2abd54666458cd12a31333641e8f292c19549e6468cd319aa3294a9391cd199a465400581fb21aa32d46ae847f0b1e441aa93cd0100a23e2c490847f0a6a4fbc6ae533d9b5e4cf26b1cb99146a206c82b55f596164512863cf33218d54e66dd8d5f243e00a47bf55b59b6256d2a03c6f1280d580e11a8f2cab6b252490c55a198122e746c284772b414fbe74c90dea793333c9e455b395ee201c6048dc3173a56cc9f795a5981213ccad255a1ab42442a9e4ce0927922c1c7a3891d1f213de63a684471dee3de468395b51a664b0477e866f1eca3fc43a684471dee3de468395b51a66551477e866f1eca3b94b018baf2a722ee4a9a95f5202e4b046b18f0925424b2c6c085112a4e3d4c5ce900b21e247b462096131d4a174c9c191e325222c3c80c8f729ac73de46b18d072b6a34cc3a684471dee551477e866f1eca3b94b018baf2a722ee4afa90172c4a54d4a938f5321de402c6088c152bf23c9cad58511258231045db8bb51b02588cb08961f03023a94aae853501c610eca8655aba59656ac9ad8ea4ab57205c28889dd203a24747ee8cc7991a158486b550d991a17e4a8690d6ac4b56d47bc874d088e3bdc6838d33175e3bf43379539177257d480b8f651dca54d496095271f825894ada8f790e9a111c77b8d071a662ebc77e866f2a722ee4afa90172a4e3f04669960312423d9477295350a22331c5fd95b51ef21d342238ef71a0e34ccaa28baf1dfa19bca9c8bb92bea405ca938fc12c0624847b28ee52a6a3d4c87792c11822305480595ab2c46587c6be8ea51e4e2fec6698cd50a224b0476e90f123da31045f79291284a586c65d947a998f4b2c40b92d71996331ca3d56259e1209ccb1255f59ef2341cada8d330e9a111c77b8efd0cde3d949608ff12c061d342238ef71ef2341cada8d332a8a3bf43378f651dca2ee45d795392a6a549c7a990ef173a4b0460b8c11176a57d478494431f8254cc965952d1ef2341cada8d3325821d342238ef72a8a3bf43378f652a4e3d4c5dc8baf2a723b94a9a96032bea3c245da94431f8254cc9658e0d0aee2ffc8778b9d201643c48f68c1718264024af48fa12bba4b34a97552d9d4a0a6c2e9952d09ae30ac2c3552d8536282c2bb8bff173a402c87891ed1882111c96692912a5a14d477092910ba6402c87891ed18823624a888f729dc33c9c2fc823f1dc254a458f8f7322aa4062a96cbff173a54b42c195dca887580c7bc8d072b6a34cc5dc874d088e3bdcaa28baf1dfa19bca9c8f651dca54d4a938f5321de2e7480590f123da2484a218e07199e3a947dc829b00161f1c5ae8f471ae63ae4726920723e24b2c2bb8a0b1cb240ec6ee8e4517c147c62e98b9d1b024e0c8ad91f1072611f483855f597fe19bc7b28ee521de2e7480590f123da30445da8c15088e3bdcafa95332bf24b2c7938577246a310460b8c1302fa40244ee82e72076247478c90971c7a5144a0f8807252148d6a7c8ea4abeb19bc7b28ee521de402c87891ed088e3bdc7e095f512422ffc8778b9d182e30445da8c1518263bdc6c092352c3e35f4aae95931d4a3c9c29a95290bf210ec9fc900905ce43947b4855b106e50246399192abeb4b2c70495f5173a310460b8c11182605f48048fa1259a4a44adf8a35024254b47d48f68abeb3a945ff94f8abbb398c6208c111826577482f8807234a4b3494880a32a5a3dcc4559060a60336bc98055ad99a256b2b01d5b50e9a111c77b8f791a0e34cc77e866f1eca4b04b018ff09afb36f46c08b9d001e57446be81610dc6486c60f90e2ac0756d43a684471dee3de46838d332a8a3bf43378bb5175e580cafa8c8b177254e47b28ee52a6a319ca938f5325824ad47bc8d072b6a34cc3a684471dee5514a938f53173a402c87891ed188236047ea874d088e3bdc7bc95b52a4e341c69995451ea62ee45d78efd0cde54e47b28ee52a6a4b04b118c8b1c2643bc8058d6324f61d342238ef71ef256d4a938d071a6655147a98bb9175e3bf433795391eca3b94a9a8c412582588c6458e1321de402c87891ed19a658948468f0903f62fec8b48e8325223ee4a128ded1d5549ee7e0927b1b0231046088bb7176a3054afc96111e4e06046ef8a872a02472c91f8355236a3d34990527b9e123344ad64fd59d4a174c9c191e325222c3c80c8f72a56b4ad440b8ddb2b523f047ea874d088e3bdc60a8c1121de19bc7b28bb9175e54e4772953524f64d8cafc8f26a4f73a945fe94f89fab3c246f08cd11faa49ec6a9892d25323ec43e755adab5a423463d95e6ac2336e45fe8dc31b023634b0894dd21b2556491189ff22da466493a950b224d57d6ada874d088e3bdc7bc8d071a663bf43378f6525823fc4ada874d088e3bdc7bc8d071a66551477e866f176a2ebcb0195f5256a54e45dc90171eca3b94a9a95271ea643bc5ce8e632582402c5ff95db29ca3a9414d95fd23462c7aafecc1d2bfa2ffca7c55fd9e12282c70695fd2a5a4b3426b90191e4553967bc95b50e9a111c77b8d071a66551477e95271ea62ee45d7866f2a723d94772953521de304460a95f926c63c9aaedcddb1c26341c6998bb9175e))) (q (q (ReplayFast.packedGroup 6 0x36242a08dd11ee93ea60098e8d26ed3f565b1909ca0cb32a480490e9194e3ac47c4952d1ea2329464f92f920da506c84ecf1d1d493c3e7068f9ca86b36240079434a3e354b46838d05147a52349d654359b96266ca1a4be1a6c23c5c7bc8c1927863c8c5f08ee90d023d448f88f0f1c7a0d9c3ca91e9213a4d846828d071dd25044a9689691ea243bc0988ebb2a2237446e68f371cba0184730509d9d4a3564697866f1eca4272787d36123e23c5c7bc8f7d23d630649e18f23184632347878be12a5a05947348f511952329c832936118324f0c7918c2317c254b478e8fd526c247c46468f0f1ef230649e18f232a5a25a47348ca9194e14ac0988d590cde3d947728f092012334470790e91d6234e47d482731e8e3a3432b8013256a40c418d8ff120a234ba7eacb6325cd419677e8ea50cde04c47b28ee5201243a47588d391f12355492a8d9d19f63c24707892d04e63f3284ecd051a0e5044a9689691cd241447f851f1a6c240ac78b8f791efa47ac60c93c31e46308c7878be12a5a32a465386ad23e23c5c7bc8f7d23d6158478786ad213a195ca0f93611e1e3c5c7bc8f7d23d61ab433a8561066242542628ec719e2239c06a906502ba13e2832ce7f164630649e18f23213a195c95a834b0fae32345f086811a0e34148f490651e2e3de47be91eb184654b44b48e690a323f5416c8ef71e3a3c146e881f71b1228e42a08f749fab3bf43378f651e12301c295869f0bfd41967eb906519a640c418d8c7b230e393c3e051f1a28234e43ec8ba320123b947b2866f1dfa3c746e88b6324aa14aca5bceeb19a2383c3b68f9c99e3383c7dd52b5a6c23c5c60c8ee90d02341c6828ce119be3954a0892b4a13b32a46538f191ba619d41989094a7eb341c68293f49e1f4d846838d0518323ba49dd93c31e462f84a968ca9194e3c3c9b08d071a0a306477493bb27863c8c591952d07d64bb2787cd39174640247728f650cde3bf478e8b6325d95146353844111394ad687091e8abd339743538e6097c34d8460c8ee9278654b46838d0517c22c8caf493bb1e460fac97655e9a6c2386c5f08b231e2e3de47be91eb2bd230649e18ce319c2337c79192b51bde383c7028e11215a514420e851909463c3c84e52b5a56a39e46718e1b19be42b46c58eed1c662f84591952d173a442a95acf171ef2386c7be91eb1a0e34143ff85db0a864ad46699593283e419295ad3610bb61ffc78b8f7918324f0c7918c231c362f845918f7d23d657a43408ce119be4ad47268cf114863e7c72a94b7032a47c2a5bd4b71eca19bc6ac936f23d20d9c85052b5a6c2176c3ec81951e2e3de460c93c31e46386c5f08b231efa47acaf48eb92166146445e91f128a13ea67348e4d0a5604c46ac866f1eca56fe784919399a23ae2abcd36120562c8c60c8ee91a0e34146528c9f2af254b46528c9f011a04146a38f211dca3d94337941b1ab155e697c8ee51eca19bc6ac81312af23c2a638d0d518e2354aac9cf9f19e24222a0fcce119be0d9c85054b7aa5a05947348ca5193e3b9478492f91b7a33ea9b7d02b2a5a25a46528c9f0b464dbc7758effa8364be2a28cc232a5a51443378d590f9604c477f8da724a93bfe611952d02ca39a409892551b3a33ec7848eff205654b412e8e69194a327c7848eeb296e359277fcf651e0a3bfc3375451aa5a05947348edd1eca3afc7848db1246b301c295921a99f7301c90d54b7a5f22d6c20090ba97c33eb49b0902b1e2e3de47be91eb2bd2306477493c32a5a05946838d0519c6337c6548ca7194a327c8a08d391ba61f642ed8ba3137240247768ee51c663d943378d5917c24eec70d90ad1bde37749db8f23296e3bac6688a43174e33ec8594be1aa5a372446592d0a3e3377440b9092aa5349545f9910aaa23074c9684ee1811a4c9aa97c1812875577640b8db2a88754b457b8d071a0a36dc9f955e98ac2338c66f8ca9194e57a433a82e7288557a66e989b905ce3bb2804ce6b194a327c9de552da6c2341c6828f8b18323ba2976cc231b924bb2a99d36118324f0c6838d051c9a1ab49dd8f231b92308c92a54439ef23df478b939d066247aa828c9ab20a14e766718cdf273a3bb265dcbfb066655cab0dce0b0ef640e2a12c7d721112fbe8da8f4d1e5a3bb280bd033202d35f673595ab1dba47da9c7d38f27114d6e6988f130d015136a268f5325a954365c18eb31a722e8c7a98ec8aabb4dfc9b88e5f2aba4cc441e8d28aabb50c477293b51c7a2df495e8e3d2a264e240d08d28aa2733a46348ccf0eda3234a89922d9aa648b43e791791f892df66678e071bc232649b5876d1916354c0fd8e831f72407c6924f15999e381c92d87c71f714d8680593611ef23c547be52bf994a3eb464f92f69d9b3eb45a3500ba016401c8778ecd268b4afc9a250e996f62ddc5918b7d21d1587e5c18eb32bd53eae198857f2a2a06c4a104fef9fde3eaaab3cc8f2a02496c7938d8b2acd4c7e60c931eac232eb45d992a7a54e4a4aad5cea11dfa3f02afcd09b14024252b12d1e90d0214ac6944f73973e36149b25291996240ea9c1c5351a8937ce6f98e58ab73338466f95b8a5ff0bec13b92fea7af30b49eb5613869e428a9f5cc2d1892499a69ac5a71a6a3ef468193ea9883322c709908d16ce496c0289144a89f39bc5d34c579afe2e7c2488a9515ae) (ReplayFast.packedGroup 6 0x36240fb910a9dc34d8478b8f7918323ba4a9689690d02341c6828e3d184617fca0889f123d1510e9b08c1927863c8c9b08fad1caa40247728c051e2e30647748681194a327c295955923d21dec99d930328855566a9689690f324aaab03cca9194e45042ed90f325c633ac70c9606a5c722f43568fd6a2d34d8460c8ee91a0e34148b493bb25c655647d68d9b20ca3de4a9688071e2e1a046528c9f1b7a3b847728f650cde3bf46aa93b7069e05343a191e91e3a35645f08c53180a55f26aacefd20ca54b46548ca721d23ac480b8f89172a442c0fb8f1d0c8a1f2c6ac4ee1a0ca3de4a968f511952329c6528c9f20123b8497c90e91d62405c0a68f89172a35548855559a6c240ac6838d0518323ba48b493bb1cd23c247758f650cde32a480490e9194e3ac47c48efd2a5a329464f955925f23bfc654900921d2329c7588f89270e54b277fcf1d0c8a506c6ac5559995240248748ca71d623e2477e952d029a41b478e4be1a0da54b2971d3611a0e341460c8ee922d24eec9718be11f5a4194aac8c531dfe40247728f650cde3bf4a968ca5193e41b478e8645029a3564a0d93b697c34d8481592e31a0e341478b8f7918323ba48b493bb1c8a4194a9680e70d0239a46548ca71e123bac7b290090cde43a475890171dfa3e245f091e9146a47c46ac864518955566a968165180a486a77fd52d02ca405c602921aa3e3174c83852e3a0564b8c9b08d071a0a3c5c7bc8c191dd245a49dd868123e247a42a287251ab219bc7b28ee51dfd4b8e7758efea3e34d848158fad1a0e341460c8ee922d24eec832952d04ba329464f91f11dfe4d848158d071a0a30647749169277654b46548ca71dca3bac7b2866f1dfa3bdc61087251ab219143a1877f1e3a3c149718fad2a5a09746528c9f2af64edc6c19558a5c743a47588f89172a4b8a8f8d01720123b947758f650cde3bf477b8c530e4a356432287430efe3c749db8f051b125584aac4c53a57e32a46538b231fff4a147c44effa6c232a480490e9194e3ac47c48d071a0a3de460c8ee922d24eeca968e69194a327c77f8c210e4a3ffa77fcf091eca19bc77e906d1e3a19140a68eff1ab145a68159065257e32a46539169205639148328f792a5a0b6478b8681194a327c6298f650cde3bf48f88d9b1b7e370477592f92012405c5ca94fb23d250d478e89dd26ca35628f8d02b1c8a314c7b2866f23e24d847228c1920ee3ba28f8ceeb1b924d848329009202e2e5478b8efd1dee39147bc8c191dd254b41ee82d90d02341c6828ca5193e2f848f49435291a47c478e8e5d217241d47308c210e6e4a74782818f25f145a65918f8917464a148048eeb180a427271acd071a0a28f459b93aca13b36fca9681650666486aa7dcb951dfa54b4470823f1ab253ec78e536f97fe2e54a96880720bd2f8677e952d17c254b46528c9f283641b497c823f1e392f866ac843b18974e1c78e4c53a6c230647748e6920ee3c22832d36118324f0c8328f22a0ef36fca9683dd1a0e34146e48333217241dc6298e611cba312c1f592549dc332a480490e9194e3ac47c48e452a5a097478b8681194a327c2a2874323d24be46c08dbd21063f4c7704fff995240248748ca71d623e245ce952d1ea2329464f8fff195240248748ca71d623e24722952d05b23c5c3408ca5193e2e7493d92f9069e05348f492b51e393ffe93d8ea50e864be293dcd81221541969b08f791e2e1a0483291e924f632a47ff8ee5201243a46538eb11f122f8460c8ee92a5a25a4613936f180252dc27b883d184e54b47a88d071a0a0fac97692e7277615143f7909ca6df3ffc7f88e68a96f4d846138c191dd254b46838d05088239841f58e5d1b9a4952832d3611ffe49ec60c8ee91cd2341c68294110d3e3fc4600952d12d2308c2ff527b9ffe3c5c7bc868124f64d846838d0518323ba44df93bb1ffe3b945f085450fde0d3c832527ba3d24d8460c8ee92a5a25a47348d071a0a3fc4613869f18024e7c7308c1f1cba1cf496f4fffa6c23c5c7b2866f1dfa3ffc93d8f1d1ef230649e18f2317c239147748f7d2a5a0b643408d071a0a308c6e891eb19ca35645b192ed24aa54cc9dd852b0a8a47a4a5b92b5164552de8158ca9194e450469c87d9174652dc8044ce59ba2308c4af9579826249527ffd3611e2e3de460c93c31e463d943378efd1dd254b44b486811a0e341471e879506ce158469791e91ab250440988ebb00c254447308dcd1cb949ee9b08f171ef230649e18f231eca19bc5f08ee90d02341c682927b26c230649e18f2317c23914774952d07ba25a46838d0528223ffc9b08c1927863c8c6828d071dd25044abc8f650cde3bf477b8be11c8a338c66f8645029a287470d8d591e0a168c6728f4d216e37bc9b08ca7195246e45918e8d1a0a341c60c8ee92822306c61191bd26de33445218eb899cb54b44b480e719ca338414c81d302623aec82e8e4f1c6a09a471d8d2e9fff4eec34f948d1cba26fc7ff8e60a4f747a43f7843b27763564a9681d325d957a63d195e8aaf34d8478b8f7918324f0c7918f650cde3bf477b8be11c8a3ba4a96896914e6039c3408d071a0a33946708ca9194e38cc0b88d5918464bb409893bb24aa1fbc0a68a1d1b9a47a47828e5d2822168c7308ebb20ba03ec72780611c6a421469795791c7646e414c52b587d6)) (q (ReplayFast.packedGroup 6 0x556a95fcfad17d632a495f8ca720ca45a46298b771ff234e477e952d20da3c745ce901719c6337c6528c9f1b2641948b483eb18a5364e8858d81276e38346c98beb1e8e3eec60d91ce9b2726e41738eeca60735642e993651b4e4fea6aacfad1dfa54b4832916918a641b478e8b9d19524afc6538b771ff234e480b8beb194a327c6aa93031f5a383c5ce8de12a5a338c66f8ca7194a327ca0d9365276e362c6c98a0b029a2f4485653039ab24c0c4d186450afe383c6718cdf1bba554c7a58c7f198226e2981d3b71b020fac8854cc19e8e47f25e8c9b90a463d1c77790a518fe1da45e892711982465aa12cf47284952be05f94aea2d34d8478b8efd1ef2306477486811a0e34148b4930323d24fcca5b94112ab204c46ac936120563de478b868123d21e646828d0718323ba4a088ee517d654b44b48af7100e2e649d48ee1199e3c2c99d8583243a1a9482b4ee1a6c23c5c7bc8c190d0247a46828d071dd250445f58ee126c23eb460c8d051a0e3ba4a0895592a5a30845cc89bf27761e645f59065100e2f046548ca7194a327c73e905f209a47ccabd8a0f10362e446a590e91d621d0c8898d391f12478caf18d5513722f82a5bd36118324f0c7914ee1aa5a2bdc6d58e072676160c90f53f3a05645a45ff8f0aa6074d8460c93c3260630347915303a6c24c0c60c93c32a5a201c6548ca71e464fcc8dc8b23172a068482f5387972a0e7c82f53f3a6c24fcc6ac825318324f0c79193871dd2341c6828ce119be06844f890e10a8a4eec4df936118323ba46838d0519c2337c84e95e92776151477090e0a7e74d8460c93c31e464c0ca968807073e2e6482f55e99a0e3414af45387a05645a4785936118324f0c7918c0d1caa4c0c8b48ee51dd254b44b48af71a0e34149c389bf27761dec99d93f3243a046c7308e5d184a2e640d0946f136e041a9c3d36118324f0c7918c0d1caa068484e53039f5a4d848b48ee517d6306477493c31a0e34146548ca7194a327c981936118324f0c79193871dfa54b46718ce119be52dc6ac906d1e3a10ec1738f1b21414c0e5918f8922822e8c3e393032676333cb0d9467277639547918c0d137e068484ed52d12d2309c2ff54b7981a2e54a9688071d6e0e7c0988d8d16ee2dd4a9689691782309c9b28f7309ee367c88894b72502447aa2ed45d0ab54e1e9b08b951dfa30649e1952d12d2039c4038e3d13e2249c6ac8d2f1e4604c4606904d184e174c27b873920b545a69b08c19278645a47915563994a327cab15169a2d23de478b8681194a327c9c38ca9201243a46538eb11f1254b44038ca5193e42744f88d591d6e3c847b98d46a13b32a480490e9194e3ac47c48c9f194a54cc97c952d100e427465490e9194e3ac47c48d3917d653ecadc86571f2e1ffa84ecd591d6e3c847b98d46a2d306846068ca9201243a46538eb11f122e54a96880720bd4e1eab191e8aa67329464f85fd0df64c9a5f5d02b26c241947bc8c19278639a45f58f091dd63d94804866f202e3c8c6069533270e4d84815906517d63bac804901718324f0c7918ca921d2329c7588f892a5a201c6528c9f1d6e3c847b98d46a70f356471e8ca9201243a46538eb11f122e54a9688071e2e1a046528c9f20be3ad47908d47103627c48f44e999d32586aa99d02b26c230649e18f2319522fac775900921d2329c7588f8920ca405c5ca8e691e123d94337952d100e329464f953320564d846838d051ef230647749387277639a45f58f091eca19bc77e8eeb2012419480b9169213954ce6ac95331d6e442c7908d851a8d42769b08ca9201243a46538eb11f122e546aa8d391e2e30647748f7d19c6337c8f586ad213a38cc0fb8c771e3a4efc1aa509d995240248748ca71d623e245ca952d2216427473d8be0a92f3094a4b5533a05632a45f58eeb201243a46538eb10ba63e229c3cbeb1cd23c247b2866f2a5a37249c3902b26c241945f58eeb2012405c78b8f7918323ba49e186812a6627c479191e9137e303471a9558aa6740ac9b08f171ef23df48f58ca917d63bac80490e9194e3ac469c83311f12419480b8b951cd23c247b2866f1dfa45a460c8ee92a5a0b643408ce119be329464f83eb2a664a7497c817d212a3c6432b939d05ce3c74a1a90a123d14e768158ca91dd640248748ca71d6234e419890951e32195c7c4952d05b23c5c3408ce119be4e7478e9435214247a29c3cd591196544284ecca9201243a46538eb11a720cc47c48b952a5a329464f9533253a42540be92f897d74d848328c191dd2341c6828beb213a0fac9c3509d9f5a4d848b4906518324f0ca9681651952329c6528c9f1f12314c5d18c05213a3eb46538ca91f122e8c8048ee51eca19bc78b8b2322821ffc8328c53180a3de4a968165100e1a046708cdf194a327cabe902b194e32a47c48ba320123b945918e111ef2419462994432c0e3594a968165205e3c2aabecd590e4a55f490d91e91b6e4cec3bd90aaa13b4edc6de921b0a563c8a5f5d3bb17d6314c602909c97d754b484e8beb23e3372419983eb24a9554e7088ce319be3774aa98f4aa70f54b40b2938726c230649e1852b1e454e1e9c38d9d23e205948858da71b3649545f5921aa3e32fa490d557397f655ca9c3d2d12a593bfe5ce93651b4e54425f0cce319be362c6c490ad1e393556a968e1b1e3a) (ReplayFast.packedGroup 6 0x4af2a0ed02b2672352460c8f6d2a3e3c4c0b2948527724dfc6828eeb28894ce6815903f1a924ce49b08d49180e50748a791f91dca306477493df02ca4cec6db852b24354ce67848eeb23f2453c73b933aa9874d8460c8ee927be059463594311b6e4f2aa0ecc071b7a50740b2852b243550769b0951f18323db47748c6b27be3b9473b54498f463dfaa22d07b2889484e6a49381229d34169b08ee91a924ffc78993cb1a0a36f490953ffa7fe3c5a682d1691eda4f2c6df92b11a66401c877822f0cde3d92683d02b26c235246d58e0b1a0e4d848b48e0b1b5637c481f8d0526c240ac6ff8e0b1b5637c4a628d4918323ba49ef816527963c4c7b28d270cde08bc8778c8d28ee3bac6b291f92892350c3d18c251b8e50748b48c250f46371c8988e471be237bc6b7844719ba335ca448523216e52647935449a2d24d8460c8ee927be0f746b78447298a398ca248ee31a4e3d9473086a70cde30dc569822f1cca43bc6468fb31a024dfca6180b326723c9a682cee51e124a5483d8c071e2e3c4c60c8f6d279614ac9b88ee91a6605940b0900f23ca169c04789f31f7a34143d18c251b8e32bc85c85ff113a457c9bc8e450426252c7238fc71df610ac7c04d05a6c23ba47d98e5c9a0f453c8fc8ee51dd6306478b8ee91e264f7c0b293ca9783309c44e4f178f6a3d6c0b294771a4e30e461e92aea83b44c45e38ea6a7973db4a64852b19f541eea628d49011a04149494c9f993e34a47b64e77a98a3524546898f252554ee6a494c503020234082933b2a75327ea648d2926c253146a48e6b19b6335c64f91f9229e36f46468e771a92327c8fc914f207e326483d930917562eb47f893cd26c23d6c7914e77a57a3c845de8105131e4dc4635889328d6334ca448e7727960acc7228f231d223d6c692825d1a2a3f4ca0e920aa99340ac6a48e6b207e3c24775907b29924af264fd36118323b94a668f22994b4edc9a491f4a2d340ac8b48ca5193e4af478b8f6d26d6336466b8bc11a0e341474c8e3d27863934a2c883d0d3e14ac99893711dd61db48228cd12846035478c8e0f1c0e475432b8f3d24414f0e9b08c1927863c8c8158fad194a327c8b48d492a5a4edc9b592bd1d8a3bac6688e991c7a3c5c7b68bc1107a1a7c9989371191a51b2a96d36120563eb4652916926d6327c95e8ec51dd6334474c8e3d1e2e3db43a6844718323ba4a628d492a5a0f747a890ef1782341c6828ce119be55849b8955f18d6381ca2c883d26621db4a1189a3277657a46579398aabf3eb48b494c51a92329464f955e9d8b3eb48b48d492a5a05946528c9f1d8a4d8474c8e3d1e2e45a460c93c31eda32949b58bc11e4620f434f933126e20dfcadc8f5729b53b169db8ec5180e516274cd36118324f0c74c8f229f332d8c7cc4e99a6c240ac805916919d23c5c74c8d67194a327c95e92ff1dd63b9460c8ee91eda54b44b48bc1180e309c29594570bfd3a669b0902b194a327c8b492bd25fe3bac78b8c191dd23db49b5952d12d2341c6828ce119be3a649b08c1927863c8c9b0902b194a327c8b492bd25fe3bac6018c191dd254b44b48c270a564fd42ff4e9998d6334ca2c8c07184e14ac1b385ff1caa57a486f8e99277551669b08c1927863c8a97fd3611e2e45a460c93c3194a4dac79192ff26c240ac78b916918324f0c7918ca5193e4af47728ee91eda54b45e094591e154bfe9b8836726c240ac6138ca522d24dac6688f1718323ba464f92bd1eda54b44b48ce119be3c2c97f8c6b29c2517486f52ffa6c240ac7d691691e2e3524a628c9f194a4bfc9b88e3126d6334460c8ee9257a3db4a968d071a0a338466f8f0b191a4e148ca93b71c1a24246a9801303f63f7474691d50cae4ddca0f90df0eae3cf28b4cc9f22d219bc7b28ee5194a54b48329009202e32a48748ca71d623e2476f8e691f8255ac6048b95100e417cb028d9b16aa442ab02d06522d219bc7b28ee52012405c76f8e691f8230246528c9f2ad632a48748ca71d623e245ca952d15ee201cad2960497d730245ca8807253a2d5482f4e69a6c239a471e8beb199e32a48b4866f1eca3b9480490e9194e3ac469c9065202e3c5c7bc8c1927861a046528c9f213a54ccab192f923d2282c7918c5300161f1c7a392ab1e1d42769b08e69195245a43378f651dca40248748ca71d623e2483290171c7a2e5460c93c32a5a201c82f8c0d1e4539a683291690cde3d947729009202e32a48748ca71d623e245ca952d194a327c73492f907d64a72734d36117d632a48b4866f1eca3b9480490e9194e3ac469c8a0b199e419480b8f171ef230649e186811cd24d848b4866f1eca3b948049065202e30649e181a11e4539a6734956323d23c8c6068c5300163a0c7a389eb1e1e48847268e55213939a665491690cde3d94772900921d2329c7588f8920ca405c734936f1fe1314e9b0906522d219bc7b28ee52012405c6068beb199e30647748d071a0a586ca3393bb1caa26fc84e52aba6c241948b4866f1eca3b94804901717d6306477493c32a5a25a46838d051c9a481c9dd8f232bd230349555169a6c241948b48c53173a3064774952d1a0e34146aa93bb26064d847d68d071a0a3c5c7bc8c191dd235549dd8efd2a5a41948b48c5320da3c7480b8ef704ba1a046528c9f257e10ec4ee868b23d24edc78295611b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d94337822f1d4a3c4ca8f8f0d289253246b784471dee327c1bf903f1e123d94337822f1d4a359c7b681311a51359e6b78447207e3c24a648f6d1eca19bc11790ef193e3414775937f1e2e3c9c7cc951e9e1b349c4658dc92a2151a670b9188a4271244a055233a98a50746a44f17869e38446ee902d0a4639e477787ff214e42a48518cb301fe4af2866d4c926fe327c1a78d6f088e3bdc1bf903f1e123db47b2866f045e3a94877951f1a0a33a46738d2919ca3c9c81694371372472486654379c2250dc81654499a0a327c1bf8d6f088e3bdca248f6d1e2e3a941178dd58cde3d946ea5529980e1a7c61394550bfd3756a8f8dd50a5634a26eacee502ca37545fd921b246236746cd81bd1ae20faca944f179eda547c0738f1318321c9478b8eff2a22074c6158d711b5a37349198e65171a3ecc82d849126fd3c5e7858f6d2a3e05945fd872524363674a884d71a8e246cc1274d339c5248c2a24cc9f06fe3f94682944922d20dfc7f2903f1eb6398c699900721de08bc3378f651ae23c5c5fd8ff09ae345a47318d33200e43bc117866f1eca3d6c0b2837f1fca35c49098bfb0e4a51a491852139fe240faa24cf132892484c9e08ccd1e452dfe1c18ba91219333660c8ee9199a306477493df1dca4b34a4785a71cb6002c3e38b5d1fba47046b98c27107a38248d994710e4a53146a48c8d21aa2dfc613883d18323ba46748f0c96ff4af49848cb1155a2f0c97787f309ee2a3c0479595201e55dc5bf4ccd999a31aa9e0cc191dd2484c9ef8dd49e1b376ca808f0d29d2496c9bc900b1cba391ca0584071b9e457c1c94ccd9b6e33329add16918324f049ad5561a2d24d6a7d6cfad2ac13e8e8b48fa2a5ef3eb497b500b9ace402aa40d02b290134c68b48d3118321a045fc8f131eb6074c9a18dcd24aa04c46944f03a2d22ed417d8f02a6f345a49bc53b79f5a4eda9b0d1690e9a3c0c9a891e89e473c8c9b052cda59a4d828a8cecd22a132ae8b48caaa1ef45a487b5183a2d2460a8f9cfad23e53bae8158eea9a1345a46845105a2d24412884d1692211441e8b49106a31345a48c4514ba2d2452a87cd16921f13b567668ed4a28745a48a14d19a2d234c28facecd23e93c1e8158f069e1740ac7854ee99dd24d82a47d1691a6535be8b48d6ea4275124392816524363674a885449a6c2301c79151b39a922eac5d89292a8e335245d68bb325253c5e8b48ee501ce05946a48725243648c46db8c6b1cb61f1ca3493090922502ca809378a6cb2e749b24d719dca05946a493091ae205946948c07094a486c6ce95109ae31c949b88f0d18d632966db8c03243537567f8903ea8d32eb45d5903f1fe23dcca344d059a0a34a48b48d051baa395464f837f1ade111c77b903f269e32948b48d491d92547c4b48af71e2639546b784471dee5314a698fe51d4a306411793ff0cde3f04a4e8f651b6e485c9bf8ee5179a35c49494ca59e1253247b2866f045e526c7525373a2d235bc2238ef7298a35246db8c0304ee0bec90d92931dca3d9439293fd0cdd507613b82fb2525526e613949a9a0b4d846ea8c9f06fe30647b68ee9299231ac7f28db718061c9490d81651eb633347914dd5993e0dfc6ea8d0522d2327c1bf8d6f088e3bdc81f951f1e26039c694941d1e12532460c8f65290a4ee4337937f1a4e08bc75285a315861c040e990709a0b3db4a648fe526c2306494a8efb202234143928dc92a2134167ad8f22a0234d8479193b91a4d3bee72a8efb186e3094808896929a540469b0900b180e1c9460c8ee91caa33a42d38f5f08fe1c0c6b38fbd0b4635ac80885fe9df74d846038c191dd2395477d8c471a0a4d8460c8ee91caa1a1c7c5896929a53416a698969011e169c8078d6b1f793bee9b091691dd23dfc4f78d6b255e1c0c343819aa8ef36fca3b541d9e2630649dc93fe9bab40ac7758c191baa3c4c9dc93ff1a5137569b08ee518323db47f294cd1e4640ac9b08ee518323ba49ef89691dd63954a694c9fa6c23eb47668d49193e4ce46698dd5283a532477d8ee518323ba4a1893df02ca34149e593731b7a329277dd361283a532499c8d4923f2453c6de907b1df63c5c60c93b89df73c4c60c93cb26e23ba40b293749bab4d848b48c9f1a9231a468390390016470c6ea8efb1832059474189eb00163f74a3891b3180e51248b48d491b7a4aa49098dbd291e151485490a31a3232dc8f64d199f5a352444993b6a91f4dfc8158d49229e47e4a598f0aa42734cc80390ef045e19bc90954498a56486a8d9d02b04ba3a0c4f58b5d1df246cc7ca800b207e35246348f091dd653248fc914f1eca41ec337937f045e151487790a92892523c29a8d211a3208d45e48de9247638b25e4d169200e53142a290a91ade111c6a48e6b291e14d411a8e1b1e4247bc7938bc91262360c85d5449a2d2002c8e087c719b6335c748914aa8e345a48158165238235bc2238d49207e336c66b94711a0a3c2477594c923f23db48a78f131eca41ec693866f26fe08bc21d90ef1e4e3a44a4c8e649df7169ca8f92cd18323db477494c927be14ac77291f9229e36f483d93cb26e227bc8f289f31df6151421d8fbd26f232bc35394489df74d84a8f8c191dd24f7c772907b26e240e474189eb00163f7485490a31df64d84a8f8c191dd24f7c772907b26e232dc8f64efb9126) (q (ReplayFast.packedGroup 6 0x327c9b58bf71a5241bca4d883d184e3954a2a84f726fe31547308d430a6a3ebc3d18e831a4e27ac1a78d449d873db4a8f8165193e502c77587251949502e9b58c99298a35248fc930921d611dc9c4521398323db47898ee3266a526a77dd1f9261243ac5e293891a0b0a6c7e18f731ae15836a628bc326ca5832a24c34f1a8a32cc81d4f678ab638244f888e11ece5122b06cbab175a093aa81d4c51a924c245e18bc51eda547c0b28bfb246206f46b883eb221534ce7ca8d731a65489e9b58c99298a35248fc930921d6489a699c9031a65530e9b58c99298a35248fa9151244f206c9c45449a706441a699cd33214d511e66c8cd7212238f42cf94469a67379c6998d3e993f327c60c8f6d1e263b8ca248d2906ce4dfca2a856120de1e54a8f89691c7a35bc223903f184e17fc6038f091eca19bc9af822e993f327ca2494c9244e36746d58dbf1b6236f4a61951f1a5215847f2906f2a21530e6358cd319d2530c3928fe501c614dca81900aa98730646358cd31c7a40fc76e8d4919d2530c635960d0ac234147f2560dac1a30647748cd31a92169c96693df1f7a3b948fc914f0ac23f9477d8e5b0f8e39e48169379184e284433d92130a8252fc48d80631cba40dc75e560d86ce4dc2a61cf2320223d6c73194cd1a4e40e4073948f1dca1f1c5ae900723f239e46b990ef229e40b411793790cde3afca618fe506ce1e5480592ef0c0a41cc8388a0307a235c2a61c5370e8640ec95d89032579489ea249227299238dc60c94c31dca50cca668c071e45530ea649449193e1c94a618c6b252a58348fc8c1919a638f46a48ce919ba335c0738d050cf60d9c805907b1862502c8a78e450e024de470490111d863bb2b06cf5b1e464f2c4f78c07183238f4b068367206e3f22913c5611fc9540e60c8d4919b2335c726852b1e465334772833323f241ec8088d271c16453c81c87432a06002aa61d51f1a52059467d4c9fa892327c919903f1dae3c24a618c031b6e489ca248c9f207e3b5c78494c3180636dc94a8e3d298a038c7f294bb0e4a5834652878f1f6d489e2b08fc91fc9530e7b68bc11a513b5e9198ccd06ce4dfa64fd4491dca3bac64f8f6d178234a264fcc031b6e1584a194e779a9247e473b914ea8673f9460c8ee90e4a50cc9ef4fc9a6e2547c0b2872524355126a248fc9193e352476b8fc9289253246018db7193e53146a48c8d298647e494a92331cee453c91392bd252205948078fb72a3e023c3c7937129b2534c7f25291a89253242958fc9289253246018db724353b5e7918d291832533477291f9246639dc8a7937129763234a6c8ed725795366a6c88e11a564a4426252279a924a54a648c031b6e53145de9293179a14ac90d8fb793de403c4778c1929be485a666d295291e401c877822f0cde3d92a61cfc92892532471894c31dc94c668f98ea6a89335247e48f6d1a522f047758e7723f2453c718944926fe327c66c8cd7191a4c64726906f208a3b5c4708ccca6333db460c903f1f9234a45e08f091eca19bc1178d491dd639dc8fc914f1c6251249bf8f131dc64cd46058c9f21de3db4694951f1ade111c77b8c6f18da526c7cc8ea526323c9c7db8ed70bf2489c8c188e697833db460c8f131dc64cd4605951f12d236dc2958bc11a8630942ff82091b9a44c25e0cc0b2a3e2bdc99a921712d239846308bc09bab2e4c5c7911ea3e330ac8f84fc9993e40fc6a48fc9207e3754784933b19a653247b68f13207e306464f8f07191a520ca598d531a4e4dfc0fd8e832c353f267918d291eb6398c60c8f6d02ca532463594cd19a63b948fc947123663fc46468fc917f64f346a993311ad6453c0fd9011299d33362628d2b257a4a4677792909bab35bc2238d491baa547c7898ec9199a334c99c8c6b1e1a4cec7e08c1926fe3b9411793ff293a3c5c8778f270a563e62666cfc9199937566668f6d18d6334c7e4cc9f19b233a466b8ce7191a42347e480131e5646dc822854b219d33368378ccd180e547c0b2921b1b3a54446ea4ccd9eda3f946358d0519a6327c9668efb199a341c81c800b1fba32346a94ccd9eb63db46038ccd27813416603816524363674a884dd59ade111c77b8ea5045e375264fce231ade111c77b94c51a92327c713837f1a0a2fdc669937316fe327c1bf94bb20de51a441e90cd1b6e3294b0681651e52306477454699ade111c77b903f1fca3a947b6822f2a3e19bc0b28f6528d12dfe6358b7f1eda14eca8f8d2923323b2483790cd24363f046ce822f2a223a92866cc9f06fe34146699373207e53247838c191eda4334a418d271e2551a66528f08a0df35bc2238ef7207e04c4752822f0cde3d942958f08a9773c8c6948f5b1eda0594a648fe50e4a32929b9d4c528924dcc24887251e1a36dc3ef8ca52c1a05947ad8f22a6e735bc2238ef71a923f947528f6d045e547c0b28ec926e63f02786d03f18d63dbc7b68f651a5252cc7f85449a07e3c247759233267534166828c9f06fe35bc2238ef7207e51247848eeb299230648fc8f6d2a3e3c4c7b280e70cde08bc8778ea5200e3c34a5d8f6d2a3e039c38088cb186152ee6938e1124664cec72d87c716ba0f2c73c8ef9297640b4793849114ca41b4909906f1ae239342b991ef00b63f5c84489ad28d13c366b784471dee327c1bf903f28923c2460c94c91eda) (ReplayFast.packedGroup 6 0x3c4c9f38d27175a2ecc8f98ea7191633448778ee927be15848468b671d165404a748f271cca52646944e759cea41126b8cd4928e23b94a018f6d18323c4c9f38d2711963ba46b893deaaef51c47728c191dd24f7c4658d719b9254427fbcd4928e23b94a018f6d18323ba49ef83dd12d2232c2d18fe31d763164a468ff6a7cf35bc2238ef728e23b946a494031eda3d94337822f26d6356c7528d291e1651c47728c191a92500c7b2866f045e43bc77493df1ade111ca59937f0fde33947934c9f9ade111ca388ee518323524a018f650cde08bc8778ef71d4a3ba49ef94c926fe1fbc6728f26a993309c6b7844728e23b9460c8d4928063db47b2866f045e43bc7b48ef71d4a08847898ee31dd24f7ca2a935e9ab72e2c7078cd10eda268c2b09422a8072ecc5d694031ab64c62a00d2b11eca523ca00560d9f324de25c5cb8b1e4658347b694c9193e4ed49c48c05184e068429593e7100e35c4abb93cb246241346d8946f17222e24020920f23b649429f3cd712c1a3db4a64852b27ce327c9da9389180a50cc7f28c191dd24dac81f8edd0b4e4b349ef8fbd291e3b94803922728164b94877937118d638443a1822f0ef619bc9e58db11d7e1a649c74d71993e58347b693b52712068461394c90a5630145ed8c191dd255dc9b58c991a9205944f78161201e4f7c04780691dca13dca389309181e4054826852124d14f9eb068c9f18323ba49f3816527be3b949b58c991a924c246079471201e01a40b089ef1eda532419993b5271230145ed95771856372493383eb1ae240549348b551f854f9eb068f6d29920ccc6df8c9f276a4e24602921a971758347b694c918322e2c9f38b8b1c9a58347b68e63291e401c877822f0cde327c60c94cd1dca502c635922726e2521497294331fca238470494c9276a4e249b58f5b02ca301481f8edd286e4de48368d712b6a3afc481869927d248129f3c3331a4d2e2eb068f6d1cc6523c80390ef045e19bc64f8c19299a3b94a058c6b29924ed49c4936b25ca3d6c0b28c0528663f9481f8edd243636fc6d88b8b1d7d5836a198c9f26d640fc76e8e5f2a3e3c4c0b2960d27ce327c77d937f244e583460c8f131dc63baca948d28a7cf4ed4a648fe527ce50149c490071dca3014877940b25ca08bc635866f243636fc6d88ebf18322e2e34c8e091a4e4ee43a1938f9a662d749024ec3a6d63264a628c6f1d2a31a47614bc18a8241f2a94d51f12d254a277dcc192c1a547c4b48f13193e40fc77d8e55290a2f04694938f184e4d3c9be4efb9df63c4c60c8ee32c1a547c4b48c9f26d635bc223903f17163becb06951f1ade111ca818f650cde08bc87790cf08763e6479350cfa19e3bec64f8fce97173c247758f6523f2502c972866f21d64cec11793891c122e2c8778bff1a52309c0d0902709ee398472787f30a6a3ebc7b4800b165a52e29bec1a10bfd3f3e9b589f11f9e4df4276865727064412867cc192a063bec4708f131dc65834a8f8165193e4dac86788e113e2522c7b88ca5267638247d750cf9cc230dc8678e649a67380c6995503ac1a327c9b58c99207e3b94a818ff0a19f27c466c8ce919ae339c68084ed2146195c3ff8f19239252fc8679090a917156c85490a30a6a13b48834efbac1a50cc64f936b193235bc2238ef7207e3a94117866f1eca3b9478495031fe15836a198d6f088e3bdcb068efb2a3e55dc6a48c9f26d63264a62948b21de08bc3378f651dca4c246b88bc31842442ab06cea5045e19bc7b2960ca917397c64f9007291e3064a45960d1eca2f049bf922720de3bac7b783330a564042a45d48b1cbe401ca478c9f2976397c803948f18323bec7268f132a3e35bc22388e11a5214ac7758b8b1ae2520c693943727a552ee9bf92271dd614ac694548b993e4b94775852b1a512f0660c8f13193e52147b78d2928162f04775560da07e3c242958d289f9350dc7934ec3811a283c761506fa6d63264a628c6f1d2a31a42c182771d853beea8f88072aee327c77d8eeb23f243ac9c48d2903423f0c5c5cf07207d55de64f936b193253146378e9518d22e645e28ec39daa4a1277dc52b1a514fa65ae8d731df24fa48535433993e50cc7728efb29924ed49c48c051d863beca648c9f276a4e249b58c991a9250cc77293090e4a303ca388c0505362e645ed957713de058480791a900d2110c8268fc3171649a482d8301202955de81f95771fe13b0ea7c8d70a8673beca648c9f276a4e24602829b173238dc9b58c192866356ca718ee91b364f7c3929365100e0594918824f1712413277dcefb193e3db4a8f8ec325ca3bac3928c9f25ca3bac0b2936b193231bc74a8c691e1641bc64f92e51e163f247758165100e4dac64c8d4917320a6c7e1960d243636f48fa506fa50a3b548a8951b2c193bee7b6951f02ca201c64f936b1932531481f8d491dca3c248fc93090e4a43ac5e2960d27120a6c602904d171248c2972d36b193253146a491f9261243ac972914e9d873db4a8f8807193e4dac64c94c5207e35247e48ec30e4a3bac77d8f069d873b0c99d8f6d1a5241bc60c8f6d1e263b8ca8f8969193e4daca4d883d184e3954a2a84f71cb64dfc62a8e831cc227ac6a18535291635127e4cc9f207e3f248fc90eb27122ffc6028f069f933bac5fd8f0aa0df382460c8f6d1e263b8ca8f89691c6e))) (q (q (ReplayFast.packedGroup 6 0x2c7f28ffb107a3ea4ad18b8b1dae31ac6678f13290a519c5ae8ef90016471c7a387c71c0e33a46348e4d15862e9c6938fc525c2547c16c8d491a86048c626908b1fae386c722834f26f252548a755a389ee409c72787f31cc24bbc7e4c9cf1c754b868a58d012ae93ea66138cd919b6414408392ef1c9e110471d89cf1cc1557681f8e811fe247e476b8c271e263b8ca8f896917163524a598c6b199e381caae922720f6515434f8c8d229e17fc4848e4d1f52354aaaeced7207e3a047f894b318d6309c7898ee32a3e25a45c5955d25c22e2c7038ccf207e3a047f891f9184e3c4c771951f12d235245be92bd1d4e544c9728b07284639344d190271a4e3984a508d42a5c33f9409885ff204e39846a18c492a2152cea59937e9d0347e476b8c271e263b8c6a4951f12d22e2c6b784471dee33347b2933b0cde333c703822f266a4dfc913907b28aa1a7c8a7949b0bfe24247408ea4a66b43bc5c58ccf19aa3c4c6f08d6f088e3bdc66d8cd718d25214a33800b0f8e3a0c7b88fdd238247144f58e5f1d4a4cd464690d51d2235a48a5805121be32dc9705335a3f2547c16c8f131ade111ca628d4926d64b9464c948b1d4e08fc1a78bc3178e3c9c7a08d269cbf2e2c66794671ee22df495e95131ece4b9276bcb8b1ade111c77b903f18163b5c72f8f131dc64cd46058c272a3e25a46b78447298a352471181a10b0611dc33c936b2816041c2ff8c991dca3c2c2208e4d23ea50c47b294831cc24dfc3378d271a8608bca4e834f27ae3f248774e5f9e263b8c99a8c0b184e547c4b482d91cbe35bc2238ef720a2568c7898ee3266a302c6e18c272a3e25a457b84411cc2350c9ea8f131dc64cd4a8f896920a22e2c72694ab1e263b8c99a951f088239846a193d712d241446058c271ade111c77b94311eca484ca4f94b30cde349c9bf8c1f045e44c48778ea51c8e3da47938b2d0a8a273c7e354ab9dca48cca058e7719a2383448493771d1a004c969928b26fe4bba9eac5ff132608248988d9d1b4a485c4db911eab47041c9d4889d1c7a08245aa883d1c9a568ca8f8af71e262e2c6b784471dee340c6a193d5226236746d68dc7242e349c2098e0f1f963b94a188f651aca4dfc3378123293a08bc84590ef1d4a474c7b48f270a8a27aca0155a39cc2568c61b8d9d1b56366c6dc8dbb1cca3f2c8638d271c2e3b94a188f6526fe19bca4e8fb3045e4e248778ea52956454276bcf0b1fe248cca058e771dae33347b28cd1191a484c9bf866f28da4ff2a01c9cf26b13f2e5c5940b1cee3344646937712123f2aa6dcb8b160e536aa38d4711dca3524a018f6d175a35c464c8ed527ce4e2469481a1175a35c464c8ed527ce4e246a494711dca500c7b68d29181a306477493df100e2e445c7904cab33363cacc53e79a9251c4772940327ce3db464f836726fe34a43ca94c8993f15849f3cb8b19a251c47728c191a92500c7b68f650cde08bc7898ee31dd24f7c6b784471dee4f9c64f8ea50eda356c693945b1cc2350c6e3905d28e23b9460c8d4928063db47898ee328b639846a18d6f088e3bdc7b2866f045e327c7528d5b1a4e1e8c694505da0ba39146b88c9928e23b9460c8d491eca19bc11790ef200e3ba49ef83dd175a2e2c6b7844711c210ec2c891f51e4e47bc6e08caf20ea393442a94231c02359282ed48d26fd516e6b7844728e23b9460c8d4928063db47b2866f045e43bca2d8f691e264f9c77b8c9f1d4a356c6938b8b0eda39146688de1186e399482e94711dca30646a494031eda3c4c7718ee927be0f744b48b8b1a5a55dca118e4d1fc634a462c8cb0a0bb3a6c9bf4cb18e323aeaabbcd71193235245d68b8b1c0e3834a9d91f4a8b751c47728c191a92500c7b68f1327ce35bc2238ef71eca19bc1178c9f1d4a356c6938b8b0eda39146688d7121de401c7718ee927be0f7466c8cdb19ae2ab486987cf00263a1479590db208a04fc56583411c9a4dfc73091ef1a5a516a64fcb8b19a235c46f08cd919b6327c5568c8d21aa1f3c5b38e8521b62b2c80f914a993f51c47728d4928063db49f38d291c6e3524a388ee528063db47898c19193e55dc69353e7971633446b88c9928e23b9460c8d491eca19bc11790ef200e3ba49ef80e7175a35bc2238ef719b2336c9f391f51c1a242464694e71aa63a943e780131d0a35cc746909320763c3c6ee8379196632c47268f2723de436c0d38f6904d22994110905ca7cf3524a388ee528063db46948c191eca19bc1178f131ade111c77b8c8d29ce3a949f38e5529324ee4a428d2726fe11f47fb54999caa51c47728d4928063d947b78c0b29354f9e6b784471dee51c47728c191a92500c7b68f650cde08bc64694e71d4a34a45c58cd11e263b8c9f38c8d29ce2e2c6688d711a9251c4772940300163dc47ee948b21aa4dfc55694c8a7cf519c7b793351816526a6b8cd4928e23b94a018f6d1a5235bc2238ef728e23b946a494031eca19bc117936b175a2ecc8f98ea7191635c49f394e71d4a52649f38d7126d62eb46a48bb323e63a9c6458b8b19a251c47728c1928063db47898ee31caa515499a937f1fce4ceaa4cd49b18023c2a9f3d36b28e23b946a494031eda15841b387951a5253249bf54e797163344a734d71a6d62e2c6b784471dee51c47728c191a92500c7b68f650cde08bc6b88ea50eda) (ReplayFast.packedGroup 6 0x3db46378c6d0ac24234a1194e716ce268c72289dd27c250049bc8dcb217236ec6359513228553c65c589091c1a33447b68e4d026253c47f2560d8bfe4f84816960c9d032e2c64c936b19a23a0476b8f6d19b233a466b8e8b20161a7ca748e4d02623f942b0876d1cea4232a74ced71eda33a4745900b19324dac7748b8b29d23b5c7b68ce91d16402c64c936b171625a466e8473195a3494a5980e7171632649b58cd12a76381c7dc8f6d171632649b58cd12b4e504ca6b54b3a9662424ad48c2718d6302c45585fe99bb0f744b480e71dae3db466e937919d23a2c8058b8b19324dac6688e811dd235247d68e071dda37ec6ed94451dca50b48f9914f28d63404a448e550d0e32bca00546b9a4a3ee400591c128d6504c5088b7d1fc951ae64c936b1d023db466d8cd711be504c2b08fe49f5b31ac60588ab184e17faa74d3df1dca51149198ddb121231ac77684732b523492a59cc991a9251148a78ee5285a47caa44d48924953bb65c58c9926d63a0478a93f71a4933766748ed71d16402c7408f6d1dd2337466b8a871bbe4d9c85a8c6b0a4648cc4558eed216e3b947228dad1c364f7ca0083dd1b7642e2745cc9926d63a0476b8f6d1dd22e2c66e8cd711260d9cb108e8b0eda3f9409894b319324dac5c58ed71eda3a2c3b68fe52c42224c7748ddf26f253a41598fad171632649b58cd11d0251aca444fad98d639dc7728ce527bd53a676b8f6d1bbe4de46c58c9926d62e2c745876d1fca04c4b1083671d023ba46a494e9107a29946928c471f5a3b948fc9295229e51cc48d839322d63dfc8ac9286a96748f485a91c10a4653a4613883d1a4a3c546358c0b1cee3b949ef8fad12d24de42ff8eed02261fbca004fad993235249ef942d01ce47cca39914e9d17588464c936b06ce224c5c58cd11d023b5c7b68ee91aa62d9c00981fb1d16540492d8e8d1d0653a49bc8def1f3a34947268fb918d639dc7728f9927bd58864498b8b19324dac6688e811bb6496c4848b6725a5522e2ad8b8b1c1a3514a4585351966105450891072c42429aa24cb8b19d2339c787944920794edea628d491f5a4eda9b3ce8117162a1c6ef90b51e2a148c9b38d24a88b51146a4540f9a925314a9d914f23ea47e413b940ea90736ec90b5431960e3c3a740cc9919164daa76bcf131716378476b8e811dca3c2ca18933b290652cc66a8ccf290a519c693800b0f8e0f2c74189eb274e2e2c76b8e811dca4cec6678f0b286252cc789948528ce3a0c4f58f650cde08bc8778f712906349c6008d6f088e3bdc5088d0100a2437c8519107139e15147b48ea51356350a9d3cd69191a10c40c1936b297e437c29a8d509d033b5c7898b8b1bc240fc740818314224e9ca4d91f921d63a049d383672712249c4f8935f1422060c71e8ed71a923b24a8f88071e262e2c6f08d6f088e3bdc9bf94831a4e52746a18ea5045e3f0466a8ccf1ff9526e7f8933b19aa333ca428ffd9ffa519a6a1cd4329354dfe5cc93f925dd4e9e9af8e811422060c71e8ed7184e3c4c771951f12d22e2c6f0903f274e4d7c7408f131dc635bc2238ef7199a3d949bf866f244e5154117856126694e9e7f894b318d633546678e071ad2002c7dc94671cc239549d35335a9363a929afce811c7a47e48758c271e263b8ca8f8d6f088e40fc6378e9518d2303460092851fe20d9c2b08795199a3d949bf866f28aa4d7c1174e81a3f243ac76b8d491716378481f8c6f1d2a31a47408bf7181a30049428ff1191a33347b2933b0cde381c117933526fe41ec8a789091aa61f3c0fd901f2a924622740d1f921d63b5c7898ee31a923b245c58de11ade111c77b903f18de3a546348e811fe255747d494831a4e5274b098e65186e398497081a1135620f49428e5f19a232347b48e87139e268c752822f1f823354b0d800b1d06471c6b452e19e263b8caae903f1d023fc47d494831a4e5274b098e65186e398476b8c271a923b24a8f89691ade111c9708f131dc6557481f8e811fe23ea4a418d27293a584c7328c371cc23b5c6a48ec92a3e2e2c6f08d6f088e3bdc6a18e5f1f8e393452d8e491e2652747718d491d923a1c7308c371cca340470b84ed1e223ecc4f58d1726d539267b48c4d1c922e2c7078d6f088e3bdc66c8cd70cae156c1298f191ee23be468f90911fae3a9468d822f240a3f02724ce49112610c402892bd0a6a35141a785451a3e4b94752800b19a208bc6b48fc1197a45a46678e071bc233548a291cd0f8e4fb2724d1f905b221dc6b78447298a352473590df2146392429a8e45069e1fbc790914f1e4e2f2c6c1904710ce3e327e3cc2712d235bc22384f7204e1fcc7308f991ed23c9c4e785f90fde3f1a970d49b20a217fc72f8f691c9a3a1a8e3c9eb27fb014486f4d1f9716383c6b784471dee0d3c2a292e51d4a33441178fb91f81584e6808e1709da3c447d989eb2c264b9268bc13f21bd3a1e5c58cd919b6273c7438b8b1c1e35bc2238ef70cae156c1298ffb1ee23be4ad18d171a3e3f5c902854527f93a1e86f8d45112610c41a792bd25ca334455690d51d0e436a9fed3fd1f81397e6a48ec921de3ce41178e5f1f81568e66c8cdb1f91350e6138f131dc6547c4b48131204e54447308c491a853ea6aae903f1d023fc48fc8ed7184e3c4c771951f12d22e2c66c8cdb18d6333ca4294671cbe)) (q (ReplayFast.packedGroup 6 0x533477291f91e463d6c16c8e63291e30649b89227191a2e2c6688d4919d2336c66b900b290a519c00587c71fba47046a98e9112121db4732914f1fca4d9c9139371191a2e2c6688d6f1a523db46738c6b1e463064a42946700163f7486a8e8313d633546f08cb727fa35a29b3d2bd11264d9ca31925b26f2362ca49c4bd2925339ea668ee51ade34a49b89227191a2e2c6688ce919ce39dc9198e0d1212402c7e592d32c4251b43e78013257a46dc81e80131ae639fc1a7948b05023b0a9b8d2271ade0d9c69494cd1eda4dc47729233288a31aca7e92bd1bb619ec77652279ade2e2c6f08ce9299a3b9491392e52816383476b8c6b19aa333c94a818314224da46b4800b28ce3ee4883858f1a52402a94ad4cd1dca4a5476b948f200e502c63591f921d64e24a62936b193235249848bc5244e40fc7f88d6f1a523c8c60c93711eb652144038d051cbd3b5e6b78d291ed9533660c8d6f1a523c8c7b694cc9adf30646b784471dee3b5c7b68e81199a4af495b8ee5291e401c877822f0cde3d92666ced71eda33346008c27196a4dc47748b8b1bc233643e783cb11ce4ed46688c8d06ce3a6c9ee91ed1aa62ab448492ef13561fcca7384f71dca25a473b8f8b2b0e31aa9daccd911ce3b5c7b68ccd184e32d49b893b5271230340d094c329b63f9409891b3124e4bbc9bf87f326921fe28d9ced71eda3a048d99471276a4e2465a937119b206845cc87351dd22e2c6378cdb19ae31a49db8cc3198a333c46f8c6b0bf2502c9bc8ee51e164f7c4038fc320da439a9dbcb8b2986383476b8f6d276a4e2466c83cb177e3a048d98cb526e23ba4a3894c5276e25a48f392cd222211dca528c6aa76f3b5ca618cd907b64edc7b693b52712068460684510796309c65a9371284617fc41d8e5528020d3c6a290a30a6a13b48a554019dae3db47748b8b1caa519c635940b022650047725349a33e13da666d03f1e1633347f854a5a8ce3ee4a5254c39dae3db49da9389034233641e58c27196a4dc47408ee9171653146a494c325ca3b9478593df269225a48fa867918d65384a334cd99dae32d49b88e811eda4ed47748cd919b63a148bc94c31d2a04c47f289f120de4e249728c0d173206847728f0b27be201c82693f91c4251e49774e95a4da3b5c7b68e8122f2530c7428cb526e24ed47748b8b1bc231bc74a8c692a4e45e47428c271dae3db474091b3196a4dc477494711a92336466d8e23181a06849728ee51e164f7c9a4896923ea13dc76c8e4f0fe63f9497789f11c75549e9428c8d06ce3a6c6a885352a4e3b5c7b68cd919b620f44d58fe525de2ab4ae05527aa4e25a4a408c27181639dc27b8f0b1dae32d49b88f6d1c9e1fccad192eea90331ac66a948128ce002c74191c7239941be76b8cb526e23db40988fe513e22e2c64693dd0eda131473f908caa4f0d9c5c58de127be549c772906ea4db2f7493654c3a76a2e2ca628d4919a2333c9c48c6b0cf211dc8fa51799d0a45e46138ed7196a4dc47b693b51dd22e2c66c8cdb29862fdc6688ccf271231ac0d0940b1dca3c2c9ef880712d258345cc8b8b1c1a3b5c65a93711eda38ac6748cd718d239340988fe513e2238458394471e7e13147e28eef12063e1ab06c4f71c9e1fccb0692eea9873a148bc8ed71eda3a048d98cb526e24ed477494c327120684a1e93b522f2530c9c48bbf28e22e2ca62896923ce4b34888847718d65204a33800b16ba3a0c7b88f47239235cc4f5948b1ece512410b947117322e2c70693b5298a40fc6378c6912d21bf4547867d259a4f7c8ba91a5291e3fc45e18fc32b2a439aa1ed4231c9a04c47f289f12879508e76b8f6d276a4e240d08c0d184e32d49b88ee919b2336c27b85ff1c9e3154a118e551dae32d49b88f6d1dd22e2ca338b5d1ee235cca458f671c8a08fc1a78fe526f2299483880e71236169c96694e31efd508e635940b1e523c2c403937f2c1b249c71dc13f1c7552062c7847f1aa1530e5c58e0d19d231a46738c8d06ce2424a3692d31f9a004c7ee8fc51ae63a348db865712063c3ca24903b14aa40f2761c30b1aa150f65c58e0d2879538e3d18fbca9cf3b5c65a937106ce32347b68ee927be25a427b810702620eb47f294010a8a539a9eecf6d1716393409893dd1fc94ede7b68b8b1c9a04c49db8f0ea36735245d58bb123663a9c8f994e31dc941be73b8c6a996b3ba465a92271dca4f7c4b48b8b1dae3db48378c6b1c0e333c66a94c5276a4e241cb8c0d1d86530c61394811cf258347b68b8b1bc239340988fe5160e508c787818314223a34ac253b7960e3f9265accb5276e32d47408ed71eda3ba4a788c6d0d3e309c6059233115617fc772896927bd31b663594fd1e164af29dbcf0b288932d67408ed71eda32d47408ed71eda3ba45c58d4927be039c9db8ee927be2e2c6688ed71eda2424636928b1dae3db46368fe50b463ba49ef896929ed4a2e97787952516503c7b68fe5171624246468cd119d2339c6a98b67002639e48db903d205a33949bc540f80263a3478753b7a76e4d24a0791f52a2604c4a0955139fca1584a894cb59dca4af4a22923329fa31aaa3dc31720f953f666a8b8b121238346688de1191a53f45088cb528f553f666a8b8b29fa33446748c69245932d66b48cb51b2931b676b94f1171624247068c8d1dd24f7c1ee8cd11d02) (ReplayFast.packedGroup 6 0x5947ad8f2302ca306496689ef1efe47948e092271ef2317480788ef02ca3d6c60c92cd13de3dfc8f28c4d267a31446278c33274655842238ef71dfa19bc7b2953919d22ff47748f5f1dca47e49b8808f23522ea44d3918d1d2e13cc8f48e91244e0c2c7238efd0cde0d3c6ab8e4d0bfe255492c4e91a29e45346a5901723ee54dc76e8f091d7e09cc0d19518a3831b0c66b4d579aae405c6128b872a6e322c40b94ca984b3d9476e8f091d7e4ddc0918f470fae3f5a6abd2271eca3b94735930923ee3b747848ebf02463f5c3eb800726823bbc50592baa3cb31745fe81651eb6306496689ef1efe3ba480788ef23ca355c66b89a720163c8c7948c2522692fb673590169aaf05947ad8c19259a27bc7bf8d5702ca3d6c60c8ee917da47047948f229aaf3c8c0b28c191dd2403c47791a91e5230946ab94eaa5074a0c8fb51c1a01e23bc0b28c19259a27bc7bf8c5d17fa402c8d493aea0173674624921697db059460c8bc3259a31744f78f7f1b861e3c1cc841324d637348d48bed02c154e662e8bfd02ca306496689ef1efe3ba480788ef0b4e46a40b08dc31a6a3ef499e8dbb1b8e54e49359217179a335c5e18bc717db458c5f6913899af489c0b28f5b259a55842238ef71dfa19bc7b28ee51a5227bca6f917497df3cac5f785292121317691381651eb64b34ab084471dee3bf43378f6518ba39ac7f891f698bb489c0b28f5b259a55842238ef71dfa19bc7b28c5d173a3fc4a0e4c5d82ca3d6c62e8f229aaf367489c4c5d82ca306496689ef1efe30b48078d2924a205846e18c0b1b1e4052a0ecb232bd654dc97d4ce99c22383c8a68f0923ed4e8e95381651eb6403c4778db918323ba4a758f22a54f489c0b28d291eb64b34ab084471dee47944c78a8d22224a9c87454df9762537a619c1651eb63064774900f11de36dc61994eb1e4530ce0b28f5b18323ba461981651eb630649d18bc71dd2169c8f28d031cba30a46e691351e523c8a619cf5f1e46059460c8db718063ba4807808f11de3ca4611852b242e318444e53a3a74605946948f5b18324b348748db718063ba480788ef13de45d45e692171e523c8a9d1d2271ef205947ad8c19259a55842238ef71dfa19bc7b28ee51b6e300c9b88ee92746489c73581651eb6306478992cd2ac2111c77b8efd0cde3d9477291f918662c8c6db8c031dd247944f9900f11de169c6748ba91e424d5c2ed941d188e357c7c58a8d229e336c69a8fbd242e37241998c5d211d507691381651eb630cc5918e6b18324b34ab084471dee3bf43378f651dca33a45d48f2126ae1ffc8fc8ee923ca27bc7af8f7f0a6a30a46e6941d178e2a3489a914f1caa355c69a541d82ca3d6c6db8c191dd2403c47794eb1e454e8e8f4941d2745336e1408e171c220d3cac94d57869e3512674d22702ca3d6c73591f7259a55842238ef7201e23bc8fc930925263bf43378f6519d2489c64e8c331646326c6ab8f89176243ac4c784f3251a3fe46ed8c8b1126490a674d5f71fe134a69138f5b259a55842238ef72c2240caaf5cca3194257aaa6fd29321d130ce60c8c3302ca3d6ca6f8f2298672dd46018bdb201e370c9288b9d1856448aa6fc16529be2e942d38ee91cba3ca46e68c2916ee2dd46db8c03201e23bc0b292cd23ca485c89b89a70d8644425d2cd031ebe3ba2a6fcdb7201e23bc0b292cd1eb627bc61e8eaf29be3c8a938d227191e05f49b18f270ac243bc7f98cd32b524db47048d532b3a1f3c6879188986b3f8480b4c3b987652347ad9560982f304460b858697734d6c9d6cc3b187e4eb265fcc05066636fc90d559f93720b8cacf531ba44e37bc6488eb922814c7e6098c1120f9339e673931f1832349c95895609b0f217c6c38f74a9830b9ca6052a59fae422428c8def2a9d4c665d78bb526314a1e8178ebeaa173674a85540985ce167ca0454c79c96531a812ce31204930e661c8c3b250d3eae4968ccf1f5552b672594ac9bc7378c9524f339e6630ec98d50279802409a9d5c817197e4eaa60ecc0917323072975cc090c124baa9fdcdc903a64fea980cbfd26014dde7068cd126ed3fa67c28fe8aa6b2ee4a9a5279986a49e26c8cd9124e1491e6c89246a4bb2f7492e527d974a49f2932cc3524c949ae5d2926aa4bf325492f4e3f982a30cc71f51eb99ce34a48f54f1399ce3c4c8f54d499a521a029b8cf130d013a267258e88a883102ca2053059a024c129bdc2fb26f53f6e6688fdaaa330d9ca8c5329991e4ca2a91ccd12a455676645959ca7cb14449f252d799a64b5a9aec21f26b94236646908ca7e32e749f8539f98024e7a7f0cbff1fc14fde66990389717129467d5387981a4e1a5f5c67917d54ba661692e8a78f11dc9e352df984a4b7a99ecbfd26793bfe3928efea8cf333ca335515999e545294ecb9525394a365c5928ca623300c9885297999e4a5a5c5cb8b21d14bce81992f2aa6f40cca9b4d6fa1d635bc76a4d25903644529ded3bd1cd54c2e6ed847326154af668c86811cca3c4aa7ec5a7259a3ceaa22d48f170e3d94784548f97523d947848f9a98d7111c7934ce79efa3de69138f789edb2d7477c9088a99b36ec0d58eae9717453c5d58bb123ea35be64c91f2a44f489c6b78b8b1a5253347b68ee519ce31aca479445121253f495e8ddb2b524fdc692548f9ade34a47b68ce718d6)))) (q (q (ReplayFast.packedGroup 6 0x464480b8b23229e3604b008e5e9727489c73b84471dee3fcc5c994a31d494d2676e8c3326d13f967f29006a6ff110461386a7113a023c807921aa367340493051479d423b74765537598324dd4774525fa4be451a66cc72519b1536e3568f12a98715140be8e112a95561e26289f11eb615147b08f129f4b30647748f291b7626fc90b8fa511393a6e9138e77088e3bdc77e866f1eca3c2474d8cd8a9cf467c031553d823654f2977d2271cee111c77b8efd0cde36e46d79283a50645329eed163211e2b4c9354e9ba44e39dc2238ef71dfa19bc7b28edd1e123a843928ea51ea54ed66e490b899b347946db921a996b0a04a5f4ccd8aee57b2740cc3325f5341604a8a3d1b9242e272fcdbd17f6486a81fcc191dd21c0c3438f8aa6d73d6c5218f12a98b324464a9146a2073b1c88153899846372444e908f23c2023a5cbd227252a2ff473b84471dee3bf43378f651dca46948d59057231a2e5ca755007a44e39dc2238ef71dfa19bc7b28ee523f24be48a78c32aa7b308c8124c29985237346db8c191dd23ca4295953ca6d347dc97d8e6b2a6d4a569138e77088e3bdc77e866f1eca3b942798ed788ee53aa8c8d227246639dc2238ef71dfa19bc7b28ee5202e31747538c9d2321502e7ad92e583623c4a776cbfd23ca4c3a761c61d1f15522e3178fe89cff489c73b84471dee3bf43378f651dca47e4875901718ba3a9c81ecca3250a34e28dbc2fb231951b69338804ac43489c5c18eb329de585a7e5cc230bfd48ce9138ca319424642652d1e519494ec66c28277276139de7ad92cd2ac14de60058fdd18e1518e8fb8ecb1cd64534ac49016a7fb27bc0b092f1a4d2405265bc9212415335e78491f71cd6335ca9b8b86a947489c77b80e311c2528c65b95ab1fe63b7487792fb1ed24e8caf5c13f215132de470837f01c6334c9b68e5b196e32143e38b5d228635cc649903aa51b47e48a7914d251a57ac97853679a963f968a795369d232eac5d894eaa947489c17a8e89214619d49a086569e034cfca2295611e0219ba65bccd3274642a465b8cb92946434a9d1c6570ffe3f749d14e8999160bd474490a31bf6195c3ff92611fba33146a9553998323ba29d1d22726ae19d428890d7198636ca627ce551a061ab43d28f1318323b8c73085af25b2489c70b8d0109da473c92452d9a5b23de2628d2271df931769de901697e7385c851855b0ffe3dc49308cc52c352e4e9138c272b5647ec60384f7034235f480b542f9db6398c68c4c3f9e4635247318d189d4f328464d8ee79dce4ef28aed2271ea63b24b0f4c3d987a311ca7ecf8b1dd14e3690e922718c2143c61b8dc3271a2bdc1af85591eb634a4a7e91e71e46111c61381071dee08244c98efd2bb219bc6c68da31eca45747729326a71b3de4630850f187a30dc6e1938d1abe36746cc8d9b1b7236ec7538c3f175a4ec45cf942f222a3c8c44f8a91223e352493b91e924a219bc7b292591c9a39946748d26987f25a461f8b9317e62e744c98107264e3b947b292510cdd2e4e5c98c27223e3754939910f16ee3c2c9934b93987e49443378f651dca56649938b9324e62ddc8874ea7a44e366461b8c3f1eb634a4a7e8f23088e309c77b8efd0cde3d94772942f29be2eec888910f0cfa4a040838993234144f65bb8b75187e0bec13b910e99af3c24a4791f7194632847359616a9d74a4ca9b8d471e4230ce6518ca12c2d49469138c3f1a9234642238ef71df94c9e59192932bd654dc993542f984e366c5cf942f24d21bf49289116a85f2e7c6138d9b1b3246848d791190cfa49461048106a247494489151e59b8605940b0900f1eb623bc60c8ee91a524794a17925118663c8c6058f29184e53ac90e8d990a1e40545cf8cd6a54f2b5c88c4c3382ca3d6c6198e4d1e46403c0b28d29285e494460c8ee9011e05846e18c0b1e52309c2ff8993254d30ce6198b9f02ca3d6c791900f02ca34a4a17925102c2370c6058c27254f363c80a4c339ef2489c0b285a71eb630647748c33259a55842238ef71dfa19bc7b291e5188e3e2ca1792a726e244f48f48ce91f7a36ec69a900f11de335c5e6921718163c8a89ec2fb04ee335a674cce91c2e340414084ed297e176c844834f229a3fc48fb542f82ca3d6c60c8ee9285e3ca4791542f82ca169c7ad8c191dd2479480788ef299a3ef408d8bfd011e3abc99e921d1b5636e4a1792271ef22ff48f2811b201e23bc90e8eaf1b7236ac0b28f5b18323ba46238f8b0b4e53347de8e17259a55842238ef71dfa19bc7b28c3326e2023c8d48ba9177e0bec5e784f323d20a047918441227a39447538e4d18462272a17d42f1c9a3c8c2208c27113950be9138f7902ca3d6c60c8ee923ca311c7c5937119ae09dc8f4828108ee2f145d58e17259a55842238ef71dfa19bc7b28ee523f230cca128ca3194250bc8a79337202e2e8c76e8f0919a234e475f93331d7214440d187d91e8e3a347ed87d70026332c8448db30e2e4982a17d2271942328c0b28f5b259a55842238ef702c20d3c84487d7000e374c7778b230aee4074af690a7285e3a946ee90ef1f6b3ed47935425977a523c9de92f9202e0d3ca1293769d4f3b948fc908b0fae001c7a38eef2b7e0d3c8ce8ea7288a47069bb9016a33b489c6ed9341233a4aeaadfcee523f2453c8a68d4b202e47dcadf9536a3cb) (q (ReplayFast.packedGroup 6 0x3d4c8ae94ef2c423fcc7698b770ba651c40d193751c0e405c9fb827300163d1c94b53dd981e363c60c87371b92499c85c93dd16c635fc86253f19b92465e1f59266a13711043538ad3271134167e08ed298b738dc60c8ba50d4e309c44e808f23c2477c8ec91e71fc6423c811913b1b9611b45e98bcf21b24312825cc271eb630645d284410b4e3ba4af98fbd0d4e227404791e1151e1bf49bf8e151cee111c77b8efd0cde3d947728d29259a412c34f8c19174a169c77495f31f7a1a9c6138441113a023c8f08d8f23ce0c5c54786fd181e2b5c62d8dc927b9412ea6f917515561bc48258ad30e6e49ac7898dc924ce341485c8e3307d6074c5b18e45164645749468ea519ae43bc7068b072816410479385291c3a377484d91970989316e8118bc318b64182af9cf5b18322e94613902526fe110473b84471dee3bf49b88e172be631a49f88e55207e0a0444e8ff32c023f046be91e90dfa023c8cf90ef1dba47eca1490e90d3e4774a0e8d81173a4434752947b27be4a9c87353f1a6fe30645d28c27204a31a4af98e171cee111c77b8efd0cde3d9477291f921d634a49f8937f18322e94613902518d257cc70b8d031cee111c77b8efd0cde3d94a6d8bf320e611046138f5b26e2306469492cd1c8a1514a3d91e921de1a7c9cf93b31ea6457437e942916ee2e147e98bc1210541ce844918f19ae0fac5914bf3a9b6385c6138f5b18322e94681937117e6383c8c790890a8a51ec8f490ef0d3e4e7c7a9915d151e50a45ce8d8122b52fce70b8c19174a39dc2238ef71dfa19bc7b28f0923f647dcb00914d1eb647ec7508f5321de39dc2238ef71dfa19bc7b28cd71646110461393711e260cc45f98e450a8a19148f48f270d3e4e7c95a9159151d4fc69db936b27e242248458e45115233b4591915d1d2243bc7528fe9208220f42b9902729ce41ca873d36b170e3b2ca9b8aab0de22e4c8258e5121654f7e69492cd020a2f02886c5d3152a41c2676ce1726d64fc48448e4518322e94676910d18322e946138e77088e3bdc752883d0ba6409c04791dd20e144367f98ccf1d723d1c005946699db309c73b84471dee5884752883d0ba6409c04791dd20e14fc673b84471dee4fc4676910d2c42174c752510d8fae309c60c8ba51cee111c77b8b9d19da58849a08ea5200e20f46c0910ca7e3001c7b885db1cee111c77b8b231cce3b74a33960099db1f5c7a385db26d6385c73b84471dee3ae46628ccf19a249847f996011afa405c2398e471d4a3b7467693f1170d4ede6138e77088e3bdc77e866f1eca335c78491fb164647dc7508b9d229a3d4c6c08ea5107a174c886d027233e4432634ce77088e3bdc7058e0f2c0247ea5e0c08d22e9463e7078e77088e3bdc7ad87d7000e176c7a38f71231e2e4c9198e671dba58046679515241a48242d28f1297271f5c7a38f5b19e23c4a951c0071ee2519aa3dcc271cee111c7ad93711c8a1514322877f23d23c9c82085af0d3e4e7c2a080fb23ce51ea5f9ce77088e3bdc77e866f1eca335c5918d811c163c248fb8e6b173a536c61390890fae3c648d6867d09ee38f40d090950cea405aa6dcf5b29b557ce7ad8c19174a309c812937f1cee111c77b95f32c4a2fcc9b591fb2c02536c6374bf3a6fe57ccb128e111c2e30645d28c27204a39dc2238ef717e634047088e170e8642243eb8f191e8e176c9308f5b1e260e1473b84471dee3bf43378f6525462c1c8fe8cfd21354a8e66b817d25452fce5f98c271eb630645d28e77088e3bdc9b88ea11ea643bc752883d204e2a3c8f38317172639141a7805b029a47a48208f270b5e03ec5e04bf39dba47ec8fb8e6b21d25074a518ff31d4a20f481386fd011e19f48ee9471202e4ddc7a387d717e64222637ce77088e3bdc77e866f1eca3c248fd8ea11ea647dc7358cd716462ddc7088c271d4a20f481386fd011e19f48ee9471202e334c72d800b16ba35cc6378e77088e3bdc752883d17e531be80e919d28892fce7228bf2a8e346945ce8d29259a56049c39175178646b2a51cccf1cb6002c3e38f471d72399a5f9ce77088e3bdc8388ea4972758947088e171cee111c84485db23661bd47938dd124cd409608d9024ac4b384470b8f5b1cee111c77b8efd0cde3d9471983eb1646457466b936b03a63a943a18b0721121f5c7a38f1923fa426c67e8f12abcf489caf35611a44e5842a26d22728995436913950cab5b489cad64f79ac4a3de26bed2271af9580691395aaa40f489c90354efa44e53bab05d2272c15578e91395e2aa8b489caa251a7a44e469a9abd22726ad4d069139340a373489c8dc51e9a3d23de277ed2271df9440691391009f63489c7d85149a44e45228e7d227239d46f691391bc99d7489c67550f3a44e43ca6e9d2271ba535669138d58a283489c8a04f53a44e3d4a7f9d2271fe557ce9138c19174a11046138e77088e3bdc72a903f113a023c33e91ab1d5e56ac6be8edd283a2e741f5927f1b4e46b28cbcde1232e3254af9537f98322e9477485a726fe3ef4b00808f201e486ab00cf79244e340470b8e2b1eb630645d28441184e39dc2238ef726e23ba427b889d1c7a1a7c0d08b55132626ac41e8e551e5247a427691b324961f1c3ff960117260d3c5f95601ac02428c2a28ea51fe6382c9fb5601a44e39dc2238ef71dfa19bc7b28ee523f2) (ReplayFast.packedGroup 6 0x561c78456238ab23d6c60c8ee91e463ca499e8a8f1cce414469a8e77088e3bdc77e866f1eca3b948c2937125263b2ca758edd1d423afc7a990ef1d4a3da40979623151e3d6c7918e671cee111c77b8c19230a3b2c76e8ea11ea63a9477e866f1eca3b94a758ee91e5241448778f69025e156499e8ebf1a6a05f43a1910eac474b14a97943b23d219e42a29017221e588c59153af98323ba418582811f153b0e7ad8ec31e25443e7ad859f212a3c4c06a91d325c534d660c8e77088e3bdc77e866f1eca3b948c294df0c722c7c2ac8bfd1b863ba469492cd0b4e3ef469a948f1b76533499e921f134e2e949938bbb2226443c72e8d8d173a49f46168dc7275e46846d4873d0c4a3604104904d009d4a0e73b84471dee3bf43378e111c0a4a0a74dce77088e3bdc1a785451d363a948d3548f98323ba42d38fbd1a6a520a8c2cf5b18323ba48c28f291e453b0e1a78c191dd2336c7618fd6a30b2ef45d58a8f0ab22ff46e18f5b183239dc2238ef71dfa19bc7b28ee526e23ba42d3933d200e47a49748a8d08ee2f1c5e19185242e3abc7178ba51ebe3974a47918517862f1c5d58bfd1b86306477485a72a423ef46e393af24f2363c8d8548fa5f6317497c948f1756371c9d792791b1e46c2a47cfbd06160d3ca478e77088e3bdc77e866f1c564dac612548fa91e2f6c6e6947ba75e49e48d855218a6a2f0c5e38477151a2ea473b84471dee3bf433795211dba3a8475f8f5328f638149b590ef02460c2c6168e77088e3bdc77e866f1eca3b949ee908b1fae36b470d834f0a8a3af4793928d1d4a076c53b9388aa4347dc99b8e6b069e405c61985772a4151ee185853508ee2a345de8ba91c6239dc2238ef71dfa19bc7b28ee523f2048ca3d8edd1e123a847a9944f1cee111c77b834f1206430c73f8cd91d4a536c666924d1fad513e74d914f1d4a405c2a280e3274642a2a3dd1f7266e39ac1a78903202e548461950c3aa4248cc9ab855b032a430c85483612075430e3bb90c2aa431444a90901ca30b2f0c5e38477151a2ef45d48e77088e3bdc77e866f18323ba42d38d9d1b5636ec6db8fbd230a169c7ad8c191dd236ec7de8db71b5611dc5468ba917fa39dc2238ef71dfa19bc7b28ee5174a385c1408f23184e41447338441113a041c7268e3d284a364476e8ea11ea643bc7528f6928f604fc8448bf3215146167c58e5d185a3af40ed8a7718b647dc7cd93371cd614d41a790171866144480e92a10aee28948fd918516423afa62dc30b1cee111c77b8efd0cde3d947728edd1e123a8475f936b1ea6048c62d87d71e8e4f7462e937725f1316e8778e77088e3bdc77e866f1eca3b948458fd71c360d3c2a28f27251a4e2475253dd9642328465187d7000e374c8c581a327b94e261e88c38a7bb108c85e4bf3a3a627aa6c8c5a718323ba46dd8fbd1b5647dc99b8e6b069e405c6199089203a49367778006a5d32ff460c8ee90b4e487c90e92e902362e9472e500798324b3456b82772069399e5fe8c191dd220f40988f291f9553e65fd94f8aa9f44fc73c954ea457174c2d38c191dd23f8c5d28e5d1b8e30b44659058a047169c60c8ee91fc62e9472e8dc7185a232c59b873d20b244d27f1cf5b186e3c8a9dad4ad25f530de4658c37276a232c9538804a76b4ed46ce8c37107a1a9c61388cb1fc631640e99267151e3aea61bc83d0d4e309c61e8d01186e232c7ad93711a523914380847d0a0200948f48dc903a6499c93f9259100a2a3c58780170a9e534c2ff8ebb17d2302c0308c591c72408c84785871b5648ac5de8e671bc2401c8d68b22a00f58849a4900721de4dd49264e679cee111c77b91fb1cce163cb004c959cee111c77b8efd1f82575a6fec8cb1eb63c8c6139451254e2a3aa28cc0128a1399e73b84471dee3bf43378f651b7e36d478491fb23ee3a8475f914d1ea6399c87752a798564a9a9a4ce77088e3bdcb008d7d26913d066c48f40a49b385473b84471e4e410470e898921363774925924d032a37f464a8d91008e429a733ce03088e3c9c820909b1bba011c0ca90a69d3738dc73b84471dee3bf48a6942923ee3a6c7e0509b9c3a262493050259cee111c77b8efd0cde38246ff9282a6ff3d6c60c8ba51cee111c77b93711dd2169c613844126fe4094af98fbd0d4e2274547808f23c2412c8f4909b1cce38dc60c8ba50b4e3ba4af98fbd2096309c22086a7113a023c8f091df151e1bf45f993dd27112fce60c8ba50b4e3ba4af98fbd184e1104353889d151e4dfc73b84471dee3bf43378f6517e630645d28d29184e11042d38ee92be63ef4353889d0dfa39dc2238ef71dfa19bc7b28ee529be4b348ba8aab20962a3c812940b18b62b4ca278e071c023412a27cbbf1eb64dc48f48e77088e3bdc77e866f15a63c4c6e4926707d62c8c9b48edd2c023afc9ba8ccf0b4a513c81c4bf399ae4fc45914e67a76a399c8fd8ea11ea64a9c7524e67984e30645d284410d4e227433e86fd1cee111c77b8efd1afe399c6138c19174a1104353889d151e39dc2238ef7254e3a94b108b2326ea39dc22395d11e4e38744c4946723661f1a733cff32c023f046be8ea51dba3b4c874847d0a02380480b94291e4e2424a3f891d032a3d1c73381a31fb14a9e6e4910d83a6499a9dac6a7276943a641e90e9234a2e647e192f30ba651c26bfd0ef1e72))) (q (q (ReplayFast.packedGroup 6 0x309c34f939f0bfe459460f9614a00f30647748e67272a34d4a6f8d29259a46dc80391609ccf3d6c9b891e91e4630647748f291ccd3ed677790ef1cee111c77b92330aee33348538ea51bba3ed2a56d09b0bb53f968ab91591cee111c60c8ee90b4e386c70b8f271cba003c6c48c38ab0f39dc2238ef71dfa19bc7b28cd72b0e3f92a47d15d21de39dc2238ef71dfa19bc7b28ee51c8a0d3c3f7928d1e4e360ca494e3f9a52537c73b84471dee3bf43378f651dca47e48758fe916463844707928d2a36335aa6fce77088e3bdc77e866f1eca3b945d594dea1c7455c8ac8f750b5638fc8714e679a6a2ff460c8e77088e3bdc77e866f1eca3b947748d29259a169c6138e670cfa479c8d5948f17fa479473b84471dee3bf43378f65295a310ca568e670cfa46ac99e8c271a6a2ff46e18e311cee111c77b8efd0cde3d946c68b9d2c4640549748bfd23ca36dc2959067242d4ba666b8f0923f64ba48fb8ebf17523f447358d47229a381474d9017102e552a974ce670cfa46ac5bb92e91a5234d496691611b0a36346e194ad0dfa306499e926b226a34a45bb92cd22c22f1c6c28b9d275e309c60c8e77088e3bdc77e866f1eca3ba42d38d9d1b6e457c7848e5d266e58948d651359d5e458c6e6916498872c8c6218cd6a91f3ef4a4794cd134e45946e391350d86537c8b052e99a6a34a496692e8a95b399c33e91ab1a6a34a496694ad16462ddc9748e670cfa52b459196231b1a2ddc9b58e0f1c5646ac99e8c271a6a34a4966952118ce31949b58e0f275e2ff45df89a71fa2485c977834f1d861f5c0038eef233a32aa977ce77088e3bdc77e866f1eca3b948fc8b2316ee4ccc97c914f25de405c0d19518aa4345846c29521183239dc2238ef71dfa19bc7b28ee523f22c8c5bb8d29259a45845469333178e4dac7078e2b275e3ba42d38d9d22be397470b94251b223b7475f81a323fa56fc3ec5521951a4ebc37e8c190cfa46ac99e926b1a6a2ff46e18e77088e3bdc77e866f1eca3b9477492cd242e3abc8b18e2f1ebe45946d6952128494ba68c692e922c156fe27691b2ac472ff469a8d8d184e370c5ce901516ee34a496681a12c4611dc2799160ac4746ac8d28bfd2c46415aa56ce670cfa46ac6138d3517fa370ca568d8d173a4054adf81a1252a588c5cb55bf973a5884877936b1cee111c77b95bf1d4a174cac38fe51b0246b2a56d62121de4dac9d78c271a6a2ff460c8e77088e3bdc77e866f1eca3b9477485a7295a56fc75281312322588473b84471dee34d461390ef26d652b4adf8ea50262383c7158e670cfa46ac99e915722b22ff460c8efd0cde3d947728ee9188a3e2c8058c191dd231147c5962121de39dc2238ef71dfa19bc7b28ee51d224dac7078e2b275e4cf469a91f91a524b3472386c3097a45847938fd10fde355c9b3500ba2be36746d3900b21e238bc4d39327177a2a34a908c5b25f5464672e95f31b72464494656238c4a48727f2ce77088e3bdc77e866f1eca3b948fc8fe4ab0f4dac9d791919d861f5c0038f4726ee4642733cc271a6a2ff460c8e77088e3bdc77e866f1eca3ba42d38e672b0e399c8288c2717fa3d6c60c8e77088e3bdc77e866f1eca3ba42d39623187a046c2208fa5113a041c7de8e4d0a5638f40d093af1c2e4c8c78491fb19ae47dc7508e6b1ea6405c8778ea50cea3da42a28e8925f657ac9138eeb27463c02b11c3eb1a6a4b3460c91651cce41445fe96231eb6306477492cd22ca3d7c6138f13183e457c72384bd221e169c60c8ee9137e3ef430e93af0a56393473b84471dee393c8d091bf275e39dc223854513e23f5c2ed91d3172644fc73c89eb2c423bccb0190e0a37f3a9479c96211ed23c9c4968927139e02d43f791bf04a643828d0d3af1cee111c77b8efd0cde3d9466b95b11ea643bc7528f691e4e15144f88331139e4d647ab94c0a21f08240835587964645748778ea5295a39cc66b9587184e34d45fe8c19259a26fc7e5945122ca37348af89552c45561ea058fbd2b7f56fc6144e73a3ca310e6db852b245d52b66948c191cee111c77b8efd0cde3d9477291f921d62c8c7488fe917fa3ba45cc81a1252a18bca568c27188552b63fc9056ab7f39dc2238c191dd2169c6d68e1b1c2e3c9c72e84bd22bd4c8e73b84471dee383c6148ea51e725884a778f69202e0c6c1398cd12646434a614ce0f275e151484487d7000e2e4c7a391910eda33447ce5185a75e39dc2238ef71dfa19bc7b28f0923f6335c8fb8ea11cd63d4c80b90ef1d4a19d47b48545025e273c84a8f572151588e6138d351b9a499a69acbfd23ca39dc2238ef71eb630649b88ee90b4e2a3c69a8f23184e3ca47339623151e3d6c60c8ee91e463ca48288c271cee111c77b8efd0cde3d94772918529be15645fe8d29259a46dc34f939f264e2eec2ff912f173a1f8c3a58c210e7a38e42c35623a3d24ebcb118e4d29b64dac44e8ea508823d4c8ae8ba52b620fac72e8db7200a2af461456238ab23d6c60c8ee91e463ca499e8a8f1cce414469a918517fa4dc4b118bbf1fa2269c8db918d09e64a0c90b91e91b6e39dc2238ef71dfa19bc7b28ee52b7e0d3ca569453288a31746688b0726ee39cc84654ad9cee111c77b8ea51e7251347b48927295956fe73b84471dee3bf43378f651dca47e49b3914d234e56fc8fb8ea51d8e) (ReplayFast.packedGroup 6 0x111c77b8e4d02623bd484455f3980234d46d58c690a5657ca8b0cf5b26e22f648f48d351cee111c77b8c191dd2169c72a9161188e30f43538fbd1c2e31bc726852b026231a4b1296011fe647ec7528545231e4222637c5a71eb6306477491610d4e3ef462a8c3d1caa4dc45ec91e91802309ca6f8e77088e3bdc77e866f1eca3b948fc90eb1a5231bc71b883d09ee1bf4047867d201e47747aa8cab19da4edcb0e900698df458461e8c0126fe169c7ad8c191dd21a9c7de8e5526e22f648f48d351cee111c77b9157294645646ec8ff2ac4b34d46348e171cee111c77b91592112151498b8ea52ba24572803d007037a3fa29dbcc3d18024edcb128c6e99db20f471b8c0126fe36ac70b8d351cee111c77b8efd0cde3d94772936b1d86422467687ef22ba4a3487794731e4d32ae61e8c0126fe36acaba4f559c6e30049bf8dab1a6a39dc2238ef7269258046be8b2321d2587480b91fb19da4dac9bb8f551d8537665c98ea4a947436461e8c0126fe36ac70b8d351cee111c77b8ec32112151475293b719da45728acc0070bb63dc4662961aa2af36ac72a8e77088e3bdc7ad8db11b7a4fac7528f531fe650a4aba8cdb1e254fae70b8e551cee111c77b8efd189e151484480071dde55d49a48fc11da650a43b4817d207555d60038f710bb640e4662ccc52ae9458672a8f5b26e22f648f48d351cee111c77b8c191dd24b342d38f5f22ca31343d18fbd22c23c4c30e93eb1eb63c4c30e915722b239342958c212a2a31a473b84471ea64574b108ff31d4256c476e8ccf29463ae4a148f471b021f5c79993171fad4fae9f58e3307d62d8c591915d262e4d248778ea51c163c9ca6d8e1b1fae1f5c00385db23863c647b88e792a2a27c42fc909927ee38ac74f8dd8aa2b31a47ad8f130c3a39dc2238ef71dfa19bc7b290ef1d4a15144f88fd70fae001c2ed91d31e8e3c647b889eb17263ebca8a89f11cee111c6328c67164631dc6558b9d070a559aa8accd72a2a333c67e920d212234849a64b939cee111c77b93492c022e4c8fd50d99cee111c77b90d8a62f15143f79316a2c3306496691650262074c9f54bd998324b345ec85af080e45925eccc01184e306477485a717b21cf472e916102624dfc6ce910ca2c3300434f8bd9259a306439e91651a52537c56b91610882309c9cf86fd0de2479c555913b1ca20c5c2d38ee91cba150469a8e77088e3bdc8d38105210a391404a8b331f7a385c8258d2929be4b3456b9161020a1a7c60c873d22ca309c9cf86fd012219f473b84471dee3bf43378f651dca47e48758d9b0ec6501c19d8fe9113e46b2825d04b1c9a14ac63490b319923c9c8209305207e58046be8ff31dba47ec8738ea4999343bc79c8f532c422e4cad851a798021a7c69494df259a2f6456b9161184e306439e9165273e19f48d28091234e537c69492cd20a633228d3cbbf0b4e3ba472e85411c8e34d473b84471dee3bf43378f651dca47e48d390ef1d4a3c9c70e92d526ce169c7ad8c191dd22f6439e8e5d1802340c96691651a52537c56b91610de21a7c613939f23ce1104555913b1ca2150473b84471e4e387469a93491c122774a5a937f177e4da476e8ef71dfa19bc7b293c9207e3d3a9e4cfbd15a636fc7898ebf19ae16949e451a7a34e227c69494df259a2b5c8b0869f184e306439e9165273e19f48d28c01012258848ae94ef22ce34d47f98e09177e51342d38ee91cba391c7f0915b202e366c6458cd3209614ac75150078262300491854b59a6a4d2460c8e77088e3bdc77e866f1eca3ba42d38e4d0a5626fc66b8fbd207e463c85952d59cee111c77b8efd0cde3d9477291f925aa317480b94b5229d4b5673b84471dee3bf496a867518ce319473b84471dee3bf43378f651dca47e48038d4b228638240ca8f90a5ab3f0496a92712851401e66986751bbe322c92d8b672119459e40b8c3497b31a7c6008c2729be306469492cd17b245949cf84410dfa459c803917317c62e7c8b08aab17961e828b9d4df259a34a480390530d3e309c60c8bd922ca4e7c37e93df0b4e3ba472e8c011a6a39dc2238ef71dfa19bc7b28ee522e64dfc6ce8dab24ce38cc0e983eb16c62c8c8ae928d269243bc7528f271c3a27746ee8e7f22e6309c2d38c191dd22f6472e8c0126fe36749338b631cee111c1f5915d21de3c9c0e98ef71d4a34d459193491dfa19bc7b28ee50d3e4b348b2939f0dfa537c80393df251a479c18b84411556418c378913b15663ef481f8f4e9cff45845de8e7f19a60dfc8498195072a39e474190af1a1e396a8b9d4df259a34a480390530d3e309c60c8bd922ca4e7c37e93df23ce0c5c8b9916f22ce19f4220915522a6300469a8ee90b4e14ac09889bf18423ef42c38e39112241f4a578bbd178646b486554afa2c22aaca578bcf227619945c69228a00f1a7c61392cd18322f648b2939f23ce0c5c33e85a71dd239748aa91531802537c69490610de222448b08e39173e161c8108c211b364dfa5eccc271b9a457a86cd4db26d63a948fd8f531d41432e73b84471dee3bf43378f651dca2c8c946934919ae39fc81f936b28ce39bc9bb4bd3a0c641842758bd321b2432a5e7cbcf20c22f645eb83a6979f2f2c5e683a6a0c7418c5e7907c9ccf334c81c4d359eb6306477492cd17fa34d47339395200e0d7c8d591e71e46)) (q (ReplayFast.packedGroup 6 0x12f45ec8a8f02c230046138d29107a04c453284f70fe649fc92b9059161e153c8b586e31c723ccc2c38d9b1b12360c5cc8b23245e561aa60c5a71eb630647748e5d1f162f6454781611802309c73b844726e234a4a608e55080e312462687a323d23ef479c8e551cee111c7ad8e4d02624c5c8c78e77088e04c498b8d350a5631a47268ef71dfa19bc7b287d718de3c6465590ef1d4a3c9c4f892a305ce31dc66b4f399e7220f427b87f31e26074c93f9059161e153c3718e390b0e2e748ae8e3f291e43bc7938f691c3617e44e789272b262fcc8704f3997b22a3c6008c271a6a3ce427b8e3d034226ac8c28c0117b22a3c6138f3909ee26ac0d08e3d1cee111c98b81611a6a3bdc72f9573250639c48778ea51e4e3da4a6d8e1b139e42248e989eb26b1461686c8c69230a577473b84471dee43bc7528f271c3630a2aeeccab1fe553062d38c191dd239747f2813117b22a3c82885a71eb630647748e5d1f16142c6138d3529be39dc2238ef726e234a49668e4d137e3ef4a60852b0b4e306477489bf1f7a31a473b8447262e57742d38c191dd226fc7de93af0a56393473b8447195643bc7938f691c36273c77a91d313d64d62aeecff318de43bc77a8e1b1e4d53068f4869f0e7a3c4c6e68c210c3a44cc75e9171086a38e42c38b9f173a45d4591915d20c64d248778ea51c8a1c0c7938f690b3e3f5c4de94c10fad39c67a996211fe653bca14901719a64fdc73895dc9e7339dc223931717b205846008c271a6a3d6c3f98f130c3a3ce400391d31ee227acb128d351cee111c77b94db21b23a9472f95731ea63fcc8128ed314564812b12d62521de3c9c7b489cf26b158967f98e0b195645745ce83eb1cd93ce669a8e77088e3bdc7eb94db21b23ce47528e5f2ae63c9c7f990251c36564a8c7cfd722c318747894fe597b22a3c6008c270bfe37346ec913716aa49faa60cf19298132ae7a98caa97b334d47ad8c1926e23ba42d38bd923d23f949ba91611c9a14ac09889bf1f7a382c8c793752c49463e7c5918f0b4e306477489bf1f7a04c42958e4d26ea54528c7cf53195545867ad937117b247a47f2937522c230046138c191cee111c77b8efd0cde3d947728ee9259a169c8c78fbd1c16489c72e916508822274047900f1c6e33b472f93b72aea57448ae928d1d4a536c76153b79cee111c98b8e171c164dd47ad95752b263c4a676ce370b4e3d6c60c8ee9244e39749669165231e3ef49b88bd923d23f949ba94a299575884ad88ccf1d723d1c0059466a9474564a514e37a2c2309c60092cd1eb6306491391650882227404791dd201e169c7748e5d231e3ef49b88bd923d23f949ba94df1cee111c77b8efd0cde3d9477291f921d634a471b8cab19da4edca7c9006a44f37348b08c2722be227c933518fa2c230046138c19259a463c7ad937117b247a47f2937522c230046138d351cee111c60c8ee90b4e19f48d592271eb64dc45ec91e91fca4dd46008d35183239dc2238ef71dfa19bc7b28ee9259a169c723937f1b8e309c44f9266a6ff39748b2937f1bfa36746d58dc11b7e36d4af69375184e39dc2238ccf28ce002c3e38d7f1a02426c79382eb24cd57b666b8f0923f647dc7508ebf229a3d4c3b48ea52bda2384777855b13e2428a913d5e31cba4dfc6ce8dab1b3636d49138ccf28ce002c3e38d7f1a02426c7938b6321c5489e9ba8c191cee111c77b8efd0cde3d949668d9d1b5637046df8db522be335c78491fb22ca47dc7508ebf1bfa45347a987691d4a57b40be88e1072a3a0c9028699244e47eca6695ab1c12552ca22518f8bfe51448b28dcd24ce2554af1cdc722bd35fe33e86fd21de35fcaf196209fcb45845ec8c01184e34d473b84471dee306477485a72c023f947de89bf231e47842d38c191dd23f947de89bf1a6a4d245918c01184e43146d5937f1cba371c8cb50c59a6a3fcc73b84471dee463c75285a71eb630647748fe51f7a26fc9a48efd1f824dc45ec91e91802309c862940b0afe37046da94291da61da40d191fd1e8e24747c350c5a6fe39745918dc7232d47868fd8dbf26fe39746e3915f097a3764047900f23be478472f908f21721c748624dd99802309c10485fe988f068c8fe518f8b4e30647748fe51f7a26fc9534fe59a6a3fcc8779349164639dc2238ef71eb63064b00937117b247a477493af1fca463c69a8ff31cee111c77b8c471bb2311c0038eef0fae57cc7ad8c19174a11049b88bd923d24ebc69a934916462e7473b84471dee580476e8ff31dfa3f048b08c01184e4dfc44e86fd0cfa3d547528545172636f47da9428a31f3e2c8c78f5b1a6a39dc2238ef72c023b749a48b231fe63bf47e0916126e22f648f487d7000e3c64637961d1a6a31bc3eb8f4726922c8c73b84471dee35f4b008c01107a3f2c37e867d21d2405ca7c8c6923f64dac8c9561d9d4a1514a6d8b932c3a2c8c5ce91611802309c72f8d81201e456c0478e330bfe38f463b561da85238447778b9d1f69463e8c78f5b26e22f648f493af0a8a536c7eb861d1e25463e75294f918d247ec9b5908b0c3a3c4a637cff31cee111c77b8dd98a5604c46ec4fb59f6a467497d4c47abe63d6c60c8ba5088234d49a48b231fe643bc7f2937117b247a49d791611802309c73b84471dee3bd444e86fd0cfa3d54752854529b6422277ad3af1cee) (ReplayFast.packedGroup 6 0x2c7c0348ff524d2467c60c9036a33f467cae891d923be0c5c80a85ff1b3e365c4df813122b6227c5e9539585f62e74a6f8d29259a4e54aec8a910c024e5c6c290212232028c8cd8c62a72f4e5c8ba86f10a1e4184ab8921cabb34e546e18b9d1b1a2f6469495d9243a487c2878d9b22422b5c88b911b24d22fd29cbc15b0232318e8308c63243944865ce8d8d17b2537c69492cd22ea44449409120abc311cc6479039291257843e354899a02323c23994889873382c3439038a047169c8118fbca8bf2f64403945f253a4b12749ccd327ee32341b38e929b83370404a81052101321e6688e0f13463a747ce8c8722821f628b8c76d2119510663e9096ab8b3024ae254a79b122e54a53539ba736405a9e8c17d191e376cae5932911264f44a204e81a3ee39ac7408e09257640ec2bb92faa2d73824733537d981a309c9be4ebd88ee405a801cc8f247d51fe801947e9daf36ec60492a3179a3b5a899d1331922424a899cfdd1ba632166428c8721a1436675f960108ee3dda699cbd915ee3b8c69394cd1cc132d69b08ce7196a4992655cefd0cdd4b3e6818e64a7432f644b493a0a57b3c7477e4bf397e63f5a9d6cea51ea544be60c8af71b86309c6058d5f243e447c10a9277225d3ba69d68ee897732ee47744f7d98323df495e84d7182d3df63a68f7d0b4e4b3c79d4ba598322e92808cc1920214ab660c92aca7774eec7744f299e523ba2a4ecc1929394f869f08ee8a77330649dc5485983252129cad3951dd1399660c8e649ec73d8c7744e5d9cba3ba2896cc1922593b8e60c8ee29ebf3d7c774527d983249f2895cc192255345660c912e9eff30647bf516598324592957d2af1dd13ef67de8ee89a4f306469352b1a5623ba2a13c08d284d511670b8d0109da49229a6cd211a894a8e6dd8c09243d4c563789315122242129f7c47d21714f3e3618dc7279d32de65b853527dd524e3029492a0b308fcaa5552597b2201c59191f71f3639aca92914ca2c7378466790fcaa1719d4669908c98d74d848638c6aa4cb306495e500d97b22e741f5927a9dd33064774520f973a53f41f5927aa9fb3064a7e4b73973a2dcc9078ab107d6456a8f2cdbd1b0236345bb8b731b8647947e88c03201a483c55892652a16458ab0bce6f28cd354e1b38d52abcb2e64af2530f97fe4c3a759ca8724792e0e5c18eb329de585aa6dca35209d426676384c5213145765469326a4af282c49691fc979b2f3490f4f8b9c2205348444bcd979a485a858cff91a7144fe73c913f2a9e3cb42b790b09fcb2c8c75c8ed119a25496a929016a737301451a939a9fdb47dc7358e81aa6e3a026e7c6f523654db62b0936cac432e6414d8fc29deb2e6444c95e4a94718741858fd69e931da450581a31e924a5a8accde119a6335494b8fcd0fb23a34508925d21f9566e40b8ddb1916334c81c800b16ba3f746b9959b21a13f465ec8af71fa14fae76d8d18a8cb3b745ec81651eca5192626cbd902ca2fec6df9218a22b2f6457b8bfd1b722a3488a8c4d243d397e702812321152e4e6518ca11ba532266448c85228943de6328c6721ed3586a178f12aa73306473b9539187e3584ab08d2716c64bb26b0cd611b12360c9aa4c4f9bbe37746a54e719cee4fec673541d96e647dc735941c9fff2c8c6518ca11ffd4c8e68c8f3b26a63982af9c5a30b5e3aea69ac6ad285e3c4aab9cf6517b2059476e8f092ae63afa7bbcbd915ee3ddaae2cdaf043e5712637ce5523652f667ad8bd91e4553066c08b9d0ba6456a5eccc191dd2169c6138bd9151e53045d28c6f1eb63064a608ba508822f6454781611802309c69a8e77088e3bdc9b88e172be64c8c813889d0d3e20f472a91e91ce23a94627854521122e4c72f957327d52e4e69a9159172539c67ad9371183253045d28c2717b22a3c99190270d3e47a42208c01113a395441e81a11c7a57cc0b08d351fe639c472f94a298df3ef44df9450a6475304af98e171eb630645d28d3526e2393429593231caa16bc8f48c6f1dea3d4cb108ff32b62333c75c8f470016519a991c1310a563934a6095f31c2e3d6c60c8ba508822f645478c01184e4dc48288107275238f40d091e918de3bd47a993232b6131be9d794c11a6a456463754c197b22a3c6008c271a6a537c7ad8c191cee111c77b8efd0cde3d9477291f921d64dc47748d290b4e3974a6084bd1b9e3fb43d189bf1fc93fb67de8fed18323ba47c58bd9163e05846008d35275e495c8ae92571cee111c77b8ea513e239dc2238ef724ae3a94a6d854521de4ebc60c8ee91f162f645478c01184e34d477e866f20b239dc2238ef724ae3a94a6d8545275e3d6c60c8ee91f164a8c7ad8c191dd23e2c4e794db0a8a4ebc3eb91d31e3227ac9a68f13137a4242951cfd70c3a3c4a82ccf6913561fcc27b852b18d2416400391d318de3dc44f58faf254651144498d15240945767a98ff31c1645740058b5d1ae632ac2958e5f2ae650a4769834f145634cc8ce944c9957382c9d790d9195545767a98ea11dba45745ce94ef1f5e4fdc7cd901703423ad27f6d1e90d3e3fb420387f31fca44cc75e8f131c9a14ac098916b22e210d453b8c2118d238e461c85871b12360c5cc8b2322ba4a349a48cd721de3a9458392891ed21d0c2cf93971e8941669d78f5b22c23f5a92bc5a718323ba472e94c11b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc61385ff113a2d5462c946d211d4a6e66b8f5b1e4626fc613867d0bfe2d5494d4dc797b239dc2238ef71dfa19bc7b291af16463fc47f64f298b4e2e9472e8f291b8e39dc2238ef71dfa19bc7b28bd91b8a46bc5918ff11fd9371e79485a7174a39746e38cd71eb63c8c4df8c270cfa44e410485fea35f2e746c68f5b1e46309c5ec8d2924ee46ba794cf29261a39dc2238ef71dfa19bc7b28bd91fe2582a794ce77088e3bdc77e866f1eca2f647f88fecac173d6c7918c0b181a39dc2238ef71dfa2f649d68fc12bad4eb68fb8e6b202e467c73b84471dee2f64aeb960b27594c362d38ba51cba4c3473b84471dee3bf43378f6517b23532986cdc719ae3d6c79194771eb63c8c6038bdb1b8a309c5ec8d2913de4c340b04cd79eb63c8c2d38cd6a33f3d6c79185a7233e3ca47de8cd78d4e1e8c66b4f299cee111c77b8efd0cde3d945ec8ff11e52382c729919f24d23d6c791883d0262309c73b84471dee3bf43378f651dca47e48758bd929be34a4966941d1fd236345ce85d3204630348ee5023a3ee39ac7f68f291eb64dc48cf926923d2408c80b8c8d19a60d9c9bc93f6a3bb477403491231d6e303c88951dda3ba477c8f1907120b636246c088cf21913ca67ad919f1e463ca473b84471dee2f64b008ed0a4d33d6c79185a70b5e101c66bcba51cb9467e73b84471dee2f648cf8cd71eb63c8c9348c070b4e30f47f18fbd17b22fdc8118e77088e3bdc77e866f1eca31a464a8ff11fd9335eb008ed0992b4dac97e8f470016519a634cbd91cee111c77b8efd0cde3d946a64c3d9eb63c8c9348c07233e04c473b84471dee3bf43378f650b4e2e9472e8c3d1b5631a47de8dc7192a38247038cd71e122c8c8fb922b229a27cc9f74c95a33e2f6464a4c3da33e39dc2238ef717b230f47ad8f2324d2301c73b84471dee3bf43378f6517b235349348f5f1efe002c7ee8f5b1e4630345fb8e77088e3bdc77e866f1eca2f645f68ccb14223fc48d64bed9bc23354934800b1eb63c8c6068bf71cee111c77b8efd0cde3d945ec8ff11ad247dc6468bec987b580476851ada3ee3fb47358c71202d3dfe5fb8fb8a4d33d6c791883d0262309c73b84471dee3bf43378f6517b234a496685ff0dfa2a3c9348f7f1eb63c8c6138131107a17fc8d68a8f233e408c73b84471dee3bf43378f6526e2169c61e8fe31a023ef480a94c127be2c8c8f48cd7269213b4a5f87c726ea519a80ac5a71fc63ef47ad8f23184e04c441e85ff235a2f6461e8e77088e3bdc77e866f1eca4dc480a85a71fc63ef47ad8f23184e04c441e85ff26f6382c6948bd90dfa49a433e8a8f204639dc2238ef71dfa19bc7b294df23ce4dac66b8f09164647dc2e99471235639ac8a68c0f202e566c5c351e78b4e3f8c7de8f5b1e46309c098883d0bfe4dec7058bd9187a34048f383171a521bf4934867d2046537c96693910b4e3f8c7de8f5b1e46309c098883d0bfe4dec61e8bd91a521bf49348a8f233e408ca6f92cd20a6432c2e991ab1b42499a865ce171cee111c77b8efd0cde3d9477291f921d6537c865928929114e469c89175181e2e7c56b90211b4646ba80ad1e919d24dac6a64f7f9efe37148d58b231fe23fb28d6c08f23ba403c6948bd90dfa49a45478f5b1e4620f40988c271cee111c77b8efd0cde3d9477291f921d6537c5ed91ad1fd248bc6cb9231202a2e3437f905aa7bf479c18b86fd29be34a49668a9527be023462b53dfa7be4c5488853919c2e1bc498a90611c8a391c9c851ab9eb63c8c6138d8d173a40528cfcf5b1e4620f40988c271cee111c77b8efd0cde3d949b88bd9259a169c7188dc3181617fc37e8a8f0cfa479c8cf91ab25e230dc7ad8f23184e04c441e8c0b0bfe4a9c5474c379f7a4dac61b91ab1a522f649348f5b1e46302c6e18c2729be4b346cc8f5b1e46309c5cf86c3235e36948af4d99a2222f346ce8d99261930de72e912b271a30dc73b84471dee3bf43378f651dca53044c7915c986f4dec67491e8a61b4c348af50239eb63c8c41e8131184e4dc4a6f8d29259a169c72a902323d24ebc7de8c37174a3974a698c0b1b7617fc547867d23ce578c8d586c3179a4442a69ce77088e3d6c9b8902323d24dd477b960117b23b42811ce551eb63c8c41e8131184e39dc2238ef70b4e408c61e8fe31c2a34047de903f26f6534c2ff937d17be2f9c5fb8c0b25e235f49a48de126d6405c97e8c8d2489408e72a85a7174a3974811903f0e7a3d6c7918c27206e2a3c6e6915ea06f3d6c791883d0262309c73b84471dee3bf45ec85ff18163f04aeb537b9cee111c77b8bd929be34a496686fd0cfa46ac9bd8ad722ea40dc7ad8f2317b2302c17d938ca06f5804768537b9eb63c8c73b84471dee2f649bd8c0b2c023b429bdd1e7062e19f48d58f5b1e4620f473b84471dee3bf43378f651dca2f649bd8d2917b21bf49348a8f1eb63c8c6138e77088e3bdc6c68b9d202a370cb008ed0a6f72c8c9a4938d26f609dca75519f9eb63c8c60391ad164639cc9a451ad811e403c33e8f5b1e462e742e98b8b1b3646b2978cf5b1e4620f40988c271cee111c77b8efd0cde3d945ec8d2919ae47ec59196011b1a2e7460585ff0dfa4bc4547502383a6408aab2cbd90c022d545ce8d8d1a520584ab293fc9feb30346138a3511322e746c68bd91a524b3475a878b0ff2) (q (ReplayFast.packedGroup 6 0x2e0c7a98cbf2b62282c6868ddb191e2ef451a81a11c7238346ed8f49252e333c7068ddb191e32644498f1524b63fbc4769208a52f35248f44e399fe63a8476e8ecb2b8a3b4cac6819524b6224c71c4d9f9b3e3fcc667929724ba496c0289144a52f383450592969b3f2f6464c91a52a1a3d4c5ce958b1f363a8476e5297832a1f6472c8c7f252d32fe73b936b17b234346478bbd234a2ffc711950d1ea62e746c68cbf18560fac7368d29221614ac6cf8d9b223e48640208ea1209a430476e8e3d072e3b2c7d38ff320223c8c7bc8d271126531a686d50d1ea639dc5ce83eb2216361468651af9cee4694a868f5328523c7c7508edc9aa7205c1b38de119a238346a98fcd0f9e2d9c496914519fe3ec28d2cf532bad4c1e73b8dc318164c1a71ccd4923d1451e5fe941504ee451aa87cdf12a1d37ce6f58df29a2b34549b84ba5a6d640baa0ad26928294b5e40b92d6a28f269c8a35215a4d2485490e8dbb1faa47a41d48609255d5436591950c9b8b3f548f44c9381c619d484a4fd59a4e4dc27c7c36723d24f8479150b7975e2ed494954b19fe23b2a7bece77185639545dc830b187e4d8434f8f7d1b9a52c27c4d2ed1ced349673b8b9515ae36146925349a4d2160c95152479f7a2e7461f83eb258543fe7068a0b1bc2376c64d8e13123a43fc8528769248d2e8e6f08d689c833fb47048ddb191e326440b95a919a6569ead38feb22f636cc868932b8cf631e4995517b8f9e004c8bd8d732b1a4822796ceb326822c8c8fb8e6b191e377c543923f236a3824a808195233a063c796814d1e9a39045d18eb326822c8c1f593489747111c5d18d271f1242dc7c78dad2af23c8a7c4cf532bad2e8e73b8c8f1bbe2a1c91f91b51c123acca808195233a063c7968f4d1c824fec7c78f532bad42dea9b8e09150e377c647923f1e9a46d47599501032a46740c78f2d216e11e4ace9017193a326c5d18f89177a3b2c73b8bd91bbe2a1c647923f1e9a46d47048eb32a0206548ce818f1e5a42dc719814d0f8e39049a484471f1e4fec75b958120222fdc81c53499cee339c9768c3ea9fb2f6460681a11d693ace6478ddf1d6551866c49460a2c33dcc73b4d159dc649de9678e60981f303c6864da19cee30ac34f8c171b1e4b446d08dcd24ed4cfe68c8f651dca4cfa93bce77275e1a7c88f85ff24ee16bc68a4c319cee4ebc94d81312a2236b434f8c2b17d217fc72a95931c8a30c29a2cc9d1936450260bcfbd182d348e69193711c8a1fbc1a7934522c23c8a691c7d72946348c14091049a471f5ca519445220955e673b8c230f9655e2b0fce1705024222764d36b251e4d5472b951b1dd54d1673b93451ea655847649429088e587c6918b9d24f545868b083eb269253f28b0d16103a63f528b0d1611d4a4a6c098883d20e1458677b8f1d22c2111c6c193551a314d2678e8d8922c134a673b8ec928524a7480b54fd9cee3ef48778ea519ca40647939561088d45866e38ef71e3a111c6e88d1918223dd29f8c3dd1ced4ebe4b48e769eb729cc73b4dc785b239da7dec4d71ced4a6e0738e76a4d32bdc73b536b82ca39da8cfc25d1ced2f664038e779cee2f642238ef7233e4dac93485a725363ef46e38e77088e3bdc77e866f1eca2f647ad8545275e3d1c7898cf11fe23fb29b5cea51ea6575a9d7c5a725363ef493493af1b8e4dac7ad87d727e23f5c8b094fca4d33d6c9b891e924d23c8c34f8c271cee111c77b8bd91a52169c9a48c93173a371472e8ba51c723d6c9b891e917b2324c5ce93491e461a7c73b84471dee46948d78dc3181e3ca475a903f2c023b4271cc7e30cfa1d2c08380611c720fac2c38ad71e523fd49ca903f2c023b426e2cc93269249a46e291af2271324e73b84471dee3bf43378f6517b22c8c7f88fec9923324464990a4a07f371c73b84471dee3bf43378f6517b240fc7f893aca07f39dc2238ef71dfa19bc7b28bd91fe23fb29a4c5a725363ef46e38e77088e3bdc77e866f1eca2f645fb9349207e32547f88feca6933d6c7918c0b1b8e39dc2238ef72c024d2476e960a9e5339dc2238ef71dfa19bc7b28bd91fe23b2a6d4d27d1b51371e7ad8f23184e4dc46e38c070a563ca466b8f5b1e46371c2958c0717b6309c5ec8d290b4e2e74a3693fd174a31547ad8f230a56301c67d8e731eb63c8c2d3929b1f7a467c8ab4cfb99f6403cab2808f27b54ff672e8dc527fa486c9188d9b1b622dcaa36cf5b1e46371c295946d1b42365c92c91a919f549667ad8f230a56301c613867d0bfe2d5492c546d9eb63c8c6e3852b180e309c8d7867d0bfe2d545ce8f5b1e46371c2958c07184e39b266bcb231cee111c77b8fed1dfa19bc7b28bd91fe13ca68f4869f24d217fc047867d201e3ca46cb8cfa9e533d6c7918e77088e3bdc77e866f1eca2f6460391af16463fc47f64e739eb63c8c6038e72a46f26ac63092369b8f39dc2238ef71dfa19bc7b28bd91a9944e67ad8f23184e1cf46e69138a8eb0b9c4f885f928ea31da9f8c5a725363ef49d79444a5373d6c7918e77088e3bdc77e866f1eca2f6494d8c071a9a4a6c73b84471dee3bf43378f6517b24fc47f8960aa7e339dc2238ef71dfa19bc7b28bd91fe23fb294dcf5b1e4626fc6138e77088e3bdc77e866f1eca2f6494d8a8f27e22c8c7f88feca5374a6c6e38d971b423ca466b8f5b1e46) (ReplayFast.packedGroup 6 0x3f449495333964647e45058b772216366c6c08d852666569496252439ee2519aa2fce07199e2c8c2bf8d590cde469477b84471eca3b948fc8a0b16ee362c6c48d811b0a3c749998d4b28be4b146478a871132490c78a93612312163caf05617999e2c8c5ce910b1b4e4b44726961729d9303e6e18fc1181d4a6e6948f5b1f81374e5aa953c9f0b2c8c0358f851ba54bce9468c5d181a2e640d094fd28961bec99353bd9dca3fc49de8c5d25e62e640d0929aa59f339c6998029259d4c3e10a89351a293d6e5fe8c6b202e4a747ad8d9b1b0a2f349624c6ba3f2453c7e8943b151a4a4a7adcb9522154df69499016a4d33acc78e4dc1a6764cf46b2519fa33e3702ae2d2692b89529ea538e76a7372f649cd53afa75e4df276bd2691dad4c567ad9314a0c73d6c83152a3a4d24a8a6e3d0ef1b8e31aa7a0cdc71e8144be8978e76979b49a45e6536ba6d64c3a93fd3af1b9a309c1f5927f1bb244da60cd3af1bb1562e5ec958aa90749a4a4155e597b25792a49cdc7292558865ec9620a4374dac90d4fe597b23f92a13d4271ced57ce9d795f2aa834dacaa054db97b2536aa28d3af28a14cf6934933ca8c7518c73b5287a6d64a1a820d04121dd361e6e38d86986b2f6461a5497a92e39da91ad36b2469533693494cca71b49a49c6531f9eb64c7a8dbd269236d4ec69d88e76ab33566473b4dd59baa39da9ebd3d71ced49ee93d8e76a56b371c95a54359b8e50d277fceff1ced4b469688e76a3e347c473b4f999f3239da9fdd3fb1ced4bb69768e76a7534ebc9d44ce599ca39daa3bd36b28ed3dce7b98e7699774dac65d4b8ba6d62e2aa88d5111ced56969348bd92b495686ad08e76a70f2f649c34beb97d639daad9d5b31ced4f1693493c4a0a34ebc8285301a4d24c02a9fd36b2a7d4d969b28e76983b2f6460e55c7a4d2571aae4cbd92b9156065ec9580a9a32f64a684f1f9e3e39da94ed29d1ced5626ac48e769f4343bc7d08e76abef49a4afb551ba6d6546aa0cd4191ced40d69348c192069506ea0d8e76a73f4ebc9cf532d97b24cb2a50d4a11ced431e6e390c6a31b49a48c6526f97b249baa46d48d1ced4f1e9e38e76a87350e473b505f97b2417aa0bd19f282d50ee934943aa7b34f6473b4bdd97ba057416e8ecea6234dac9884fc397b23f0a817d36b205d442e8858e76a0db41b473b4fbda4aa39da975d2eb1ced415682a8e76a5bf4b7c73b4f379e6e43ba752cf2721dd3abe9348eae9abf49a46af4f699ed243ba8d2cea523494b0e7de92c2a627467c9894fd3a33e3f4a963cf5b258d44968928e76a26344c473b511fa23e39da94dcbd91f853ad65ec8eb49d534ebc7545027a75e409a802d36b200940667de90189f1b371c7c65231a6d648c2917d36b245d3a5e9348e96a43f49a490f521da4d24872860cbd921814fc69b5921aa177467c85d50b9a7e242e290bd269242d423e9f8908e9eeb371c7ba50859eb64212840d19f210141fe7ad907ea0fb3d6c83e50799b8e41e2838d29b20e151369d78106aa7b4ebc2ff50619eb64182a25cbd920bd416e94d905a9d774ebc75d4b81a75e227282bcbd920ad413e5ec904ea09b2f648264eb797b23ada5f9d3af020e227471e8e4d17e6428aa97d2691bce54baa9ad0b72a6956a69d78c01088224d444e4ff3923a1f5c8498dfb2b25569e1f58b9d182d543673b8743029a35646728f1ca79f39dc7298d33259e00a49e751af9cee2efc591817d221636046c292c4abeb4974afa532f9cee46948f493611faa111c9fd932ea3eb36046c291f49ef717e47bd4c55a75e17fc62a84f69ea73f04ad854efab4239da5c1c6ad0f4a33aa77acbd91de943be87791a5a34a2e0ca778f53235e405c646950d102e569c7f995a924d2569c7f98f53234a2fec6db8b812896485ca0a953d234a3d4c5c0950d289a53bc8d7901717060d9c449959d1c062e94769553da3d235247bc953d25ad56a65fe95b119a256a43e7801324da35cc7468fd9125a068c63f8ed31be636bc6a99146a5af085468a4b81a6d646947a98b8118364b5a5c0d02f1da5379e95688ab1e454b5e934950d1c062e0c2bb94ef235e405c28891a517f6569c7f98db7102e32347a992d721ae19ec1b3914700ea379c48e8195072a35cc5c091d119f234fc85e8de91c5e2c8490b8c6f2211379e5c194ef235e405ca8688170a2215dc701958d1bce543c7ca91bd00ea55bc8dd550f9bba543c80e8c8d25ae435c3ca8cc721ea49a44a194ef235e405c5c1950d102e323428890d706ce1e546638e030aee569c7f98db7234a2fec69f82a91f262e040e181dd19e633e425190872116395490b8e2f21f6344c90150f5a29212ac59d90f5247242fa8a3d2691e264b649569147243d34fe934950d1c0646945fd95a71fe636dca7791af202e42fc69f8ab5117a38bc699921726e23e3a96bce030f9e004c7c98fb11ae601d4ac691bb1bce55baad4cb8329de46bc80b950d102e323463890d10cf628442888c79289a384c6ed925b247a06546b48ded1cb1569e5c194ef235e405ca868817191a334c70493ab289a376cad495a6a757334c40b8c8d0a224eac96b90d112421f3c80f8d50aa1b39dca868f53173a50a41f5927aa2b3334c64682731c0e45644968c7b21a21f3c6f18fb0a35f46bc7a98cbf2b6237846868c8f1c262e0c6ed8d9f24d2))) (q (q (ReplayFast.packedGroup 6 0x2e1c6c28b9b177e36e499b8bfd222a357c68a508da11a47dc7359453202e44247f68b23172a479497d8f9b1dfa56048d295b31c063e6c8fb8e6b28a6405c88495b3026e3bd48f28fed164656048d2817d265a42345ca8e2725f63bf496095c72b1636746d58d9b1ea638f410495cb2576371c48e8f192025380e7e095b1205e3ad47698e3d1c063e849e89247088d56ce7f68f9b23ee39aca29901716463bf4ad98fc12bad42368fb8e6b28a6405c8848f9b211a47948fb8e6b1f36514c80b91091c9a3fb4591932d254647ec77e866f2c02571475f8e0325f605f46f691f71cd6514c80b91e525f63e6c7f686ad29864b649cd889923f658046048de7186a3bd26f6d5cb1bda47a47ba8fd4a11b56048d252a39fda2c8c8fb8e6b202e2e546158e6ca213302460291089eeb3d4c8fb8e6b202e3dd427992a31abe00a468a4deda3ee39aca2990171f364e6c44c91fb2c02302490a8bd51de930d65ea921ca5773e6c8fb8e6b28a6405c7f68b23172a4bec8f2817d2b964aec3a18fd5186a47a27bacfc127e256c2a29d45323ca4bec7f688171916376c59192c11eea37b4708908d1fda4bec8f28f751c22322c6ed8b231ce2111c6d9930b1e82496a6d9d45323ca3dd47088fed25f637b47388447102e322c6ed8b671b662fdc6c48f6928823c8c9fd8d26a11b46942b09363211a111c6738c3f24d230046e289ab274239349e85269a4d23cdc6c48b672616496c9328e47292d42369b1881719162c8c752800f211a158440b8c8b1bb64974985925b1882224c27a838517ee40346e28f69025e0c6c6c487cf00263a148bf8f2b21ba436c8228cef1a3a4842846cb67032a331c8468d8918f22fdc7b49329207637147228d491e4647a42a09460a4d3003c9764dc593564e8482883ad27c237126c4c7950636435aa20c22102624e826d9cc8b1c2636cc96e8a111ad248f27bad45323ca4bec7ba91e525f63fb440b8ddb28824bec8f28c8b1fda205cac894532582362468c8d49184e20f409892689b13111c7528fed164636249b25441a34a15843a1959d21260e14a204f759eea469482d8e71088d416e7ba8fed1646416c40b8c8b1bb63404239930b2b3a532c85a81950b8a150c1b38e5920d62c049258e1d210d416e7a0905b2b3a0d9c098900ca0b73fb45918f412b3a38f41b38795201a3da4a49cc0127413d067238893150e3a947a08d891faa3d8ca4991e89eeb3fb46ed8b23258215849b1959d1c8e11cc1c28eb71c8a2eec2238ea51b12003c7c68f751b963d8a5ddcd1919ce4994a4b8d48a70f26ac9d04eb78ac2205c8499441923a3f7478c9441198d514e7f691e51dfa19bc7b28b2328a6469477f8d4ca21358048fd5453a5f63e6c3378f652bae35347e08db718062f3472a945320d3379c9aed1e9261e3522806cd491e4647a4693948d1cc947967cd91f71dfa19bc7b2914d23ca47ecb008fd11a99479677e8fed164647dc8a68f9b23ca3f0480695d6a3cb3604601935d23c941ae8358d0320d13d4e6df8dbb1ea5395e9b092b51e3943d687a8e0b1ce143d687a8b7716ea395c68c8c3f0262309c41e941b0ba644246068eb722c24ebca53938718aa2eec82d90711a2a1fa449f88cf0f464322884cc3f1cae346461891f921ea506c884883d184e37a409890171cd6453c8ce8c3f1cae346461890f519323dcc984519d98ba3c848ce903917ee315469f8d14a33b376c647800b0f8e2d74985925b1ae649947238893233a4d84722840720c533ce6798ca3194242c287acde9164643d48fc8e9121d643ec61f8e57107a309c68c8131181a315469f8d14a1f73ffc679cc5d1f27327464d90b0a1eb395c68c8c3f186304c47858c27107a49a68138d3f1a29395e6f48c3f175e2ed46b790191646395c94795451e16588480b8fff19ca31bc9349318abe74a3c9178eea9dd3163c23f8ee8a97f481ca764c6fa6822e4c98c4de9987e37a463794bf2a1e31bcaa28cd31c1657cc9b09039107a309c5ae8ef91ac2074c6188c16ab27386c3f79592a3773c243378f64aadf30049cf953d237b101c68a4f958b464f84a9e550f8e061a1c77454bfa7f6339aaf9ce0b02624fdc5ae8f711df257cc3e38d0121364002af9d1071ac254447cc861d1b5a3c743f78f9ea0033e6478e4c6f9a6244246378e0b200204c469f5001a4ca385c8008c6f24ca385c68c8d151c164424698883d19a604c42d795f318be3b6c81c87c716ba52fc77c950ea0034d84276900127ed543e72395931c8a41f2637d3fb19cd4426ab093b91ce137a661f94191b4e55e269fcdcd2a214b7664692dc99f3319c6328e0919ce4ee48b5959b0f8e4eac8a151479fda2c8c75b91611d953e267c48c3ea35b47dc7359017191a46b27eccd590cdd3e366c48f8ca5af19bc7b28ee49ddb36dc7764f8d897a3e325d2cf470fae3b1cb0f910729463582767d2c11d96558495691b6a48f30fc9b08b23172a1e6492385af080e345468c8c2707d6305a923d3610f322c8c5ff8c23273e54f460f92471a324b7c68a4f6d8d0e3db461c52df8e7a4b7a89bc3312bf146267dc8c392311517e1f592d09bb3226493755e183623582694cb230afe35643378f651dca282c1398d292bc237645918b9d28be442a6eccb230afe35643378f6514162e748858d81229a3fc48fb55e19f822e749994f15a02e) (ReplayFast.packedGroup 6 0x51346749051088234bc68a8e61139e4f5c9ac8f1c99d338447138ef7088e4b046748c4527ae4d6c78e861d1bba17e470d87ef1f3e176c8e98e792a9e27ac8578235269533a69608ce924c94ed672a949d1faa35244df93ae9fe74b04ad98ef7088e34646a48fed102e2c8c9608d192ac250bc1f592ed1faa38441a7949d1fe63f741b38fed102e435c28893b49a6356cc8fb8e6b1a62405c7f6881725823bdc2238d19185639c47088d49107a33940988f1d1a7e05346468d1518aa2fdc9f2959125f534c696095b31dee111c6988fed16462e748b094a705363b2c5c38f1d1d6a384c5fb8c09180a2ffc99d8c8f1ce2353470d814d174643faac4d5b323ee39acac4929d202d400e4499002a53b3fb477b84471ac20cc49608d19164647dc1f5929d229a05f4a928fd50d5a1d0cad691f71fda2c8c77b844707d64a748a692c11a323584a928fd52ac2527468455ada1022e1cafc84c51dde330a684c7431c221ab47f6817d066257e478c8ff299b7474ca518cdb1a1154967f68b2307d64b0477b84471a324bb46a450d38d5a1d0c84a559d9856373439e9130ab133fb459195b307d647dcac4914d173a49ea72bcef7088e39142a286451cad5626ac48fed25823bdc2238d1916460fac6ed85611a924bb47ea8e110e8656741c28eb6ab133fb433a92fb0a22331c80e801311c235ccac44cc39bb638443a19092a8c33f541849460a1af435c66190d2ab133fb48fb8e6b1dee111c5c39081202e19d49b092fb258234645919427229a15dc81d89dd0e863c74a1a8fd4a1034d846928b229deb491c80b508d9b92517aad9d2c12b663464223908d23ee39ac7f68b231dea4534a0d91a50afe42048f489f12b123fb459191f71dea4534a0d91a5211a3bf47358c99191e549470995ad1fd9549680b952525a5562697d8b872b12405c6688c8d0a22357469587cf16ce004c8be8e792b5a3a349908deb1d723a947268f98a10342347f68b2323ee3bd48a6941b234a15fc6c092c12b66346477e866f1cd64a847cd92fb020a384c64790811fda2c8c93792d2a103405c2b095231bde37c46d58e012102111c7228b33021e410475288c905ce2a1c84b8f192b3d420684085cf1da63afc7e08fd11da14b4e5f58fc12bad3bd6ad9908d23ee39ac7f68ef5211a3fb45058e0d258256cc68c844723ee39ac59192d3202e41648fb8e6b211a4b4c80b8fed1416383496095b31a32111c59195cb25f62e1c7d095a12c0141668d294a722c23a9482c8b869deb47a49508f9b25f64e4c80b926f11323b44b008c091dea2f546f3921cab6742348fb8e6b1fda56cc8a38fed164656f47f68b231dfa47dc7358f1f211a3fb42bf95b313e2388c66891ad2bce24b476d55e799a2579a78fd0171e3e2fac7e095d6ab7b506c8d25147a29a383450591472b964bec2bb95bca28f46948fb8e6b25a6405c8a38d48a5a73fb45058e0d06ce334464692d31f9a1f3c0098c7f24da35cc6f98d52ab5b15fcad6526f9fda2c8c5ce8d25146a376476555b3a4de56ca975c89918124bac77a8d1517aa0ea490e526fa11a4a8497d8f9b1fda2c8c5ce8efd0cde47dc735926f211a4a8497d8c8f1c263e6c77e866f23ee3fb45919393229a3604a0d91a52a4638047078fd5233e173c75f8ed31da2514c7e0526fa02e226451a926f1da258045f592eb229a376c8f28d151c8a0ea498a55238ac233441398de12a4631f463d91ff0fb20f6c763925d098a451467f87712bde3ec2a91c56119a209cc818952303f6378c4968ceaa72733441398c8f1c1a376c9c98c7f18f64a7a950cfed164647dc7358c99170e3494a13901725424532ad9d08d2b665804a3193131fda2c8c8fb8e6b202e2e547cd94fd1a914c4e97d8f9b1fda47dc989914d191633447f6827326c2111c591941b234a158499b8c7d18f60c6c7b48fd31da2384c6f091f71cd63fb492e8d49228a30049c387711b8a393470794211fc93f4e3ec8ec103624b6299bce9d1a923f541f592eca8c747dc7358fed28c64cdc7f68cd104e62c8ca0d91a51aba579c49692d8a66f4a848a65463977e47dc7358fed1646405ca319361088e3e867688fed164632645c38e0d22c23e848d255b3a11a47dc7358fed164656cc8468efd0cde47dc7358fed266e42347229361088e47dc7358fed16463f4c8848ea5001e3e34a1c901726262e1c6e88d869fa739147e95337a66e380c84691f71cd63fb45918c99170e44bca7790169c073e6c97d8ddb23ca4c4c80b55b3ab6632645c38e032b662efc8fb8e6b1fda2c8c9968e452b6647dc7358fed25423f4a996d01728c650e47c64e03a66e44bca779016ab674bec7cd91f71cd63fb499b9313202e2c8c5ca8ed12b1606846a451e59fda282c70695c51d7e1da40d190a5123a3d1c8fe8e4d1a924c3c9d7512f99a232349f25337a3ee3fb45918d8d16ea4b048a693371b72514c5ce912f1a91514e8fb914d28a63f447cd543988ee13cc7654f8d9c8a3fb45919361088e4424752800f1f1a47dc73594391d962e1c98990171812529c8d28d150e86143c90a5313a72624b496c5337a3ee45344c793369fa747dc8a68db91fda2c8c6c08fd3266e4c4a884c9dd029a4cba6bac69f27c2309ca9e501d8cea144480e8d75198d42367f68b23211a32645c38d8517360fac8855453a3ee45347f68b231932)) (q (ReplayFast.packedGroup 6 0x4cec7b2866f1f5e3bf4ab094851a324d5c84d8b231e3a217c0078ccd28c24542930d0f51ab137c66f884ed24c1482e3e387ff241632e46a2561f97ee333c61f8eeb1e16309c35384410a562e027d7d561290a382c87a8d591a6a15147d7935b1c2e587c7b68cc50bb53ebe7058faf16ba3dc477c9089294638648805035a1d640d477b844723f23b947b2866f175e5584ad98bbd25ee2e7c732935b0d8614d45f29151186235644f888e117be3334777855b215252745dd4bdfa06a3bdc2238baf2ac22e7c7328be522a256cc87591f91dca3d943378c311ab223844f88bbd25ee4d6c29a86c31726195c61f90a9292e52746734be5951a4f62618d0351dee111c5d790eb187e47e46188d18973f2e7c81a8ef7088e2ebcab08ee31a063984ad984ed21d647e47728f650cde2ef497b8be517be40bc8a89251206a3bdc2238baf2ac23b8c6818e6117be40bc8a895b317ca43ac8fc8ee51eca19bc5de92f719322ef497b95b3206a3bdc2238baf2ac23b8c6818e6117be40bc8a884ed1a02311487591f91dca3d943378e4b1ee635646668195196a53347854c99972626e432b8c3f193213b44f888e12146342c74f8c3aa4a32c8c5c9891d0cae30fc9288d5913e2238485090a31966527481d8ce7160e51dc7754b9f9b1e40d477b8447173e4c1c61f4c999ab24946098883d18a930ee8368f1ca05f36e45468d5ea06b43ac81a8ee523f140d67b28efd0cdd562677e866f1eca3b948fc55b3a1d656cc8fc9589088e4d845d79561255a09dc56b90351e15562687591f91dca3d943378ef71df956ce87595b32b124cec7b2866f1dfa3bdc22393611eca19bc77e8ef7088e35845d78d192ac243ac8fc8bbd25ee509c8a890f51ab240bc5cf8b2307d63614885502f972640bc6738c3b1a2a4e7c92855b39dca47e2817c7d700161d0c9dc946725c63bac8178d64ab1343ac78591f8a0ff41fc7724e6b9dce405a648cc9121e643e46408ddb214942665088771213147de4d18d271e453fb658394311e633cc4afc5099a1323e7276ecedd25834b047f691f7164639acac495b319324bec80b8d251d964e6c6c08ccf1a92346493784471a9a3bdc83f4d81ab1236047f68b23193247dc73592fb202e3494765889926163a049858d812b1238247f68b23193247dc73592fb202e34945c38ddb1d96226463990a71c8a28d4a6d8bd721093a067408e45146a42145eb904ea0ff32ac7b25085ab1236047f68b23193247dc73592fb202e34945c38c8f1bb63b2c44c908520fe39547238d4ea61756246c08e091fda2c8c64c91f71cd64bec80b8d25170e56cc9608195072a3a0c81c924120224c2ca80935b088e50d475252fbab1236047f692fb1fd63fb46c088172b12334c7048ddb191643449958c70a5f74eac97d4feb9fda360440b958919a638240fd8e8324823faca7e92fb1bb645eaa7ed5891b024eac7f64c99ab663264a7e8d4923d153f67f68d812b123824a7e959b27564bea64cd5b3193230fc2234c999dee36048fb8e6b202e326497d8f9b2b123fb45918cdb234a529cac08ea517fe3cb266dcd811fda47dc735901719324bec591936320da3a9264ccfed16462e5464c8b8707d6336aa85cf1d234953f6ad98e412b1136068fb8d8122993906a428f229b033fb45918d81173a0fac88555b39fda2c8c8fb8e6b2b66405c7208bbd1d962e54a7e4e41a3ee39acad990171fda2c8c5ca8b8707d6336a663cfd51ec6163c8f455b3ab1256cc2238ef71fda2c8c8fb8cc7170e39046638b871d963fb4ac48cd323ee56cc2238b230cea542c5b3801303f654046b98e831d4a003c92d8d31286a418c7058cc318723ee4907914ca0c7150434f93e127ae418c7b1810f26164532720d1a5283639048a64d319a62303292dc1fb1d062d9c646889324b637bc67c8e66981b47a49768fd49a63382c61c8fb92295331eac495b3088e3bdc7f68b2323ee2ea47cd851127564534a0d9427234a19d466385610f9e2d9c009917d1cf23cac6988b2326420b9c8f492d907d60cc497690450d5a3f52698d06d1d4933e62c7847f229556ce7f68b2307d647dc73595b3202e3fb45918b9d19b653f476555b3a3ee56cc8a692c12ac256247f68b2319f226fc84655b39fda2c8c6c08b9d07d6442a8dec5af237956267f68b2307d656247f68b2323ee45346c08b9d22155626ac492c12b663bdc2238d191a62356460693612102491c9508d4918561a7c295956ea5434a847f68b2327623b3a950cfc1254256c2923d0811fda2c8cad98ef7088e0fac6069361173a4b0468c8b752542491c6d08d48a48f56246988d590cde3d946a652a19fda4a849c992fa9b4314ac6038da0a10356cc77b84472582346460693612b1234c46ac8fed23ee39ac80b9081248e3b2c9758fc12bad4e7e613869f273d303696095b31dee111c68c8fed164630347f98e11211a3f527f9cc0d2b663bdc22392c12ac234648fb8e6b1fe6405c9da8fed16463b6c1f592d11f3237246e68f1d1faa4994ac98d0129593036ad98ef7088e4b0468c8c0d1a91336e6c2910a981b3934ad98ef7088e4b0468c852b137e3f5476d8e11069e56cc77b8447174a47dc7358ff3202e068460692c12ac234649da95891a6235643378f651fda336c92b95b1261e3f0266dcef7088e0d3c66d89eb184e4b04ab08ee31a32) (ReplayFast.packedGroup 6 0x3be46858c3f1cae4bca79dcbe9207148266818e17298a23b42ed92091606422aa62d345191253148a1525f94863582a4bd2c1292e31146818ce71b9250646158c3f137e517c591925f2bc235643378f651dca3fc4a9a94511cc23cea92fd2c119ce372461f89bf28be2c8c7cc94971a02381c6678cd51bc2497c3ec8e8d24ba32249ab9141268a43f4a628c8d1c3a3c7477e866f1eca4ef292fd2c119ce372461f89bf28be2c8c7cc94971a0235847038ccf19aa37845d385a524be002c3e38d6926822e4c98d525f9c0e333c5f49038a637322498d8c8d24be4ef470e8caaa92f30fc6158bb91ac2339c6e49419137e4bb47cc945f1c66227c5aa8b23292e4994a9a95451dca3c2c78e8f6518024e1c337953d1a5e35649f0859f137a57849b085f9139e10ec8728f5721212e962a28ba49d6b33cc0d08b9928963ad46094ee9a37a3462685cd611fae422430e8e1717713066a4b87a3183149ce54694eaa0af18bc82b5301a6024cea655cf651e3a32aa60acf1d27ae499274bc8ab27514f5e10a93d698271beca754f7da5822fa461f8f7d26c2304c9608c3f1caa309c34f8e972a7a302c6008bf71ac230545218e0f24e630fc72a8c270d3e3a5ca9e8c0b17ee567460a87d91a164b0461f8e55184e1a7c74b953d1802302c60a8ee92ac24ee499d8ff09a172c8c9ab93451a1649949a8950f1ede4cfa939ceb91fe23c2c99d953527725582609d34f187e395474b8dca9efb3054140830b17712fa660a93b92a1e5582685cc151c1e378470a8d011a163224a6291409d2f4b0461f8c1518423a5c5f48c0118163df4343933b1fe13a5e9608c21187e14ac7268e552b3a1a7c6138c15289a3a5c60992c11d2e395461f869f184e5134610959d182a2e747748f7d1a321a1c68a933b08823fc2609cc132ac234649dc8d15267611047f84e979caa30fc34f8c27289a30842958e4d2b3a363c6e18dd51d2e2e7477493071a323454220938d24e644f274bce55187e1a7c613944d1826346468a844118c24e3474b82771e164c9a609cb23187e1a7c6b08c151caa50646098c112a8a4a3c98f92c320c23b947758e4501662e845cc8f651c1e4d543378d59160e424ca0c8ee51eca19bc6ac8b07182a383c6b08c3f1caa343ca6591c1160e26f42cf90d31fda131466892331751470669790511e15424e5dc861d21263d1c63791c0a12724743eb90931bf642ca5bbcea11db93f665d58ef7088e50647ec8b7697572ddc77e866e96ef2ec47b28ee497632ec45bb8bab264d2dee5bd8b771f09587eb0f8d6e9dab587c76a5611ac2219bc8198ef7088e50646ac5611975a3d947725033ac2240ca5d6cb7517593ba65ce8c15187e0fac9618f7d0d3e0a049b04c15987e339c4df8c151dd24234aa24ee9a582346460a8efd0cde3d946738ee91fe130569608c3f19ce26fc72a8c151a3252c460a8d191dd2339aa58d4b11c124b04a0c8c4f1ab230fc6138d192ac23bdc4df8e551f1252149f5889f16aa4d84a4b8ebb2a7a372468a8e4f00c2317c5fb8c0718b234bc83e908f137a1e746d58db51e0a3adc6b284931e0e1694af091032a2d3ade7f892c09c134cec7f84c4fa58219bc7b28ff0a963309c6059483282e2e041048c61292e3452774cc3f137e395461394511a2a3064a4b4c15987e339c60a93611dd226fca588ee526764b2ca0b54b199ce52c494752cb96aa4bb2a58cc3f137e423260acc11175e304c61f8ce7137e3954a0c8c151e3a52c46738e55187e26fc6008dcaa9634ebc34f8dcb282e41f45f48c071c8a025496194b11c663d9499d866f1ab24b2ca0c8c111caa304c61f869f20fa02544df8dcb17ee52c47b2866f1ab23bdc3ce8f051c8a57847318f13211a14a47f69354a5973bac8fc9535216e4b2c62790171c123ada6e5cc270d3e54f2a58cbb5175e52c260acc11182a372c4cd90791b3642e2954d2a926ce30cc8f95419987e4b04a0c8e7121ea4cec0988c27107a4d3c62a953d042a345468c90192be64a3c6db8eea9ce350647b2866f1dfa358487a8e711856074c99d8e0f187e04c441e8ce5181631547de8d3f1e3a54f46d68d151caa22ac68c936120324a3cac987ef0bf23c2c2ed91d32366524c4f58bb9280634ba5d4d319202d505e6138c0b022654f2a0cd2c118563b94a0c928f1a3230fc098883d1a7e34548138ff09d2347e48758b231d222eb47f49427264e0414a0b5419987e55e46d39418a29b47e49b3914f229a2ea46198f20975b2eb45d99326a6034c046b25035837a48c2ad9c9351d5d3f263f78ba4a1ab3fec8e28fdd06ce323486a8d692402226c7e44cf59f3a33d48ff50f998ca319c87c54a38a8a528ab0fd0eb2c3e111c77b9588a5ef41fc8fc561f975e587cab08e65177a4bdcad9903521d647e4772933b1eca19bc7d78ce7294230fab0fcbaf177a4bdcad9903521d647e4772933b1eca19bc7d78ce72ac252147718d031cc2587c9058dff1dfa3914680948521363c7465d88e12a7132ee87a8d589bff1f1ca3390391dd637fc7858cbb1ac9482e87591f9206a3b9499d8baf177a4bdcad98f650cde3ebc67395611dc6340c730961f1a0252149058df124c243ac8fc90351dca4cec5d78bbd25ee56cc7b2866f1f5e339cab08ee31a063984b0f948520722d746b987c71a022ebc5de92f72b6640d487591f91dca)))) (q (q (q (ReplayFast.packedGroup 6 0x5064722834f122e1514a8596111fb246946ac8ef70cde3c147b28ee51e1247e4875928d283241b4a85528da51a3fa46de8d830f8a42ea638cc8d06ce31c2a85c7ef0a8a542a718ce31187d4d3e7e892732875578627995e09c634b0485b94191c62393469a8d590cde3d946528f089c634b0471890b7269e525c9878d19182e33dc5ce95f3251e14ac7754cf7a16e525c9878cf71dd614ac6524cf79a324a3c1f58cf707f24b446d3910a982f309c6ce8db71dd64a3c5ce83eb28be0fe460b5497a582309c71890b7269e525c6ce8db71dd63c1c6b089930dfe0244a268cf7226211049914d61a5823584a0c90b7292e36dc7848f650cde356478390511dfa34bc4de859f1dd636e46cd8dab1efa512c947928d1a3254345db8d0b26c21f5c8e98f1913d642441c290a2a8970fac8855497a58238c485b934f1b86506490b949713261a7cacc936128963d943378efd1ab24b042a289f11c6242dc9a792171b86309c6c78dd51ac23df44c98b5504125664630852b183e07247848eeb1e0e44c46e08eaf117a4b8c68a8bf30fae34641c28f1918ee54d2630cc271efa2e047cc92d1136e318478e8dcd1e164a0489594752a69512e96090b71e123fc42958afb2009525e9608d8f184e38c485b934f2a7a51342958c21183e31847758f0719ee26dc68c93071a2a02448985237984e2e04a9e9237242d42de9609419216e35643378f651fe2525ca2552fd9e5e43e2a4bcedd164630fca4b8ea1283242dc6ac8fc1234a4bf47be83eb1ac24bb4694892d19ce383c92f91fd1e8e3f24a228d231e3a4f5c732544ba896497c967544b9dba512c7a39419216e356433794971d423f0461f8f651dca54d468c930f267a3afc70091a525fa3df49678fc9288a3052a25cedd283242dc6ac866f292e3a847e08c3f1eca3b94a9a8d19261e4cf475f9561181647e48758fd9259e50bc2d2934719a233cc5cc81a12b16512caf0c47729d54b3e76e94971d42506485b8d591f82339c6dd8bfd0cde3d9477295352ac24b3c9e78bcd29d542de61f90b72bc2339c4df941716aa4bb285bd2c1216e525c99d8ff0abc34b0485b8f7d25fa27c4af094971c1e15145d28d0b1ac230fc3eb8ff11e1633c478c933b212a302c583876d176142de97e89f12bc2525c7be90b71c1e15145d28d0b1ac230fc3eb91d319e230ac6008f1913d64254583876d214613b4932934117262ebc5da935118de47cc99f8f6f26ce405c5cc81a10cf2417a932ce4724ca34646e69131261e4cec7728bb19762453284ad1fd19fa425285bd0b719ce346460c8c3eaa5f17f4a754c19984e26fca288c191a2942de67390b719ce525ca9a8ee5267630fc4df92ed16aa505a85bcb23187e26fc8464ba5abc24bf47078ba4a62b34540829314a5fb30fc9b092fd216e525ca97933b26c24bf485b952f0d3e309c4558c0b1d6a54f4610938d1156302c9d48e4f292e4bf46b094191eca19bc6ac8efd1e76383c34f8f7d176e4c048288d190b4a22f4697931f137a39148c381dd1a154e367858cf71a3234549c68f0304ee160c9be4cf7a5862e74947552fa5824d847728ff11deb3bd45db8d18a5fb525c92f8f3b187d42de61f8edd258242dc9bb8cd1292e3a84a0c8f3b1c1e4bf47ce876d1ab219bc7e08f651dca3fc4a97914c9e774b0434f8f3aa16f4b04a4b87d9216e3b74a4b8ea128323934af0920719ed42de85b93e1187e383c79d53e1a582525c85b8c3f184e4f847be8cd1187e42dc74680131e8e1f5c3ec925d191a37846858e4526a63b7466894971d4250649638fc122e235629a9cd191d6a49949a98e151f453cee61393e099ef30fc6ac8ce70d3e505c7e053e199ce4f844df953d282e300499d8ff0a16f1a7c61f549797d2333c70394971e8e002c81c4ef5aa6a42dc77a4bb7a73e2edaa4bd49724be381c6678be91bc24bf47ce8cf71e763e4c81c800b16ba470c77c8d0b069e15146eb4f3b9e7634649b08be9199e381ca4b925f25fa4aa467b8ba719aa3784906949724be333c97e8e0717d23cec9b092a919ee33546f094c51b5a385c93292df187d48363e3920d187e48248de959d24c93e4e66a8c8d27ee35a40054bb7a37a567468a4f3ba6c22fa46678e07292e497c97e92a91e763e74a0c8bb72a6a3b947b2866f1ab250c43b68f9326c21a7c61f4f939f26300461f4f93976a587c5d791f326ce3e4c5cc8a0f20bd3e4e80b8f9326314aa69ab87c7207133dea4b925f1c0e333c7ce8ba725fa3784a0c8d011ac230fc67e8cf725523cec61f8c011c0e525c92f8ccf174e358467b8cfd1a022ee4508805125fa2fa466a8de121aa381ca4b925f199e2e9c6b08cf70b4a33f43b88a1111363cec7ce8e2925fa2fa4a0c8f651aca19bc77e8d590eda32dc77b91c51e323fec5bd8b7916ea3e125bdcb7b26822e4c6bb90911daa43743bf8e571a5e3c147f48765158a17a482a4cb7801640e286acee52a6a2ec49328dcd25be4d849fb8cb721a94aa69548d01177228440288be9196e4bcc66a90d527ed4bce81c8d611a022ee40058b5d23863be468594a3069e375a954d3611d6a49945d78bb52a6a3b947b2866f1ab250c49544eb59b9a4b7a86ad0d500152ec65d891f921d63ad279dd2c1292e497c66792fd1e1650647f88f650cde3564a188e071f3a1db477e8be91e76002c5ae93411726) (ReplayFast.packedGroup 6 0x49228bbcc8d1bc21db42b08cf50fb20f6c7638e8d2bea45da822cc8d1c0e333c9548d270eda15847cc8f131d4a06c467a82e707b63b1c7469177a2ee13140099045240240c2737cc011ae9437e76a9617198e333c66a8efd0cde382c86f90111eca1c0c3bd93b90d0e3b947f88e6f21b248cc8834e6f99e647147268e6f1f3a1db46508c869cdf04c48d250df9c16333c66a8efd0cde4aa477390df1c9a436480b8ef71cde4694694813127ee3a447b28ee4a7ef333c70592a9191a37846a491e927ee3e4c1b38d0100161f1c74180511fb9437e86f90711486490ca33507199aa333c70592a91dee46940e98d3f1f323a9470d8de120e220f47918e651a023e4a838ce0b20e1437e76a8efd0cde382c66792a91dce405c86f8efd0cde382c66792a91dce405cb0d8d291eca54ba86fd1a51eca56028e2cc011caa372c9b84fdd9fba47144f590df2922452a86cced51dfa19bc6678f652a5e5604694961b23493bde4d18f9c9cdf4ddc737916a9d23506c54a8e90a5ef3bdc97b55899dee562283fcef720fe4c22679cbab19e53b7676e8ef721b14b06ab992c0a8cb51949604c519dee3142943d2871db9448e81991229afb3bdc6be56019dee580476e53c5a78a4b02aa2cef72a894a068199280a4c740cc9314ea59c623a927fccbab1ff13bf677b8efc9e133c2496052b79dee4ada7b4ce311ed1469677b91a49fd340cc5d58fe89d7f3afc76e4ff19fe24b02888d03317564442ac0d2c1175640cc7728ff117fe58847f491612b0253aaa97cee52a5e43069608bab20663fc45ff8ee517323b5486094d129153e766f0876d0ac23a747ce87d907b63b1cafa8c1b22ee13148229149240326f49004cc79dee4b0477e866f1eca3c22a97c6fb2a5d3f567ea8cc723d2311423f93baa6e34dc48f4524398364532838d0711c8a42249218006a29b473c0054d299dee3bf43378d292299586e4d18de11c163354a188743160e1f647a38f2f1fda24740058c912c363224680948d19fe2c1c706914903624262a46c7d9286206c44d192d91e263994a468d269a533d947725617ac2e34a493f8fd72c2e34a493f8e171dee2c8c5c08e4d18363bfc1f58c1f0a56469477b8b23173a49ec7158efd0cde3d9497b8ee5235e361c89b8e0b18e544de8f58355226d385e693852b1e453f5e7eb8ef71c6243e48e98efd0cde4e045918b9d1c9a382c77f83eb183e469493d8d872112386c8368ea49faf349c2958f2297033bdc9608efd0cde2e026c3ce311c8a1d0c3228d871a9531ce8a48c730fae42247eb8e170c3a452a639d2c1183645241988e0b1e32339cafc800718e6462ca328699217949fe2959010a437386c7c54ce7a1123f5c70b8e19229618748e74d299dee4b0477e866f1a5238c477b96171c9a33546738de1199e381c75c87d91e8e3b1c85b84c51caa40448288f692bea486c09891a49a533d947f8521b8afe04bc2cf9044abeb1dc4afa56179dee4b0477e866f170239b4b0b5365a6ca366c90d4b819eca3fc2736cbfb16462e741f58c2b1cd942f645e80752179361e6c38ea4a2b3301c613911e987f4c2480b561799aa585c8ac8c3eac2f4b0477b8e3116463bf43378ce72c2e39548088f65275e309c7728ff118ba41446008f692a7a372c5c08b55107a110469491a5025e3e6493f8ea51a2a50248f4561796460facb0b4c3fa5823bdc77e866f1eca3c2285bc00b28cd339e77b92c11dfa19bc7b28f0897573bdc5d55033a0663bde77b8e31888e38c467390b7187e506468c953528ee3baa68cd2c11c62339c61f90b71a3230649b08f07187e309c7188ce7137e301c965953c9b7f36fc0de9004a8332c8c7188ce7187e26fc84653619c62339c3d186a71a29542e37a92489c6338c4a85936128324cec61f92c1216e3c24603852b1dca1a7c6138dcb237a3464ad3928ea83350645d68d590cde3d94a859361187e4b046158ff11dca2edc34f8d192b4e4a3a5d6cbad1a6a1d0ca859361187e42dc5db869f1a323b245ce83eb25852eb661f8d350c8a42dc5d68ee51dd63d94295866f1f324af25d6d2c12a164d8475a87431c8a42dc5d6931516462e741f58e571b423bf48dd5315a29a54d4a138d1929d646f498a4d359a6a2fa47058d0b0fae42dc7b88eeb1e162fec61f8c230a5640d47c24f719a6a2fa47058d0b000e3dc45fb8cd320712fdea858e0b17d234d468580071ee24b045f49361216e40e45fb8c3f1dea3c1c611852b251e3ba46e54ef59dea4d82a85d2c11c6242dca0c950b1d423c247b2933b0cde2fa47058d591a6a342c00385db23a63dc44f58dab198a2ee49a692049b574b0471890b71d423c2499d8e0b17d2542ca0c8f650cde356469a8d0b000e3dc481c4ea1987e3a84611c3eb180e14ac6118b9d1cd93a8676e8b232a1638c475094191b562c8ca0c8f1d1c162fa4a858d351a161f5c7c28d451e162fec0de92310a5630fa6a2cbe92a16382c69a8d0b23a627ac0038f710bb64a3cb0d92051a8a3314690935a9e3b46946ac866f1eca3c7461f852b1f313c767728f1d251e5584a0c8d590cde3d947728e0b17d242dca1796112b2636f43eb8007229a470c7778f7122d651fa6d5cfc1267658046ac8ee51a6a4a3cab0949d1b56342c2ed8e79187e14ac91a8dbd229a3dec8004dab9b5648d461f5611a46a30faa85d2c1216e)) (q (ReplayFast.packedGroup 6 0x2ddc6638fc119e649cc77e90df16ee3f047bb93d91c9a268c52191a523d63b8c6058c27107a54f462a956ca7b3550477e866f1eee3d947728e0f19a2437c5bb8fc127b23bf43378f651dca33446f08c8d26ee3b8c6dc9057287656ccab653779a524ddc3ec8f471d1a49743eb921b1d4a4f5c7328e152a554f669ec8d2912124ddc7a38e8d1e5e24740098c84a4e7349c9398e4d25ca40ba939cd27198e3c8c77e866f1eca3b9466892731a52383448493771e8e3a34797891d00263212939cc0b1b7249cc6af9309243d49ce4c79272990b321495990f2a7b3415c9ec556d842a49da7bbcf7714863c4a7bbd5411eee3b9477e866f1ec93dde77e90df16ee3f047bb8e0f20ae34a448493770fb23d1c9ab891d0fae55b4a3e93709eef3c8c77e866f1eee3afc7078cd11bc24d1c3ec8f4726ae1f5c70c9149117a422c6fa8e1b1dee3a9467291a4a68f3bf43378f771d7e33449a385a51e253a5e6058e96a7b354d45fe8db91fa250ec6af94eb27b2509c69e91650d1951f61a7947ca0af3f449394cf39dfa19bc6798f651a4e437c95890572a8133ce9588cf32a813b9e76a8efd0cde405c7738ea7207933ce86f8ed51dfa2ddc7e0866f1eca3b946798edd298a53bc8d281a1146a3b948f58d4923d2151497187d7172655ac8604fff9daa3bf43378b9d17323ffc73550579daa3bf45bb8fc11dca33cca7781a11e4553be5cc8bfd2b1653aca77847720ae3fa2a62ccf3053658845cc958b1fd2397ea7794ea9c334d5c70c8cff1cbe531470a914a9dbb3bf45bb8fc10cde33cc75f8edd2b8a53aa958cefd0cde4ac47228b2321be3bf43378ec1191a2c8c8fa8e0f19a209cc74e91a5183658046ae90d11d7233d472691cf1f32517c69f8ea51b5a3994680950a9abb2ff474e91a51c1e35745218f129abb33446338c651d721f647469143002614448f68f2326e204c44558dcaa3eb3bf43378f651e113b066938f651e1258045fe8c2b1e2624b47608e4d28be47d47914ec1985609cc6688c6718ca3b043ec8e8d2286004c2888d5d23da3c8c8d2932f02623e52958cf651fe143466338c650fb23a348a180130a22434292bc27319a232346338c650fb23a348a180130a22434274eccd11c1e3a744d1851125fa3ae2722cb2321be3bf43378e451dfa19bc92b8c1b21be4ac4591960122c23bf43378b2321be58047b28ee507d6306c9588e0f0afe268c94d92ad267a3d6c75f874303463cc488091fca5374ac470789a325361d0c7988f12a537437cb0092b11dfa19bc5918f651dca0fac94d8f1319e21f647638de7098a3d828b0d1a522c239345218f9928be34fc7528dad1e26399468086f51f62493a8b0cb23173a4bdc8b083eb1dfa19bc7b28ee52666383c62385772b2e41b475252579eca3fc2722cd271eca3c247f8960123f230ac7898e45234a495c7268d3f1e4656a495752579a4e3c4c72291a51c1a2c8c92b87d91b9e04c47914dcf9f32517c69f8dcf1d49391659183eb1c1a06c47988f231c8a23844ee8c0d256a3a928fcd2f721be58048fc901717d653bc6a55597a43605346ee9597000d4ab64d1857f255a320c67883311d8e1314afc854526b9320e4d1857f1c1e452496c87d906aa15148fe8c832bf1311e77e866f1eca3b9487b8c5d2ad63d1c7bb8c471d7d440676391009e6315fc92b83311e613d8660d93710a8a27c47b09148a05f3c8c8d28c27107a302c62a953d2613085495751f5ab5237349575161a83645846a551f997fa3bf43378f651dca47e48fa914f261240bc5cd9115255d4ac677e866f1eca3c2286fd0df256239b477e866f1eca4adca878baf20fe30cca5f8f091cc614ac7914e6d9dfa19bc86f8f651fe24adc958950f175e41fc61994bf1cda3c22a5fcccf216e519c7a394bf0f8d437e86f90452c2e404493f8fd5180e35d2b0bcefd0cde41147b28ee51a4e437cb0b95411b7a14ac7914dbd9daa4d946de91a51a524db46024dcf9b5a373c7b1536d991a4db2602cc2b19e630145cc923127e236747de945f16aa4132822d0df2a824114808927f0ef64ee48e250459daa585caa090df226634a48228cd3171235cc77750459daa585c86f9541226634a48228725234a1d0c6108c1f1c9a382c7158efd0cde3d94a328ee519e62e648638725234a1d0c7268b9520da362c7528e1b1f15431e7f4936b1f86366c51a8209218e3a9470d8ddd1f153bbe39291a49f173e2c00385db1dde44fc02390a6a08b3b5481acbfb27e240d46ce945f1fd144ce93d91329713334c6de93651a5235cc8d255419dfa19bc7b28ff0a4f72e7493d5133aa363fa281acbfb206949ee1f5927aa6cb2fec9b290351fd135ce705916b06fe1d0c0058b5d1ae644ca6decdbd2a812e565ca83eb221541367f48b892099437e77e866f21be3d947f8904520223f549cf8eb5255d411676a8efd0cde437c7b28ee51a4e585c6638e07199e335495490451c9a3fb47268e07199e4aa476a8efd0cde3d94ac0952f234a34a4a188f470016519a7f6ccf31e2645dc8d281311e45411676a8efd0cde437c7b28ee52c2e331c6678de119aa41147038ccf25523b5477e866f1eca349c6f08cd52b0254bc8d28d29160e3e647898ea5036233d44ee87d91e8e3cbc7f6909919122474648504599e6323482291a51f32544469f8ea51b5a3d8c68086f51ad2) (ReplayFast.packedGroup 6 0x437c66a8c8d02264d247914c8d991a3b9c6638cd5279e5502646d0df19aa323408993491e4532366638ee719aa3bf43378c8d1fb63d947f84ee799aa437c7738cd51dae331c66a90df1dfa19bc5918dc91a9247ac7b292f71dca4fec84693b1234a39348f48ff118d638344708f309dcf044c9a48f229daf3b5c7735349805206ac77153b1a1be4ec49a48c3ea79f437c5fe8dbb1dfa19bc5e68f651dca53ac9e78f2e9fb709cc6688efd0cde4cf475f8e0103463f6c8ff851125f93b5e86f8efd0cde3b5c7b28ee499ab3354aa04dc9a1be37244df945f275e2c8c7734cd5998e580486f8cd5199e381c9fd91a5216e39547ff876d191a374ca9191eb19ea45dc9ab87d89fff42dc72a90df1daa3bf43378fff1ba63904a1a8ee717fe28d46ec8f651dca53ac6928bd90c5e3fa25eccbd91ac550d69fd91a5199e33546f08b23211a50d47268ea529da0b9c3ec925d1802589c7d54c01983645226e9cc2b137e4bb46008dd2a16f437c9fd91a51c0e333c66a90b7255254bc3b68e9322ee4b648f58e53137e39baa97ce07199e42dc95490df27f6469477e866f1dce3d94a978d2924ee42dc7738e07199e4aa477e866f17fe3d94a978d2921be4fec8d28c2b1ca626fc97681a128a23e649c38d751c663aa47718ea51ed24dc4a338f1325ca27742cf85f917de2d7293bd2771e8e002ca335277960e33d48f550b7999e437c59190b7211a3d1c72694ec9c8339046a491e89dc749dc7715177836245da607d14916cd437e77e866f21be303c9588b771caa3f049e28f651dca44ac6db8c03242e2f345ed94eb2a6a2f145e18bc7224636dc601921717b64cf4757959915f6401460f912524fa2eaca3d527da4fa44b2891cc2b2b32448c9408baf183e48ba895cefd0cde3d948958ff0975f2ebc5e186171b5144ae77e90df181e4ac47e08b771caa36dc601921716462e74acc8afb26213f0686f9600a2b32f6c5ce915896ef550477e92b121be2ddc7e08c031b6e44ac693922f0a563c8a895ced51dfa19bc7b28ee521be44ac5bb8fc125622efc9b28eed226634a41bf924c9ddb3bb47f45365a34a1c949b24bbf9b6e3b547738bbf26d63fa25dfcee7177e397a895cefd0cde3d947f8912b256233cc5918f4f22564ac45918eff234a2e746798c031dfa437c60795990cde4be47158e4d0e86384433a8c6718ca407487b90f922863c648e981952bf242246408dfb214d38ae5918eff234a1d0c7088e2b25823e6497187691d4a377485352f9a5622c8c77f91a51daa44cc6798efd07d644ac3378f651dca4bdc97c8d4b0a224ec47148c1f1b0e14ac7268b231dfe469433a8c8d0ac23de46958c93066247aa7a7cd271e9e3d8c2958f229e9f2c8c76a91331dfa19bc7b28ee525ee4be46a593b11c5214ac7914f639dfe46947cc945f1d4a37347a78f629c5314445918eff234a19d46018db71c5640149608f991c52108c752856121ae1f3c5b3801322fa460473c8f2b06624c8496c512ba2562e02926ce11194a41b47268ea5243649347c8512ba2564ac46798db72b662c8c9588cf318063bf486f8c0f173a19bc6c28e111dfe0facacc91a50e8605f46739287214a362c88555b39a4e56cc79152879dfa19bc3b4928699cf3bfc8d287431c2224740ca839523a64b8c7268ce6a5c70e548e981951cf23bfc8d2874318560fac6018db71c5640149608afb25c6505496c8e311cee43bc92a92e71b5a3efc7934bbf977e3e9c62e4d859daa2c8c97b92b1173a0fac899910b1b0a352a895ccf3225633cc9588c031b6e485c7178efd0cde4f145e68b2321be303c5ce8ebd19e64ac46018db7242e38bc77e866f16464cf475f93091c0a3bfc8d24ebd9d7a498c77f8c2b2b3246949408e051d7e185c5d791111cc63c8a895cb811dfa4ac46018db7242e2c8c5ce8bdb21be303c75792af185a447c57d9310975f2ebc5e3912b1b9a44c275ed2b11dfa19bc9e292f724f6352c8a78ebca4c7300c6db8bdb260e498c06b852b246d38163b48e050e8605f460d903b032a0e548e890bd22914c2677e866f1eca3b9497b8c6aab6756cc9844cf3a1be5802958d0df256233cc66395e11dfa2ddc7e08e55231a3bf43378f651dca2ddc7e095411c1e334472a8bfd269e34a44848e8d1e1e33d4ad091eaa31b349c7979540abc33b5477e90df19e62ddc7e092b11caa3b9c77e866f1eca3b94aa095e1231a53bca758209278d3cbe77e866f1eca3b94668933d269e3afc6948e0112123a3467a8f129d1b3d1c7468f2f123a004c6424cf3a562395486f8efd0cde31946338cf3293a3d94b0091f919a209cc7f8933d1d7e38040d191ff0fb23d1c74691430696004c28891ed20d547e686f949d2c023bf43378f651a4e2c8c6338c651caa3fc45fe933d23f23afc50581a30ed254f43ec83db228649cc791553d941638348fe8e4d25ca3c8c8d28c27107a54f2a4ece551dfa19bc70796011eca527466882731fe24cf475f81a324ae47faa4ed6011646395477e866f1eca4bdc7728ff1267a3afc6358a0b0ed2527477e866f267a3afc0d18bfd1c1e56848fe83db24e6311aa4ecf23293a35248f493b120fe307480b5273a0a23da46138bfd106e460409791a5107a04c4a9e55a1984e39344d1953d107a4692635cc6b202e56845f58d4a99e73bf43378f651e114ac686f8efd2562))) (q (q (ReplayFast.packedGroup 5 0x44c8348215126a0d9ca8c8c71255e4c946075051a67a414475f8f691c02068c18d87952819303e4968c0e9e2b2c8c77e866f1eca3b947f88f1521e62ef46c68efd0cde3d947f88ee51c1a282cae190f321be4d248348d27069e552aae1d33d1d7e068cae1929321e63bf4337933d1d7e068c5058e0d17fa269ca0a9483123a06546938f47240e47f2949d293202e563448e8f4723fa39349d78d33240e0652699d0f31a66340c806558da1be376cac64d8d96463bf43378f651dca3fc478a8bbd21e62c8c5ce8d8d1dfa19bc7b28ff117fa3b947068a0b1e464c1cae490f321be41a40898215126a552c1a792aeab934cf475f95c326e2572474b9293136e405c2c1921cab87437c6ed95c3200553ae5de8efd25ae53aab0fcc9d21e634e4628829b1732562cb0f94c51dfa4b5a628cc9b18a23fe4337938121d5400e86f8ddb200541a683490f2a82b437c87989a717fa376c77e866f282a36bcac68ebea82b43cc5e6941526b9572687993711e4622ac8db4f15977a43cc77e866f27023c548a792c52b92405a78ad0f3177a2fac78a4dc39b8643ce86f90f32c024d049a2953700162d9c77f8ddb191e48f423995411c8e334c8b592dd2482394c1bf93bb2a7e4692723ce472b1243aa723cc9d21be326cb0093411dfe376c647923d1126391c7598e271a7243cc9428b992a8a437cb0093411d6641b47525545aa8a3fa40de962126d63f0c6268d9d1b3628d45aa8dc69dff3bfcac490ea9dff3bfcaa0960121e63fa4a8d8d289dff437cb00934120da3acc7525601a1e658045918eff1646382c5ce8c2b23e2301c6938f229dff3bfc8d24e0ba1be2c8c77e866f270243ac7058e53170241b47528ddf150e386c1738645215e04a48e990891c9a40d2729ce5327724042603cc0707d655429dcce53180e39549dc877b24fe372c9b850f3a1be384c64d8c9d21e63bf43378e07199e58046f091a523d63c4c5918c27107a53b49fd95790262373481392ae9e2753b479193fb1a4d47ae6f091a5164647ac615883d2af204c46e690271dc63c4a667cf651fe1381e77e866f1eca3c22879d34121e646e40058cc72a6e381c6678bdd191e458c6808fb9220954de86f8d7d2a6d53b67038ccf148653b41ed8f47001646226f0d0df1c26381c6678de1191e33fc7dd87d924ba57d48a28a111f5533fe67f8e07199e2c8c8a683eb19aa4bb4a1a8e41207133566678cd52292268c3ec94ec99ab349c7894cffa1be384c6478de1199e33fc01694ed0fb249748a24bbd977a437a64dcc9b21bd384e70990de993b327486fd54121be335476a8bfb191a36fc8f88fe8991b335419990de99ab) (ReplayFast.packedGroup 4 0x3b8c5ce8c2d223e2bec9885281a5022e74acc5349a1e63c8c9a48d2720d239545918f0921e6437c4498c8f194a41b47268ea51bbe3acca8087ef1c3648fc60d91cf0bb646d47a692a49e473c248798b231e462e2c93190f31b8636dc6018f0916462e2c90b8f2322b22bec2959004a4c72e749314b8b9e1236dc87990df1e462e2c8d28efd0cea158472a8de7126a044c10a9371255e224c2a28c1b1d12428c72e865704a627ac73091cf1df22e0ca514efd9b6e437c7848b231e462e2c8d28efd0cde3d94772938126c64d129c0cbbd1b6e43cc5ce8efd0cde4e0493d92c5229e569480b5345a0da3a92601cf09180643ca6dbcf091b6e43ca5edcbdb1e1343cc86f8f09268a2d9caa08cc72682323ca758fd11a52376c5da8cd112124b7491e4bb5a1be326c64e90f31e1246e4aa094eb1fa234a48018cc7134e2ed45fe93410fae34e4628961f173213ccae381372b16469490e95e5242a36746cd8dbb03422d5410491f71caa486c6e34f099dfa19bc7848e1321be43cc5de8f1504e64e4c5918efd0cde323c7b28ee51fe241446a4933d21be3c541398cd120d254646388c1b181d4cf699e8ebf1c02068ca919519234a47a4a0d91b725893c267b28f08a0a3437c8798efd0cde3d947f88f1504e63344647905121e6437c1398cd1191e)) (q (ReplayFast.packedGroup 2 0x3f447848d29193a400c8f4930f1a912ef65de94ea9a532ef469450039936400a987d30f21e536de8798db718062f32784cf092bee43ca7e8cfd121e532763ef90f299372ef464d8c9d23712ef66db90f3177a370c6018b231e46398c9a48bcd22224a046db8c031b862f6c8798f0916464d2490b8f231d5e) (ReplayFast.packedGroup 0 0xaa08bbd1b6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002000040040050000000000000460000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002000040040050000000000000460000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  exact peel_all [8,34,58,66,77,101,102,106,160,162,174,186,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102,b117,b120,b121]) rfl
