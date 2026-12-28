import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 100615985504407)) (leaf 66526426767385)) (.fork (.fork (leaf 88521357598865) (leaf 109410601984131)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4292891)) (leaf 931005867666333555936184696888)) (.fork (leaf 29138736029701) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4243717)) (leaf 1208304440598833875861399470184)) (.fork (leaf 34636696870935) (leaf 4358465))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 58039191)) (leaf 123710025162911)) (.fork (leaf 55530505150469) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 78624276406403)) (leaf 4587977)) (.fork (leaf 21441483431939) (leaf 4456919))) (.fork (.fork (.fork (leaf 4260137) (leaf 1109271653573455062323789299776)) (leaf 1153833264669796396540917596242)) (.fork (leaf 747768376060085868192602570766) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 119311307448473)) (leaf 448073278175)) (.fork (leaf 4407767) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 437468783299)) (leaf 121510062301261)) (.fork (leaf 68727329169461) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 123709085573325)) (leaf 4325759)) (.fork (leaf 58384665) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 42817151055) (leaf 136904835915945)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 61027123585067)) (leaf 140202833862815)) (.fork (leaf 61029808365639) (leaf 4243789))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 120406926254107)) (leaf 792339655980340863884071403552)) (.fork (leaf 123710025212113) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 119311441764563)) (leaf 57731273482279)) (.fork (leaf 4391295) (leaf 43085619283))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53025075)) (leaf 85218258313243)) (.fork (leaf 4210975) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 114912724066501)) (leaf 436126442177)) (.fork (leaf 53823291506) (leaf 4587993))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 732911281978543932467369508872)) (leaf 54335955)) (.fork (leaf 732911281978543928618877485064) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4374811)) (leaf 5014110)) (.fork (.fork (leaf 4374801) (leaf 4407779)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4538837) (leaf 985462537371051437238592258062)) (leaf 653)) (.fork (leaf 1158785629363652716749034520660) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1143928535577249675704961974350)) (leaf 4555181)) (.fork (leaf 4243795) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 66524279119897)) (leaf 1267728283084220674327277207680)) (.fork (leaf 70926084153425) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 95110776053797)) (leaf 48934106603603)) (.fork (leaf 1010214688548219814063071363096) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 51809779796) (leaf 72018481422339)) (leaf 123709890928845)) (.fork (leaf 56628540153895) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4227369)) (leaf 4358525)) (.fork (leaf 1143928535577249675705230868558) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4538769) (leaf 62129856897071)) (leaf 119311441764553)) (.fork (leaf 69826572574767) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 16084238292916330507)) (leaf 29140078370853)) (.fork (leaf 4473237) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4571571)) (leaf 55056939)) (.fork (leaf 4538777) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 66524279136309)) (leaf 955748349207967563039883952259)) (.fork (leaf 112713566101581) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 836910939368709853920291733522)) (leaf 4268551)) (.fork (leaf 52883652708) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 40266702889)) (leaf 52822711)) (.fork (leaf 827006209980988204657079271438) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1010224360840251973481320742936)) (leaf 34637770743823)) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 92919001325703)) (leaf 138004616012003)) (.fork (leaf 69827109511271) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4440533) (leaf 106115288703129)) (leaf 55827081)) (.fork (leaf 24740152582149) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 67627683438643)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 107211712913411) (leaf 4489665)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 673482905652448238364382052364)) (leaf 66526426882133)) (.fork (leaf 4358441) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 136904835670185)) (leaf 87420906365063)) (.fork (leaf 48051224604) (leaf 58384695))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 693292363247137775041065943048)) (leaf 106113677910169)) (.fork (leaf 593) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 1109252612881106658073752371264)) (leaf 106115691323553)) (.fork (leaf 123709622509781) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4489723) (leaf 137996964618331)) (leaf 4571537)) (.fork (leaf 136901614297269) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 14844950634499)) (leaf 58384685)) (.fork (leaf 45636067449) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4391269) (leaf 57432909)) (leaf 39033669476355)) (.fork (leaf 4243763) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 478275953455)) (leaf 457066963705)) (.fork (leaf 4276503) (leaf 452771472107))) (.fork (.fork (.fork (leaf 53598585) (leaf 85221748859011)) (leaf 30238650343447)) (.fork (leaf 76425118900227) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53286355050)) (leaf 123705863954577)) (.fork (leaf 1079557465668652625655670014100) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 125909316690019)) (leaf 4301323)) (.fork (leaf 1059748007188411278803332268172) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 50064736314)) (leaf 134702322458677)) (.fork (leaf 4571529) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 62125695688749)) (leaf 53331750412365)) (.fork (leaf 46734143692805) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 454113813233)) (leaf 122608365592731)) (.fork (leaf 122609976598687) (leaf 4243813))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1262776220732490710621275799678)) (leaf 70927023808625)) (.fork (leaf 138004481663099) (leaf 4456895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 673482904471784551806394269704)) (leaf 135805189939383)) (.fork (.fork (leaf 54663675) (leaf 841863304062557166928214392852)) (leaf 172))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 140204578889967)) (leaf 56628003282983)) (.fork (leaf 631) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 57990033)) (leaf 693292364427837485998026178568)) (.fork (leaf 44) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 57629541)) (leaf 87421577486363)) (.fork (leaf 85214231748619) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 26)) (leaf 4489643)) (.fork (leaf 4489679) (leaf 4235779))) (.fork (.fork (.fork (leaf 42145980485) (leaf 125908377215173)) (leaf 112707257376845)) (.fork (leaf 583) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 103915728511021)) (leaf 454248047345)) (.fork (leaf 4489725) (leaf 57826173))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 1105924)) (leaf 123709622067353)) (.fork (leaf 80814775779332) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 43891023967)) (leaf 57645927)) (.fork (leaf 623) (leaf 467805692693))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 34636696870927)) (leaf 1054795642494563965795006758954)) (.fork (leaf 62127843385361) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 123705863954585)) (leaf 4407743)) (.fork (leaf 4374789) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 58384741) (leaf 118207768879239)) (leaf 41877512257)) (.fork (leaf 123710025162959) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 35736342749209)) (leaf 4309253)) (.fork (leaf 4473267) (leaf 4473289))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 69823216607263)) (leaf 455590388467)) (.fork (leaf 4555177) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 67627817787491)) (leaf 124802288115811)) (.fork (leaf 136904298930329) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 473711993635)) (leaf 69826975162423)) (.fork (leaf 434515632827) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 92919001391241)) (leaf 35737416605737)) (.fork (.fork (leaf 67626206978075) (leaf 1223157303181730225354450518126)) (leaf 4538755))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53332287299657)) (leaf 58383297)) (.fork (leaf 129207986053219) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1163730740281207899548793618518)) (leaf 45501833335)) (.fork (leaf 464852542219) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4211031)) (leaf 53582199)) (.fork (leaf 4506001) (leaf 4506027))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 466060649233)) (leaf 464718308107)) (.fork (leaf 141304224751841) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 58384681) (leaf 990414902064898750246649167888)) (leaf 61029942616163)) (.fork (leaf 70926621089897) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 61029808201775)) (leaf 114912724066449)) (.fork (leaf 56187573) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 66528305913909)) (leaf 122606218076311)) (.fork (leaf 57449295) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53331750363153)) (leaf 62129453998121)) (.fork (leaf 4292909) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 649)) (leaf 4571547)) (.fork (leaf 4227417) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 127007486189767)) (leaf 439079592649)) (.fork (leaf 51132995575877) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4538779) (leaf 47380054034)) (leaf 54680061)) (.fork (leaf 141302345244833) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 124807791796355)) (leaf 134705812644067)) (.fork (leaf 457201197817) (leaf 53746059))) (.fork (.fork (.fork (leaf 57285435) (leaf 88521357615247)) (leaf 871577492225609516479488393296)) (.fork (leaf 4424129) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4555237)) (leaf 67627683438675)) (.fork (leaf 641) (leaf 466194883345))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 7129)) (leaf 62128917192781)) (.fork (leaf 1044890913106887354177939357734) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 138004750229731)) (leaf 4407759)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 95115071037483)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53331750395921)) (leaf 111610833232003)) (.fork (leaf 56630687948871) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 140204444672215)) (leaf 4587989)) (.fork (leaf 1049843277800734667185862017064) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53762445)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4432411) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1049828770395719859609753681960)) (leaf 58384717)) (.fork (leaf 70927023349823) (leaf 4522493))) (.fork (.fork (.fork (leaf 4588005) (leaf 68727732084829)) (leaf 18144022437905)) (.fork (leaf 473577759523) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4325753)) (leaf 47833655336967)) (.fork (leaf 58022805) (leaf 442032743119))) (.fork (.fork (.fork (leaf 40132468775) (leaf 56515293)) (leaf 812149115899509319876720771140)) (.fork (leaf 4309265) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 101717107974297)) (leaf 66528440279095)) (.fork (leaf 42334217707533) (leaf 4227441))) (.fork (.fork (.fork (leaf 4243787) (leaf 141303956119769)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1188499817268455153417153937504) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 970595771292620742025836265480)) (leaf 120407194820635)) (.fork (leaf 112707257344069) (leaf 4227345))) (.fork (.fork (.fork (leaf 4424185) (leaf 1158785629363652716749034913876)) (leaf 4506085)) (.fork (leaf 635) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 109411541508227)) (leaf 911196408632676376074215096368)) (.fork (leaf 106113677861009) (leaf 4440451))) (.fork (.fork (.fork (leaf 56367819) (leaf 4366867)) (leaf 118211393167559)) (.fork (leaf 58384761) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53328528744465)) (leaf 461765157637)) (.fork (leaf 4522497) (leaf 4456873))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 657)) (leaf 85221614641283)) (.fork (leaf 615) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 648721082183211673325238550535)) (leaf 139100905971885)) (.fork (.fork (leaf 130307497500845) (leaf 49259331630)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 2163392811492445440261135065858036871672676356)) (leaf 70927023743073)) (.fork (leaf 137997098901619) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 35738356146207)) (leaf 1143928535060736335292688089166)) (.fork (leaf 990414902064898750246514917392) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4571543) (leaf 43433863536647)) (leaf 106114751766697)) (.fork (leaf 138003407855771) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 990405230067978467210733617168)) (leaf 54876693)) (.fork (leaf 812149115309177476872504115208) (leaf 4342113))) (.fork (.fork (.fork (leaf 4325757) (leaf 1049843277800703140339202981928)) (leaf 103915996749877)) (.fork (leaf 112711552868493) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 46574649350)) (leaf 4522491)) (.fork (leaf 113809185431687) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 99517815234611)) (leaf 141304224751809)) (.fork (leaf 80823433846787) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 70927023743041)) (leaf 4505993)) (.fork (leaf 47834058006599) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 470893077275) (leaf 139104664461493)) (leaf 42336097181701)) (.fork (leaf 4260169) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 55630449)) (leaf 53332555767885)) (.fork (leaf 53008689) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 737863646672391243276268879882)) (leaf 97318390243373)) (.fork (leaf 69827243729007) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85222151577731)) (leaf 139103322218701)) (.fork (leaf 55528894341157) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 812149115899509319876720754696)) (leaf 74225826193411)) (.fork (leaf 55073325) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 625)) (leaf 123709622509769)) (.fork (leaf 439213826761) (leaf 4424081))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 70926889590881)) (leaf 15976151900248694787)) (.fork (leaf 4210967) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1188499817268455151218130681952)) (leaf 58186665)) (.fork (.fork (leaf 123709085573265) (leaf 4473257)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4342041)) (leaf 103915996995637)) (.fork (leaf 437334549187) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4489645)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 18144022454287)) (leaf 125909315919971)) (.fork (leaf 665) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 841863304062557166928214507588)) (leaf 70926889607285)) (.fork (leaf 58203051) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4440501)) (leaf 4210991)) (.fork (leaf 4522457) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4358445)) (leaf 4210999)) (.fork (leaf 693292364427837485998026178580) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4407791) (leaf 4407695)) (leaf 673482905652448238364382052360)) (.fork (leaf 4424161) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 39058595863)) (leaf 99509627953173)) (.fork (leaf 53205321) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4563499) (leaf 4522395)) (leaf 139105067163771)) (.fork (leaf 53332287348809) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 67626072694811)) (leaf 4260161)) (.fork (leaf 141304358969569) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4571561) (leaf 633)) (leaf 435857973953)) (.fork (leaf 437603017411) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 112705378295821)) (leaf 4358447)) (.fork (leaf 99509896388629) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4587983) (leaf 443777786579)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 62126769446957)) (leaf 445254361817)) (.fork (leaf 4456905) (leaf 4391245))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 585)) (leaf 136905641074869)) (.fork (leaf 4309361) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 42280214599)) (leaf 141304358772929)) (.fork (.fork (leaf 57465681) (leaf 112705378295877)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 16084304263614980227)) (leaf 62128917192777)) (.fork (leaf 4325697) (leaf 4391257)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 66526963769429)) (leaf 56171187)) (.fork (leaf 4440475) (leaf 4374825))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4268551)) (leaf 970605442699177659059233914888)) (.fork (leaf 4473315) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 708149458509379421723259224078)) (leaf 1015176725534081272640691126410)) (.fork (leaf 851768033450251791294590943256) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4358521) (leaf 46734412161093)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 787387293610801321311109300254)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 107212249784323)) (leaf 4276521)) (.fork (leaf 68727060930605) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 112713163448397)) (leaf 4391281)) (.fork (leaf 4342093) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 931005867666333557035696324664)) (leaf 4227353)) (.fork (leaf 1252872095844639916863203786938) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 457335431929)) (leaf 52231030431771)) (.fork (leaf 4407711) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4522453)) (leaf 114912455172233)) (.fork (leaf 50601672770) (leaf 4276487))) (.fork (.fork (.fork (leaf 4440523) (leaf 464584073995)) (leaf 4522465)) (.fork (leaf 56628003266567) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 688339999733990172990103502854)) (leaf 44535388905541)) (.fork (leaf 4276505) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4260209)) (leaf 136901614280857)) (.fork (leaf 56908557) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 43435608825863)) (leaf 53330676293649)) (.fork (leaf 25840603750407) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 931005867666333557036501762104)) (leaf 4506063)) (.fork (leaf 114912858284177) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4227401)) (leaf 54303183)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4456849)) (leaf 4309291))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 445120127705)) (leaf 4456927)) (.fork (leaf 52212482138) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 62127843434573)) (leaf 4440573)) (.fork (leaf 1247920940039705221736103870584) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140202699514015)) (leaf 136903762026697)) (.fork (leaf 37934560485379) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4473337)) (leaf 1247920940039705215139034103928)) (.fork (leaf 673482905652448238364382035976) (leaf 475322802985))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 97318389293101)) (leaf 91819355463811)) (.fork (leaf 4211023) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 123709085556937)) (leaf 51944013910)) (.fork (leaf 136905775308983) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4309321)) (leaf 4243739)) (.fork (leaf 56531679) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55974555)) (leaf 4506061)) (.fork (leaf 453979579121) (leaf 53002939))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 577)) (leaf 4456953)) (.fork (leaf 53331750035473) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 140202833862863)) (leaf 136904835801289)) (.fork (leaf 911196409186092210184164016208) (leaf 4571545))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58384705)) (leaf 56630151028807)) (.fork (leaf 100615985488007) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 139103322218709)) (leaf 35736342749201)) (.fork (leaf 136905641205941) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4456857) (leaf 106115557138605)) (leaf 4473301)) (.fork (leaf 4424105) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53221707)) (leaf 4473241)) (.fork (leaf 57613155) (leaf 4522489))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 871577492225609516479219892256)) (leaf 43488321625)) (.fork (leaf 69825364418591) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 1025081454921766890906921844766)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4276581)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140200686117047)) (leaf 140204578889919)) (.fork (leaf 123709085556881) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 56154801)) (leaf 443509318355)) (.fork (leaf 127008828317795) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 66528037642313)) (leaf 470758843163)) (.fork (leaf 4276533) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 881482221023039860632889884708)) (leaf 129208120270947)) (.fork (leaf 4210971) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1247920940039705221737177874552)) (leaf 452368769771)) (.fork (leaf 655) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 127008827564131)) (leaf 130304007577645)) (.fork (leaf 69823216672815) (leaf 55990941))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4276569)) (leaf 851768033450220264447797690392)) (.fork (leaf 123709622493385) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 48934106603545)) (leaf 645)) (.fork (leaf 51407077454) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 30239724216359)) (leaf 1109271653573455062324326301760)) (.fork (leaf 69826572574823) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 118209782145159)) (leaf 106114751766673)) (.fork (leaf 53332689936415) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 48453926946) (leaf 54843921)) (leaf 72018749874179)) (.fork (leaf 4424149) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4588003)) (leaf 53332690001951)) (.fork (leaf 53795217) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4473303)) (leaf 473980461859)) (.fork (leaf 123709085196433) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 42334217674757)) (leaf 141304224555201)) (.fork (leaf 128106594902153) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 44964896879) (leaf 747768376060022817247728025614)) (leaf 4325657)) (.fork (leaf 940910596906454227163330347068) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 140200686117023)) (leaf 99517413531813)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4555257)) (leaf 4571563))) (.fork (.fork (.fork (leaf 455724622579) (leaf 70927023808609)) (leaf 134705544077493)) (.fork (leaf 110511187435657) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 76424849481731)) (leaf 62129454227497)) (.fork (leaf 140204578660475) (leaf 53401953))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4465183)) (leaf 463241732871)) (.fork (leaf 101716973658265) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4407723)) (leaf 4440531)) (.fork (leaf 44535388905489) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 65427854876743)) (leaf 53332287332425)) (.fork (leaf 101716972740661) (leaf 53332555800609)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4440571)) (leaf 629)) (.fork (leaf 4211071) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1188490447982663666200514658400)) (leaf 56351433)) (.fork (leaf 792339658304644129070137081888) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 57809787)) (leaf 68725718556749)) (.fork (leaf 92918464454791) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4227393) (leaf 112706183602251)) (leaf 841863303177095435342177665044)) (.fork (leaf 58399683) (leaf 4456937)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 97318390276241)) (leaf 46843117578)) (.fork (leaf 66526426865689) (leaf 54483429))) (.fork (.fork (.fork (leaf 122) (leaf 135802505322663)) (leaf 110510650499207)) (.fork (leaf 970605443289509498214958530568) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 911196409186092210183895384112)) (leaf 66526426865737)) (.fork (leaf 575) (leaf 56711925))) (.fork (.fork (.fork (leaf 54352341) (leaf 113810124972175)) (leaf 25839664226311)) (.fork (leaf 140204713140347) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 851768033450251791294591041560)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4432411) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 103916265447477)) (leaf 827006209390692394298373619726)) (.fork (leaf 114912724033613) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53385567)) (leaf 68726792233005)) (.fork (.fork (leaf 123709622493337) (leaf 56924943)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 461630923525)) (leaf 4399639)) (.fork (leaf 448207512287) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 70926621089889)) (leaf 69823350956063)) (.fork (leaf 99515801968661) (leaf 4506023))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4555261)) (leaf 4260129)) (.fork (leaf 101716973494325) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 47830836387863)) (leaf 46732801122309)) (.fork (leaf 62125695672361) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 55040553)) (leaf 4555235)) (.fork (leaf 16079734143533146123) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 87421577420827)) (leaf 4407719)) (.fork (leaf 4325729) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 4571585) (leaf 4292941)) (leaf 57269049)) (.fork (leaf 1267728283084202655529647472768) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 127004935774343)) (leaf 54494462076)) (.fork (leaf 4243837) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4374841)) (leaf 56892171)) (.fork (leaf 123709622509721) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 66528037642341)) (leaf 4530727)) (.fork (leaf 14844279480323) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4374849)) (leaf 732911280207620468745741565960)) (.fork (leaf 473846227747) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 65427989127267)) (leaf 98416693764227)) (.fork (leaf 647) (leaf 4424141))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 53332287234073)) (leaf 671)) (.fork (leaf 48856629288) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4538773)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 4456897))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 53332287348761)) (leaf 476799378221)) (.fork (leaf 72019286728707) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4522393)) (leaf 53331750395977)) (.fork (.fork (leaf 4489697) (leaf 140204577906811)) (leaf 58384727))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 58219437)) (leaf 53942691)) (.fork (leaf 118208171548823) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4489633)) (leaf 69827243532351)) (.fork (leaf 58384725) (leaf 42414448713))) (.fork (.fork (.fork (leaf 53926305) (leaf 4440525)) (leaf 139104127393965)) (.fork (leaf 70926889525345) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 58384753)) (leaf 98)) (.fork (leaf 444985893593) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 55450203) (leaf 48934106112023)) (leaf 911196409186092209084383756336)) (.fork (leaf 99517816021045) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 72019286745091)) (leaf 87421443301511)) (.fork (leaf 4235779) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4260113)) (leaf 4506089)) (.fork (leaf 1104319288879598739917588643902) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 70925010280481)) (leaf 827006209981051255601953816590)) (.fork (leaf 4571573) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4563499)) (leaf 250)) (.fork (leaf 931005867408065628105368862776) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 438945358537)) (leaf 45631544647683)) (.fork (leaf 57105189) (leaf 133))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 62129454243913)) (leaf 55433817)) (.fork (leaf 35737953558581) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 52642485)) (leaf 57088803)) (.fork (leaf 57662313) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 46173003905)) (leaf 57731273269289)) (.fork (leaf 130) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 130306155323469)) (leaf 673482905652376172523805573128)) (.fork (leaf 99509359501333) (leaf 58384765))) (.fork (.fork (.fork (leaf 55614063) (leaf 53975463)) (leaf 440690401997)) (.fork (leaf 4571527) (leaf 95118829920301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(monoC true 7 5 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 136904298930391)) (leaf 124801482793059)) (.fork (.fork (leaf 56548065) (leaf 55531042086981)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4506029) (leaf 4260159)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 443375084243)) (leaf 58006419)) (.fork (leaf 137997233119323) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 643)) (leaf 67626341195803)) (.fork (leaf 91818818592899) (leaf 65428391780451))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 451026428647)) (leaf 137997233119347)) (.fork (leaf 4473321) (leaf 681))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 58384737)) (leaf 599)) (.fork (leaf 53959077) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4538849)) (leaf 1158785629363639204299945443412)) (.fork (leaf 443643552467) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4506083) (leaf 1129071441495734758279226654792)) (leaf 35737416605713)) (.fork (leaf 1129071441495703231432567619656) (leaf 48934106505287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 119311441666247)) (leaf 53778831)) (.fork (leaf 4473317) (leaf 5021748))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 123708011454617)) (leaf 990414901474535384244131266576)) (.fork (leaf 138004481728715) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1084509830141125496230477217846)) (leaf 136904298930377)) (.fork (leaf 53330676293663) (leaf 4276553))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 137997098901595)) (leaf 4407803)) (.fork (leaf 66527500755017) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 134702859460661)) (leaf 965653078595662189055595044870)) (.fork (leaf 4587981) (leaf 4555265))) (.fork (.fork (.fork (leaf 4325659) (leaf 1208304440598833875863278780520)) (leaf 4440493)) (.fork (leaf 935920755438411884356153589818) (leaf 1168690358751333830316596068440)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 767577834835439091427274276902)) (leaf 4342043)) (.fork (leaf 123709890896077) (leaf 451160662759))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 136904835899561)) (leaf 136904835915977)) (.fork (leaf 56631493189671) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 985452865374135659451705769998)) (leaf 141304358985975)) (.fork (leaf 4276601) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 15971647750865510403)) (leaf 99513654485013)) (.fork (leaf 121509793800269) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1257824460501553204927940493436)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4571523) (leaf 4506057)) (leaf 46440415236)) (.fork (leaf 35738356211759) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 139105067032699)) (leaf 124808194449539)) (.fork (leaf 135804653068499) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 435992208065) (leaf 5021876)) (leaf 70926889394241)) (.fork (leaf 83022322917507) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4342039)) (leaf 110512261111943)) (.fork (leaf 127007083520135) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 57056031) (leaf 54499815)) (leaf 106115691372703)) (.fork (leaf 54532587) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 762606125262424593148619816980)) (leaf 52229017165851)) (.fork (leaf 4358513) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 54696447) (leaf 56875785)) (leaf 95115071070253)) (.fork (leaf 140204578824383) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1267728283084220674327277469824)) (leaf 4588001)) (.fork (leaf 35737416622125) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 110512261243017)) (leaf 35736342700049)) (.fork (leaf 121509793341517) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 57072417)) (leaf 123710025179351)) (.fork (leaf 4530727) (leaf 47245819920))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 66528440164409)) (leaf 31339772813337)) (.fork (leaf 4555201) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136903762043093)) (leaf 114912858317001)) (.fork (leaf 120406926319643) (leaf 4571551))) (.fork (.fork (.fork (leaf 53565813) (leaf 138003542139035)) (leaf 123705863905425)) (.fork (leaf 122606352326811) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc14c4c1797621b4c14c4c1593222ec2609c663176130461738bb0981f1f645d84c0d893e2ec2605c123176130264588bb0980f15fc5d84c0583f62ec2601c3b7176130065d786df17612ffe5d7835b17612ff641f8bb097f72ec428f8bae97f32ec413e8bae97ef2ec43b68bae97eb2ebc21e8bb097e72ec405f8bae97e32ec43388bae97df2ec417b8bae97db2ec44e68bae97d72ec4136829897d32ec43b0829894db29b45d84be797620a1c5d74be5888e2ec25f1c67d17612f861808bb097bf1adc0f04bdd931e19840684bdb8fa20a8a5ecc011179f0dc42794ba5974a2e844f2803b0ad60b54170825d03061b0c5d54bd796d222a433d852717aa162c21c8bd7174227945d28b6304ba060c5e386c306262eac22282e106c615ac13b812d02ca2f3a5ebc2d5074e2a741704bcf8c722f3a5eacb630b8e2f425e9c2670eba2d445aa888497a31e945e7ca9b07612f1e5d089e5159e2b2c12e81830d862ea25e6cbb9149e29345e68a4d178e0a225e6c9a5163a0a2430686d5016d2f2e2c289c097932e7c43b89d914a2293c02f83d9119a12ec4d2879d077a23cc1fc4bc797720d3c05b875f0daa161430689c1163e08f45e14bc5926618041464bc392c22f0c50f8a21119a12ec043847097872e7c43b80f10f3a021c4668a2509752f065dc8517016e0a225dfc665177307fc5dec807047a25845dd8bbd144228945dc4bbd977a0ab43968807063a08f44d2808715e212ea5dec0f108e221dc5cf8a1f119a2bac57684bb134a18cc18e872c9777288c5138bb993b22e7c4668bb78f3a21da5dac2d5074e10e25d9c3f909752ebe4af8bae976318bc5d7c74108212eb62138ac70ea92eae5648acd1753109c5c38754974f0b8456488a91712109a5d2c9811747245c5d0c9e506752e7e35b859e973b0cfc29b4b9b8a1614da5ccc1870a6d2e5e48c8536972b107c29b4b93844614da5c8c53707d206ea5c7c537053606ea5c6c5370f1206ea5c5c53710be06ea5c4c5370a7a06ea5c3c53706f606ea5c2c5970c312e0e106861897031c3c30c4b7f8f061ac429b4b7d8f060cbc29b4b7b8f06205429b4b798f0613c429b4b778d261e0a5bac7ff0f052dce312878296e31e4c3c14b6f88ca1e0a5b6c0e30f052dae375878296d31e0c0d7845696cf1e0c145845696cb1e0c225845696c71e0c4d4845696c31e0c182845696bf1e0c3f6845696bb14dc0eb80d696b714dc1c680d696b314dc00b80d696af14dc4ff80d696ab1e0c3c6837696a71e0c22f837696a31e0c06f8376969f1e0c4328376969b25cc30c4b4b895618625a4c8bb0c312d1e2c68618968b0ea430c4b438c3200f414c4b418c321fdc14c4b3f8c32132c14c4b3d8c32051c14c4b3b8c32236414c4b398c3216b414c4b378c3201bc14c4b3589d2035a599c5c501ad2cc639880d6965f0ffc06b4b2d811a035a595c96501ad2ca631b80d6964f110c06b4b2581ae268442c4b2381ae0bfc42c4b2181ae12d442c4b1f81ae231c42c4b1d81ae166442c4b1b81ae1e541bb4b1981ae119c1bb4b1781ae03941bb4b1581ae21b41bb4b13869a1862588c3770a2a035a587c377032a035a586c3771252035a585c3770bea035a584c0ef06ed2c1e43a8376960b154c1bb4b0383b20dda580c38f06ed2bfe00c837695fb28041bb4afb8dc60dda57cc35f06ed2bde420837695eb0ddc461800095e70ddc104800095e30ddc1e6800095df0ddc02a800095db0ddc355800095d70ddc194800095d3125c0dd4ae7822606ea572c3ad03752b8e34681ba95c301d40dd4adf92aa06ea56ec29d03752b6e3c581ba95b311740dd4ad78376285c29b4ad583761bc429b4ad386de06ea568c1bb129214da567c1bb051e14da566c1bb089e14da565c1bb135e14da564c1bb061a14da563c1bb0fe614da562c1bb1012115a561c1bb09ca115a560c1bb11f2115a55fc40705312af604b82989577191414c4ab985860a6255bc7b305312ad61f78456956701e422b4ab192b6115a557c62308ad2ab6150845695571e3c22b4aa988c2115a553c0e108ad2a9643384569547151422b4aa188ae232c3c14a9f88ae16743c14a9d88ae13e43c14a9b88ae103c3c14a99837604bc42c4a97837622f442c4a958376163c42c4a938376081442c4a9182d60a62547c8fd05312a362e782989517091c14c4a898e6a0a62543c40505312a164b48298950718fc14c4a81857e0a6253fc7ab053129f614c80730c3129ee14c89530c3129e630e829894ef0a6429f861894eb0a640e0861894e70a6450a861894e30a64428861894df0a64066861894db10c414c4a6b8a462162534c1a110b1299e49c885894cb181c42c4a6385022162530c77310b1297e21f885894bb030c42c4a5b933a216252cc67710b1295e42c873701ad295642c809501ad294e321885894a321643d880d6949f216408180d6949b21642b080d6949721641cc80d69493216401380d6948f216425b8000948b216409b8000948721644648000948323ac14c4a3f846a0a6251ec3f1053128ee000808110b128e6000862b10b128de00082a710b128d60b38000946717240004a3184820002517c393000128b6000889b06ed28ae000856d06ed28a600087f506ed289e00088d706ed289600085ab06ed288e00083e706ed2886000806d06ed287e000895106ed) (q (ReplayFast.packedGroup 6 0x2d34275846d1b35362e6c58ac71959363e0c58d8e9a432e44454858b1a4210e269fc44d1a7e0d9a6dbc395015d34865c78d209b6b30bc46086489a4334845638ac90eaa0b846548d4d874e097416a4d219a9a34826d9c8c11a5936c66118a189b5f123c20e85e710522eb26d6c8b90fc225c26d5c2d700122b4a6d4c87f0a4d369e5a78b510e11362e6c28439078a162c4cc88a91b160b826c9c6211b2536966488a189b4714840e34da189b21e426cfcbd50a4d36463488d909b3b176c3da822a9a9335244544d9b89f6337c3054d9990d21e5c2984d978152109c5d086529b2b018c1d289da9b27319c3648d029b2317a467c4d8f85be015a6c6c57306e202e26c5c9f9171a362624787551b0f20a420e4d858a0a097416a83a705c135d623b8ba70b8e0ec45b08d749adf32b42e3847706c619ec2228527062621fc6b78732958332445604d118a963442687c1b31a1d2e965d2801c977f095c5df4d379a6e0a125d3cba70c71360e33c8371042d2ea62828ba89ad335a444c4d81933227e41704d739ae6273a6bfc2a31afb15e43914ce598c62e14636889f19ca0b646bdc3710ae535e662e892f168e192442a88171aef129c0014d2f8d9612bc6974d7585c222a41d38d489ae71104684894c9ae332942c84d6f97162e4421382e11152179c380848f13f226626b6c833085135ae27a87b49ad31d54414874e95832b0456180049acf03146b2c13d06f1358e6478d1e9ac30dc433c4d4d959a2e2c5c78b91084e1d546a688a89757141420e85e710522eaa6afc48f175310742f388291751357613f86549a0730d46814d5b99121c326acc37112d532b665682e09aaf0b3c36a4d219a420b826aac4f50905354e3e287189aa31b2c6974d4f84fe267a6a6cca90b16179c21c848f0db1352e38087329a9310e42c54ce799ce251a6a3cc63113d2ece6198bb29a8b0e541604d43859e04fc6a0c0650bc134fe09f8d3d80ca244a69dc9a313a934e664981ee9a6f281c5d2c2b7174f05945d38ba504ed34b605588331a5a222a69ac6cb0ead349669285e09a671b2c1e98d318bb6120a5e8cbd1108a0102697c26500f52e8e1d38ba3015134b62ed8907090605443658d2904ca0a7c03d4d2b8a421aca694c9b517621a2a693c77b0fdd34960328869027e1e5c298844c9a47113409f80649a432e2c5c88427176b22a45d08bb50b15347e58d8b5516b6070a68ec0f9127d346e5e782169a33251c68bc747019616944ef4d158f4a149a5d3c203025a2e9c21c4d13872a0d92681c07d139e340c3904d118c22343e4d582190d76104c5df4d0d93b22332685c15100f6241c214888b1065342629081bc9a0f2fa463d8c0b1553278455485a69a0b31ec28c8c0b0b4d340e3e282fc9a0330cc0db4cff962a2c6458d8c4d0ff21c9409e811099fb21a40e58797109d33ee56a83ea99f321ec53b82b299ef30d45b183650dce0bec4cd87e30ade309c5858b0f16892bee29a8afb052933d651e8c71067233ce0bb8a5b04a533c65e0848b0e8e277c2d280cb128e039c4344cef996a2692676c74710d2277c07385a5128e032a675caeb097533a62c2875f0511339e0738868997b32f450e4ce599220a7c4608c2f0295338e1bc8cd70361338649b876299bf0dfc09e88ce9767317442a4bbb94522ecc5dd4cdd982e0abc3d783da99b70d3c34d85850ebe0a2266ccaef15e62f0a66bc93703a1331e58984a906163354663828c99ab2c4c5c2846d06161f6a669ccc70fb533461b88a1c999f1f144cb4ccd8dda332e1ca8414999324dc1bf4cc7932e1f145094cc58a421522661c2fd19831f140f84cbf8cf232f61b8801099770e14253800a997326542c24cb79772145c24581aa996b270411e4bbf8356223c0cb8bbe97a3171c5e84ba791522e245c68ba719521d545638acd19652e9e36c848f04ba179c16a83a7174d32ce21382e1174232c616a83a6995f32a43aa4cad84ba0b541d38439078a162c4cc88a913f22e24655c48f0bce109a654c9e50d852e865d0818297472e8c0514bb9816e2ee25dec8b71779329e35b890c994b027c4bb4ca38c9e0b22650c7b70909327e2b381ea993b0e740184c9b93ea1b4264cc34b1071325e2888192992b24942f94c9384ce1d72648c42b0161323e4c78660991b0b943eb4c8b893a0482644c3b50089321e4de8696990b0c644014c8389b60562640c8ed0b7131fe11c872898fb0fd40424c7b81da21c263cc54f03a931de1c4801498eb27f436e4c7386b220f2638c9330c0131be13d876a975f146c5d74c6d83362eba635c92d175d31a62fe8bae98cf09cc5d74c658ed22eba631cbaf081a18625a6cb4d175d31862b18bae98bf079c5d74c5d87362eba62dc02d175d31664f88bae98af1b345d74c5586922eba629c835175d31462878bae989f063c5d74c4d85522eba5d8cbaf0f322ec2625cbaf08d22ec2624cbaf01d22ec2623cbaf10de2ec2622cbaf0a9a2ec2621cbaf03a62ec2620cbaf070e2ec261fcbaf00262ec261ecbaf13f62ec261dcbaf0db62ec261ccbaf06ae2ec261bcbaf0a3a2ec261acbaf0e9a1862619cbaf08361862618c6b700fd30be3138bae985b1adc45a4c2b8d6e160a614c6b70775309e35b84b106ed309637d8bb098470f045d84c21809a2ec260fc9c51761307634f8bb098370c845d84c199762) (ReplayFast.packedGroup 6 0x321c1e74ec7990e273a762cc8704153b0e64380569d8331d43244ebf990e1652515ca2b08dd3af665189e29d7731f40ad4eb99946185275bcca301a53ad664a86029d67326c4f94eb198ea0452757cc7505b93ab664d81e89d57326c2b24ea9992206fa753cca3066d3a9665186be9d47321c04c4ea1990e102274fcc8712d93a76643824c9d37322c21b4e99994a0f1a74bcca500a13a5665288be9d27326c3674e91993600ba747cc7104a53a3664385d49d17321c39c4e89953e212a743cc7112113a16515880c9d0729544214e8198e213da73fcc710bb939f663881769cf72b5c3e34e79991617ea73bcc8b04e139d664587669ce730d403e4e71990e1c22737cc71036139b656b89e899b7305c66d4e6b961a31bc40f4e37969a38da716cc811c5939a65448aa8978f32445e34e0198f638026d3cc871b4d374e6438dd29bab32046ea4d9186563642683ca891a0d2ece63d8bb29a5332446944ded994637b2733cc751c4130c658a8c3097bf2fa45ef4cfb983233ea5d6cca31759382e63a8e0a9ccb324442e8bfb0a7533d65488cf49cc729fc28c8dfa9bdf2d246f74d6f953a35ba723ce4707b139866488a93152e0da45f2853a9cbf2d3462c8e369cbb33846258dd09cb7322c4c688e303da17ea72cca6d18222782670cc6316d22bcc5a98b4f170a33541858b1308da09bc670854314de186c29c4d5d82a2241c4454dd195aa2d4c5a78cd51ba235742194d43894e178a66dcc8100c209542d04e35985e38d26fecbbb0b0a37f416781aa9c8331f43ea4e4f9c9e0db43bd87ef07be05ec0d5897d177616145908a4b051239043064d7d9a321c8c43481f70af216dc6be8797047a14c466d844d1a8606aa72bc3710eb139564468a811bcd394e269888b0e221cfa728c0f301fa0452675c6ed14260e543e2885b0ade2d145878a6f0a7134366458108944b2c3c29c4e098c660ab42388e09144a28846864e0999d638226e4c77b0fde0f7c6e44e4d80560b145d0c1751aeb083c69bcd37018e0d8c6ba82d5174211dc72685c69c9f2f5431488689a2334444344bdb86c6111268cc8691a3232da5eac157145b28b45ea8e0717b539367038312945b34845ea4b9f80861c8c5e54cf199e21c8c2bc8af505452f065e081aa99e333c40d54bab8db22eac2474d7d99b20a8a65accb51afa2e7a65acaf305452f062458bc0973f33c40d54bb7976e2e7a725ce4b196a28b45108e489c9728a472389a49c9327645e14e479c8e392406b890306ed392672488591062035a724c001123e0dda723ce471c9200042f683769c9321641a380d69c8f035c0b883769c8b31f416588ee9c8729fc63d8a6d125630142d34e41806a1d7a71fcca305252eee66c823d15ea2bcc34d89c111e62eec4d24e3d9782122c0d54e3b983e0aec2804e39993a25ba71bcc810c1538d66488b55169e04c463487f89aeb2a746ba4df198f630cc6388df1109938ce314836c9c0f2b445678acb1c0d38c663e88ee97732ee41444e2f98ea094270cca9f17d22fdc70c4e2d982e041454082149c57328c2808aa50d7d32de65b82889c530f4423a4e279502305c41683d10f4208546e0cdc107f9343e0738d0e9c4b328c5fd8bf513c5347e64788611a3d388e5ab8b5d0fb537ae4db8dea9c431cf462089709c3f31dc0244e1d95322a4c55d852d09cd386e4e085bc9bf3234c6fc87210f8a188417e8dfe9c33212c5fa81c917be141c15c4e17811238562d484c29c27130c2d487ea9c231f9c4ea4e0f8e7e222a700ca6d04352e8e5d182e0979b19ec1e985db09061b2c3ab8b8f14560a8c08d81ab0b6e33c43918579015620cc445873f13aa268c1898bcd1c0221a2706cc8b16a22d4c1684e0b89322fd432d4def98f637ba670cb450fb633842484bd58b8e11dc1b180c7041e05d4162802b0be222b43e8875705461b2c5ea84830a4e176c33d83d29c1303c42388877119a287c5cf4e07995a36166e28cae97572eac6c24e058af208ca701c9df0e8d2ea654f8c7b17d227840a0898311021ba45ef8bfb10952f1e2478a93152e2b2c5678bc71752194c14b80a9183e06fa700c797059e14c4691cd230bc137fe64389cf15fa16526fec34f0ebe0a22554cc7b14da2aa26fdcc7b14da07cc609821a9bf330d4310807c9bef2ae41cb80f49beb2d34640884899532d4c5a78b850c621f6a658cad1178e32c41704bcb99e206aa66dcb2516460d3c66d88f305122eec3af8bcb13492eb60338bf710452e865c78b8b04ba2e846548bac9a33039c68c4df3894e0e126f8ccbd10a937be4028bb29bdb114c621894a9bcf320460b8de69bd71d2c23a4de98f92187c08a4de790f230342d04de59866215465e8bc49a27344c20a4cbf9ba632fc5e24cd786fe335c5e24de398ea04526f0cc9116aa2d3c69489db1aa7354c0f84ddf98f20f926eecc71150615ec0bb4ddb91d21e426ecc25d0ca5375e0c58827129937565a6860b027221226e9cb4f16a2082a6e8cc6308da2e1444f4dcf8316373617d8a1116d5372e5a68403103606a26e4c17b12f9371e6408b4d10920e942954d3386e2214a5edc3131a6e083c0ba82c5005617c44568bdb0eae2f5c6994dc5970e2e345dac427176a0b826e1c3d51b831cbc1814dbf9a9e205a6dec44d098136ee5e78a089b7300a431089ce9aeb2a6c6ba4d9b9902))) (q (q (ReplayFast.packedGroup 6 0x2dfc2538785144940c62a18931017940be5bf839510b62892816cbeb0b621ba4744502b97da16c41e486a6a0532b543e284931a8d409e5bf87c501b22892812cbeb03723a22811cad505b2351a810cad5014a351a80fcad50caa351a682cb7f08b22892710c20118ea1cac26b8e209c77305471d4e1d8e96290470e4ce3969231ec62f8b13186631c434c84c51112338c14a4dd7986631ec26f8dd69b9732043ee8dca94db29b45438d0499cb2b543188ce4a03b2c5c639865ea03729b463d83e0a03329b463d871ca02f29b463d89e099bb2a3c6408cdca02b32645ac80b49ab72a646ad501398fe1d0a808cc731486218a807cc1719021c5a806cc1719020182805cc1719020f6a804ca6d18f62782803ca6d18f6169a802cc1719020852801cc1719021682800cc9f16f628127ffcc9f16f6006a647cc8f16b615027fecc81169a14aa7fdcc81169a25027fccc7f07ad3fde63f87149feb32045a681a89fe731bc58689109fe330cc63d88549a0331ec6804fef986631ec4a64afb98f630cc57d4fed98f630cc14a4feb98f630cc29a4c8996a632245ae8774948f323c52389b098632f9c1b8823118613fa602f84bb119a1a6c70c4fe797ce239c6184bdd948e2f72739ca9f027a23947394fe5953e129c2da8e729fc72a7c1b8822f1ce536f654f87c50e4239ca64dca9f02aa39ca5eac86903962f5431486ee9a1f21a468781ca9c6721a45ea8e329a7b28341b38c9b1a7935065068c9b1a81380e5068dbd1c05349e1b38d2707be13f25dfc367177e032c2d24d578356355c3064dc99b9206aa7f0c1ab059e0d3a7efc1ab0916145a7eec2890ef217dc2524bbd85121de43af8bbc9fb70a242fb81289a9b35341704fd985c20d541794bdb876201043d28844974f0ec41898ba717b534461d88041174e1b9268acd150761347668e83b0974b0c4c0208ba5088935ae189847717b534ee69d83129aeb05441158d751ad535560a88d751aa92e865d0864b04553936151807b1c9a248c08d4e0585461e447028d109a6b0a8c69a811a9faf00d43064fd5884e02a42f387be9ad335a42134d8781521d546c387be9bb337640544d379a6e166c2694fd38e22134a6b6c07b1ada2e7a6a5cd4b11513f46454804f011d3f3e02084770dc93686020887f108928b65168da097bf1cbc23c8bde9f9b1cbc1fe4fcb8e5e274a7e4c72f0fe12ff62d4838b17f93a162d486a31d093f1e2d480fb17bd3f162d4821e9f8716a44e54fc18b521aba7dfc5a904c53ef62d4822896d704f42a38b6a9f7704f43374fb9827a286a7dbc4a7039e2daa5a2c4a7021e2d12613c4a70ee2309a7dac4a701ed3ece25385d69f63129c3434faf894e1c6a7d6c4a708593eae25384329f530dc41c18b6a989b0dc40418c4c9f4f0dc40608c269f4b0dc41274ef98192249c77c4a53819220445294fa381920ae45ef4fa18192269a7cfc0c90d053e76064821094f325d446e8a7899f725d42688cfa9f3725d411f4f9992ea050a7cbc9750d013e564ba83089f27150c11b8c4c9f23150c3e08b449ddf150c37f8eee964f150c2928b269457150c1fb8a2a9f1f150c0cf8c269f1b150c0c64f8b8a8609a2736c395004239b25c9c3950b5e2e4a7c4c39506463bba7c3c3950eee2c9a7c2c3950f3628aa7c1c39503b93e061ca80dc9eff0e5425c4f7d872a131a7bdc39513b939ee32c82db1cf53a0e32c83611d053de632c824b14a53dde32c89849eeb19641a94f738cb20fb27b8c6590ef93dbe32c84dc9edb19642ae4ad38b620df45694f6b8b62174c5294f698b62089c67d4f678b6222045ef4f658b621e1a7b1c5b105213d862d886a09ebf16c409a4f5d8ef209ac1764f5b8ef210bc2524f598ef226545de4e09934a19fc1de815e9c37269433f8e1b1c113d5e3e288db17253d563e2800f16d53d4e3e2895d18993d463e2856f16893d3e3e28283164d3d363e28675184d3d2e3e2845a9e931f140d14f4784c239ea7a2c4211cf53d0e3fd8cfa9e83053467d4f3f8dee33ea79ec22514f13cee2648a789e7324045294f3782de294a79ac4ef14a53cce3d38bde9e6301ac5ef4f2f82922e4a796c30f17253cae2668b929e5321ac5b54f27913a2d12792c1a5164d3c8e3048b269e4324f45934f1f8c0a309a78ec83b13313c6e4e487329e33077c49f4f17906602aa648c42f0251326e3bd8306977f277c5df4bb789c22eda70cc8f3176f0fe45db4cbf990e32fa5d4ce191751366e64d8d9a998f31c46634e5998f639626f0cc9b1bc136e66438db89b5b31d46d64cff992233fa6c9cc87153e2e0c6c94de998ea37a271dcca31c7533ce6388cf29b2b326c6ca4db598ea36d26d8cc911b61324e64987c29e2b32440024f13992a1dba788cc9b00c53c3e64d83349917322c1684f0d99161232785cc8b0f753c2664588909e0f31d44c44f05993a1202781cc710a5d3c0663889449dff31c43074efd98e2213277dcc9d0c8d3be65ff80b29def32542e54ef5992a23ea779cc9504853bc664a816898fb31f408f4eef94aa202a776cc7110313bae63b80389dd331f44574ee798fa15f2772cca30a013b8e64884ce9dc3328c3bf4edf99221fe276ecc9102953b6e64883109db3326c35c4ed79936207276acc7508153b4e63a809a9da3326c27d4ecf9936276a766cc9311093b2e64980fe9d93) (ReplayFast.packedGroup 6 0x38cc6a0510996d235247198dc9175634847038bbb0abe44247198dc913662eec8858d231b3216dc0fb8f171c1e34ec86a84a919d23f5c72a8d40a217423c5dd5109a206348c6cc85b703ee3c5c7078d3b203b4354883c5ff21f53e3651290671776367c54e867b1b020f4c6988f8d1b3e19ec1e98d31220e2d5c80e9107192e2d5c09591091b3e289483391011a7628b454a903f129e1ebc74851099c1e3c5c82b8bcaa03b414c8818d3b1a46383c78b81f70b6e36627c6cbdb0bfe067425490532206348c71990ad1b9243ec6cc8c0d0b6e07dc78b8e0f1a762e2c5c78daf13662a3c8324ecb887643be6118f3ea0cb28948338d81201a336c65781e5195529de608814514fe2aa2883cd9f0cf60f4c6988c9516aa2d3c88381f71e2e383c53b8b2116520804597906501fa279c86890ef1fa529de88381f71e2e383c6cf867b07a634c45129067153a36048298d3b17162e3c6d7910703ee3c5c7078d9f0cf60f4c69890531a7638cc6e48b8f17162d648808a2520ce2a746c08c9517762d545a78aef19d23f5c53b910703ee3c5c7198dc9177633a47eb89b32206348c5638ecb04ea42b42438cdc94ef32bc6558a77145a09d487d80fd13ce02446ae8fd31f1a376253bcb8f171619b453b4ecb9c1e367c33d83d31a62414c69d8e331b922e2c5ac8a2520ce2a746c08c9517762d545a78aef21f603f44f380911aba3f4c6cb8f8d9a5212541d58f8d1a8a3b2c5e982d32039441e2db9100a20b43f46595103a11e2eea880cbbb1b32348c84750ff9b2e376487ecac7195d43ee4fb8fdca1f32a2c2ab50f7950222348054a77a1ea253c4d98e910c5a29ac657900b201e32ac53b8bf71e7d43d62af834321e732bc65550f19576155a877cd2917a635141d550eb9e2e34c464a8b55169e35846bd8d291aba156c4418d5121d62e8a876cb51169e3b242518ebea1d72d445a7869911123b22874ccc31d89439e51f8cf2a1cb2a545498e90a1c7359c7f650e18a0a157c1a18d5ea1bf2da46cf8d490abe0d0c54e8d851a99437657a8cd915de2ede7048a23144e28a45db50db801a41d286ccbe12195435e7f08d991a4543565b1906ea1a7353c7d68b51169e2bbc6e98c2d9d7e0bac61650d197ae0f4c5e58d5d20d1433e541811d1d0d2f6e2e38a2516c62f6a866ca8b084a155a512cbcb1c22383c8344f919f2229bc5bf85430c362892865c52d1e61419e5b48b6320cd432654d8d14a18f3c1c7df87eaa18b2e0c03b8fe49d972d545a88ecaa18715444108f10a1832c7c58e8f4ca17f41244fb8a4f149a2ef47eb8b1f163a39247ee8ceea17b2a746e285c6a177381c2e350b995162a3c8568d3ea16f0c7c1fd8f10a11b319431888ff205242327c7c9d900be391c7c750b58cda157c79f50b39afe339a831ca8520c542c65268d57177142be1cf9004a15b28b46cc4b9396422e4a5f6cbed06e209e405e50ab8cf62a6c5d38d151a42171a854c2f1195d429e41681e51b09429662e8cd384762d241858b13172233646f28bc5104e2c0450980111eaa33446698b711fd9334e6388b5d16ae2e0c589830b19a62132851c23b11e23d6c57850a19ada383c33d8d3b07a635f46988d509ee328f45018cf29de7369478a8ef308a20c947b88a469de7369478a84511de5427e6ab8bb89ac71544469829f1d8a34a43e58d629a173f7c5dc4b9f973e00342968d0aa13b3f845de509b9816401a84ccd811a95425e64a8ed2a0db308c83650959aba35b2849cc0b200d42460cc9006a11f3f84674508d8a6638fa845c47321133f5c67450879fc22ef2842cc5f15f5420e7ef8bb8a10327dc7ed507f9446289c83ec9d91fd141ee4539024a0f3274434887a0a0ef3094812507594822f9479850739cda0f7476b5071872e3cfa6d7c5051b5d41be54d8d10a0db3c546d88451148d41ae6738d1697b72a6c5ed50699e2e415a833cd4b15363472766c7cb1d99419669a8bbb209227dc7ee4f1ba07e2b445678acb1e36352c7ec8b89171a35a281fd03f15a23602831c9d11bd541867f08bbca0bf2ebc03b85511db941765498a951d5a1be4755505b95322a4c55d84e6a0b33f7c5dc505783ee35fc2db8d251bf941565dd8f54a0a72ee48248a4d1fae33a45dd8d351aae41462db8d24a08f348c69a9046a09f2c5458b8e2ea08b2b3c5658e1b9bb2365c5c38caea09b28b46cc8d231f95412e8248a4f149a412c8268a4f163a08042c48e1b145a4114674504d84ea3f5c6748af0a0974124526904b209227dc5278b1d02563f7470d4af19c362bc433f869b02bd2bc65768af11785412e7eb8bbca09338cc6e450478b6e3662822cd251fc1410e5b08b8319d5410624484d71dfa2f647174ab198ae3fc27e5cfe119d13e6631d8a93152a3aac32682c71f323f2c5d68ab11d19329e5288a4f1c8e084c653503f959e2b2c2828d5ea07b2ee45278a4d1fc2355c58f8b1d1c9233a4677503b96261af45e24d73990e30cc6b94d7998f630cc6bc4d03953e321c6814ca793b2017c65350398b7e31c45468de71b8620626f2cb4918f637926fccb83153e37e270cc05f097623344d283bd1c312ede02f84bb119a19fc0238bb6a06f305c640839f0b4137ae55d8dea9b1f137c6438d8e9d1329bc397861313592fae5f585a914163a2281acbed0b521c143534d4795aa04f44c38d46a067)) (q (ReplayFast.packedGroup 6 0x444e8898b291b31290e88489f71fb5448e4608d5ca23730447584f719ee2393c88489f71776446c86a9123211e3f6c69190dd215a16247ee89151485448e88d90d5221227dc5dd8ce91fb6437448a91091fae440c5b48d9f1a922eac38f8e331a89290e6cf8b691a922eac7198a431a81438e8718da6a2433fb46b38e70a23f2f8452090caa23b069c7054a439506088438f8af515de39fc7478e0b147215ec51e8a431c31446e7b88b691b3e35245d582210e3e38cc727910913ee2eec57a8aef203a440c6748fdb1a463f5c86e90ad1492292c49790fb1c1629840d38e19147a3bb45418d40985b069c1094de384422f8c6f1501d97761f7484790ad1a453dc67b890d5221227dc7ed90dd122a367c5b48d4917561c7c80e4f719ee2367c6908bd707a634c45b48d49175626cc38f8a9d1a9a44244fb8bbb211e3f6c69190dd1b322a342db8a7503ee2e8c80e8c2d04b634ba5e9ccaf0cda37127b8cd9f16d235245d5910913ee2eec6748fdb1ee129d66078cdb201a32bc0128dc4a1d706748568d23220544365908d3b1b322ca670785b71e2e07da883d109220e2eea727ce4f221227dc7ed8b29153a44348758a75221227dc7ed8b29153a44340ce8a2d17a529d62f28bdaa1a704ac82950eb9776423c6918e071a42366485685b7033a07dc78b8e0f1a76179486a510da21227dc7ed8b291776423c6918e4f144a419c6c0910f136644346cf867b07a634c48759053040212a47198fdd17b630340c8900d15023502875d0eb221a367c5dd908f1a4634ec7078f1703ee16dc6cc4bd39776423c6cc8d22a1d744345dd908f1a4628948338d81221e26cc8848ce91c9e2c847eb8e3321d644245dd8b8f1716423c6918a2520ce360488789b313ee3f6c59485ff1fba30345479064a1d72f6c0c890f71a81443688489f71fb62ca45dd908f1a46393c6468c9516a22bd45798b4f1c0e34846cc910d17ae16dc87583d303ee3f746988f170bfe049c1008e0f1e4234ec6a790d51d8a24146a84d8d9b1a34a2594ce4f02fe4372824c82d223307948794f8b96562cbc78b8d9f0cf60f4c6988c8d16a22d4c5a78aef04b624540858d511f162f6a616cb2b165e3c5c6988c8d16a22d4c5a78aef04b624540858d5121aa3e2e6ce88b91e1605f412c8f8b1ac230b47624f71a1ba44247eb911593661c7c5468a3f1dda299c88a90031ee22fd47984f8da14e4032727ce4f1f1a2a748848a2520ce36045dd908f1a46443c38f89f71fb6407486e511797623ada889ce071a4234ea80eca8d147e3a3a884ce331b91393e7279109203a348a6a2cd41147e433a80ec1f70b6e3662727cf8d192a2eec5aa8b4f1e2e383c72791091a4642b47c68a2520ce2a746c08d23221e3c5c80e90dd1b3e34845eb83d31a622da46a4871f177633a46a290d52226354488b91189c9f19ec8808e4f07a628b452b8e07209234c44fb905316522cbc2c487dd1fba2f6c07e896713ce43446a88fd317a6024c32090d3198217046944e4f9e2e383c51290671f1a2a746c091091a46443c38f8bbb1a762c847278e331b9227dc6748fdb1fae43745248a75042628f48678d40a23339fc7198dc91fae04746a051179c6637244fb8bd707a6383c64a8bbb16aa2d3c5948b2f0b123f7407e89e71aba3f4c5e980930c82434c66085c11a51445651c8af515de29240fc8e18a22738cc6e489f717ae0f4c5dd8af515e6259c2ad863b1fba35745d185891c6a35ec7914d459cfe38cc6e487dd1fae04746a0501d9c6637244fb8fdaa22314341cb88871c3529d6691910f0e3e07e473f4e818e1603d273fce7f14ea3a02887ca2520ce2da45d5903f1a9236646cf85b703ee3c5c7078d3b17162e3c6d75109a11e2eea7c6ca9d1f1a2da46a48e331b9234845eb83d31c0e2eec8848cb3221e348c6cc85b703ee3c5c7078d3b22223e347038d212212443c6918d990b6e07dc78b8e0f1a7638cc6e48bbb21d640747c68e071a422da46a49109196635346e28caf221e348c6cc85b703ee3c5c7078d3b21be2f5c1e98bab129e26cc6a28d5d01b63a445748a8f201544468568275033a43ec86a80fd1a8a3572654cabb08e935165898f171c1e2f5c1e98d31192a2bd45aa8af3169e18c469488a3092a0eac7d58b271a8a32a45948b2f098a2f4c6a8833d1fa543ae5b48d491a9a37146578bab136630345478cdaa21f423c5dd510996d23e346a48d4d1a42381c5638caf221a4424691908f177544267198dc917ae0f4c64a8bbb15ea2bcc6cc90ad0b6e04ac13a819d03ee3c9487d8f171f72383c69d90d501fa279c0488d5d1fa62e8c634889518b618f471f510d951e2da46a48bab1366443464b9109201a2fdc55f8f3ea21b2da46a48d211c0e2eec886836b221e38cc6e489f7175626cc5eb83d317762bd45798f171c1e34ec86a855f201a302c60691031a4e43ac79182011fb9443e0fb85b71b32348c847510d96d235246a68ac7195e38cc6e48bab136634845eb83d3192a2eec57a8b5515e62d3c886910f1c6637244fb8bd707a62eac4d98bbb15ea2bcc2af900d181630348818d231a4e36642db81f721d63c8c1008fdca21f43542ff84a922063e1c87d8d2307560f746068d991a5240342db8ca503ee3c4478b81fd1c1e35744158fd2a21b34847038bbb1a76383c78b81f70b6e3664691908ea217) (ReplayFast.packedGroup 6 0x20b45315143a21227dc7ed501588fe40526afc50503ca20b46af514187963782872c4c521c542d62f287af151e2aec51290671b02378c4d9894f10ae403480580f517ee2b9c85a8dfd1a464394531513f8a0a2a3c8068cdb03ca357a89ec9431cc9374e34c8cbea27707944168daa98532d445a788d30fc23b127dac21d019e41a45e5870b1bd52f2e33d83d31a622f2c6a89056a127066484951059a9a18f42e691049bc7378c7198d411f6940061558e909f6b423c5dd4d8593da246c6c24de3a1da378a72ecc652051446e6218e36a1db2da46cf8d491756215c54e8d4d0bca40745428abb13a203d2895cce51ab92ba63368abf13da2ba253aca751a992ba660d8f3ea263306c8985137953a2da46cf8d491a9a2ba489b5135998a12fa7c6cf17040e357253ac2bd048a441289ccd531a5130b66168cfc9bc7435454e8d9f1c662da46a48bbb1bc6423c6919139225242b453a8d40a273367c54e8bbb211e348c6cc85b703ee3c5c5b48d491756215c6908bd707a638cc6a690f516ce2bbc55d8b13061635045429139150a367c54e8bbb211e348c6cc85b703ee33a45b48d49175626cc7198d4d21ea44244fb90a71f1a44d4895900d1fba3f5c6018c0b17aa43b46935139a15a2d2c89c8c95223639746598ac7195e206c2508ffb00160d946d18df31aee3eb47d88fb5097e2f147808f0f12f615448008d9d1aba39b4449870b226611d45d18c9d18b612bc17c810d227630a288dcbbb19d2423c5b48d9f1a922eac1108e331a4243d488489f715ea2bcc7928fd71992397c71b8fdd18ae446c693513996960c2c5898a9d16d2367c6a48d4d22722d2c6cf8d2115ea2bcc5778f211e4a37cc7d68d4f19922f146e98e5f1c6e315c6144a75994a2da46cf8d49175626cc54e8d4d150229d48058ba3020a0af4657513b9bbe3faa876c801169220147338bd91789374e5dd908f16d2367c6a48bab028a38cc88489f71ba643b434c831b193a349c7ee8c11201144e672e8cb3158e32bc250881b1dae337c7fd513795762da46cf8d491756215c5429078a26b2aec6cf8d2117ae0f4c6988b691a922eac4d98a9d1a9a429c5478a75174612bc6a8900f8e96403a899cc1f157610ec898c6c71e7d36c64a18db0a25f085c6998e3ea25b250c74f512ba14e43da88ac7e1063632fa6f1d10913ee3f6c86e8a3f1b3e2da46a48bab0e3e2a440bf8e8ea253353420184eb22092f4e51f825b1d1d3e365478f8c95d317a43638d84a01f2da46cf8d491756215c07a8aa30aad445e88b8ec0a217049478550eb98ae38da616ce431a7d447608e8eeca20f368c71b4e4f8cd22eb2531cd990b6e07dc78b8e0f1a762e2c5c790f29ee336642db81f71e2e383c69d8b8b171e379a80ec50d072e36127c6cc0d1f1943d65dd908f1a4643d478b8a2520ce2eec8478d23153a407433d83d31a623dc453191010256414c7078d3b171e2e2c7278d81221e08848848ce91fae27dc13a8fdd223638cc6938c571696444c8838bdb129e179488e90a10d3213148718889222230b287ac1f70b6e36626f3c50d072e43ca616ceb31d2618b433690f2a237292c524911b1c162f84616511d94962924110911d223e084a531d01d1776423c6918a9d2226441c5ed8a2520ce360488789b319d23dc4727910913ee298c1008fdd181a1ebc547900c94c728948338a9d1b02443c4a789b30cf60f4c698910920a63f5c5318a2520ce36045c58b8f21ea379a531cd3b1c1e3c5c0fb85b71b31379e66e8a6b0bca3aca883cf71033a44045478f710952393c5dd908f1a4628948338a9d1b02443c1109107033a44048848ce91fae26cc6f38a631c1541a633d83d3179636748344f8b82763e5c3268eb31d2618b43368daaa03b44244fb8bbb203a3e2c8478ce91fba17945b48d9f1a922eac4d98f712212435425490eb1fae39548854ccd999a3c3286fca81181a40327c5d01d16d2367c6a48bab129e26cc54e8d4d1ee2393c88489f717763e2c09584a9211e3f7486a8d23215a303486f8eb31d26403c3368ae91b093e2e80e8b691b3e35245d5894f04422a746a68f711c9e44244fb8bbb1f1606746748fdd21aa3f5c5e991291d5a29947054f8ba03a2da46cf8d49175626cc88489f71776423c6748fdd1a463f5c8568e55221544a66cf8a9d16d235246a6866d1b8a1434657501d96d2367c6a48bab136638cc7b89109177617fc13a8201220643546748d231fae42b486f90f71a812f4e7598e930c5a2f4a892cc6902223ee475b4f719ee228948338bbb1486437451f91251c66423c6918a9d1b02444c887871f203a2eec892908f1a4628948338a9d1b02443c7b891131486437433d83d31a62393c88489f72252245412d8bdb11723f746068d990b6e07dc78b8d511f160f2c6f18d5ca2532a345dd908f1a4628948338a9d1b02443c38f8a3f1d1d407680e8bdb122a3a3c5418d409a8b12b46d251259ee2290c86e8a3f1c9e442451290671776449448a8d45148643748848a2520ce2eec8948a9d1b02443c67491151fad44a65dd8d23211d3516880908f19d2348c7eb8a9d1492292c6c09113221e2f6c110892f21f6382c0d3821317c2280c7984d139a263c32892ca4321ba442451290671776449454e8d231b02443c38f8ce91c6635147eb5127952a2a4c7565125a11e2eea880ca2d2201)))) (q (q (ReplayFast.packedGroup 6 0x37926b1c3cb1ac5461689a8ecea3073ac478389572021460660385291e0d40e608e888d207145fe6088e430a523e5448e8f06a18f21e42948c0d218e400a8bec145201145de13a91771df9384e6058a7f1c86384c81b517b96260c2c2ff8bc4a2f32c4c13a917322ef37cc62c800b1be945d665580251bb145ce2628bc49ce72e0c3108e72a2db45b47ac51718a3200fc80c4dbb9b7638ba835d06b1a2545be65c916da0d63f7a5d9c8f1176545ae5f2916986d23cc25bfcb7f16f23d428b3c9d91c3145960c48d88a2c7300c81b5161828a3cc48048c83193a3b1a8afcb831b79457676b82ef1db1344e7ef8bb8944b1be4802507fa0fe33ba578d07f15e1298e6769058a25b1ea48965109a2122eec5318a4321ba28fc51290672206348c54e8d81221e2a440bf871f19e5298e7eb8ce8a0eb003483a513d8dce1bd462c8d23144a419c54e8d81221e215c6d38c771cbe32942ab8c9d136e00fc5e58d27137e3fb28adc71f147e096c86c8ddd042543d673e87d320d137866ce90658fa639f27ffc9bf21c533364a1855b1d3d29de3e68de3957a40926d3ca9d1b4d451625f8f0e9b4f44244fb8a2520ce2eec6c08e331b4e45146f1910f1bfa29dc6a04de39776348c8475145a28a2c4c6f18ccd17963ffc8328b211bc22d2c5a690f516d230cc62b869922b62f12666cabb1ffe41947198de1228a2d2c51290671b02378c5a88b530e9633348878dfd136e051442b8d41150a44f48a4847520d2298c64f8d12999b2eec691908ea2b7284c0e88ceb19922e146ea8f569b4f3ffc8328de1228a2d2c6f190f516ce2bbc5b18c591626369c87a8de1228a41947ff8b13157638cc5a58a2520ce36046f18b5116a61d2c8ad910f1bfa26dc42b8d41227a2a14834847512f6327c6668f00a2b72eec691908e9b4f2f2c18d8cbf178a19cc376801103a23df46b08fa51992369c6fa8efb0bbe377c6f24d1392f6344a706cb45206729bc8194fffa28a378c7ff84c51795454e4b391529fff378c7ff9145144a419c6c0910f10ae37f471986bd20d244f46a04fff9776348c8474f83900a3fb28abcda32041424e5dd8cb916d2323418586bd098a2f6c8348bcb1a92444c3858bab1a9a348c542878110ae355c2d989b7212611d46578ab91b8941966f190652206348c88991570bca2f6a8accd2b1b69455e51290671b02440c691910f028a378c7199065191a37848a28b4b21ea44245dd874b1796455c87d91591bc6419444990690e962f2c6f09145169643d434c8f83001637cc81d4f83a28a2c4c87a91451bc22d2c8328c8d1bc61d2c5e5889320d22d9c62b86991c6e37545e28cbf0dda041c6658f831ffe38328accd2718222a2c554515786361f845898cbe99af2d2c72f831b19ad419651290671b0241948878d2322054556211891d18fe3e6c07a51539d3e3a8c29687fd042545464bc8e82a0cb378c51290671b02419433d83d31a62414c8818d23229e38cc6a0514f9ee22aec42b8a8513a203d28a6c65d175144f6542870b1bd541ce6088a8b084a4022832c857028a37848a28b4b1bc643d457a8af3220638cc691911317b635041858abb2292298c3738da3097e42d47a74a63950a348c6f090f51c6e2ffc62b8c4f17aa349c495803f1c01405676890151e1d2d5654580a72011396e34c8da6a2932a1465289d101e9424e056872702663a6a663cc130ea640225e4c0911d6131fe28683971b553ed628683d101e9451652190dd02fe451266ac40309d636ba8a2ca2520ce36048a2910f1a46440a75dcebb19f94436528910ca20f315c88351458e3e290c86e8a91147e3a3a8a0d1411ab9450e6118f68a1df2eac8778cb2a16b2d5c5ac8f0ea2971f4c3858e749bc32a745129067177636046f0914b216a44026f0d10f1a46423a7a1cabf1e85293e527910ca29728948338d811776452c8878d23211d452e8a58de31bc21d2c5e5817f1126323451290671b02450c691911317b6348c4d98de321ea44244fb8bbb16a22d4c6748fdb21ba45148348e3312f60494785817d198a2c4c7808f0316920c6c53b5143a11e2eea8a5d1031c66350253bcfdd14ee349a8a2cde3220219ec1e98d312212414c7eb914521ed378651290671b022eec6f0914b1bfa38cc6a04de1a21e348c8474bf39abe2a3c60b8f971f3644fc80580f517e6228453c5147981a400a8a5cde31776452c6f18a2520ce36048a38de11bfa38cc590914310ae0a5c4d99101151e2aec87a910913ee2eec66a90dd1f6a31fc6f18b21151e215c7da8dfd08aa43d46cc85b703ee3c5c7078d3b152a2a645658acf179238cc3c08145151e331c40290931a4d331e6638b491a4e302c8a44cc79626378c87a8b5116a62d3c6638bc519561bb40088caf199635842508c291796396c834897b1e152f265e48e1d14822f2c82d87e1001a2d548684c7f9fba303486f9003206e336c65281e5020231fc5ea8a631c362a5c5498a771a4e30cc5a48ce120ca12840869073192a1c1c25790d1227a2f2a839ced720e6085c64f8d3308ea32746f6514b97b6444c691908e96ab15445aa5149807e405a66ac71f22022a3c51f8e8e9bc32eec691908e96ab0c2c5908b6916aa2d4c5a78d291bc2228c6bd84a11f56335479751479366378c880867b07a634c48848bbb20a6440c691914521ee3f5c674514583ca) (q (ReplayFast.packedGroup 6 0x259c5ef85eb1d61388e5c8829f1c4639c45c18dce9897315c5a68c330dda00448218cd11b9a209c7f851a397c219ec1e98c8d098a1af48508d9d12ce2aec38591551d6138c678b8e0f1a762e2c6d78c7719da19ec1e98d311a6a29fc71882751bb622348e14e3194fe3c5c70785b71b32348c7f08b911c222a746c08d4b19da2ef46088ba91c62304478b8e0f16b62d5c5898c770cf60f4c6988b4d169606748d98e511aba468c6a884c5053e388c13780b91f2235ec6248c4b1dc538c66ed91f51ca9370e6e18d9c9ceb31bc1668d9d0ad20aac800893b0cda39d40998d689753290453e8b831a3a0e0424d8ba8a347259c8d14eb59ce23ad2728cbe11ca247ac3a85099a13236825f5cbeb0111425e1a1855f1ad131ce55d85e501e93a0e09d85691d063e2c6399096a00315a480051c39816400c1818fc9155133ae6758a12957b315c55e4ebb969234246688d8f00222c0c7374e83815a0aac7414ceb96fe33aa63ccb6117a135e65898bc4a3170604628918a9d3b35fc83551f798ae30cc5a58ab11bca334447b8d051e4d47d61818fc9155147ce5a585bb18ae461c8b981810dda07447bf8cc91ff237d28acd1590929370e08b8f0a97a714b45e98fc700b946360a08aa8a30305743f08e66a0733d9c0a051dfa3be3c5c70791ab207219ec1e98d3120a540e68ef8f171c1e19ec1e98d311a6a16dc69d8b8b153a2ee46d78d991a46355c81c867b07a634c469a85b71b3232dc7018a210cf60f4c6988d350b6e469c5788a41150646045108f171c1e19ec1e98d311a6a16dc8d38af1150634ec54e8d991a462c94591907f178632dc68b8b5b16ae33b435a871313ae01747cb91eb1aba46344eb91eb0e263e5402e8a830b6e29046e18e431bb633f48f9852d23ea2aa28c6cd3f231a383c69d8b250cf60f4c6988d350b6e469c591907f178623c47e08f6f196e345c5108af1148247dc850852d1f8e2fbc5fa8e9d0f3e297452c91b31af231e40c08eba9d3b096c5a388f118ba383c65b8d170cf63a747b78f6d023a2a0c3dc91c318f20d045558e30a3872d1c4788c5d0cf62ecc6bc8d772366205c8e14e9d99fa06045d98d791aee46cc40b91af1d3e2a9c74e518d9bb64714446913b201546060bf8cf2a0733c5c7078d3b177216dc6cc8d231aae2e446c08d4b196e421c7018a211e2e383c2db91a715e215545f08d3b164a2c8c83f8bc31b3232dc68b8a4119da384433d83d31a622a0c81c91911bb61c4c4eb805d1f2a47ac7b38fbf1aba320c29683812302354468e8cfd175e313c8f88d3f168e00a48c68afaa3fb47ac0a08e68a3cf32541038e619cc23572536d1eb028229b2809ca4117ca47ac7e38141121e271c72184e7202629cc8f351fb968e315c5c484eb23da002c71b51839c86460a8fcc7e11d9d36ce78b8d5d1a6236cc6a851f7968e23c462e8c2f196e345c5c8867b118247b440b8db51da631dc49786952366470c67e51f597ea3f1a8f9c69518b23c5c6ae8c2f1a6235440ae88c11da605cc6608d2ca31b2e0c8c651f198222aa26c7c4411d86363c8f7c0291e5147b66bb8dd715f600a47db4abd9bea002c5048d771bae2bec0148fa8a29b14b45208abd229947ae520800d17ca3d9a832ca83021641928f4cdb51b7f36fc76251b995f600a45e84f2f8dea46e47974dc398162a0c44684732006370c88e51e794823ccc8f3897508f9479e7ca851900462a8c80c51e59afe45ba8efcd1323be345a8f1c52d17bd3cbe37a8cd116fe3cba8f0cd7f22dd477e6bf8ce6a3bb3d44682ca6f1a09476e51f825b19e5476637690431b99475e7038d211a76383c78b8d7f19ce345c7ef8bb894cf3bb45339002a3ab32b44d98caf214e38b28e9c02521e5474662c872b22f245cc37680111efe2f3c7fc86951c5d362e23990ce995b32b45648d8a9a3f284c66086ed1f023b8c68f8edca39f315c57d51cd9b5e215c6f385032399439e41290e7211147364e88cf8a397080482951c988da397256dca81171e2e2c512870b136e11d467c8adb105a43ca8e3c2af213d4716239909ea38730bc08e87b923863b4c0b68fd3038a11ac74151c398e626e4741846b1fa535e66178c75040e35e26f0ca83191a13fc6f051c18a3215dc80c51bf8f3e427a8dec0f3211146ee7eb8ce8a3732e147a851b7982a46d675889571e0d46ce5c78b8b1b5e28967088da11722352c54e8d80a06f0e7c5129036a3632b446c38fd89cc32f9473051af992a383c1e9833d0ab63f4c6ae89b9185e3b4a8a5cd9d0d6a3dd48a551ad8b1242c28d5c67b07a634c48d48d3b16462c94724907f234e34d42db507fa0fe28a467751a9a07a348c6cc8d350b6d3f5654d8d1c9b0f14145678acb1b0e2e1c7ea51a79b3246966918fcaa3472f8453f8c111d6224747ca8aa8a34342c458f8b1d20fe2f0a7b9ca810d6a1c4c7b98f97206e40428cfc4df1b72363c82a519d904a3a3c756919b9f3a0272730c3691cc23e8c0385199970a3c9a8cbcc8d104237828cac0a122953e260fa85811f11464e6088a7f028a2aa2676cced196d46465418a3d023a1554776511d950628f488e518998ae462278ecc951d8932b65d58505078a35246568f1d17122e345668d68a31f27bc57d918d9a12326a6c5c5051b15424653f8c11212146268c48ab0a3173fc48c4c2eb1fd5461e2628c570d32) (ReplayFast.packedGroup 6 0x1c7c84d8c0b1dda195c8014dc39aa619ec1e98d311b86478c6a9919119da35fc78b867b07a634c469a85b7234e301c4d98b8b196e36646919087223e35448e18c77212e131458985bb17c2366468b8a41028a2d2c8f991731a7e00440e88a7f1822390c6b08cc91f7641d467e91611aba313c1e585931d2a38da8e1c67b07a634c46a98ced1afe478c88f8d51098a34d42db91a7180e16ec6cc8d23196e2e445ad8b571366470c698911f1aa22f84520822114fe304483a8eb1192a34b46619160a38734fc8e18ddb1caa355c5dc4dc3a0a634ea8e1cc33098a2c4c2dd8b4d1696312c7378b0316022ac41b98d0919a211046828f2717061a746e6818b1ce13a0655d8a851d0139d61f18f0a987b164c6348edaa12f376c72a909ea32319ec1e98d311a6a16dc8d38a210e3e2bc45dc8d991a46421c8c88d569aa7383c78b8d7f20d546ce12d8e8ea3c7478c8d58e0f1e2e32d467891e523bf41fc72451f796962d348fb5183950a45c27dece151f7e3ef450f8c1123053a7665d8df49c632d2c58985bb157a45cc69f8a1303a229fc6648ba91bea30fc7a851e3953a478c33d83d31a6234d42db8cb71b32380a866cabb0e9643328f1c67b07a634c482991e31c623a7478b8e0f0cf60f4c6988d350b6e469c6038aed20fe384452091df1a762d5c5ac8b8b172232dc6d78d811b32352c8d98b130616429469f8a7f15fe4284296914d1a3a14642bb9019028247ac7b38d5d17ce081c6a951b39d3a3c5c7078d3b177219ec1e98d311a6a16dc6cc8d231aae2e447088f191fa23f645c58cb716ba2d6c5ac8b5723be469c60391e30e5638c467691b3212e3a7478b8e0f1a7619ec1e98d311a6a16dc6cc8cb71722477c8d38c0723c61cac7188b4d169630f48ef8b4b169a3a7478b8e0f1a7646cc33d83d31a6234d42db8b911c222e2c6d78d811a96469c60391e30e5638c453f8b1323a2428420b914d1a3a30d4821903b0a3215dc6ce9019118a2aec6694c3da3ee34fa84bcddb150222348e3909721ee04ec1818f971eea3f343268b13187a39d478186ed142600446658cc1179e470c78b8c871b6612b48008dc2a387428420b91c31f1634fc62e91ae9aa7417c6a98ece95ff1cac3f08ecf0b4612fc6f98d2b1e062bfc8c051f7962647da8e8cb13169631645a68b9117161cac8e89179098a45cc66b8c4918721bb40e88cc5208636dc7bf8fbb1e523fe40348e950d2a1ef47745039a072390a669c8d11f3e31fc2e180f4a3c738c474e8f171c1e19ec1e98d311a6a16dc8d38c0719da477c8f1867b07a634c482951e39a762d5c5ac8cb7177236646918d57210e2f848ff91e30cf60f4c6988f171c1e34ec54e8cb71a6a16dc6cc91ff16b22d5c8d38aed20fe334c5a58b4d0cf60f4c6988f171c1e34ec65b8d350b6e36648ff8b911626373c079867b07a634c478b8e0f1a7632dc6cc91ff17c2345c5ad8b5914fe30448c68e8322fe468c6a88de919fa35e471192029b9f47dc69f4cd3a366334c5a58be114fe30448c68e831aa237a40678c951b9d334e69f8c5719a5478e6ed8c0d150221e472a83030fd647d48f18fbf1a7e35445a48eaf1c1e384478c8d3b17222a745c58daf0cf60f4c6988d350b6e366465b8c0d150239548fa8d3f060604ec5a48f970c9a3dd443c8fd11fb236046a590971626468c73a8bdf1df93abe8d98eaf019e3b3c89a8d789b9f35e489a8d94a3ef47dc6258b011df9388e6ac8010a3ff08ec2dd8d3f231a35425f5cbb1204148060b09200a31b14b45f08a4114fe30447b3918c9c633a7478b8e0f0cf60f4c6988d350b6e469c6038e31196e36647014c078cf60f4c69890531a762c8c5928e51a0fe2f0a8f7ce6f002233146688d01031647ba8f1cbe11482478a741cc11123a3e545545203992a279c7e988ab1d9938c633d83d31a62414c8ef8b1318ee3a7478b8e0f19da384478c867b07a634c469a85b71a762d645ae8b8b172232dc54e8bb91b32348c7e88d571fb238c469f8c33169208ec90182750bfe31746ed91b31502223484b90f702760c0c7cb8f751f9a193473a8c3d1cde1bb40088ccb179e33446f78b09104e3c2c7d48d9d2086311474152039e2e383c33d83d31a6234d42db8d3b1b3232dc7188d3f04762d247088a9d17223c647e88fd91a463f845c58daf1b02352c5898c7719da2ef49018f171c1e34ec54e8c77033a46cc5428f171c1e2c4c69d8b91169208ec6258b4d186638446c08d4b196e345c33d83d31a6234d42db8e5117ee301c67e818115621bd46848cd1088234147a88a7d11ee2e0c34e8e6f1a3a2c0c16683810bca36743858beb193a04648ff4beb97d611d2728cf171c1e2c4c69d8b91169208ec62591a31cde2c0c5808ab10dea0dcc6848ccf08822f847078d3b148219ec1e98e511aba388c6e752039bb630345408e5502760c0c7cb8f750c9a480c72a87eb1f7e3e5c4468a811e2e383c69d8b91196e345c589836b181a2f8411d8b490cf60f4c6988d350b6e29047998de9218e14b464a8cfd1aa23aec8c55203a366425c8d18e7517be39ba7eacf1b16c23f52900ca81181a47d43d790de987b323435e8d9d15763a02757cc9509da3abc4238fd297bf30cc69d8b5d16ae38445098011199e33445ef9043170630f43ed8b7115f52f7e5f08a411a3a0e045ef51ff9ce235426e7d0a10a5a))) (q (q (ReplayFast.packedGroup 6 0x60467e50039b6a40fc7ea8d8f1ee63cf62718da09b1f137c8c088d30fc234ac6c74f7395a22b3c5658a93152a383c7088f19148240fc7ea8da11fa23f6448a8def1ad2275c7ce91eb013a35747488ca519c9287e60b8a8314822fa450f8be1181a16fc7b98eed1d1e280c2ac8fc70fd63cf42b89002a077354c58f8b1d0cf60f4c6988d350b6e370c78b8e0f234e41fc5e18b211a7641646cc91d719da47a469f84df14822a5454c8e031cf2348c7088b4718ae40ec6a98b211b863c5c7078d3b20b219ec1e98d311a6a16dc6cc91d719da2c7c58e91a720fe2f0c8f48d3f18ae2d1c26f8a41152a2a647018e7915062b3c6578acb1c2247ec5208c77165a1f748dc871f212e280c74751b998ae2d1c5498a95207e3f546d091ed122a002c7478ffd1f3a329404e8e90a3f747ec38f9075212e41946f08d5d1906280c6ce8e8f11ea47d48dc8f7f0de947ee62b8b4715262a5481f8fd523da002c795817f1c6e47ec6528da111ea466c747503ba13a135c2c48db51faa40ec8f68915102e452c7178adb17ce3ea28fac551079604947628d831d9d466e8cd8e90a3d3290454a8a990b6e366482c8e031cf22a0c69191e9150629045f48a5517c230447208d0523ea383c7088a8318223b9c5208ad11a0a41946ce81251bc22b3c5658f190fba446c541814523e1446e7ea911b1fa22cfc7ec8d6909d611b47878719205231b48fe511b95a22b3c5658f191e363f547e88fd9175235a4275846d1e1e12fc88d8718a3eb376c60b85bf23ea3a3c77691471f7a15642b88f3ca3d3427426b815d23d205745208a95153239e45678a9314aa32042c48c5902fe404a8f4cddb181629b46ae88c1053e47a45368d5d053e230461790591a2e2a6454a8e0f1c22290463b88b92136384c81f8cfd1b42314c48a8ed3229636fa8f4ce67102e353c7628ec91bc232743898f952011404e5418a4122962b6c8098d5d11820a7c8f44e79990a045c73c8d9c95b7320c0068d5d118247a27d4ca411f461bf482d514b9bc213fc8a54db582ba290438f907520ca37846ae8d9d11820a7c6da81171b7d40ee62c8ad1159e2b2c78c903f1faa36847e88fd911a61f846cd8d68a237368c88d90289a0b1c4c7ca8aa89eff31e45e88cab170618840148db798d636f268ec55115a22b3c5658f191e363f5468e8fd11fb22d7c5c1905f175e01dc6b488a30222351c7d98fe5048a3c12683cda1207e05146834def922a138c74751fda3fa3572773cda1207e05145544e7982161f4c8328e791eea1ad27b9cc0d00ba3efc8da8f731e0d42961e18f951551478e3898f951a0d39065f08a4111ea24547de805d1d1d312e2448b4904762c4c2628e6f142630cc5a68b7f189542662dd8b13098a12241008f03187e472a63ccc792131472e6318b8519d530fe1008c3f1892410274ec12b0bbe3a728b0c6c91d6d368663c8d4b1b412cd65898b4d025633ac77e5099953a42628cfcd4f233d37d669f8c3311e22d1c7178817066235dc6a18e0d19922ac40b182b11bea2c2459a8f0aa12f2f847984bd394822f4a6e1cd7f1a26339c68b51e589ae0494410815d0fc2460408b88171a56353c25f8ec5063e3b3a6a9cd532356383c78b8cb519e239248f2907ea36729048d94c079502458a55ecb4715793a765a58c4f1d3a2f126a9cd530cf60f4c6988d35180d47be26291ee980f16dc65b8d991c05354e33d83d31a6234d42db8d53234e301c576907f19da35fc6e1909722c2472c7208cb71a2e2e445ad8b5718ba2d24619872b1e2e33b470885b723c6215c4d991d70cf60f4c6988b13214a47dc6ed8a811dce31745a48c33030237bc37a83731a1233446bb8db71efe110437088171a093b9e67e8c03206e3b9c6a8903b002233446f78827160a3ea48218c45179e38ba81dc67b07a635e481d8c8d15b63672773cb13169245cc65e91b89c8319ec1e98d3120a634ea8e5cdc322c2317484b8b491866354c33d83d31a6234d42db91a7180e33b48f189b318ee09d42ff91cb1bb634ec540916316ae2d6c5c88cb71a2e33f40c08def0dea0dcc6848cd11aee36dc7bf84410dc2205c68251d3a1fe303c8068cdb23a53fde4f789211ea934160088cc10d2a1cac5898d051fee39047738c3b186e30e47a88ed311ee2e0c34e8e6f1eaa3b8c5818b750f7a106475a51618cf60f4c6988d350b6e33b46bf8a4123c605148b091d723c619ec1e98d311a6a354c6e1909722b216dc8d38c0719da384458984c520a634ec5ab8b59171632dc57f8d9923a2348c69f8ddb2386471c51284c50e5647cc87f86731b262f428e1c9b3238636ca8b0cd51196e366469f8a7f21962fd455451f3828a398a8accced0b6e26cc63b82751bb632dc6cc8d3f1b66470e53f8c0b111a400a84bcced1afe288433d83d31a6234d42db91a723c61c7c5788a83212e19ec1e98d311a6a16dc6a991a71b8633b46bf8c0723c605748298d3b16ae2d6c65b8d171b32470c69f8c5d22b219ec1e98d3123c6288469a85b7234e2bc46cc8d230e3e31dc88e5159a0ea456284bcd5123b636ce5dc8d251aad45666438f171aba45646d9511da23a427a8e1c15d190e3c5c0a28e4320ea33f46ae8db318a61a5461788c1232312546958ed294570574520871f23ae19ec1e990751dda3a3c6ae8c6f122a23045158c791b1d426e54189b3028a) (ReplayFast.packedGroup 6 0x290470883d3207e368425091970a5a2f947d451979aba15441038d1b232e275c7b08e1c9b432a0c5208da109c62f4a78ccdb31b862e3c6a98d3b14a219ec1e98d31235234d42db91a71b32348c8d08ced1afe3c5c5208b8d1c223c647e8881b157a315c5a38d511baa096c00586e7141235dc5e78afb193a3fdc86c906109ae23c47178e67185e325473050d98a5a29045f090d91ece46c419684011d3d404654185b71b32348c78b8a411c2229341e98d312022287c53690611aba135c8f18a99152a057473c88c1053e399c40b8d4f1d8a32348a551e39aa2096c8f190651bde39f46ce8d0718de264c4108551040e400c7678afd0b4612fc6a18eef173a3c22808c5b71b32348c78b8e1115ae0f4c6988ddb2022206c5418f1714822a645268a951a623904608918d1c263b9c6828d511aba12848cb85510796419473c829f1b2a367425f874523ea2be47775011a0c231648088a4115322a4c5268a9502ba39e46da903f202624540858da123ca3672808cd51150647040a08f611c3946b65418db30cf60f4c6988dc3171e354c69d91a91a6a16dc6cc8d2319da290482c8e11149a475c63b91ad18ee2a0c5208a4d2022376c50f909b1816418481f88b91b4234146f751ad9a7e46b46ed8a1f20c222e45e9ca93152a05fc747871f1f3a40fc04e8da10f5e3a428d6cdb3165a31dc33d83d31a62370c5c78d531a7646a469a85b71b32348c52891a7234233b46bf8a4115262a547088b8d23ae46b462b87dd168e41845f08bd31aa247b4005817f1ffa41047475011950629348d687dd20c239046088ee6a06f300c81b4e13a3d605048f84db39aa619ec1e98d311b862e3c69d8d350b6e29346d94e83981a2a045f08e831c263c1c8da901111be3e545545041994a1c7c7ce903f013a3a446d04df18e5608042448b8d18662d2462e8b131be23bf48208827142631148219054a3df2d242dd8b13098a47bc8ec8e6f104e311c50981d120aa00a473951ab99ce2efa836c43b20d947662628b49186647bc737882723b1354e7078f171afe41aa6e1cdc31aa63c5c8d58e0e9aa7354c58e8b1f1b86392483f8d7f22dd370e33d83d323ae354c6988d351b863c5c7078ced164234ec58f8b1d0b6e469c83f8bc3144247a45788ad108aa41645678caf1596384483a8d5d1faa2c4c24485b71b32348c2dd84c517b213142dd89b3162612242db8d991c06345c8c98d3f1692312c8ce8e6f1bb632ac3768a1300222a046068f81198233446b08d63231631e481b8cfc97b3427410088c117b13f5670e8d5097b33c0c5ec8e2095a32b445678acb1e2e383c7088f191faa3f447ec8d69162612242db8d9920b2380c6918d3114fa2c4c24485b71b3241647018d231e2e16ec262919d1a7e426482c85b71b3212242dd84c5233a34fc5c28c63207e2c4c7018d171e2e383c7088be11a3e40fc78b8e0f1c2212a40958da12402376a68fcf030dda284c0088f811982358468f85b71482003453690391bb63a7467e4d1f9aba0a7c3188c6d1ac6347c6d08c4924022ec46755099a13a080484c8f03169600446ed8bcf14da448c7104a7d9aa229f42968a4117c23f1c4e38e1c94fb4274100872b14fa29fc8e081411ec2387253ecd3f18662d248e58efc97632d2c6ed519d970a318c5898c33169233ac73751e99aa619ec1e98d311a6a16dc5908dc31e2e383c69d8d9920b2380c6918b1f163a469c83f8bc319da29548eb91e91aa2467433d83d31a62370c8f48d510a5a096c6a98d350b6e2c8478b8e0f1a76366482c8e031506348c58f8b1d234e41fc5e18a99152629045a68bb10a5a096c5f08fa89763427426b858918b22ec438f814508aa432c8328e7d09ce2f9c5fa8d9d18de29f481d8df4976331646a98589163e2c7433d83d31a6234d42db8dc31e2e383c8d3907f1786135c2968b211a76366482c8e0315a22b3c5658e111e3229048eb903f1faa3f447ec8d69176247040a08f611c392ec669f8b4711e22ec46d091af102e05cc1988d7719922bec71b8c9d1fee32947cc91b0a33b376c50f909d233a14b412d8a8320b2345c5688acf15962a645498a951c1e384478c8a4107a631dc45c91b30e3e1c4c4eb8f9d207e3f547cb8f6123d602746d08fd122c6139c6ae905d1d223f6467e8a7d067a18ec6528d691b0e314c7e982d3211946768ce84551c39467626b825b150641645688acf15962a4c54a8e0f1c223c6452083d3207e3f547e88fd91ad22e148ce903f1506383c7088a4118f6453453691e31aba37bc6178da1040e34728cecd3f11e231748ce8a83148211b48f38f611c39479e4eb9065232e367409291e71a3546766d084e31bde46748d78f9d0ab618ec0b9809d1aba46c47488631194a3972801ca830aa2465c10381251a37399c68d8ecea0772a0c55451af87a638bc8d78c2f1cc12ec65c28c5909d611b472f86e7141240a45e78bb11c5d47a66a9867b07a634c469a85b71642370c78b8e0f1a76366482c8e031506348c58f8b1d234e41fc5e18a99152a33b47088a4114aa475c73c91e91a7e40ec6ed8a1f213a135c62e90031aa62c7c58e867b07a634c469a85b71b863c5c70791a720fe2f0c5908d3b1b32348c52a90591c0633b481d8ddb143e427426b91d723d234fc5208a95153239e45418d171c2231dc45c8f730e3e26cc6f091631456)) (q (ReplayFast.packedGroup 6 0x2c942db8d991a46423c5138b2319de2f0c63391d710ae32dc68b8d7d1c6234d42db8d99196e2e2c6d48e029c633f3c718855714f62a3c76186a51685287e2dd8d929c6332744db8df91aa13c668338d211b862a746c091d710ae171c6be8f17171e2e2c646830b098a1af47e78de71e3235444db90d319f235d41958ecb21e53c668338b8b171e2a746c08de723ae215c5d090d3136e39342db8d9917162e3c6f391d710ae32dc7408e029753419c6908a9d1b02171c5c78b8b16b22d5c6528de7175141265c78b8b20912d0e5ac8b57033a28a466f8ed8a023419c5c78b8b1b862a746c090ff1c422c94591901120ce2c4c5c78b8b1a42370c54e8d8121fe38848eb85c7196e2d745ab8b4313b2475c1c0907a968734545c18b431e32419c5c78b8b1a422a746c090ff23ae215c2e38e31199e1c643b18fbb171e2e2c5ac8b571e2236546b84e319c623f3a78cc7db0c422aec78d8f1920ce2a746c08abb1e36475c42b8cb71b221d2c72685b71b32380a78cccaf195644cc6aa8d350b6e366470150119e9a2f0c38c907f211e348c6cc85b71a6a35548338dc91a422a746c091d706ea171c3488b43202234842e38b5916ae32944438ba8a02338ec59b90fb1f9e17fc8524b418bd20f443d04b37a3ae215c5c78b8b1c6317945748d9121e52ea67888fce9e371a448eb8857171e2e2c4e88a851fd21e848c9ccab0bd232ba5a1d0671a422a746c091d710ae171c5c78b8b191a0c2c6c88fcf195e2ba465551cda0ce38cc4ec8a9d1b022e3c5c591cd23ae2c840798bb91aae348c6cc85b7223e39328e6d0871a4636642db8e4d023247346a04af79e022bdc5e24b759c7e2dd475b50a596b22d5c1858ecea30b475c0a28cb71a4634fc8438c1123193b9e88f9086a31b2a2c8044e21953638826c6c1ad1bc538866908dc30b8e34547108b5b16ae01dc5c18d8d14d938868338dc31a42171c7108fcf1a2a2ebc61a8a9d1b02475c42b8cb71a2e2e3c5c58b5b16ae3234589807717061af469488a3092a379c8628c9d1576434c2ab8ba114f62a3c8c68b4d1f2146365b18ec2a15342a46554e8382c2437a710c30b1b8634842e38d151c4201dc7414d798e5617fc6bc4e83975e2d6c5ab8d29218a228a710cdc31a42171c68a8b5b16ae2db45b88d2911463eac536cb5d16ae2c4c3ed5119a3ae26cc5c78b8b181644628ebd067171e2e2c6d78a9d1b0141ee55b8c1d20f547de833837510ae35f478b8b91171e2e2c5ad8b571a5243a4451811705be1f2c6a78fb71bfe2a7464e86c91b0243fc44390d31b3a34dc36280bb1759434e3288fc78d5a33e2740c8931d0143a65ad8b5721d234a2514cc5b0d4a38da7f4ca850d8e41e2531cc670e0e43146a5c6f31d6d2bc67258af09b53419c5428b8f153a27446c08daf1bce215c07a4e9d9ad635242e3506b9afe41aa8c3cda718ee2d9c5778b470d322c4c8c38bc51d3a1bb47be8ddea0cf0f142e38a9b1c22419c6e18da916c234526d4ce1120ce370c6a58da8a1033724840505793ee37267198dc89c2338447078f1720ae298a513ca27144627645148fe8a3df32d467891de99db36f42994df1982a3c1a5e6cfe3017146b661a8b831689411e8238fca9d87339c69a8dda9d933b244708ec2a28b33148a251a7894245728fccb5916ae47e2844c2af21113b2e55f8ecaa2cb2afc56c902ca2eb14148ba8dd9170e459251acb1309520c2c7804e0b882e259c7058a351d452cae2628b1322e62cac7375187962604ac8c35119951e336c88c900c980726cc72a8fd719d146ee43c91baa15f300c8574ef393863d42560cac11de547c654491f09b67303c66d900d004a36aa8a8c62d22a1354e66f8f0e94cf2a342398a669b8719ec1e98d3120b234d42db8d991c0619ec1e98d311b862e3c6a98d3b235234d42db8d991a4636cc8d38a51234246b45789059179a34fc6f8906117c212246768d7f14822e348f78d510a5a3f1c4e38e1c979b370c5e68b8f1aa634ec33d83d31a6246a469a85b71b32348c6d991a714a246b457890d323ee302c54091a119da35fc78b8e1123ae29b46ae8e211a4647dc6058a810912416452691ff1d0646340b08d511dce128406783cb230938868308e211aa2429470e4e218e5612244608e21102e37cc58984c51e0546165898551230a3c0a8fbca4d18ee08047419060a1a7354c6e1867b07a634c45c78d3b1a6a16dc8d38a51235a2bc46cc8d23234241646768b8d1bb6434c8fb8d531b8619ec1e98d31171e34ec69a85b7234e29448d68af119da376c5a58db31036366469191a109122d0c6a98dc30cf60f4c6988b8f1a7646a469a85b7234e29448d68af119da376c6d9881b21a6366469191a11afe41647088b8d23fe46346a88a7f16962d34244905923263c6c5d48e31166e2cd25a1d0610e5645dc5a18b41166947de69f823b23ed46b633d83d31a6234d42db8d9920b2380c6d9867b07a634c46e18b8f1aa634ec8d48d350b6e36646918a51234e46846768d7f1e2e416452691d7235a404469f8f191bb6287c8308da11b862e3c6a98d3b20b219ec1e98d31235234d42db8d9923ae33b46bf8a51234e348c8d08db3235a404469f8a4d1e32376c50f906118ba135c5418f1714822e347088a99152a39e46c78db517a640fc79e4da19aa2368422a8e1c9b43096c47884d71506) (ReplayFast.packedGroup 6 0x447c87d4bcda0ce38cc7158b8f171634846e18a9d1b0241dc87f8c95204a475c06a85c7196e2c945918d3f1a4e366484785b7144e33bc5788d351c922f347e78915236a39342c98e209a8b475c0a28a8920113b9e8eb814515e22a2480451b58a5a3a7a715ce33204a38ac8338b8f171634846e18a9d1b0241dc87f85c7236a3f3c25790250aee39342db8d991a46423c7738af09c57349c8478ee715e146d68338e331b922e3c5c58a9d1b0241dc87f902523ae088459091b51dce38cc8eb81451a4e2a2455451b595e2423c6918d271b3216dc69a8d311b5215dc72685930ce61aa46aa90fb1a6e2f948de91b49b5342045928b2313b239a65db8e489dcf419c592908f144e2c8c6778e49171e2e2c54e8d8120ee43fc8eb8cb71dce475c0a28e689dcf34fc6cc85b71a6a41d46aa859302623b9c72650779c6640948408b25164641dc71990251b86475c14b8d210b8e36a46cc85b71a6a38ac5fa8c13182a349c843908f15e228f48b58fcf1a8a355446090cb1c9938ae8338e331a4232546d48d990b6e34d469890251b862a746c091d70442171c71590671a4232546d48d990b6e370c54e8d8123ae0dd40a285c703e642a478c8fcf2036475c5208d3517f6307c8658d550796393280dcea71566406a715cd27211e2bc45e68e2b1f9e2fec60f8f191aaa42a41d78e4d118217448438d3711ea46d2715d0671a4232546e18a9d1b02475c1ba85c7179a3f3c78c8e2aa0ef2764724907f176e423c6938a8920913c6e5c78b8b123627b487950499826475c0a28aa8a2d728f469a91d70fc2081c726916b1aa946165418a3d23ae1c7c7474bcd9a6a475c5e691d7223e41d484382071aa92f3672683cb1c43436c6aa50a9a3ae0dd45c78b8b215136a681291d7028a32dc6918d3f211e304c7348af0a15338ac5d68c1b21512d0e592908f144e2c8c6778e49192a475c1108b210ce6421c5f08c111bd2427a812d067196e40945a18d3f151636a47108c95153a36048eb8375028a2e3c5c58bcd20ce34846e18cb7204a2d0c69f8a8b1b522a746c091d710ae171c5c78b8b230a3f3c6f3904920ce2e2c5c78d211b862a746c085c7230a3f3c6f38cb7204a2d0c69f8a8b23ae215c1958c72a09332bc6558ab90bca155a5e6d0ff16ba37ec6578ab319561b1c5d65185968636a48128e2105f246125a1d0671b8634842e38b431f9e2d246d48b25204a348c8478a27164633bc7248bc31c422a746c091d710ae34645c78b8b15762f3454289d10f4211d4824874b1e362aec8eb8d7d171e2e2c1c0907b20ee43fc257870717513c6e68a8f1b21fe12bc62f89ef1c9a2bec6ed8d77033a002c5144bcda04a380c65b4b43a0ce40946d48a9d1b0232dc5c78b8b1bce179470191d710ae274467c4da9a04a34846e185c71b52419c5c78b8b153a360434890ff204a348c71084af0e0e0be45a14da99f9e32dc5c58e03157617946d44e31833a38da812d0671a42370c54e8d990b6e34d47108c951b02475c42b80d50b8e2e3c5c58b13204a38c46aa8a9b1a2a2e0c5e68a6d1c9a2cdc87f91cd1b3216dc536874b1c9947368e690671a422a746c085c7171e2e2c5918ca51bce41247e790ad169a2d2c0ce914519ee28a28e6ccf9155a250c7464b37a3ae0dd45c78b8b226632ac6578b5d8bd20bc45d64a6da0ce2f346e18d210b8e2a6c68a8b83204a2a746cc85b71a6a34c47108c951b02475c1ba8b8f1716188453680b916ba43fc59b8fcf09da473469b4b5d8966319c7f14bcda0ce370c69085c7153634545c19025153a36642db8d81171e2e2c64e8691136e43fc7268c670c422f32812d0671a42370c54e8d990b6e34d46c091d710ae171c5c78b8b0d7a0c2c2628ba11f9e39346f38da1936e434a718d0671a42370c54e8d990b6e34d46988e21192a36048eb83750b8e2e3c5c58e3120ce2a746c08b8f171636848338dc3153a2e2c5c78d811bce40946cc85b71a6a34c47108c9523ae03545928b230b2623fc7268d370a062d747d389d9136e054c2968e8c96bb475c42b80d51a42171c5ae8b59017209645368b831a2a06b408c8cf91d1a327c642822d19162e826d0cb3721fd38c67e787070796092487f8e4d1a6e262c8e6c0bb175a464e3639192966f419c54e8b371b0140968338d211b862a746cc85b71a6a34c47108c951b02475c42b894f01aa171c5c78b8b16ba2d645928b23190601dc0a78d151c9a2adc83d811921fe4094383813111fe30847e78d371956379c2818caf19f23a340758c9f00b232147598ba1239a322c7d38258979b2f34536514596b22d5c8a28af696872c948478a27164633bc72491d71afa421c83a911f175335546a84a1f98ba3fb26a2cbe5001a351278cd1d7171e2e2c48d8ae921e5351660f88831a8938867108d211b86171c5898a9b1a2a3c6450f8d551752388450f8d5523ae41d44ec4ba9a0ce2e0c6e18a9d1b02475c42b8b8f17162d745ab8b2516463d345e18fa70e3241fc05c8ba9211e1f6c7658d230c4232ac6cc8caf0b6e0cac72689b70e9633e2808ca8b007e1e8250fca1f20ce40446908dc3153a36042e38cb71a2e2e3c5c58ca51bce41247e78ec316962d0a50fcd7d2022370c69085c7153634547108f19164a34d42db8d991a46423c5138b2319de2f0c50f8d510e96370c69090111536171c68a8d351576))))) (q (q (q (ReplayFast.packedGroup 6 0x20847268ba1136e2a4473e8abb0a5a11d43358e8aa37f2c848df5077a0ee370c69085c7164247c4592908f144e2c8c6778e4923ae1c7c5908f1b11a6393467a8d5717713c6e592908f144e2c8c6778e491642474c8438c7723ae1c7c78d8b25144e2c8c6778e49178641245c8916b23f2168c8cf87189e37393467a8d57177141de0bf8a91164a423c5138b2319de392451e91d70e3e3a3a8f8d1bf1f9d474e5908555213d412671990252092349c8478af11522474c6468b25211e289c5918cef1c9228f48eb871f164233cc6ab8bb899bf337c51451d39c662c948248d27211e289c5918cef1c9240945788cb71a7e36642db91d70e3e2c848e98e33196e412469f8d990b6e34d469883d3164a349c8478a27164633bc724902515e228f48eb8a57215647c464189591e622f946aa51f19c66419c5c78b8b153a36048f890ff196e412469f8d990b6e34d469883d314ae41dc693908f21561b245928a27164633bc7248bc323ae2d6c5ab8dff05fa33046948f1aa3a7393467a8d5717713c6e83a8d54a3e338cc8248d27211e32dc69f8d990b6e409457891f11c9a2c948478a27164633bc72491d70e3e2c8467a8d57177144c655c9130a3e338cc83391f11b8634842e39049204a349c8478af1153a36044698fcf1e361a4454891b4a3e338cc6e18d210b8e2a6c68a8cb7209234fc6cc85b723e239348e98fcf21ce2c94693908f144e2c8c6778e49204a2bc451e8bc31a6a41dc8eb82211e62320c8fb8b25211e289c5918cef1c9241d48eb51f79aaa47dc0ae9087182a23d45e450e79c662c948248d27211e289c5918cef1c922f0c65b8d3f1b3216dc69a907723ae2f845f290871aaa05744ac91f6a3a7419c7198d21196e412469f8d990b6e47c47268dc30b8e2a6c68a8ca31a6a4094693908f15e241dc54e8d8123a6439c5fa8b25211e289c5918cef1c9228f45e191d713661c7c5ac8b5716422f845f29087177235540ae8d5712b243a45338b071a35439e7198b252092349c8478a27164633bc724902515e228f48eb8f31190638cc59290491a4e423c5138b2319de392465b8d3f1b3216dc69a907723ae2d6c5ab8719198234a483a8d54a3a7475c4d98b8f17162d645ab8d9523a547c67198b252092349c8478a27164633bc724902515e2475c38f8b21177233d46ab50a9875e3c6c31d90a8a3a73b3c8568c77151a474a824d067153a36045c78b8b209241dc8eb814523e22a2c87391d71c422dac6528857155e0ad480850e7807e40628f8cdc920ee40948eb8145164a2c8c7248da920fe47c46e48b23164a392483f908f1a4636642db8d2113b23d3438c90251b522a246e191d7028a1c7c2e38b5916ae2c848738e3316462c94724907f211e348c4ec8c611b8640946d491191c562f548eb81451c863502873ce4d0aee439c8048fcf181642b43528b42a3e347c487d5049a1fe38cc8129049151229fc5788d41211d38865208e2123ae2fd47984e219516475c0a28aa89a8b13fc6c9519198c22d6c5ab8c2f232230f25b5c03f16d631846a28e21204a2bc451e8a89164a288c5918cef178634846e191d70e3e171c65b8d171a3235f45ad8b571dce2fd46028c0b1e62320c5e68f1918c2370c8eb871f1a42171c6be8f17196e345c0ae916117222d6c5ab8b74a2c335546ae8d351d860f4c2db8cfd0d2a45840038d2b1cce31dc4978e8f122a3f3a8b0ca5722c242aa78cce4d1aa216dc6ed8d5519fa34a46178695092a34ac76a8c77125e3a3c3608fcea1b72d6c5ab8be717ca3b6c6aa4ba9a3ae34842e38c6918ce355468a8be5039a3cc25b5cd4516d6409457891d7028a47c25b5ce21204a2bc451e91d717222d6c5ab90871a4636642db8d351c9a00fc7738bff17ea3cc46418bcd1aaa2dd66348d2902223ee475b8b750d922daa676cced1d6d38868128af1147a475c2bb8ee717ea432a6a2d08f1a4636642db8d451b92423c6918d990b6e34d469883d323ae05147108a8b1751388687d8c61151600fc55b8e2118c2295c715815d1b2642aa710cbd5180a40226a2ce4d0aee475c42b81451516457e80c8aaf1bd5346e68d892f21592ade8338d211b862a746c091d710ae171c5c78b8b191a2adc63386c91d6e14cc470915e956f345455b85571bce234c7e74ba99822475c0a28aa8968724bc76c5119a0ce3724652908f1a462a246908a9d1b02171c590803f236a3f3c35290ad211644628dad1d710ae1b048784e2b964a2c8c7a685331e3e2e447158b6b22c3319c8b04e2b8f7a17bc6f65077a0ce2a746c08b8f171641dc87f8e2b236a37245fa90251b86475c38f8d210b8e2c846088b431a4636642db8d35175243ec17c81310ce63f3c6aa8e4d1a8a36a454490e6975334d481291d7164a2c8c5138cef15e2392451e8f31179a35542c9852d1c992d0e81291d71afa2c94591908f1686421c5138cef15e204c47248a3d20ea432c5d451b5a0ce38cc5c78b8b153a360483b90ff196e34fc6938d990b6e2c948478a27164633bc7248d3523ae46d48438e21164a423c5138b2319de392486d91d69c4335542c9911f1c9946d6592908f144e2c8c6778e491a6a475c09890751aa9351683a91d6979b41d48eb4e2ba0ce2e3c5c58a9d1b0241dc87f8e2b179a37248128d451b523b9c8478d231b3216dc69a91d720ea35542c981311c9a) (q (ReplayFast.packedGroup 6 0x46325c5cb8b20ce2ffc54e8d81221e05148c64b8b9a46295a5c7cabb0f414636590803f2319295e7e58bba9a433f2c5dd51a59776369c0b090ad23492c867198d27220541fe719907f1b4e31dc59091031a42367c8848b51169e295c5c78b8b19be32348eb8c9d0e96179401f90a117b6349c34c8e711692438c0628d4f18be315c7dd85a31ae242d28ebce331b922c8483f8bbb23ae43ec88491031cb2349c5a48cdf191a369c63b8d211b3e295c3a585e521422f6c5899114a3af419c7198dc9164241fc88491031cb2349c5a48cdf191a34846cf867b07a62a746c08da718ee2eec8eb83751afa3c5c52b8b8f17162d645ab91bd17b646ec8808c570e96428434c90e3111243fc8c98e3b228146ee6e4907f1b4e2eec59091ba9cb3372483f8bbb23ae051472c8cdf191a348483f8da718ee367c590910914ae1d2c2f290a117b60c6c8fc8d831851396687d8a8b1cb1337e8338e331c2241fc5b18d2119be2f4488190891a4e348c54e8d811b3e475c42b8a5715162aec01f8f710aad337e8338e33164241fc88190891a4e2a746c08da718ee44248eb8857171e2e2c5ac8b5719be38cc83f91032112349c6058a8723ae05145544cdfa2022d2c5458abb007e0c2c2ab8ca523263c3c66f90fea113348483f8b21221242248338e331a4241fc54e91031a4636046cf91d714ae453c6a0508997b60c2c7198abb164241fc8848b491b4e31dc88191d710ae2d645ab8d41211244048a491071e1d42267198dc920fe34845dd8da7164242245ed8c8122122d2454e8c772206367c8eb8b8f17162d645ab8d411626424c60190fb18ba20145e2801103a237cc6688fbb0b463e0c8528f0f0d0a35c283fd07f0b6e36646918b2123ae40948478af1164a289c5918cef1c92346465b8ddb238a2a3451e871f1d1e299c5fa8a031e61299e812907f0b6e3664691908f15e2346465b8ddb16422c945138b2319de392451e91d713661c7c533909ea12f2a3451e871f212e280c7474cb7996e32348248b47164a41fc2db8d991a46423c5138b2319de2f0c8128af11a42370c2e38e7f18ee474c8df90871f9e23c4514800b0dce35dc5c88a1e9cff32dc592907f0b6e3664691908f144e2c8c6778e49204a2bc46468a3d23ae1c7c5488e8e996f419c8248b47204a41fc2db8d991a46423c5788b25144e2c8c6778e49147a2f0c6908dc3153a36048eb82210e3e171c5c78b8b164232dc8438be1212e474c6418a03070239fc68a8bb91706463c6ab90ff14c237c265bd049164a41fc2db8d991a46423c5138b2319de2f0c4788b47204a2bc46908dc30b8e32dc83f85b71b32348c847902502fe2bc265bccb718ee46fc7e78a911452002c6648d77119e287c85a8c9d194a3cea65bcb2520fe16dc6cc8d23211e289c5918cef1c9240945788cb7230a380a514d067204a41fc2db8d991a46423c5788a9120922d1c54e8d81171e2e2c51490eb21fe32943488f3a9723419c812907f0b6e3664691908f15e2412454e8d8123ae215c5c88b8f171632747fb90ff23262a448785081925e28a26d4c6211b7941fe8338dc9204a41fc6d48a41164a42045918a231c122f0c5788d211a6a41246198dc3153a36048eb85c7171e2e2c83a8d55175243fc86590671b922e3c5c58d211b862a746c08ba921fe34d48eb902520fe36a483a8d5515e234c411085c716422d6c1e588c10ba23f3c87d8d37237a2f848db4b5b9b92412459290811646409483f8da9144638245e18d3523ae41d46aa8a4115e22d6c5ab8bef1a42370c69a91d7204a41fc6d490751aaa41242e38b5b16ae320c1c08d291a2a228c0148baf21892fbe7988be121f631745f79049172235dc6eb8fb700522cea5f7c8a3053e34a2865ce4d0a5a447c86590fb17f62f9c5f78bf518ba23c48548a771a2a2ebc5d990daa153419c6908a9d1b02171c10390a91f9d2cee5d790c4975337246908d3523ae409483f8da920ea35545208b2521022c8c5118e0917862bc48248dc30b8e2e445ad8b5718be2ea459d8dc918be290461991d716b62d5c591911f219643ec5f38bef11e204c45d98eda967739342c98889167622242c984df18be2d6c5ab8c2f232230f4582903111452cee87d8be11e62320c1c08d291a2a228c8f68b3f1fc940c66bb8fee9767228c24a8d771a563b4c5828695176640c459d8f92a31f317c633918ea0ff41fc83b90671a42370c54e85c71f9e2e2c5c78d811bce46d48eb8857154631ca83bce3320ee2a0c6a0507f952241fc8eb871f164a2c8c5fc8fa713b228f40bf8e8ea3e328f419c8e8e97f3419c5fc8e4d042e225c54e91f1209240946c08b8f17162d645ab8b2102fe234c78890b50fc212bc77590ff18ae1a448338a9d1b022e3c5c58b5916ae3cec8c990ff095e2adc7884bf9a0fe475c38f8339147e3a3a8c9cb8f1716464a8f8ca91194a475c42b817f15763cec55180f4a0ff372483390771a46412454e8d81171e2e2c5928b23164231dc83f8c7723e234d48eb8b5b16b22d5c5fc8e4d20ea35541e5829f22723b3a83fc9d91c923d3483f86e7211642b45a38a2921d643fc6528a910d2205fc79dd1d710ae2aec2ab4bf9952228f48eb871f19ea0ce44db8be9144628848eb885714ae2aec865847517f23cdc4e88e891e75441e88384bea3e328f469a91d710ae035438f8c8d11a6) (ReplayFast.packedGroup 6 0x2a246578dc517ae0f4c6988d990b6e07dc51d8d51171e1b1c5d14f019e0232548668d23153a2eec6cc85b703ee3c5c7078d81221e0dd45908bd707a61f841e584ed1fba35747e98c151c763a9464e876521c631445ea4f0195d24352544cbd707a643346918a9d177644346cf8d990b6e07dc78b8a891b3a2da46a48ccd1a6228ec6a88b8f17462c8434c8c95169230cc5638cb31e0243346918a9d16d22eec8868d9f1a9235346c0910f06ea215c5908d851e16438c64e8bad15ca393a780cce121a9393e3288cf89e172eec5908c5718ba46947ee4a89a19a348c54e8b69177644346cf8d49199a2f5c1e98d311b3216dc0fb8a3b1aa22e3c5d18b210d3232545a48a891e2e383c6a68d81221e0dd46d38c7716a22d4c5a7897b1dfe1bb40088ccb1ac23c2c738812513260ba464e90d5195e3f4c6c28e4e94772c845a48a891866369c63b8b5116d22d4c51d897b16263c043768a1319963c2c4c991cb1ead28ee5eb83d3219a348c6cc85b703ee3c5c6ce81ed219a348c54e8d81221e1e0451d8a390b6635044628e76999b2c845a48a89219a348c54e8bbb1b3216dc0fb8f171c1e360488780d517ae0f4c6988da718ee2d445a98ccd1fba31744028b131ba62f146a886ed0022332c5e78cd11d82399c50f8c2f062e2ccc5988c9d1aba3f4c78581851b3a08b44a181ed1d1933365b48bbb219a348c8868d9f153a36642db81f71a922f5c1e98d311626374c6a88ccd194a403c882912917464354200901ca01f32948668d23177644346cc8a2d151e403a666cbd707a634c48668d23153a2eec8868d9f1b3216dc0fb8b131ba635445b48b21169235246a68da718ee33345898dd316422d245448bbb219a348c8868da718ee002c6d18df31dae3c0486a897b1b4133368758a2d214e2a3c8074a899776292c7eb8ce89ba72c845a48da718ee374a80ed0cd1a462a746c0910f06ea215c1d78503175a2aac67c4da197ae0f4c8668d23153a2eec8868d9f1b3216dc0fb8f171b3a34c46a88b691a9235346c0910f10ae40746d04b8f9642317c5a4869911121314871510d9496443466f4b29a08a366469d8b2896432c845c78a4321ba2a2455d817f007e333442b84751c6a2abc80c4ccd953a36048878d23231938d654e8d81177605148878d23211d45f66d38af519b22bbc8be51d7895a3aaa7adc17f0aad3b5e6d38c7716d212fc76b8ed1094211b47965125a24a35728bec8f522f947066d38af519b22bbc271917d9fb62eda8c6d08f177538f66938a7f1a81331e8478bbaa34f0be48ae8b331ccd366e25f8c591b4e31dc5b488d30fc2366c8d34b8ba11e2eea87acfdd1775469e8d38f2c9d7f2d445a78ebf191a13fc87a4b8f971e2a745b48d9f1a9235345c5830b21aa40742628cc70d7a32b442b8c8d17ae0f4c71e8abb0aae2a2c69f8d990b6e07dc78b90d31b392e3e5c78b8b191a2c848c68bf7182630448be8cad028a215c54584c5198e406455d8aaf08e945f68be8577098a2f2a8bed10122fa32348e0517da2fa2a746c08b4b1b4e31dc5dd8505207e443c6ec8d231fc23d6c2628bcb23ae397c3738cc11c6a434455d88f70b8233342568e5d1026016c6558c7f19f545f61858bdaa31b2e2c8c68b21190e37f46918a8b22f946362628bca971f37f45c58d231a4e2e3c5438c0b098a45f65e58a9d1b0215dc8be910e9717440c5c58b21190246346914cdf9fae33a25c7cd9f153a2da46a48d4d214e2a3c6568857028a302c01f8e01171e371455c8aaf0f412e3e5478cad1366429c8028857195e2b9c5c74b8b96422e2c8808b4b19be369c63b8b5116ce2d3c5b18b1322e632fc0088d611f4a39c42598efa9717331c5c58abb151632b40a2901910ae37243a58aaf08e92e2e6cf8bcb22022e2c3a591c097172d2c66f8da718ee40fc8eb8b8b1c6e002c6f98b131789470654581452032215c55d8aaf08e937265eb83d31a6235440fb8dc8998f2f5c1e98d311c7a26dc6a881f70b6e366401f8d3e99bf337c5904ccd882e3332892cc61224a38d266fccdf06362f5c1e98d31198e367c8e08d5103ee00fc6e4c5b71b3232b40a28e3d1c0641fe53f8519203147068818d411b3e32b40a28a7f2381331e66f831b1796331c54e8d81221e348c8814e9da0fe3a728decdc923793cbe83f8f2ea27b38cc89e50bb970642aa868d07f21a143ee6e490fa974b41fc33d8ba521763f3a5d3d07f174d40fe81f90669ebb415c7ae4b27a0fe2c9a790d07f1e413e1e83f8f869faf37247eb4d279c66349a791d07f1e453cae83f8f2a9e5b41fc7964f57a0fe3d5a792d07f1e493f6e82b8fda9e9f41fc7a74d6ba0fe35aa7eed0571fb934f67198d3c9a8338cc6a04d819b02419a69dd07f1a752f5e83f8bd6998f2a2c2bb81452032215c5578dea97a33f2c5dd50cd9f962eea708cc0b150e4022807cabb201d475e65291d7158e2ae47088857219938468338e11151615dc54e8d81194a2d8c2828d89080618f45e88dd90a06331c70b8556a3af419c5458a9d1b0232948eb8ad72142419c54e8d81194a17346d788572199428686688570112141470a8cc71bb1475e833907f1b022da46d588d1198e386c31e85cd02f12d566098b5499bf337c0a28b2115162aa46088dc921f62eea66fd067153a36048878d23220546368338a9d1b02443c0a291011816))) (q (q (ReplayFast.packedGroup 6 0x440c8298d231a76383c78b81f70b6e36626feca391b3e37f45428abb17d62f6c5908b510dda290c5a48a3512f641a4449870b1ba6348c6904a4396a21f9451c8d9f1bfa2aec5f58bdb14864374548817f177630a45e589b717a2208483490a70e162d8c3894bd19472367c5e8910d148643745f58bdb16a205fc51f86671b022bd45a98b4f15de295c59e8b3f0fb6154466390d11a463504887871f1bba41d470c4a579472367c52a8bd1221a295c42b8fcd207e3cda52bca3917762d441b98a57148643740bf8a9107ba0d9455d8beb17b6369c63b8b691f4a155c3a48ca522020be48ae8ed1094211b47ab51019472367c6c08b211b4e31dc65290eb2202331c0808b291a452d8e7cd84749bfb35046fe4bbb948643740bf8b5106ca2aec6c08b211b4e31dc5dd8b63231a348c6a0910f10ae3f742df9101229243aa5a8ca3917d62f6c6cf8a431b022d445a98ccb1efa2d8c81789b71796234c72d90dd231a2a4451f817f1a463504887871f1cfa4194637910b20d140be8178a391efa2d8c6658beb17b6290c6c08b211866369c63b8af516d233645778bb71efa332c55d8a391b3e2f445f58bdb1b0244345dd8b5116a62a440bf918d1a46350488788571fba11d48ad8c9f0e162f2c83488d319152ede5db8b13061633845c984a122f628e46cf8b5116a61d2c4498bcb20d225ec73a517ba2f6215c88a8abb151e348423a8d4114722fac5ed8d9f193e1c2c86a9068a22b44045a6911521d6002c6648e071689396e51c8beb17b6367c4db8bcb11a62c846d38c771626396c34c8441198a45ca8bdd10f1a463482817ca6f205d2d8e5218b211b4e2eec5a48b4721ba44042df8fdc9efb332c7be8abb14722fac5ed8d9f148636045908b5116a62d8c53d8b4921ba05fc6638d231a82443c38f885722f628fc5908c5d14722fac5ed8d9f18f62d9c5a78aef193a26dc5e588d30fc226fc75f8d730882377c69588011b5945ee23a8c9f0e1645ec8344b6399963df451c8d9f17a22fac5ed8b631ffe295488688571f9a40fc79b4fff9f4a32744db8bcb11a63ffa7d2ca391b3e290c86e817f15222aec5f58bdb1b022d445a984750aae327c5718fa5194a28e45f58bdb1b3e36045908da718ee43ac5048da3179e3b5c6cd8c95040e0be45e590d112863a7c06a88130a0a40fc5278daa9f4b44046638d5f1a821c7c853917b9042322e0928c8aa22b2da4275840317252d8e5908c5d1b4e31dc5b38aef16c62c4c1858805222a45ec6f280111be6377c5e78cd11f4a168c4008a1f234e399c49a8e389fff2c8462e8ffe949f1b1c6ec4dd394722fac5ed830b1626367c6c0910f10ae11d407a89b7068a2f2c59484af1ba5396e6cf8b21193a26dc72d8bca94af367c5908c9d136e295c50f4bd1977629245e88ce91fae293c6914beb9b022fac5c58d23221e215c5908a391b3e47048808c57168e2d346d38a4321ba0ccc548917d21ea2aec89e8d411666367c5908c33193a26dc5e589bf21c6287c0b188f719a2477252bc9bf17952fae5f58d4114ad2fae5f58a391b3e36045908bbb221e035487d8d81221e28e48728d9f1796215c54289d11bd543ee87d8a4f234a3f748c3910d0a0626dc8a95187979613148c34beb9a46440a579c2c71d55439651c90e51642201462e8b131b02443c1ba8b491b3e369c63b8af515e613148b990e31ba6284c4448c951182444459490d1183e3b946079101230e3d3a872cb21100a31745a48d9f193a26dc8728bca9667274423a4ed7897e2c8462e8da718ee2da48ae8ed709422ccc1d088f71e5a2fac76a51a79642369c63b8b6716c6287c8d38e38a1f7369c5dd91bd21f546965dd91a51fb944de6079004a22726fc50f4a3996d235245908c331b4e31dc51c91031a46350488990ad226e43b45a68b47225243ac5d1800b0dce0d9466488cf22122c846d38c771472440c69190ad168e350488990ed16d2352489490eb1992233c6cc85b703ee3c5c6d1913717462a145eb83d31a6223dc5c2804b1e1e3b4479688b3095e36746a88893195944267068b13077e058c8848e5d1e1e12845c950a7947e41948344e07919e012c78750d596a22d4c86a4cad995a26dc55d885713a211d286ac8b3191543b687690d4947328e47038b691a9235348538a8f157632b442b8bd707a6369c5dd817f09c616fc66380f50aae348c6a083d1193a3f748898d99226e32bc86a85b7174637140fb8a7505f23b2c8928f169c0f2da46a48d4d214e2a3c55d8cad10ae0a5c7038bd707a634c474089d101ea31cc3d081db14061d2c64e91d5195a26cc5b48d4916422f5c1e98d31170e37148778f3f17ee300460d900517460e7c62f8cc71a46444c6cc8bd521aa16dc0868a7503ee3ae478b8d511f7236746ae84af119e43328eaccaf23aa2b1c5fb8bf5181a303c6598cc715822e8c6328d232226366486a85b714ea37440fb90dd1e2e35448958f5c9473350466350cd9166430a614cb21137e30a2886cfdb221a43740bf8fdb221a43748668d2315222a746c0910f0e3e28e451b8e7ca21b2eec8668d23221a333451d830b21aa1af46d04a3b898a33365908b49219a348c54e8bbb221a367c6cc85b703ee2da46a48d4d1b02443c5eb83d31a62333451d8d510d322e3c5d18a89195e371460d8f01219a348c54e8bbb221a367c5b48d491a9a) (ReplayFast.packedGroup 6 0x3184632913f07a634c45d58a511a920e042968d15170240246768d3b0d922efc6a890b29a4345bc5398f171a7634846418c6118ca44fc1e98a51175635240d6894320d235745c08dd29a43354433989bf1d6e1bcc6bb8a1f167e33b48644dd3826233b2823cbd7208d41ae5eb906a9d872f5c7614ff797ae3fda8f0cbd723c147b65eb91eca3532f5c8d450c197ae4302647cbd71636323a7c7cbd71f1d34466888dc29f9f3f3c6e14d3597ae34d2794cbd71e5137365eb8dcc9eab2f5c7aa4fb797ae3eda78fcbd71e3d41a668a8dc2984f2f5c6134e4d97ae39327a6cbd71e9935fe5eb8d7e9c0b2f5c7025009a27e0f4c3398131173d3d1e5eb8a9d16be0f4455d913f07a634c46528e0f0f42170c7d08e2d1d86345c8414b51953a2d7c6c0850516a237647a380891c2a40227a3cdc317ae31945d58a9d16be0f4455d913f07a634c45288d491b02141423a87a1191a17940bf874b194a357c7e7846d16421b9c38c8d891e8e3b442578d511c0a316c7184a439a2e420a5a8c3d1157617a43d080891c2a4022590cb852051335654e8cd51b012f6e36490c89b832a746c08d5f181e1a448028dc10f412fae7cd805a9b6f2e143108db6a303135c8c04df9895e37e253fcc1114fe4022881cc352205383e54e8d810c7a17346d74da99706319c6d44d3b94a22eac4f790c8a2071b9c67b8dab962a2c647a94f6f9ede302454e903f006e10d475e8bf1183639146d54dfd97ae337489f83d31a6234d42db8d991a463e8487b8ac499372e0c5d78c9a9bdb2f5c89f83d31a6234d42db8d991a46421a66ecbd7227e0f4c6988d350b6e36646918473158936265eb913f07a634c469a85b71b32348c8f74db380524322728c57b22cd33c615790f6996b2f5c65a8cf123c23942675c9d119f12bde5898ceb15ed384681a8e10a27f29445d5903f1d393fee3ee881b1ff529ce69f8d1295c33f845de513b94922b127a3c19d0952420c68b8ad5215a348c8588f9f1a6235bc1e94f37953a36027cfcbd71d852b5e6528b87171217bc36490c9153a3534657850d20de2f5c6328b89170a11b47db901ea0df41bc6e14cb199622a6c5d351efa11e2bc2692cd25211d45be5eb8d7f22de47ba864d0c91b852b365668ad71b5e3602562cfcb1772355c59ccb1f163a394284fc4a9213d2b1e5668ac7171232ca8efcfcb23be427a81ac1451c2a1fac54e8d81206a2ce45478d5f2016121c5624b399672327470a8145206a2a746c08089151e357c55d832b0f412ce66e18bd7028a14145d58a9d1b022ce481f8a511d3a0f4c6988d350b6e366481a8ad71b5e3e7c79b8d491e8e3f3c89d8dd9181e45d470a87eb158a297454790049e8f0abc562513ba27631945c2824508da39742998eb705f23d647018fde9f3f051454e8d811abe2b145eb8dc3150240d40828e150fd6402c7168c0d17fe05145d58a9d1b022b5c6d7850514723764632903f14a23a741e98d311a6a16dc6cc8b391a9202244688f6d1f3e0abc52f8a5b08e63f3c12283d11e8e32845708c9d0f4229cc55981e295c3348c7f08eb90de635dc7e48ce91b3e3e0c5784fc99a463f845de5035958a2f5c6e190351c2a1fac0a28bab153a40fc4688dab1f922b748578ae1167244fc5288e9d07a634c469a85b71b3236cc5408d811b12348c7f08d490112223487b8cdd08e63f3c5de8bd7057a34d42db82f91e8232744e887a09e833d045788d131b32345c69f8cfd1f0604346bb86f31bd93d066cc8d23211d3f2681a8a81028a2a7481f88d11b56360470a87eb1f922b144468a471abe2ae47a04a4797ee2b648024db3a06a2a040a28a9d207e23446c08e150fd614148ba8dd9181e36cc8028a5d158b2f5c0a28bab207e294474e83d31a6234d42db8d991a46409c468906d1ef140d65eb8145175640fc5288e9d07a634c469a85b71b32380c841513b98c2317c7ac8d3f1fbd44fe79b81451c2a1fac6068a9d227e360279bcbd7028a409c5d5903f14a23a741e98d311f9221e479b9047144d2ce60a28b39204f2f5c5d5903f14a23a741e98d31208e392a59cc14514a22ce454e903f18162a1c70a87eb1f9223448138a271e6e223489d9004a3bf2c7c58e91dea04f2f5c0a28bab207e294474e83d31a6234d42db8d991a463f2a528ca9d1b022e245c68dae96732f5c0a28bab207e3a741e98d311a6a16dc6cc8e031a2541b67e58a26a19335248644b5f970e36246c04c8995262a642734ccf95962b3c8794f499e92333c64487daa08b2e8c8228e9c96cb370c5b28b5f1a2a2e9c6588d4899bf293466f4e279902389a564cac9159641b2821cc35208538a65428e28987f1cac59c8c3ea06f2a0481b4f8398ba2d247c151679c8e459a8d0ca51234129be5379026948b291481a502b958a40aa5f6cb1917d932265be8b1119112b0e54b8ac3148d2f765618a9717b935266a485c6966b2d2c59a5177969645da8b9cb1322e5335e13a8cd69f6b2a147da5079950a41e2718cb4b1c612d763488b5ca3e32a448f850978b7e425a8b8ca8522e12ed66088aa8a0e32ae483850af950242ba875cb4721d546265a39188a09732048254ab1968e2ac283ece4b20f942ae54e8d6b2156171c5b08bb49b3f344c6cc8d3e9fd32ae47f44dc397ae370a51ccc0f031238b26d8c43b1b612f5e54e8bd707a634c451c8d9f1bfa)) (q (ReplayFast.packedGroup 6 0xf4c6988d350b6e36646918fe11922276489d91671502360451f817f19ba15ec7438abb17e53a1e3898e86a2eb44fc1e98a9d1b0214146008c6918ca3574655843b1ed132f689f83d31a6247fc6a88d7f19ce345c84151ff98be3ce42578dc31d6d3f2689f83d31a6234d42db8d9914e5401655d8a8113a21e8260bca81153a36044b18abb1abe305c64e89d10f41305e25e8a9d1b02357c4b18ceb1502305c72a888d21ee11cc8028c77181644fc1e98d311a6a16dc6cc8d231f9247fc6cf91ef169226fc7c18cbd22e547fe89f83d31a6235448354fc9a27e0f4c6988d350b6e36647e44c17897a2eac54e8d811abe258c6758e81182e44fc1e98d311a6a16dc6cc8d2314a235247e58d0b158a345c6738d7f1e2e35446ce91ff12c633ac89f83d31a622a746858d1719ce35fc6a88d350b6e36646918ac51b02357c7408f171b3a305c0ae867322e947fe84e8e8321be3f3c2df84af15e245d48ff89d89e732a746c082bd048a36ba51cc2f914a22eac75b8c67219145d65288bab1a8a432260bca9d227e0f4c6988d350b6e3664691906d0b0e275c25e8a81182e3604813903f0a0a37648ba9009181e28e4857900d111a2d7c8ef8a531e723cd46558be91482291455f8c1b1e8629e45fe866d0ae22f840ed8e7d1c3d402654e8d810a0a37648ba913699d72a746c0874b136e357c6754fc78d8e3f1a778cef116ba1d2c46a8fcd1b213bc63a585e9075e0bc46c880890b863f147128ef113b229042968fa29de31d2c6c880891c2a409c31a8963065629445d58d490c763f3c55d8acd075e44fc1e98d311a6a16dc6cc8d23207e44ec65a8f171de229cc8048a43151e37042438f789de30ebc5458c13202d2d065428b40948744fc1e98d311d86290a713cc6d10e640a268ad13f07a634c469a85b71b32348c68a4b5197562a745af8c63227e0f4c6988d350b6e36645288d491b02141455d83d116a2389c7a38dd90bd21e8431a89630112170c7e28e7b1f9e3bc45e08a9d16be14146c08f471bb239ec55d83d10bd21e8431a913f07a634c469a85b71b32348c813903f20da3de44bc82f11f7d2f065ae8bc11a7e2efc7ef8ce71d8632e46bf8cd51e2e354423d8c25144e35748348af1170a2c4c3188c6d186a2d2c7c8902097832aec54e8b5f07a217a43d085c30c6a44fc1e98d3117d62f0455d8a9d16be0f442f487a10b863e744b1913f07a634c48048d511afe478465a8d0f19aa2bac57681811f0e27645208cd5227e0f4c11d91eb15e235740bf8e8f18da21cc63b90eb16421b9a7c3cab106e635dc00590eb0fba3e1a5e0cec31a2e2f02804ccd5175644fc1e98d311a6a16dc6cc8d2314a23524200847b1aba31b44398c2520d22e0481486e721d634564979086984b30740d6902c944f289c6124beb9e2e35b46bf916f23c232d47028d0f144630940c08cd518ae2bc4718823b001635dc5584ef195760f442f487a101123f147b786349f7f321c54e8b5f0bd22aec3d080891f8a3f0c7df8fcd175a3af47128f45183e0fcc5328a5f1e0e3bc273dcabb153a2d7c1e885051b023d1c6ec85e90f4218d489f83d31a6234d42db8d991a46409c81f906d1ef225e431682f11cf53d1e54e8b5f1576389c89f83d31a623d1c7078ec31a2e420a7a3cb51153a2d7c55d8e271a423d1c632913f07a634c469a85b71b32348c7f08c91204e2fac5a88a9d16be2aec7138d211e8e31945ed8d1520120f4455d8a511756352454e9027207e32542578af31f9e3c5c2f28fb522aa35fc8b7863522da288c5178de91ef140265eb8eb69a2b2f6c6328abb17562a745af8a511a92345462f8bd71d6e12bc5798fcf1e2e17947da8d7f22de258c8b68a4117c23d9a68acbdb18ca2a745af913f07a634c45df8ce71d8635fc62d8f171a2a2e04579862119d934565d58a5121912fae7998d3b1f1e3adc75c8c950f5a475c4ec916f22763c5c6a891671ca61d2c26a8e2917d63a8a7cdd027207e03cc7bc51d798ca34ec7c78eb7192a41ac54e8b5f157644fc1e98d311aa21d2c2968e2901123f0474f4f8f9a762a745af913f07a634c47c791d71f3632d42968d509f372aec54e8b5f227e0f4c6988a4123ae32d46a88ded0e962f847cd4f8f800e368c3798fad1aee2aec5d5913f07a634c469a85b71b32348c5288d4913b245bc5708f8f1782354468b874b1d8638a45a390eb01123fb463b8fbf1f8230ac7058e311f9d475e3798d771a7644fc1e98d3115f62d1c7618d171a253cce89f83d31a6234d42db8d9914e53e6e7148f9b1e65348689f83d31a62316c62f8ec3177d2f5e5ed8bab14a214cc6d490c89b8714cc5ed8a51175636a48644af3957644fc1e98a511756352464a84af0b261aa47e78d5d1ca614342f28fb5095a03ac7e68af297b729445d58bda9e8f2d447a38d3b1b853d1e5a88f4717ae318463286731d6e14cc6db8bab14a243225ebcbd715762eac54e8b5f227e0f4c6988a511a92339c6bf8f171aa21d2c71489631f9a0b1c6908c9505f2014c0988fcf1ca6357428680eb23ad2f5e68b90829b8744fc1e98d311a6a16dc6cc8a72984b3e74813903f23b63de2690cd2118c2319489f83d314a22eac6a48eb70a662e14590831f0c6233b46ae9069184a40b2713c1051c4d34866308c65175644fc1e98d311a6a16dc6cc8a51190634846e18bd71906) (ReplayFast.packedGroup 6 0x2a145a88bff18ca33ac89f83d31a6234d42db8d991a4634ec51c8eb723ae1c1c8b78ae11e2e44b46ae4b3f990e2b345428b5117fe33ac59f8c7520e63e3c7994d0f99d6290a7b1cbbf159a2a145a88bff18ca33ac89f83d31a6228e475b84af1aa23ccc8eb916e97af44fc1e98d3120d62f5c6a84c0597fe329489f83d31a622eac5288c0518223d8c6a88d7f22de32d47028d0f22da345434a82f921922e0476a817308da397276aca4117ea2ffc89f83d31daa30bc5cf8f669ec731946528ad7095e3adc5218b3f800e368c2998d151c6e472659f91c895bb2b7481f8bab153a2b4c5288d491dee3f3c6758a9b20d23d8c01f8ceb14a22eac6a48ef71f9e2a746c0903f15a62b7454d90691ec614143638dd918ce329489f83d31a622e0c57b8d51095e2f6c3108fcd19d92bde5288bab1a922a6c8348b83186a274477b8fcf150a2aec6758cb51c0a47845a6907f1c2a022423a8c8d02fe2bc45a5819d15ed3f3662d8a429ec7141454e8d810d8e37646528d21177e3d8c6418c67227e0f4c6988b831a9633b400684af1f993d8e2828a9d1b021b1c6ec8bbf194a3d8c7b2913f07a634c469a85b71b32348c6a58ac917ca2f8c8b78ae114e6354417c89bf1b253f366a8916e9b27234c6c951ff977e44fc1e98d311a6a16dc6cc8a4122de29cc8ff8d509a9742546b64bbfa27e0f4c6988bbea12b12bc38390949adb319c6b68d4a95bb14145d58a9d1b0240fc56986c71bb22b746528a511a923bdc7e78f611ebe3d945428abb19d6409c3a589b71f9a06b48b24fcda0d227446f580891c2a3f047e68a8513a237ac0448e15136e1d2c77b8abb1b6214645354db19f822ffc2828bab153a36046ec8a511a923f3c7b08f5f1eca44fc1e98d311a6a16dc6cc8a9b20d2319c5c190051b62409c2738d5b0b663a2a7e6cc171a4240145c18e8509ce356c2d98e8a9d3702b474d4e8598ce44fc1e98d311a6a16dc6cc8db1990614b46d88a731a7633b2802d06d227e0f4c6988d350b6e36646918fe11922409c81f8a41147e3dac8b39005034e0b8c3fe83a31d093bde54e903f1dee14341cb8ad29def17945428abb20da2a746c09027207e141477b866d19562b4c7b58fb507a225e431685c31f9a334c7a282c718da26dc5a88ab31de233ac2fc91831df131b654285e51dee40fc54e866d15a6409c8368f6b07a22aec7da862d1f9a25e47a282c70a0a36046558c6d01e63acc73d902720da40fc7b580f30bca2a743368ad315763ed431a808b0b8644fc1e98d311a6a16dc6cc8d231fc232445fa868f22a20b8c8b387a31f4539ee5528e7a98db2a142f2902720da40fc77b8f6b15762a743368ad31f6a0f443168fcd12f23d1465082c70a0a360465584ad19d644fc1e98d311a6a16dc6cc8d231fc241ac78b8d511aba31b45218bbd18b223047708b5117f6141454e8d811dee19b4655903f15a6179455d8fb5095a44fc1e98d5d19d6290c0448fc50eb63a4c7078ce49d272d746ec4bfb9d6625fc6ec8e0f19c929ae4db8a8520312ace07989671d653b8654e8d810a0a32743488dd917ae3b8277bd03f20da409c7b585e5157640fc54e8ef715a63ed47e682c70c6a3db41e88a8512f218b47a28ab314d53bde77b85e515762a147b489d101ea3f3416386351eda170c5fd906d227e0f4c6988d350b6e36646918fe11922409c7498fc3148214b47d14fc3a2ce0e8c5354e938bca2aec5428f6913a203d47e682c71d2602247e186351eee3db454e903f22aa3d8c6118bdd18362fec5fb906d14d62acc55a8e911f36296452f8d389def40fc83690271ed52efe5ed8d3b1aa22efc6bf8ce69a7334e477b4e919d263a442358a651e0e3bda535ca5b1d2229ac534834094b7296c52e8340982f14647004d6d97062cec7f28d5d0c4235b2749ce9314be3aaa870cb4b1c6d2e5675b8b951dc133ae54e8d81150233ac8708c1706063f344e88c72982f2a746c08ceb21c2305c8369027207e33c47b54ceb94a22eac6a48fcf153a36046af8ceaa00b44fc1e98d311a6a16dc6cc8a73200a37b26d8d16f1e2e44fc1e98d311a6a16dc6cc8d23192a0be43838ae11aba2f8c6d8506da27e0f4c6988d350b6e3664691906c95873d8c7b28da50a122b0c78a4ceb982e2a0489f83d31a6234d42db8d991a46409c81f8ceb0b863e848048a81206a44fc1e98d311a6a16dc6cc8cdd1d0e29ca804d009111a41b47b54cdd99d6170c66e89d914463e8460b9027207e3dac5768aeb1a76317c79c8a551caa37f451c8b27000d37f689f83d31a6234d42db8d991a46421a66ecceb0b862aec60b8cdd1bfa290465a8f171a7644fc1e98d3122ea354429690051bda2f847d14cdd996a3c5c69d8c5f1e722aec60b8a81153a44fc1e98d311a6a16dc6cc8d231b02141466e91751aa226dc6c4913f07a634c460b8abb19ba33ac2e18fa1150234d42db8d991a46291c54e8d8115aa36bc65a8f17227e0f4c6988d350b6e3664691913b1a7631ec79c90af182e3f84813903f08763dac6ae8e550e0e3d045de4a479ed2291c44691de9b1332ac7a38c0d1b122b82802cd3b18be3ce46c4ca390de635dc7c18d8899d72eac54e8d8119d644fc1e98d3114a235242829005193a00fc3488dd9153641a46338fc923fe35446bf8ce71a2e420a8bad17523fd3a1e605803f202d33768138a9d227e)))) (q (q (ReplayFast.packedGroup 6 0x2a745b08e9d174644cc6aa8d3107a6325479b8bc716c235ac85e8be29c53398c6934cbd953632c25f1ca9b227e0dd487e8a9d15aa3cdc5e38e9d1ade2e8c5ae8cae978f2f1c5f28be3217d3d1e54e913f1d3a42ac8998ba294a32c445868d0c9bb331ac2369028a1e72a6c6584e6993b22c7c58e8e68a2bf2a2c2bb8857028a457a567c245057a43f25d3c5030a1a33e287eccb11e6e2d8454e8ccf1d3a42ac87e8d4c99632a746588ba71b0243245658acf17122e348794b5f8d9232c454e8d8121922e245c68a9b199e2e9a603cef71366301a6bcc07719353bde54e8d810a0a2aec77b89631af22d7c6ec8bab153a35e45af83d11dee258c5428abb227e0f4c6988a511a9231947a38cbd1c521e842f2874b194a3f3c6758d5115ae12bc6e18eb699d729445d58d49153a35e45af8abb1dee258c65e8e290bca3f3c1e88a850f4232943a5817f191a3d1c0a08ceb22da29fc7b14dd99bb21a445a04cbd9af23d1c6328bab153a2d7c77b89d7150a33ac5288d49193a00fc4db8cbd194a14341c88fcf23fe2f5c6978d7f196a38148f091ab168e2bec6bb800b1c6243ac5788c771d1d32f64db803f193a35e47a38c6517562a745af83d11dee258c5428a511a9231cc7e78bd71a5e35fc65e91aa97af26dc5eb4d799dee258c5428bab153a29446a48d810a0a32ac6bc86c70d222b726bccdd91af241ac89f83d31a6232ec6a88bdb095e3ce45d58ef702822a146758a5114862f6c5288bab007e34848648c671a5e36a42994a4394862eac5ed8a510a6636a48644a43a192319c75b8bff182e34826bccfcf0bca27446fb4cbb9dee258c5428abb0e9626dc4e88474a2db35fc65a8e0523c245b45788b4b1c6232ec6bc4add9dee258c5428abb13a21e8277bcabb17562a745288d491b02141477b8fcf15ba290c81f8c9d007e26dc3488dd9228633548b751439956450c5d58a51212a432281fcadd150a2aec54e903f1ec22b4c1e887a10112385483f8fc10a0a2eac54e8d811ec240fc5698e9b1bb229446a48ef71f9e290c66a8f62a28710ec8a14f6397ae3d8a7e0cadd15762a1481f8bab153a3d8456983d10f4202247e08e150a0a36046558e9b1bb229446a48ef71f9e290c66a8b3f190e41fc7994f61948614145d58a9d1b023a6c6ec8c5b14a2352477b8fcf19aa2b747b08f5f1eca2a1455d90271ed22fdc6118adf184241a44e887a1011238547e08c17212a1d2c8028b831d0a139c6ad85b31d153da656e8abb1ed22d443d1902c96a32aec56e8f6916a2409c836903f1ed62eac5288d4920d2076c6a587a314a22eac6a48ef71f9e141454e8d811d3637640448e1514d640144e885c31f3a18d47b68a4318b62a1452d80891f822ad47454a5b94b62e0c69d8c9694b7335489f83d31a6234d42db8d991a4638c452d90cf23dd352e2828bab153a360474d8dd914a235248348abb15ba3da421d8a4318b63bdc7e78cd5227e0f4c6988d4b17b62efc6a88af6a12b316c66a913f07a642545df8d6c9a77002c6bb8c6718b62d3469d8b4715f6440a64bd13f07a634c469a85b71b3d29ae28c8a6a96a32b745428abb13a21e8274dcadd157641e45288bab1a923bdc7e78a4319aa2d3456e8a85157633ac89f83d3153a36042828e9b14a22eac6a48ef71f9e290c5428ceb153a44fc1e98d311a6a16dc6cc8d810a0a2d4464b86351eda2a148368a9d227e0f4c6988d350b6e36646918fe119223604813903f15aa10ec6d78f6b180a30640448fc514a22eac6a48ef71f9e290c66a8add150a33ac89f83d317fe30546048d151eea32545d68fdf168e43ac0058beb1aba092405d8e529fbf44fc1e98d311a6a16dc6cc8d3f23563f7c6bf8f8d1eb1306660c8be914e2459c1d182e313a227aa60ccadd180a2a746c08ad51b5e10ec60d8c19192e02247e2863514863bdc7728f6f192a41b40448a51175635247e7913f07a634c469a85b720562ff454d8be720d2344c6738cfd1afe242c6278f171aba371c6cf4d139a2e344a5a8ccab16a22fdc5ff8c151826302468a8a73192e335455d913f07a629445d58d49168e43ac00586e717d632648148e2718d6357483482a520593a6e74d8cab16a22fdc5ff8bf5182a302476e8d15168e43ac00586e717d632647138d5d1586283c006906913b23d4a76ed13f07a634c469a85b71b32304c5394f5398d6440a74dcc1b1ed132665288bab170243227baca4314a22eac6a48ef71f9e345489f83d31a6234d42db8d9f0c6a3dd45288bab1a923bdc7e78a4319aa2a14675913f07a62d1c875800b1992233c76c8ed1193222cc0fe8c8d13a22fac7298d9d062a3a6a5f5c5c30c6a294478b8beb23da32d26e3cbaf186a2d345a38dc700161b9c6bb8cc11ea63b7458c8b7116e62bec67b4c05811238547314a4399d6290a566c1811fdd34be79c913f07a634c464e89b71a5e3ada7a3ca8519d62ffc690803f1e8d2b765288bab1a923bdc7e78a9d1b0214146528add159a17a46ec8c05193a00fc4db916e980b14145d58a9d1b022b742f48dd915c62b346528a511a923bdc7e78a85157630143a58475011238547e08d0f167e321c8c18f32980b2b745668a8516a214145d58a9d1b0217a46ec8ca514a2352477b8fcf19d630145eb8f62a2df33ac6908c65227e0f4c6988bd71d6e12bc84a8d5123d645ba643c74b190e) (q (ReplayFast.packedGroup 6 0x2f8484e4ef394de3bca680c0291a022bec17e8c431b7935866688d611a03137c6804ae39622155c5718474a2ef1b246d44f179e2e41aa61fcb4b0e562c4c2448c3f22ee3bf459a881b0dda472c5bc8b9295632d2c5898c330476315c558882716023bf43768a1320862dfc6e64d49995639b46a451778e5645da5f6cbed1a622e841e98d6b152a2a648ca515d974645745d18ad51bd643fa8aecd971712352282ccb1120421a44548817f195227445578dfb1a7a4162680cd01161239c2681ccff175a3af464a8c011a053d365b08f4ca393380c68550d7a15a380c6854ce9962235ba6f5cb8d1a91327e77b8a9102fe33ca739cc670d9239ca736cd811a99418e58890629b0336046574c8996e232227facd991c064162861cc65048a3ada85fd021207a42fc65390911a4d33fe1ba913e9623215c89f4d29929e44fa7f3c617227d313614b913e97db1e0489f4b7188aa44fa6bdc0d5227d3eae4d9913e9c7f1a2489f5021828a44fa769c221227d3bde38f913fa27e0f4c6988d350b6e366477b8e0321052c5658a8b171da5351e8758b2d1ff92eae6a48cf910ae2eaa7a6ca9b19612c365a48c5f1112338c7f68b0d1e9a1bd2543cc0b150e2aa28b4c69922e52f965f28a3d22d1438662c90e09eb72a4455d8f5aa04705fc8f74b0b96162c3477e4cab97122e346578caa9bb33f3c6888b611a913ee618f8b20953b34d42db4d81970e32ca5e3cbc71b01333e6678d80a1ff43fc6c04a75953a29d2888d1111b01441654e9104a2532a748944cb3953a32ca6cbcd971b0132ae6558d809a9b2a746a64e1b9c3636025d1ca9d1745407e6328b8508da407a6a9cc951da13fee7fd84a10fba354a6c0ca9d1b013b1e68484411d8d34ce03b8dbc9b2331840988eb69e4f3ff45968e36a1c309d48704b6d96da440a66bc4c519ad379651f825b1bb92ac66198b4b169a2ac46f286f519a223dc5378f269cab3bdc4d98e549adf35ac6b790bd1b2232ba616cd171dee05146cc8c2c959731540868eb8963f2c7c58e8c26961f2c3c5858f5097c734c41e98be315362b2c79b8d3318b62b3c6588c67169a2e0c7dc8d3107a62a6c6588b8317c62b2c79b8d330fba24bc62d8acf18ce2d3461a913f10ae376423687190a66407c8118d47204238fc75b8fab1af60b4c64e8b7117da313458a8fe71e4a34a45888b0b19fe097c3ed8abb14f6430a7dcd0fd03fa225471f86f3036a3ee481988cf216e3f9464e86c91fea2aec0ce8d3107a644fc42b8a7b089239b464f8deb08ea39340bf85b715e2435c6744ff5a35a0efc0b18f109a67316c5678cb118ce34cc7fa8d33159e1b9c66491c9119e43f40fe915c9feb3fd489790fd23921fa438c853322ba38fc2c082d31ff144be0fe8895225e4572699cc5b159e32c46338e370dce28246998e3f1d6e22545b68dd921f93cde54d8cb116c22a748228f36959734c41e98a9b19622f8c565902921fa07f42018ed91a620f4c54d90291596328c6588b6117c63cdc2a88d551e9624bc3ee8b811e8d3d2e2a88a9b196243f420181fd19462d8489f814522ba12fc38c82171b463d2c6ac90eb191e3d1c5268e2921622b140fa8ecc9db33b643ee892f1a620f4c54d8cb1170618844698d950b4612fc38c8fab198240546aa8baf16362c9c5888b0b0fb53b6676c84bf0e320f746d190eb1706188446990f908063fec40d90c11f122cf43a28f48a1f32aec348913f028a38a442b9083216242ac8988fe90d8e076c87c8d3ca02b328c54d8cb116c23cdc7a38b81994629345e38fd705762ef2814cacb17c640a469883d3159616041dc8ba109d62a6c6588b8118d62e1c89f885708da376431088d3203e144c38c8fe5202a3274014819d11261ab455d8475152238f48f7502988da13ac69883d3153632c45c08c6b20521c644698f1095972b2c54d8be31a620f4c89f81451c4e355482884eb1a620f4c54d8cb1170231ac7138ca3169a30d45508be308da376480f902320421c6439d8fc71f222c2c4e181631fca36547688b2f125e2c9c6188b19189a315c7825051a1fa42ac0fe840320a231644978ceb168e457425f8da31b9642c4714ce291a8141466518f37178e11ec15d8e4d20a24272899caeb15da3c827e3c4eb1a620f4c54d8cb11702376439d871918d611b480f8ca315422f8c89f885714f62d1c782869115763f9485b83b917421ab444984749c4f328c69883d3153632c461a8aa117c62ebc7138acb17c634c41e98b8703fa42ac3488403194634c41e98a9b19622a8489f88570aa23f1c53d8b47157644cc2d190c31e213f1e54d8cb100ee2e0c2018baf169a3f1c3738cc91982233c58d915d19ee1f745758f4e9c4f43f45c084eb10e64084713901f20461cec6bd80771676417c58d8c4119fe2d1c7824cff9b462d347c88e3716161f7459350c3a18632345d086ad08e944ce7d98f0516753f1e201913f10ae3fec8588d231b3216dc7268d41150a27446f54acb969a34c41e98a9b196230d45b08a9d17c644fc1ba885715962b5460d8e9d21fa44a40fe8fc7226644fa7e3cd55175e2ae436391310d22076c03b8cf90aae3f1c64f8aab14f62e8475e882121862ffc2d184bf19fe350c6d18a511ff62c9a58dcb1b162a3b7a675c92f1cbe3324467915c97c734c41e98f37227e3254193880f049235545e38a9b1962) (ReplayFast.packedGroup 6 0x418c7014ea19fc22ef2525ca4b23bd3a8e3fe8ea308c63a8256cc1e515722c025b7ca0317253fee5a69033235a058c1df8ffa96ef3fb45bb8ff09e4b2bac5768f2496db2dbc5b64eff9fc23bfc6914b15962a3c926b3c8f70d3a3b1a764c9bf2226359c7644ec79d8e3fb260ecb7f1f6d345e68b90829dff2a746cc4b3da2ba365c2758fce9e5b14347964fb595563af26fbc5e5150a27446fb8abb0bca3ed26fbcdf71a913c0e7818b3d1dfd313e6278af09bc730746f14ca9950a27446544d01970618846804ea78bca444474bcabb1b993a767a68e9c9d333a645c38e969813302421a8037175a3a9c56c8bf11c7e35227dccfb91b7933fe5d68cff0d8e3522894d129144628848d48d6b136e2aec3a5911f0a5a41f45488cf5162244fc8f88ae314a63a2c74f8d490e0620dc3e786c71de941f683e8af1210e423a894d1a91ad641f4841908722521d2c55d89b70016368c61391ef152228fc5888de51bba39f45718d99146228cc6a485b720323a2c6c686c71a6a34f4641894319623cdc6aa89ef193544a68f791a922521d2c8418a9120c6410c8af8c7721d634f2843d0631a8146a670e903d20c6350280bd03d202e349a667c4eb0806333a821ca3f208541f683e91a9152a2a4c843907d23523f2c6918d990b6e34d45498a97152a2e546538be3174e3162843cba5210e3ab40058b9513b22c7c66f5087a10e3cda8d4cd6b1e9a26dc3a58b9523522ffc62d8f371ade306c3638bab1d7946a68d4800b13b244a45a58e37025642ec02f8e471e412eae5558baaa353276485d8c26a0fb2e544ec907d21762a5454b8a9323522f8c5d389d920fa42ec5a58c71136e2d3462d8c59174a3b4c8ab91ca9da738dc63b8ed320953cb61cb8d48a10f140c8434ead974e316c5498a95169631c471b8e3118ee412c5d289670a063ab25d3c63d0b9a333a5f1cd310e963cdc3fe9087174a2f8c69b801f0176324a843c63b22223aaa8abcb83187d316662d89d916962d3471891cb170630fa85dd0bb2252316462d915718b2316c89490bb169626dc5a68d8d196230fc8318e371c6243846a08c77174a3b4c8435157a15631948ab8d6b1a9226dc1958ba6a2af2e9423691571c6131663a589b71e6e35bc3fe91310f463a2a894cf4d1d3a1d2c8949105174a3cdc5748d6e972b2e5470e90bb1e9a3a745a58b4d18b23cb451e8e1d21762d2c5a68ce921e6438461a800b1626383251ecf37220a438461f91ca972b447c84390631a8136366108d8c987f319c8814f2d84ea3d3470e8e9d15d62bb47968ce921c21b9c61f8f4e9e5b2bb457582751e6e441487086e7187e3d3a674cf4d1d3a44a45d285e515d233a2861cd770de634247a690c31e5a2e5463391ca989f313c5d289d9147a2a0c3608d0b1a2e339c77b8e430f5e14341cb8d491ad630b46ed90ad1d86348c5f6909d1576322470e83811c9a32c4339815d1a8930b65d28a830d8230b464e9136985b2e9472183970a1a35246b58a97152a276454186c11dee1ebc6168ca5147a313c55d8c8919060e040069043196231dc41b8c67170627448b88fe519da2e4c00586f3154a2a9c8758eb91926349c3d68d3718a6427289bc9d11951314e0988d5c9c872a0c5d289d118e53bde51e88f5208541c63369070989f2e9479b86c1222233e64e8869119f1378e1c08de2985b30b462b8c4f18b23bdc84e8bd51c86349a616cd0b215a28b4691909d18ba314c6164ef79a46316484e4cbd805232f27adc4df1c9a16dc6cc8d2304763f2c5784c2793b2017c7238c269bbb348c701908f23de41f451f817f1bb92f960f2882d1a912a1e85690af17a940868108a86a27f2f9489f4b1196223d6a654cb11195138a68108e289b173bdc6c54fab9f5644da6f2cef71bc9457e8af913e974f2c445d34c17a042305a5a0cb11168135be5888d6ea15f3eac8575131a26244fa83fd02120fd3b2e765913e9bc7378c89f507ba0f644fa639cb1118e52d568108b5499ff33fc5ae501196224042869cb1121a53fa65888fe89b1b363489f4ed39da635ec70551f19dee47c284bd097227d3a065888e80a06f3eac81b4e43a042390a8edcef723b5447677b911ca2e340848b85091a042424288fd11f227d3ed65888fb4a1ef3eac87b50cf9dee433a574cae9227d3a3e77b8e8ea24f34a48934bb5a0422ed286fcfab21bd3cc6798913ea0e341c489f4d759aea3c5a6aecd5d1e2d38b67d58e2c99b73eac66d4e63a042398a71fce3f1c8936766ce8f169aa335448355079962241e282dcb7120b54176694905c9e7f3cfc89f4ddd9dee3772679cef719e52aa68108aa89c4b33fc7124df7962237da6fdd0211bf538068108e009c3b2dc470e4c939fce324a80cd0212031405e8109016a01b3eac8064eed9dee3bb2803d021200d3b9667f8ee4975b33fc5d64ebd99fe3af26d2cc4d1b493ab66948eac9d5734a47554ea9989a3aa2732cc4d1cc93a9e67f8ea69d4735ec7514ea19af63a8274fcd7b1d3d39b658880f49b9b2c442ab50439dee3a3a745cd7b1d1533e65888cf896032c443d04b93962211d273ecef71cf933d677b8cf49d073eac3d78e82a3433f2c8d0500b96223eac1e88a85020a20b407a900b191a31dc76851cb953632c277ece3115e1310e5888a8507a220b43d04be1a27e27645208d090882270c738815d1e62))) (q (q (ReplayFast.packedGroup 6 0x38da5b2cd1721062d947c18b49210a339c5f88e3718be3fb434c8e4d0b6e376c6cc8d231c063a0c7504e37a106179471b4b65a106421437a8b651a2e42146738bf11e9a327465e8ff71ff92d962f28b6518be38da5b2d083210a179455d8b65210633e45a485e519a200446bb86f30dea29bc589908518663adc64a8c211a2e2d248428ce717e2449c82e8c771bb645a47264c219ad637dc70190ad1c96308485590bd18c63cba71bcabb16c93ff67268f370bca3a2c6ed4b659e6e44443488dcd1d162a148568e029d6f3adc63391caa10b30cc5a68b47210a1bd45378b6516263d445c191ca96cb421437a8b651dfa3ff46d491ca9ffb420c5a38c5716ca3bf48428ffd174a2fc472685b71b32348c7018c4f1bee35aa627d1a11f96313a7fed083220a35dc0058ffd1c6e2cb463b8bf1218639342db8d991a4a2ee46918e0315e2355c51f817f219d42165b28efd18ae2d1c8828b4d18663d348428feb1fda41c47938fd719be2e1c61f91ca970f3ff48408b871e563eb46158bad23953cae3798f2b17363ae463391ca9faf3f5c6b58ba51bee327a66fcb4d162638c4706800a9faf2e948828b4718ae2d9477e90851e4e327c7f68bf12342348c6cc85b71c9a444c34c8fd70bca2e927ebca85149a3f5c5de8cdf147e23d47474cdf99be2bc2793d0c10dce3c9a838cb83239530866109070993f420c5b28efd18ae2d1c7f6908517e2380c6a08d990b6e393434c91ef147e327c5624b87970e31946d587e90a663fe44dd8eb89b572c3c6d58f4e9dfb27bc8e54b6596ca2a7c8e54b659e6e315c5a39105169a30cc5b28cb117063bf400586e7141233246bb8faf1f62350c7068e57119e0ac41df816316261a4459090fd2206420c7a69105168e2aec62b8bf123da3c947268ffb0b6e2e946cc888720f2380a881d10319ee2c7c5b68e6b18762ebc58b8feb1bbe242c63e8ca117322e5c6868f110d222ba444390d321563aa46ba4f11974a3c447878c950bb233fc80a90531ad53bf65a38c57220a3ff471b8b2d1dfa2b543488abb181e35ac6b78d490bca05fc5a08ba51a8238c48f74efda20a315c5a38ffd1c6e2cb48828691181e42ac7f48ae90d8e35045d2908f16223bf2829cd5520a52c866358b20981f44148588cdf1a8232a42f2817f1dfa2e92861c4af218533ce8f7817f147e33cc5624e4ba106392c6a98ba5157638946588cf917e22e0c6078f3718ce317c5318fb5175a35ac6a88e4d1aaa16dc7658d99215635247018fb9203e11b4195882d1c5a1c647f2900b1cda2fdc5fa8c83192a076c6d24bad98ce2e0c31084af19d9303e55d8c0f175a1a440808fab160235ac55591a11d7a348c60f8d991aaa2a727dacc5f18ce33e45f891a11a4636642db8e4d095e3adc6d4853294c7317c6588e4b1aa62e9467c8a629aa72aec6a94e259c9632c467c8e251f6a38947258bad210632c45f880291c9a16dc55d8d99159e380a7dacf3713de317c55d8a63174a354e2f287af18e62a8c6e64bad981e32c467c8abb0d2204047458b01201a3b246468aab18ee2e945c18d33175a154438c8d529c4b392c6588bf11c4a32744f780291e6e35440808c0f1aaa2aec5808c1f1f6938964ec8a411c962aec7128e4b19622a4c6678cb11c962a4c4e88d1718be2aec5f890af18e639b45d2817f1406076c7ad8df91aa239346aa85b71d9633f47328acc999f333c8418cb117e237e472685b71b32380a712cf370d2204047458b0114062aac7128f309527317c4ec8a4117e21ebc0f2882d174a35246fc8d6b1aa239345498d550b6e00347328d9920b62bec691817f16923f2c5784df998ce37e2732cc67170633e437a90c31f7232548558a971cc92b3e08090789d9707947654e4ba1062a1454790ad1c0533e668b908319ce2fc467c91051c962b3c6588a7b151e2a4485c8ddb215a27bc62f8e4d1a4636a437a8ba6959f33e46528acf199d2e9e7f6869923dd441667c9105174e3a72725ca9f2395477e6738d169447292469a85b6949329246cc8d229493292451191de944328846cc8d22a08f411c7254a219442292a667cba51d922a8c6394cf9a1063cdc67c8d350b6e36646678e02a0232abc8084cf9a1063cdc3488ca519f235ac6748ff51e6d33a67d58ce9215a380a7d5cabb151e3eac7458b0103b62b9c8988d489feb329455d907899f333e45d28f371fea333e6528abb20f13fd65f88ff5199e234c7558a8f21ad3aae7558cbd0d2232945888abb1fb637345808a0310fa41ec6588aab170618847128e690c422e0c65e90d709be303c6814e69a342348c8568c0f1a061a647988af11cd2337a7face4d0b6e3fd2755d0830d22329455d90b916022abc6fd8d3c99f33cdc67c8a93194a2a542f28eab01221a447648a8b1a621b1469b8c951536434c65891c917413b2655d85e51b9933e679b8ca50bca33e28e4d083194a2fc455d85e51b9a29ec8e48d990b6e39346a08d3d0aea00a476490609d532a4c54b8c1f11063aa45fa8ee496732ce47eb4d33975e34ca5f8d08317e22ab489490ad136e2aec3a590b915c637340f28d491ad6387480b903d1816349a556d1cb0e962ab479b83af17e244a48568e8b95762a3c0808dcc955b2fc46cc85b71a6a44a462f89ef215a26dc55d874b151e2e4c6e68aad194a1ebc5d28a631aaa250c7454bf1a106) (ReplayFast.packedGroup 6 0x3e7c6528d991a46380c5808e03150a2aec588817f154639b2580d1ef1602327472891770d322c745864e51936e35427cfcf9f111239446a84f9f9f3e34c469a85b718b62d1c7938d25169a2c54750917715e236647f44f9f9ca23542580ca85157632944e88b009dff34c477f4d179a2e34c47cf4ec39a623b0c68b50a39446428a5f8cbf11ab934fe6988d34a10734fc8414d9d97e236726a8cd311aa1411e8238a2322cd33f667e8d169c07380c8414e519a6234d42db8d992106418c701511da106348c7018a831ddb476c5624fe99a463fa48418a23208e380c5418d23147e3f6c776911d1ca145de6198699162613146718fed0dea0dcc6848ef322ee2dfc7bd84411ce23d547f9c8a51fe538c669890831a6a16dc6cc8d3e9a2338c46884b3da2ba2cf47e78ad5080643fa5c4cb89171a43fa60ec00b183a1b9a750cd311a6a16dc6db8ea0962b22246198c5b169a444c33989bf0dea35dc6b2881700162c548408b0f16f22e0c5c28ae917062de44df8c5d1eaa062c6b34ae98dea444c444906f219232cc5748ba29b6f36646914b4b969600fc6db4ac79a9a2e345638cae9b2331a46c84db79a62420c69a85b71b6e2fc46988b4b193a2d3469a85b7210a2d1c62b8afb1b3e35dc6a38ca51b323a046918d9d0e8a2fc46988e811b3a2aec5428d0908820dcc66586f514de30cc64e8aa11546418c7368d51191a280c26f811716f62f847388f5516e63d426dbcd991c053bce34e8ef29b3f34c469a85b72266367c6bb91ce9a6734c45f8915d193a2a6c4db90691aa22e0c69986211b6e35746de8d9718022ae43ef8f3e969734c48418d350b6e2d2c83f9022969736647015023969a408c5898b4b1e1a30cc62b8ab1047604ac8998d77206638345bb91ad16f23eda786d0831a6234d42db8d991a7d351e005913318ae2d1c6a350239a6234d42db8d992106348c701902319512dee5bd8b7d1e19421669890831a6a16dc6cc8d3e975b1b245d64a239a62288a823d0471a6334c45f8c3d321062fc48428cf91c9a16dc6cc8eb71a7d33e667c8f37210a378c6b591a116aa349a6b5d08319f23cdc8428d6b1682352469e8abb19f23cdc3488c13151638045578b009bc7420c4ec8cf91e6e1a448428abb1bc632c461a8b831c5241648088d6b149a3f2c8588af1098a16ec2448b351c6e42e45d2909f1e0600445e7918120c22ed469f8d3d159e42b2808d083157633e479b90851682352469e8a8b202237ea6a4ccf91e6e1b1c2f48d489d6f420c67c8f371cc6380a67cccf91d6e339c5d290ad2106421469f8a8b007e348c7648f2d1ad62aa481e4eb7a10642145f88eb71c9a16dc6cc8d3f19ce2e9470185e5007e32a275bcce7174a3adc3398d411726472c2998d411d6e1aa42c98673192a2d7c62d910519ce2e948428cb118ce3ae46fb85e5194235ac6548a95152e42fc5538c93148234dc82d800d1ab9472e5af8da923952e4e8428df70bca35ac85f8a410702416a6a0d0831d6e19cc6738ba5210a179455d8d411a7a00fc5458b93155e380460890609d6f2d7c62d91051d6e14cc6d491ca99cf420c67c908517e2339c69f8d99215a16dc8828c5b1c9a2d7c5d691ca99cf339c01f8aa995162aa480c8bf5155e290455d8b6f1e61339e68b8cf919ce2fc45168bf11442316c8828b5f175a472a510ce4d0b6e27645108a491b32348c7f08c9122ce30fc8418a49144236646918fe11922459c8488e02987f3a8454d8c3e945b376c8568a2d1c9a348c5108a491fc240f46488e9d22ce29d454d8b5f19622eb436b8bff1516401a61fccb117061b5c61f8a7b007e406261fcc5b169a30fc8404c819caa2b12708c473158933e6841908517e233e464e8b5f1c9a16dc6cc8e111a7d33e68418cf91902421485c8bf121be32c46a98ba51c96389401f8d3f1a7a36642db8e4d175a37e462a91a1150e2f946b54e25a106437c7258c81210a42e46a98ba519622aec67c8bf11c4a420c5f88c0b1c020d4460b8e031b322f542db8c55175a3932712cd3f1a7a36644e885b7160239345f28df9234235aa725d0831902421485c8d271a8200fc6058c16a1bf2a7c8e550859a2e339c5f8908521be39346ed8e4b1a2e42146738bf121be39346ed85b71b32348c71291a11ad62f9464e8efd1f563cda725ca9b1c953d366b28f249c4b345c8428ce717e2437c7268ddb1c4a2a7c8e550dfa1be3d3479b8cbd210a1a447258e8b140641ea86fd08321be42148568e029e9b33e47a68cbd18be2eb48e550df9e9a32f467c90df18be2eb48e550df9e9a421479b90df19a200445428691168235ac5268b3913b2137c6aa8de3226e38940bf90ad209a2bc4691909f22e52ce679b90df168235ac68484411e9a234c59c89bf0fc236e48e550df9e6e437c5a08d6a9fd315545624b4195761a445a08fe91a91437e79b8f4d11a6437c6aa8d00a1bf3cdc65e90852342348c85686911c9641ec5018e8a9a0334048e54d5593b2421453d8b490d2244dc6f1817f1c4a41345784b39a342348c5268b391b3216dc69a9085215a3cdc6aa8cbd053e437c8e58b83175e3f8a86fcf4d0aa20f2c67c88d3042e3b4463b810121bd35566aa82bb178d2ce65de8fdd16713d365d28f4d16ca421462790ad174a42147a68e4b153e472a627d083174a348c7018c4f1bee35aa7a6d0851dfa)) (q (ReplayFast.packedGroup 6 0x58c4e18f1c9aa3354488f90a313b214b462b8b4714822a0c8ed8f3120fe2ee46ab8be711e2162426b8dbb1cbd428e8518b7720662d8471c5033a0662d347db91ad162647ba8efd1df1c62376c7938ca518b63c8a793cd3f0b6e36646918f271aa23bb469290e11fb63a82870cc57168e438413a8805001628246648df3179e2c2a7edcf23075e3f6c88f84011d46411a776ca831dd93c9e69f85b71b32348c5a38c571e4e2d346198b83150a2c4c7799069169a30746fb8d10950b2a146794ef383163bca5c1ca85169a315c5a38c331e46328c0148b830c4233cc66f84c519ae2c4c34c91211d8e38347c8882f06ba35e478951218c4200a426286992241316e55d9078a3db315c8f68d469e473c8c69f8c5b23be40846ed4f2398b63c8c5758e311c2234fc8ef8ddb194a2e8c69f85b71b32348c8ef8ddb1696317c5a48ca515023204750880518ee33445788a1e97472e8c5c490af1695384669f8c5b15d6477c6ed8f23194a349469f85b71b32348c5a58e1121ee2b12857cd3f0b6e36646918b49215e320467e8ea118a2201463b8cd11fda36cc8318d5098ef31dc87b8ac499a335dc6688d65102e00445854aeb9e46329462d8d3f0b6e2bac5768a3f1f963664761908f169208ec70190af19fa31440c08ff10dea35dc6688f4f05ea00442448a351d31423e62d8fcb1d862e2469f85b71b322e8c4ec8aed15d632947018a81215e423c67e88f103021a5462e86f506e63a047a74c5d91e231747f78c9d1b66354455d874b1b993f2e5768aeb194a34fc2db8c5f1d8636647e58b490476380c8578cfd03023fc437a83731e9e0ecc7404fcb9d8627646528d3f0b6e366477f8d231c0642bc67e8fcb11e21a5469f85b7215e33f40c08a8118be2bc47f7837322663a067408d9d0e8a3e1408b90631aa12bc655d8c9d111237343a58d509f973f2c5789097177928fe69f85b71b32420a791cc5b1a7e3c8c8ef8e311bb628fc6068d3f18b6477c6ed8c071caa32744448d511a9a2a3c55d874b1b9a2b8c6c04e55969634fc6038c5b23be376c69f85b71b32348c5a48c33162639547508f830dea35dc6688a6f0de636445f88ecb1966318c8cc4c0d97462e246068c9d1b663a9a606ce311a7e16dc6cc8d2317462d245478c0d1d4231744028f831aee33446b2881700222c2c2ff8d531bb130365478c0d1e3e336c59e900c9e3f21e45624b0b9616413c78f4d8183ca3602603cd3f18b6477c6ed8c07193a22244f78d5121921d2c6558a8f1d2d301e5a58c071a4634fc2db8d98980f34fc62d91df1bb6301c62f8e551d4220147c186f51aee430440b86f3238e445c6ec4c07980e32ac87b8ac4980f34fc2db8c0719fa317c5a48c33153e1bd46bb86f318ce2a847aa4a9f98be2d247f6869920c635426eccdd9153e41ba88bc2f90bfe445a72ace55158928fe69f85b71b32316c7918a3f1695349669f85b71a4a2bc251fcd3f23be376c69191ef02fe28fc6c58ac498cf43046338b83159636ac6318f569e4734fc2db8f23238a34fc2db915d1ac2338c8318d509ac334fc2db8d99210545765d18d991712420c8ae8a9f2191457662d8ec322ba41a46b08c9d15022aec62189d115b2386a791cd991c0535866b090631aa1358611d8b4915da2bac26286211ac200445958f2299c72d2462f8ce3111212247a68afaa38b34fc2db91c515363f3a8e2cba31b322e248418e03238a2a7c86451c593b2423c62d8ec31746457483491c511e2317454080292266135c6a98dd91b5a1f8446988171a9e36e28e2d0631aa1423e77f8c5b1d86423c5789097177944ce69f85b71b32348c89991ef238a35dc6038acd19f932ae4168caa9f9f34fc2db8fcf18b633b45f28d511112137c62f8d3f0b6e3c9462d8ced17ca35446848ac71d862a84794888909be317c6d48bad0dea3fbc0c090369e533ca48348d3f0b6e222426f8c5f1fde06045514d0998b633b45f28d511112137c62f8d3f0b6e342463084d720d23b0c5408f9f18e635dc40b8dac9a1334fc62d8ec3150233b45f28d511112137c62f85b71dfe342462f8bad1bb23a0c5de4d09a0d23e7c6398d771a1212bc46985a3088237fc18f90b7165e3b42792d1331e4a345c6bb8e731f3e41a2794cd091e512f9669f85b720c636647014fcf9b32380a81bcd3f0b6e33f481b90af17ca3f3a7cfcfef03022a8e67e8be5215d31ce6a98dd89d4f354455d874b151e2b8c6e68b3d83ca386a83fd11f1779423e69f85b71b32348c8474ced9a7e16dc6cc9082995707946554c619706319c63086730d9233b262dcc5b169600fc83f4cd79626335a676c62119d92d2e69f85b71b32380a62dcd3f0b6e316c6cc8e031696329459e8a851d4e2a8c6394b4b9a7e16dc62d8d991a46380c5a58e3118ae2d1c6198f9f1ce2327462b8b471e4e34fc2db8d9922ba44747f48d511d42444c37a8d77001643ac4978fcf222234ca738d1ef153645748348aa317062a1466f8e711f9d3e7e69f85b718b636646918e311f3e34fc2db8d991952380a7cfd1ef1a7e16dc6cc8f9f1c053bce5898c330d3213145bb86f506e634246688ef31ef539c68888c729f3f2e245d18f9f153e43227cfd15d18ae2d1c61990691706337c7cf8fce9ef73dec22080111ce23fcc7374f9f950a3a9a654c17f1951316e5a58e31168e2d3469f85b718b6) (ReplayFast.packedGroup 2 0x16963c8c7318a9b16963c8c0808c5a95372a6c5a58d3f23be3b0c69f85b71b32420c62b8ca51e462aec83c4c5798ae2d1c69f85b71b32348c4ec8eff1e46328c6a38d771f66473c6a88d471aee2d1c8e78c9d1a9e30cc5a68f231a7e16dc8f684df005246248c58b7920d22c2467e8e0d1812))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040041000000000020480000020040400000410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040041000000000020480000020040400000410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [8,28,34,58,66,77,103,106,113,156,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b29,b33,b38,b51,b53,b56,b78,b81,b87,b93,b102,b120,b121]) rfl
