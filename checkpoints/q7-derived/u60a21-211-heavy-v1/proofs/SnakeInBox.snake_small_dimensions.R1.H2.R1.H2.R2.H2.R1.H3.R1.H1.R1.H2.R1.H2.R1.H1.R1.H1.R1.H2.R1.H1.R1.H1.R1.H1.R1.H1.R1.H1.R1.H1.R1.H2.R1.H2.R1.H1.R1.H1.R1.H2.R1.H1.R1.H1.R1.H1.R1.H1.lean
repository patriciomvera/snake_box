import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1228113899115955198962762645616)) (leaf 141304224555201)) (.fork (leaf 575) (leaf 440556167885))) (.fork (.fork (leaf 58384681) (leaf 14844413698051)) (.fork (leaf 437603017411) (leaf 16408554645524209763)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 53582199)) (.fork (leaf 1158785629363652716749034520660) (leaf 4555259))) (.fork (.fork (leaf 44964896879) (leaf 55990941)) (.fork (leaf 1247920940039705215139034103928) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 95115071037483)) (leaf 1049843277800734667185996464168)) (.fork (leaf 141304358969569) (leaf 48933972287513))) (.fork (.fork (leaf 94018647187587) (leaf 18144022454295)) (.fork (leaf 1010224360840251973481320841240) (leaf 625)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 35737416605713)) (.fork (leaf 46734143692805) (leaf 95118293082253))) (.fork (.fork (leaf 51407077454) (leaf 4243757)) (.fork (leaf 127008023060679) (leaf 4268551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926889590881)) (leaf 55958169)) (.fork (leaf 44) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 119311441764505) (leaf 681)) (.fork (leaf 103915460059181) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 4473219) (leaf 72018749874179)) (.fork (leaf 58399683) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 107211712913411) (leaf 4522489)) (.fork (leaf 4309253) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 132506789159081)) (.fork (leaf 53332555767837) (leaf 66524816023605))) (.fork (.fork (leaf 95111044505613) (leaf 136903762043081)) (.fork (leaf 4506061) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 136905641074869)) (.fork (leaf 138003407855771) (leaf 26))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 56335047)) (.fork (leaf 4588001) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4260113)) (leaf 1188499817268446144018875940960)) (.fork (leaf 48051224604) (leaf 99513654517813))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 66526963769417)) (.fork (leaf 86322065793051) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 55794309) (leaf 14844816416771)) (.fork (leaf 1228113899115946189564484649072) (leaf 53385567))) (.fork (.fork (leaf 55614063) (leaf 134702322573365)) (.fork (leaf 98416693764227) (leaf 137996964618331))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 599)) (.fork (leaf 4235779) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 48453926946) (leaf 58384695)) (.fork (leaf 54494462076) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 15976151900248694787)) (.fork (leaf 841863304062539150880236142612) (leaf 466060649233))) (.fork (.fork (leaf 469013799703) (leaf 53328528777233)) (.fork (leaf 4530727) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 473711993635)) (leaf 112705109843981)) (.fork (leaf 53332689936415) (leaf 452637237995))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 43085619283)) (.fork (leaf 139103053652125) (leaf 4538849)))) (.fork (.fork (.fork (leaf 54860307) (leaf 1178595087991454503742496538716)) (.fork (leaf 53959077) (leaf 85214097530899))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4342033)) (.fork (leaf 443509318355) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 140204444672231)) (.fork (leaf 29138736029701) (leaf 56695539))) (.fork (.fork (leaf 138003407790235) (leaf 131405532487823)) (.fork (leaf 1015176725534081272640691126410) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1247920940039705221737177612408)) (.fork (leaf 665) (leaf 40266702889))) (.fork (.fork (leaf 4276505) (leaf 122609976631495)) (.fork (leaf 131407277777123) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1129071441495734758279226654792)) (leaf 138004616012003)) (.fork (leaf 140203907735727) (leaf 139104933028021))) (.fork (.fork (leaf 4588005) (leaf 18143888220177)) (.fork (leaf 123709622493385) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 136903762026697)) (.fork (leaf 631) (leaf 100615985504407))) (.fork (.fork (leaf 4440533) (leaf 35738221977645)) (.fork (leaf 4440531) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4473257)) (leaf 95115071070253)) (.fork (leaf 1143928535577249675705230868558) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 140203773452463) (leaf 4276579)) (.fork (leaf 99517413531813) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 113811198828687)) (.fork (leaf 4424105) (leaf 39058595863))) (.fork (.fork (leaf 623) (leaf 4555189)) (.fork (leaf 35737953542169) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479219892256)) (leaf 134705544077493)) (.fork (leaf 117111747322053) (leaf 4473299))) (.fork (.fork (leaf 106115691307167) (leaf 4235779)) (.fork (leaf 4424165) (leaf 4243741)))) (.fork (.fork (.fork (leaf 56728311) (leaf 4506085)) (.fork (leaf 132506789388457) (leaf 4456951))) (.fork (.fork (leaf 120407060602907) (leaf 470624609051)) (.fork (leaf 56171187) (leaf 141304358904033))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 671)) (.fork (leaf 4432411) (leaf 123709622395033))) (.fork (.fork (leaf 4506083) (leaf 4227345)) (.fork (leaf 1168690358493065901385463300184) (leaf 58219437)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 132507191861423)) (.fork (leaf 85214231748619) (leaf 124807791796355))) (.fork (.fork (leaf 44535388905489) (leaf 125906229502117)) (.fork (leaf 1158785629363639204299945443412) (leaf 4374849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 931005867666333557036501762104)) (leaf 58383297)) (.fork (leaf 137997233119323) (leaf 4407707))) (.fork (.fork (leaf 122606218076303) (leaf 62129722466349)) (.fork (leaf 4424161) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 54680061)) (.fork (leaf 4538777) (leaf 141303956250849))) (.fork (.fork (leaf 57465681) (leaf 4456897)) (.fork (leaf 52822711) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4424093)) (.fork (leaf 641) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 110512261177481)) (.fork (leaf 645) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 43488321625)) (.fork (leaf 4555201) (leaf 451026428647))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 141304224751857)) (.fork (leaf 4325661) (leaf 18144022454287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 112705378295877)) (leaf 1109271653573455062324326301760)) (.fork (leaf 112707257344069) (leaf 53328528793617))) (.fork (.fork (leaf 128108608430249) (leaf 4424141)) (.fork (leaf 141304358772929) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 154) (leaf 122606218076311)) (.fork (leaf 56908557) (leaf 132506789388489))) (.fork (.fork (leaf 130303739125805) (leaf 132506252353743)) (.fork (leaf 4440573) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 455590388467)) (.fork (leaf 123709085556881) (leaf 54712833))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 478410187567)) (.fork (leaf 54876693) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 4227393) (leaf 18144022437911)) (.fork (leaf 52883652708) (leaf 4440477))) (.fork (.fork (leaf 4587981) (leaf 132506789404873)) (.fork (leaf 53330676293649) (leaf 633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 141303419248833)) (leaf 4342043)) (.fork (leaf 4530727) (leaf 4538829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 5021748)) (.fork (leaf 1228113899115955198964373258352) (leaf 56154801)))) (.fork (.fork (.fork (leaf 689) (leaf 470758843163)) (.fork (leaf 52212482138) (leaf 4391293))) (.fork (.fork (leaf 44535523156041) (leaf 871577492225609515379708264480)) (.fork (leaf 98) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 841863304062557166928214392852)) (leaf 841863303177095435342177665044)) (.fork (leaf 45636067449) (leaf 136905775325399))) (.fork (.fork (leaf 4571523) (leaf 56711925)) (.fork (leaf 5014110) (leaf 53221707)))) (.fork (.fork (.fork (leaf 52828443) (leaf 673482905652448238364382052360)) (.fork (leaf 935920755438411884356153589818) (leaf 30239321546759))) (.fork (.fork (leaf 4473317) (leaf 55417431)) (.fork (leaf 1084509830362490931464203714614) (leaf 693292363247137775041065943048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136904835899561)) (leaf 653)) (.fork (leaf 4522451) (leaf 226))) (.fork (.fork (leaf 56367819) (leaf 475322802985)) (.fork (leaf 134705007239381) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 4538825) (leaf 4309293)) (.fork (leaf 85214097530891) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384765)) (.fork (leaf 123710025179351) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 136901614280857)) (.fork (leaf 99509359501333) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4571585) (leaf 4571545)) (.fork (leaf 68725718556749) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 38655893521)) (.fork (leaf 48934106505241) (leaf 139105067032699))) (.fork (.fork (leaf 70927023349823) (leaf 54319569)) (.fork (leaf 58384685) (leaf 4309347))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 54499815)) (leaf 931005867666333555936184696888)) (.fork (leaf 990414902064898750246514917392) (leaf 17044242358287))) (.fork (.fork (leaf 53330676293657) (leaf 4456919)) (.fork (leaf 80814775779332) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 792339655980340863884071403552)) (.fork (leaf 141303956250817) (leaf 53332555735117))) (.fork (.fork (leaf 31339772813353) (leaf 134702322065461)) (.fork (leaf 53332690001951) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 18144022437905)) (.fork (leaf 693292364427837485998026178580) (leaf 4571565))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 128108608643239)) (.fork (leaf 4407703) (leaf 53332287299657)))) (.fork (.fork (.fork (leaf 673) (leaf 4522391)) (.fork (leaf 95111849844781) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 57252663)) (.fork (leaf 136904298930377) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 585)) (leaf 56892171)) (.fork (leaf 53008689) (leaf 123709890863261))) (.fork (.fork (leaf 131404458746027) (leaf 4424073)) (.fork (leaf 35736342732817) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 35736342700049)) (.fork (leaf 583) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 4489697) (leaf 4456929)) (.fork (leaf 70926621139049) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440493)) (.fork (leaf 4325697) (leaf 4211043))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 931005867666333557036501631032)) (.fork (leaf 46732801122309) (leaf 4571575)))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 172)) (.fork (leaf 1059748007188411278803332268172) (leaf 35736342749209))) (.fork (.fork (leaf 457201197817) (leaf 66527500509225)) (.fork (leaf 629) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 87421711769627)) (leaf 673482905652376172523805573128)) (.fork (leaf 464852542219) (leaf 51132995575837))) (.fork (.fork (leaf 42334217805837) (leaf 467805692693)) (.fork (leaf 1129071441495703231432567619656) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 139104127393965)) (.fork (leaf 437334549187) (leaf 4440541))) (.fork (.fork (leaf 53017886822) (leaf 442032743119)) (.fork (leaf 44535388905541) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4596271)) (.fork (leaf 136905775308983) (leaf 679))) (.fork (.fork (leaf 17044108140551) (leaf 4358465)) (.fork (leaf 141304358985975) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4506063)) (.fork (leaf 130) (leaf 4473305))) (.fork (.fork (leaf 53205321) (leaf 767577834835439091427274178582)) (.fork (leaf 114912455172233) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 33538661785629)) (leaf 4596271)) (.fork (leaf 99516339658901) (leaf 50467438656))) (.fork (.fork (leaf 4587983) (leaf 55777923)) (.fork (leaf 615) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 4358499) (leaf 41877512257)) (.fork (leaf 655) (leaf 131403384971407))) (.fork (.fork (leaf 4374801) (leaf 1129071441200555326253214793800)) (.fork (leaf 45501833335) (leaf 16516641038191779955))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 727958917284696619459446849542)) (.fork (leaf 120406926319643) (leaf 4424137))) (.fork (.fork (leaf 134702591025205) (leaf 133)) (.fork (leaf 4587977) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 4506097) (leaf 48185458718)) (.fork (leaf 101716973658265) (leaf 4588003))) (.fork (.fork (leaf 58203051) (leaf 96218744414351)) (.fork (leaf 121510330736837) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 11545744547843)) (leaf 85214231765019)) (.fork (leaf 1049843277800734667185862017064) (leaf 54893079))) (.fork (.fork (leaf 4407727) (leaf 460288582399)) (.fork (leaf 732911281978543928618877485064) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4301323)) (.fork (leaf 132505178595533) (leaf 138004750229731))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4424081)) (.fork (leaf 4522397) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 70926889394241)) (.fork (leaf 128106594902153) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 4571561) (leaf 1228113899115955196763739390064)) (.fork (leaf 53778831) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 4538837) (leaf 440690401997)) (.fork (leaf 4506001) (leaf 4473337))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 812149115899473287231209766920)) (.fork (leaf 46843117578) (leaf 140203907735783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4489665)) (leaf 55056939)) (.fork (leaf 57105189) (leaf 4538781))) (.fork (.fork (leaf 43756789853) (leaf 136903761928345)) (.fork (leaf 68726792233005) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 1064700371882249584611865968782)) (.fork (leaf 4424129) (leaf 101717107974297))) (.fork (.fork (leaf 4292909) (leaf 58384657)) (.fork (leaf 69827243532351) (leaf 123710025113807))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 123710025162911)) (.fork (leaf 58384693) (leaf 137997233135739))) (.fork (.fork (leaf 136901614280873) (leaf 4227433)) (.fork (leaf 132505178546321) (leaf 577)))) (.fork (.fork (.fork (leaf 54696447) (leaf 117110136316053)) (.fork (leaf 35737953558581) (leaf 66526963769429))) (.fork (.fork (leaf 136905641205941) (leaf 4473271)) (.fork (leaf 469282267927) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4571567)) (leaf 123709622509769)) (.fork (leaf 99509896388629) (leaf 29140078338053))) (.fork (.fork (leaf 4489723) (leaf 69825498701855)) (.fork (leaf 68727329169461) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4391265) (leaf 4456945)) (.fork (leaf 70927023825015) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 35738356211743) (leaf 106115288703145)) (.fork (leaf 128104447402121) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 140204577906811)) (leaf 250)) (.fork (leaf 56187573) (leaf 141304358969585))) (.fork (.fork (leaf 139104664330421) (leaf 4473289)) (.fork (leaf 139100905971885) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 601) (leaf 56351433)) (.fork (leaf 55073325) (leaf 441898509007))) (.fork (.fork (leaf 47834058006599) (leaf 4440549)) (.fork (leaf 43432789811215) (leaf 4555261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 85218258296859)) (leaf 101717107974313)) (.fork (leaf 140204578660475) (leaf 58384719))) (.fork (.fork (leaf 16079800114231795843) (leaf 96217938927759)) (.fork (leaf 138004481663099) (leaf 4489713)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4407803)) (.fork (leaf 70927023611969) (leaf 2698708711537573147103288501221146424141955106))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4456873)) (.fork (leaf 66526426865737) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 56138415)) (.fork (leaf 4522497) (leaf 119310501748873))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 138004481728683)) (.fork (leaf 57645927) (leaf 4538831)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 68725718491165)) (.fork (leaf 121506572230797) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 106115691372719) (leaf 5014111)) (.fork (leaf 114912724066449) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1188490447982663666200514658400)) (leaf 445254361817)) (.fork (leaf 127008828317795) (leaf 4505987))) (.fork (.fork (leaf 435992208065) (leaf 141304358969537)) (.fork (leaf 56531679) (leaf 4522453)))) (.fork (.fork (.fork (leaf 4407735) (leaf 46440415236)) (.fork (leaf 4506031) (leaf 67627683438643))) (.fork (.fork (leaf 17043571204103) (leaf 39192829977)) (.fork (leaf 55253571) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 123709890928845)) (.fork (leaf 53332690018391) (leaf 136905775440055))) (.fork (.fork (leaf 129207851573347) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905372803303) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 136904835915977)) (.fork (leaf 140204713140347) (leaf 47830836387863))) (.fork (.fork (leaf 21441483431939) (leaf 4334095)) (.fork (leaf 53332555767885) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 103916265447477)) (leaf 4571547)) (.fork (leaf 139103322218653) (leaf 134702322327605))) (.fork (.fork (leaf 476933612333) (leaf 66524279119913)) (.fork (leaf 434515632827) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 435857973953)) (.fork (leaf 99517816021045) (leaf 119311441666247))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339658304644129070137147424)) (.fork (leaf 1143928535060736335292688089166) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 473980461859)) (.fork (leaf 4243811) (leaf 29139004497941))) (.fork (.fork (leaf 112706183635021) (leaf 114912858316945)) (.fork (leaf 464718308107) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 58384727)) (.fork (leaf 473846227747) (leaf 52642485))) (.fork (.fork (leaf 132506789404841) (leaf 1124119076801887445271303995462)) (.fork (leaf 454248047345) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132507057823917)) (leaf 4473241)) (.fork (leaf 4440475) (leaf 4440499))) (.fork (.fork (leaf 55450203) (leaf 112705109794829)) (.fork (leaf 80823433846787) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4588029) (leaf 1129071441495734758279361364040)) (.fork (leaf 110511187435657) (leaf 42280214599))) (.fork (.fork (leaf 69827243728991) (leaf 112711552966797)) (.fork (leaf 124808194449539) (leaf 46734412161093))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4325755)) (.fork (leaf 44535523123217) (leaf 460154348287))) (.fork (.fork (leaf 4538779) (leaf 47245819920)) (.fork (leaf 58186665) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 54335955)) (.fork (leaf 58384761) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 41743278143)) (.fork (leaf 140202833862815) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 657)) (leaf 99513654485013)) (.fork (leaf 50601672770) (leaf 124808731320451))) (.fork (.fork (leaf 54352341) (leaf 693292364427729395758477246472)) (.fork (leaf 24740152582149) (leaf 16516702610843853027)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 55433817)) (.fork (leaf 136901614297269) (leaf 478275953455))) (.fork (.fork (leaf 56548065) (leaf 136904298930389)) (.fork (leaf 4260193) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 69823350956087)) (.fork (leaf 4374813) (leaf 4407683))) (.fork (.fork (leaf 4538769) (leaf 140200551833775)) (.fork (leaf 52229017165851) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 53598585) (leaf 1109271653573446052925511303232)) (.fork (leaf 136905372803273) (leaf 50064736314))) (.fork (.fork (leaf 100617059377319) (leaf 476665144109)) (.fork (leaf 4358525) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 7129)) (leaf 66526426882133)) (.fork (leaf 1247920940039705221736103870584) (leaf 47782756376))) (.fork (.fork (leaf 57285435) (leaf 1010224360840251973481186525208)) (.fork (leaf 54532587) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 4489677) (leaf 732911280207620468745741565960)) (.fork (leaf 1188499817268455153417153937504) (leaf 136904298930391))) (.fork (.fork (leaf 67626206978075) (leaf 1193447346517305449837751713954)) (.fork (leaf 35736342749201) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53332287332425)) (.fork (leaf 31339638497305) (leaf 455858856691))) (.fork (.fork (leaf 122) (leaf 53401953)) (.fork (leaf 4505993) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 85221614641283)) (.fork (leaf 4473315) (leaf 95110776053797))) (.fork (.fork (leaf 4473321) (leaf 26941055115281)) (.fork (leaf 120407194820635) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 56924943)) (leaf 42336097181701)) (.fork (leaf 4571549) (leaf 112706183602245))) (.fork (.fork (leaf 106115288719541) (leaf 68725987057741)) (.fork (leaf 35737416605737) (leaf 4555237)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 57269049)) (.fork (leaf 30238247673863) (leaf 55974555))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 136905775554793)) (.fork (leaf 4587989) (leaf 4260135))))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 31339772813337)) (.fork (leaf 137997098901619) (leaf 132506252353741))) (.fork (.fork (leaf 136905372803241) (leaf 4407751)) (.fork (leaf 4210987) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 4563499) (leaf 125907840344261)) (.fork (leaf 135801968320663) (leaf 57072417))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 55810695)) (.fork (leaf 67627683438675) (leaf 110512261243017))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 99517815234611)) (leaf 66527500640329)) (.fork (leaf 34636696870935) (leaf 66528440148023))) (.fork (.fork (leaf 51809779796) (leaf 139103053717709)) (.fork (leaf 57449295) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 67626341195803)) (.fork (leaf 118208171548823) (leaf 135805324288227))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 44025258081)) (.fork (leaf 95111849811981) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4555257)) (leaf 139105067163771)) (.fork (leaf 443643552467) (leaf 85218258280459))) (.fork (.fork (leaf 52228882915343) (leaf 46732801155093)) (.fork (leaf 53331750395977) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 106115691372703)) (.fork (leaf 4497955) (leaf 57809787))) (.fork (.fork (leaf 42334217707533) (leaf 24740957921293)) (.fork (leaf 639) (leaf 119311441272983))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288703129)) (leaf 53942691)) (.fork (leaf 70926889607261) (leaf 140204578791547))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4522493)) (.fork (leaf 940910596906454227163330347068) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4260207) (leaf 4268551)) (.fork (leaf 16079734143533146123) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 130307497500845) (leaf 70925010083873)) (.fork (leaf 70926620958785) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 871577492225609516479488393296)) (.fork (leaf 136904298930329) (leaf 4555249))) (.fork (.fork (leaf 49796268086) (leaf 56498907)) (.fork (leaf 99509627953173) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4538755)) (.fork (leaf 4432411) (leaf 4358523))) (.fork (.fork (leaf 70926621024345) (leaf 1242968575345848894931856703606)) (.fork (leaf 4522491) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 732911281978543932467369508872)) (leaf 4407799)) (.fork (leaf 4292907) (leaf 140203907735759))) (.fork (.fork (leaf 67627952005219) (leaf 698225385127853240133640929290)) (.fork (leaf 792339658304644129070137081888) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4522465)) (.fork (leaf 18143888236565) (leaf 70926620958809))) (.fork (.fork (leaf 53565813) (leaf 466194883345)) (.fork (leaf 139103322218701) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 112707257376845)) (.fork (leaf 53823291506) (leaf 4465183))) (.fork (.fork (leaf 4424185) (leaf 42414448713)) (.fork (leaf 457066963705) (leaf 4424089)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 55827081)) (.fork (leaf 47830836371463) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 141304224751841) (leaf 12645390409731)) (.fork (leaf 955748349207967563039883952259) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 138003542139035)) (leaf 30238650343447)) (.fork (leaf 53330676293663) (leaf 432904823479))) (.fork (.fork (leaf 70927023808577) (leaf 53746059)) (.fork (leaf 66526426767385) (leaf 4440571)))) (.fork (.fork (.fork (leaf 58384713) (leaf 121510062301261)) (.fork (leaf 101716972740661) (leaf 16084238292916330507))) (.fork (.fork (leaf 58384665) (leaf 732911281978507899821858521096)) (.fork (leaf 58006419) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4473301)) (.fork (leaf 129207986053219) (leaf 127008962797667))) (.fork (.fork (leaf 57056031) (leaf 127005875364007)) (.fork (leaf 129208120270947) (leaf 649)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 742796666782183246296282071052)) (.fork (leaf 4424149) (leaf 112705378295821))) (.fork (.fork (leaf 647) (leaf 54628696190)) (.fork (leaf 436126442177) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 56515293)) (leaf 140200686117039)) (.fork (leaf 99515801968661) (leaf 38521659407))) (.fork (.fork (leaf 42145980485) (leaf 1064700371882245078263190896686)) (.fork (leaf 132507057627309) (leaf 4489645)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 87421577486363)) (.fork (leaf 68727597867061) (leaf 92919001391241))) (.fork (.fork (leaf 135805190037703) (leaf 57826173)) (.fork (leaf 134705812644067) (leaf 55040553))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4571537)) (.fork (leaf 58022805) (leaf 54155709))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 132505178579089)) (.fork (leaf 62129453998121) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 476799378221)) (.fork (leaf 4555177) (leaf 140203773255855))) (.fork (.fork (leaf 53330676293661) (leaf 53188935)) (.fork (leaf 439079592649) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53975463)) (leaf 52231030431771)) (.fork (leaf 1079557465668652625655670014100) (leaf 116008879808643))) (.fork (.fork (leaf 62127843418129) (leaf 106115691389111)) (.fork (leaf 767577834835439090877182820374) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 4399639) (leaf 767577834835439091427274276886)) (.fork (leaf 112711552868493) (leaf 140204578824415))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 463107498759)) (.fork (leaf 69823350956063) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 53331750412365)) (.fork (leaf 464449839883) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 40132468775) (leaf 1188499817268455153417690808416)) (.fork (leaf 132507192058031) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 990414902064898750246649135120)) (.fork (leaf 871577492225609516479488393248) (leaf 85222151577731))) (.fork (.fork (leaf 131403384971431) (leaf 141304358985967)) (.fork (leaf 51944013910) (leaf 132506252353737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1262776220732490710621275799678)) (leaf 136905372803301)) (.fork (leaf 58384725) (leaf 132506252353681))) (.fork (.fork (leaf 141304224686273) (leaf 4342113)) (.fork (leaf 72019286728707) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 58384669)) (.fork (leaf 931005867408065628105368862776) (leaf 4522393))) (.fork (.fork (leaf 123709622493337) (leaf 139105066262651)) (.fork (leaf 57088803) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 85218258313243)) (.fork (leaf 4588017) (leaf 42951385169))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 141303956119745)) (.fork (leaf 29140078370853) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 827006209390692394298373619726)) (.fork (leaf 101716973494325) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 461496689413) (leaf 1010224359954776731096469012504)) (.fork (leaf 4260161) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4456849)) (leaf 4456953)) (.fork (leaf 66526426865689) (leaf 467671458581))) (.fork (.fork (leaf 4407775) (leaf 4440451)) (.fork (leaf 812149115899509316028228730888) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 141304224751809)) (.fork (leaf 48856629288) (leaf 43891023967))) (.fork (.fork (leaf 4243837) (leaf 95119232573485)) (.fork (leaf 693292364427837485998026178568) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 970605442699177659059233914888)) (.fork (leaf 4588027) (leaf 72019286777859))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 136904835899593)) (.fork (leaf 137997233119347) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 452771472107)) (.fork (leaf 970605443289509498214958530568) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 57662313) (leaf 43354087511)) (.fork (leaf 39035280089091) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d250fc989069213d250ec7991311286e27e8988943308b44c44a178ada1c7a50ac56d08fd284e2b682fe942315b41eb82cc941f0c0c4c54a0d8ffe262a505c28f131528264c5802d044122e645c898a940f262c2c48220940b1f2c4c54a038a66262a500c25b131527fe330898a93fb0f244c549fb81ce262a4fcc71b131527de23d898a93eb06544c549f385fa262a4f8c9890b2a262a4f7c989056e262a4f6c6cb131527ae4c5842b131127a64c5877f1311279e4c58203131127964c586111311278e4c48367131527864c5809f1311277e4c587d5131127764c582651311276e4c58807131127664c586030441227e44f898a93af262c107898893ab0dd44c549d38156262a4e8c7e31315273e2a3898a939b09c44c549cb8ce6262a4e4c56d02f1271e296842108c617840ef8705020e1aec392835700c1271632d822a93870c9c1a849c193121a3c17686d70a3626fe00a89bb858e102a4bec97d12f2206c0188473049e095c0f681330af2260a4d6c2b111d623a44d586010fce120442a89a10ab626b41ee49bd927e1c542a28435127a24e44de8979103625f449e81ed026626cc2bc828513060dcc12b82b908e60e7c0ff80ef137526f6127803103fe03bc4ccc2f9133206324ddc3fd031926d637d893d136926e60fb85ff124e24ac37f49b78df626d63a5818c936725e440d88d511a207b40998579130126c63e689af89021ff24d6c745066526ae4cf82b1013218042c6848109da1ff448581cd10a126363be84e5042921463d088511096213439783dd00d20e62428c9770de6031431b80690e5e21441ee49a9934a267c4d484270f9a12043618099130e1ff40e68069131a0f7443889050421263629b84270f9a120404c86c3131926a64cf89a50d86109c04c887510f6269e108890109d9269629b899f832e268e34881cd0f4226844d1884d10a2267a4d1c9a3046a173c348828d039a1f9c03488e707b9268e06283990de625dc425872e9343213c429899f92ee1cbc4cec6370de5266e12782f306c526661fe863e932f0d744868907132d263e37d84bb0e9618fc4c74997905e00bc26e899589da21c4108499386660f724c8c11b073e14341fe898f85f224d40c6498d89da261c48587fd07ba073403449898f3a26224c5c5051313178c1a24987930e21c443c821112061f9a4c3c4ed1202242410888730fcd26161a888cd0bed260e46788d313030d444af85f692ff095c467871512c20d424bec7bf12f71da44bcc81b054125de2b6849292eb1abc22149738bde110a4b8c34d088525be019844292db1fd4221496b8376110a4b4c4430646056a4b3c4430446056a4b2c4430c4e056a4b1c4430dca056a4b0c443088e056a4afc44305a6056a4aec48d09e9256e0d384f492b30c3c27a4957808a13d24aac80b09e9254e312856308852546312869d0885253e3128409088525360c786249297155431249498d0e18924a3c3f10c4925161c78624928702f431249418b36189249fc62502a60e1249ec62504260e1249dc62506ee0e1249cc6250fd60e1249bc62504ee0e1249ac6250cee0e12499c44302e202e2498c44305c202e2497c443003202e2496c443106e02e2495c6250c560b32494c62507160b32493c62501760b32492c6250dd20b32491c7b309e9248617a84f4923f13d40dc8220923b13d42df8220923713d419082209233046405c4917897202e248ac2e30171244e1b880b8922302e43ef86e0921f02e413686e0921b02e41ed86e0921702e439686e0921302e424786e0920f02e40d486e0920b02e418886e0920702e402386e0920302e440686e091ff02e431782cc91fb02e41c882cc91f702e405f82cc91f302e437782cc91ef162c27a48f5855e13d2479c6c109e923c61668141017123be1668779017123b616684db017123ae1668727000123a616681a10001239e166830b000123961de815a91c7062c0ad48e18506056a46fc22702b523760ad88430885236e0ad859f08852366162815a91af056c3c8844291ab056c10c844291a7056c1bf844291a3056c3f88442919f056c13d8442919b056c33e84429197056c34983849193056c1fd8384918f056c08b8384918b056c3a4838491870cf411048c18a32088245fc1af070922f60ad84870dc122ee0ad819b0dc122e64168220916f130411048b58bb60882459c33b044122c627b8220915f08841c384f4915b088422484f4915708840b084f49153088416a84f4914f088400484f4914b088442084f49147088436d84f49143088405984f4913f0d7c110489d885e1b8244dc1470dc122663c186e0912f081c37048958c2a1b82449c36b0dc1224605186e0911f1f64370488d8a821b82445c0430dc1222614b86e0910f1b8403a80b8910b1b843d580b89107145c37048818dc2191c05c487f8dc2033405c487d8dc2117c05c487b8dc20ba405c48798dc2008405c48778dc2208c05c48758dc20a9405c48738dc21ac405c48718dc2107405c486f8dc21244000486d821a0882435c73f044121a60e3822090cf171c110486586560882431c0010a021b82430c3ff0001217e3a6800090bb074c000485b8bae000242cc81d0001215e000870d05992156000867f0599214e00087350599214600084a10599213e000831f05992136000805d0599212e00087970599) (ReplayFast.packedGroup 6 0x2e265338923081e01cc104843910022e1e572800e970b0ec44d284ec95f707744dd883c96b7299c4918401072e2d6a5a9cb53119a2a4a4b4c9690e2a121457d8362963f0de458f82be97070b9c0494afb92ce2bea5c0ca1b0e4a146a57dcafb119a233c2fb8257151e2cae17981ed049d2bee5958afa96fb10645be4b7f876e0d2c5bec4cf0d56261254dc93f0e2a163c1b1848515352bbe3a58aee96f716a40e84b798bc203424c7c98f08692dde128800b11b12dd637d843496e7299c36a4b6f92462dba5b8c95112a612f25b7ca670da92db649289270b592d3602b8b4c96a726441b18307090a1f4438a8b5304ad2dae53a82d096d329d44224b67885a05925b2c3f30c592d3650f84e908c22d3401f4b63936a10d258ccb1904552d8654385e696bf130c32581c0964f2c9c38a4b5d900a10425adc41115972b2c2754b598dd618c421e4b57811e0d444bc852496ab17245184b53906225945a8c3b70bee1aac1a54991883207b412782f304ad2ce653a8b3892ff25fc4c84b1b963608324bec97d0a192d3e4bf83fc969b2b3410e4b4b8a860b1c0da4b3b96761c2a4ccc97f13312d263e8883104ad2d1e00183d10b412d161158b4388f217125a0c2c708ed2cfe1e8800296330c4c58c4b3d8d760d5a59dc5f70d5617aa59cc8c51192001259bc0a514e703ec167493194e624c259ac2c70a852cae469896312ce25a41a885f716561c524c1c4190696133c355898293030edc1a584cf0d562602599c2050a4d2a4e54982569663091c2c64afb95f6095a597c6570b692c362c08b0c965b08143ed4b2b951e12142678363076e163a594c5a90ba92c9e1b1848495a32b443c74b2594921c424c9ca1f13252c8e55785a29643091c07e805509952c7e07e80550ec1262e531898a94ef29dc06d49898fc2203a4c5c32f0b9a262c0788988963b29dc0c34b1b907608f44bec11b12ff25fc4be81fe9613024435d8b090e092c6626180e307522c5e2c085fa962b0d74158824716032c042654b138b020c4c588c4c307512c3e5738542936f26dc3688036961b07d4030497b85e625ec0474b0b8f02199a584c4c30eb20ea40838581160a07d41148060960f10b42b24b058fee28bc2a94b038c3a19e2580c0550dd603f4318843d06f12bfe1bc80fd00a92bf6173811c95f7258c4b4835113371c544bc899b09092be65248923033924c647f892b1262058a57bc0c90f0d2bd63c78af38bca02c424c881495e318fc21a497f833203bc4bf836295df032417c4aed934a0ec42f28815093202c43c780c10b8a064423c84ab072618c4161843d0c3a0de433c80fd0636015409584cb0f72091c017858d06ba1f340758481130e1d144d087e70ffa0734562822a95d71c1435d4ae9885a0572573c2c70e452b961e880ec958f23d45634ae3943e0562570c1e315bf1bac0b386310db12b6656c884b0e5e0e644d483b10bca205424c80b10f1e03043754add91b60c9a56dca2112720af42cc82690fae19ac23a8a1111da23c449049ab933e26ac2c687e7121213b2447c127111e078256cc9770de603144d483b10bca205424c80b10f1e03043754ad7953a1f9a56ac5e50dd6205406084990f1e02c2569c4810c020842568c0c10dd52aae5558848959f29d4114872514360412566cabd0e452b2e16c80fb0e612b26542874f09d220024c9ca410dbd268642a89931341261e158855b060212043e686010b1a261a563c54f02a92b164748850956b23d413c8ac1156a1e32561c8f504f22b0455a8214958323d44ae839704f2199255fc9d1114e21b445c8885093e016c06981a30c76272255ec2c710912aee32b87ce957305d437c87d70b6a104255bc78105b12ad63e78657107d2ace216844e9563153c3324aaf8cae0622556c54315570b1c00a4aa985ba0f440074aa790922a96163883c935b23ac47487e710aa21e44d083dd135a0ccc4c387450b1a2a842ad4aa38ffa1f9a4d8c87110e613b43f3858d13612a863e68480953f267c21383b102a12a763fe81cc953724e449e82f9031a1d2c064497f8e2a25844b2897f151e17dc46688d3153125fe2c783b703da133c12782f312fd2a661a8825712f22a5e12782f2952b2a3c2fb4999927224f44cc4a9383da093c1798363060e12143e8871510622584548c3b7099e0d42547c81b0af125e64bc813292f725ec04449a58d8626924cfc099133d268e39089a2951b15b43af4a8b810a1eda544c52104892a1e32683ac950b03543834a8388d20602540c2f1005529fe415858694fb0ab435f4a7b884a04f253cc77709b129de0fb85fe94eb0d6404a4a738f9214c2538c2590cbd29be1e380e494db1fe42ab4a6b85121a2a534c3f5021d299e3a084ac94cb07242e54a63865a019a530c0c30de1297e228816e94bb20d42c94a5b856a1b2252cc77d09c9295e100860e94ab10a44c44a5382862622528c77b1311293e2708988949b07f44c44a4b8c122622524c989068613d2523c989010213d2491c923131129162328988948705f44c44a4185da262251fc027131128f641389889477160c4c44a398556262251bc6bd131128d62118988946704ec4c44a31845e2622517c9890c66262a516c98902da262a515c98905be262a514c989002e262a513c9891066262a512c9890b22262a511c9890566262a510c9890bd2)) (q (ReplayFast.packedGroup 6 0x27f44f9861b02ce07ac4c94bd7846e22dc18b889d17ad2f362818bcd13e228f451f861b011e031c03882ee979b140c4d7809103221cf42e2803b06ae18b45038237075e0c5c17780290b6622dc53c875514e22efc2a580610ab22e2a4f8ca6709d52f4e5e9845d104227c25e9c351099e2a3c2fb876f054627c6316808f147e13aa5eacbd517b626bc2e2803b0a5a1084231807f0ace241c5e8828504de24fc4bc89990da200dc21a87e1101e178438286bb0122064439e8787153614944b584a304d20af452389f1135e064439e8a9b076e291c54784cf06a21174410862d011e28fc27549f18bee1dbc151808f0c5a28fc2754bd5935e171401d852d0842118c03f8567120e2f44142826f127e26643688037086a1f8440785e10e0a1aec04881df0f0e2a6c1db896b094609a417b853917aa27c40c884ab15360edc4808ac511d623a446683510dd6133c20c879502a22c5457680eb09da2ebc2818bd70a9623cc55849f18bee2a3c4f884cf11860d42558c929124a2ac24e1c92b124a041c50e8a4f07d127c61a5892b124a2a3c35584cf0b4a0d445048add13e2283c0838a1d07d12f6e54589af0b8a00ec296842108c601fc2b3890717a20a14137893f12f226643688037086a1f8440785e10e0a1aec048819109560d5c0ef8787153614941db896b094609a417b866d08b2291c4808885158a073447588e917b62a2c4d785c5007614b4210846300fe159c4838bd1050a09bc49f897913321b4401b84350fc2203c2f087050d760d5c04881df0f0e2a6c29283b7069625ac25182690cda16744808a7b122a1e7c08389c3032212ac54d83b7158a073447588e9119a0d4437584cf0c62106421e879506f203f40a88055162a2bb426580eb09da091c5d78503135a1ff41e78a7b151612dc5e98a7908ce0bbc1a38765018e01842a5861b0cc626324e1c5f7151e1aac26785a506a2282450788c313852f6e5ea8bdb135e171401d852d0842118c03f8567120e2f44142826f0f0e24fc4bc8a9b076e2a3c267835102a2266421a87e1101e178438286bb0122064425586eb0c6210f41bc80fd00aa132c12382b1158a07344d687fd0902180458a83cf11d223ac0758baf14120d2c35585a50fe62a2c39e86d10a4a25ac25182690a7211644428929124a23dc4ac86651186153c5e689c30a9618b44f28b9b116e01425edc5f7119a0d4437584cf0c62106421e879506f203f40a88055162a2bb426580eb09da091c5d78503135a1ff41e78bd70a9623cc5ed80c717b12f6e545892b124a00a41778a7114f22f4c582810697b305d450c861a97af18e43b2802897ab26bc2e2803b0a5a1084231807f0ace241c5e8828504de24fc4cc86d1006e10d43f0880f0bc21c1435d8091032212ac0ef878715360edc4b584a304d20bdc22c8a4712022214562892b124a23ac474853b0d2a0f4c1a88107099e2c1450e8419151e29e43ca85f70dd6054458a8aed01d613b45d78503105218e40ba88f30a952f4e5458927124a2f4c22d86fd00c2023c03d848a97a7249c492846705de0d1c3b280c700c206942a5828b0c352f4648088d106a226bc2e2803b0a5a1084231807f0ace235437585f717a22a3c3c384cf076e2a6a5e8c907120a240c338826f101e0a142f0887d02a21c1427686bb01222bb25e7ca75125624940798a4f0d052f365458a09052a20140478037141614ec56e4bcb89fe0b0a4cdc8d711aa23444cd4bc994c61d0a4cfc99f0421269647788f10979265652e81dc953f0544486890707622a7c4d28994978f23d44ac854f02aa0a445e2cb0b02d52f0e44281a2926724b449986649783177c51587b0977f179440a849901621e3c06084ab0e7a18c4316843d13f62c7a551c7fd096526ae42a885710ea21ec4d38851135612040e68903154526ae43a887b135608425dec7c10b8222c25ddca63095d2ee6338880e976f1784382497b92f6095a5daca47143223dc31a81749737269c5cd821095d702442f08aea976729bc493892904912ec61df89e30a55264e5308992956325645584baf807a0fdc08989a106021f9a4dac4bb073e0ae405481ab024a090c01284d70e2e196c2fd822b0b0226d41d48435098615141894991818a0e64379872f109625da4cdca9313362a524c1c98313212eb621e8aff95fe132a4d3c2b10f9a18042c689a69757248c53386d4952f24a4492895d0a0e19924d9c8d713662a5c12b4ba9832212aa4d7cad902a126c64918a670f11261e488890f121a241c158898713621d1410889a10c0226bc3f3498580b22794353497983da25e4547898495eb030457a4ba787a20b724c9c68f13252e961c08a2d0f252e8e5338a071126227424a4ba1913e218424d4aad94ce281c5564b9f8cb213e406f4b9d801e08140768b98973723dc52388850c72115401b861b0c6a28640ba4b99950a2564104807310012e5e542895904121ea44004aad8dea27f424a4aab943e1b7c555898c97172e2c556898c972b297406f4b9394ea24ac4928b0510262cbe597818897231cf43164b8f83da14925c6c92309d603dc36a4b8b924a249c0d24acb94920e5c4ae8710962704ac3dc49c5858e1b7258dc285163606ac0928243004a135c38b89c50bf626f4589499b92be25941a8899b04ad2b9e57386dc96df04a45b74b5d94ce248c4028acb16b9) (q (ReplayFast.packedGroup 6 0x13ba61aca590dad30ce52c86a09863297432c4c2f95121052616ca7507d130ae523817498532a243104c2794ea1a0a612ca750209308e53a8280984329fc2b74c1f94fe1a9260eca5d0681306e52e807c983329fc2084c1794fe204a60aca6d0619304e5368808982329b40d24c0f94ba146a606ca6d0915302e54488189813298c0e54c0794c60442602ca810d69300e54484f098032a2405a4bff94fe20a25feca5d01bd2fee53f817e97f329fc2334bf794ea057a5faca89053d2fce544857497e329b403c4bef94da0cfa5f6ca6d0f5d2fae53681d897d329fc2c24be794fe00a25f2ca5903c12f8e53685dc97c329643ad4bdf94b210325eeca5909892f6652c8126979b29bc26f4b9b94de07ea48aca2100c52f4e53685ac977f2a1401f49c394b2055246ec8dd103d2eb65038bac93e3248c4f84ba194c22e825e1c8b917852db65368b6c971b299c5c64af995162be2582ca7516092e965448ba4978329745e049c993b2272256eca0915b926165448984976329745d84bb594ea1b8c4f5844495df28f45b74bd197a20c52509ca1315de1894395844295df2bbc0ad87ad08852bbe1c280cf0c49284e5098aef070a1c043124aef82b601dc2214a138c4a03d42214a17924628f44f8498b950a0a42599c89f1402205a565c1070eb21c12560c8db125224945608acb16660d825eac3d109992a3e52e84ef002a0b7416383d10816125c3d889170d492eb6533805103ca1252590ca810c912f3e50d8bce934f268424089a7048e05424c3ca630cb9265e2a788f513192d0e53183c4953f2a7c2e286eb032211e42558b43132e18c40e680eb087a261c1bc8b2102a12a9655286dc932f1bac4cb8631175a193a4d5c2c70bf92bb61f787050b5e178258ac903120a26345c5859d135b2844173866a932308d44c84b138c3a19e418d8b1292ff04940d580a912fe0ae257ac2b906e52a7e3758af5153d2ebe2b38bdb80fe2df62318b1b884214b44ce49b58216215e42b89b513362c6a42bc9691369267601d85c5135d2b6656c85c508f223ac11549a99352054256ccad902a1260e2c78983076d2d0e562822a953b2a745a1899c953b23a411549a993220ec44d4499d95b205424bbc99d12ed2a6e54d8a9d10ae214254dc8550fce2f465e88a9b01721d4c1664a9b95361b8435b80b8953700043b882cc97a32f4454d800109a20b3254dc6e1054e02e25e8c0b902460b324ccca890435268656281cd11d623a42ad87fd0e8a26843f34979927e25e44cc8435135e171401d852d0842118c03f8567158a0734483896b094609a45e8828504de1e1c54d83b70a4a1f8440780490bc2077c38286bb01220d5c0c884ab16fa2f6c5d786eb0c6210f41bc80fd00aa132c0a88247135a1ff458a83cf032212ac3758631087a0de407e805509960544123890111d223ac57684ed13562dcc3b085e5102a126405886d905960bdc15e8a47151e2f54545887914ce06dc495892513e21e245158a2d147628f42978a3f14ca0afc30d8167011e10dc4c581b1139a196453c823f0d06041a547c19109561bac318843d06f203f402a8b730ec2179440a849901621b64533866d057a116429a8a47100a27c43c489ef147628f451f861b011e0afc5238885124e24940f18167151e285c50988f314da0f3431a8175143a041c506823f082a15d454086070916100c1f74a8f948e2214493892511ee18d40ba8a1d020e283411f8415150217d403087330b592ebe5ed89af0b8a00ec296842108c601fc2b3890717a20a14137878715360edc5be87f3036e16f449f8979049e266421a87e1101e178438286bb0122064439e84ab01a2077c024852512d6128c134815706320bdc16484590eae24044c889a9158a073447588e90c5a2ebc54d83b7127e1c5454784cf06a2233c12b82f306c6121449e893915de06325d7c5f70dd618c421e837901fa054402a83b1162a2bb426580eb09da091c5d789ad0ffa0f3c5da86eb135e1cf43168a8b026e270a5dacbb513fe023c34c89ff177e023a5dac3af140e22142d986f5176a186a4c5c89f0aa20404362831d076a262a5b9c99113520ec40a84bd5948e27bc5ea855f011e27e40b381e316e52f564f78a4713e1270e047863513862efc5ea8a7904ce1a6c30d83ef0dea273c369825497ab29fc2b784110f7a29c430f81c10a960f0c1cd88b710d21d6a5dfc4ab0c62179440a849901621b644f789fb177e27f44f98a1f02f6110430d816704ce28645d282fb06812df65be834a97b7291c49f890712d6128c13482bd135e171401d852d0842118c03f856717a20a14137878715360edc4bc8525133210d43f0880f0bc21c1435d809103221cf4368803717b62f545e9891514f612ac0ef834b059224044c889a9158a073447588e9173602440c884ab132226a456281cd11d623a420c8a8f0fe61e542fb86eb0c6210f41bc80fd02a201541d88b1515da132c07584ed048e2ebc4d687fd079e2f325cdc4cf06a223342fb86eb0d5618c40db87f30f2a169421e837901fa054402a83b1162a2bb426585e501d613b41238815175e26b424c87fd01620f3c36c8b9b14ce27c43c48a3d0a5e28fc30d8167011e031c21b807117612e6e3758a0914f618b411b8bd70a962e6c4568add141e1e7c0834b9b895618c42f28815093202c436c8051177e) (ReplayFast.packedGroup 6 0x17c66c4d7d940234026bdc90b121231f26bcc93515e135de4e78c309aab292c28387511a2a35526bac04f17a2328a6b9c53b08ba31d26b8ca4319b935be6158d569adb103c6734d6b920a240c5084bd799122f5c4d14d698ece33726b3c85716b125d64b98975188135964868c9c9ac7258c62d4ae798022b9c4c54d6189d2312a59ecb3d176e15144c48313153e2c445864d5f90ca20e4447499d9662267a4e3c9c713393576334819f15962cf26adc9fd17f935664fd8cee977b22840368bbc9aaf33445694d55887e26626a9ccc715a5353e6688d4e9aa32e146678871133d353e4d18d4b190d3536427885319b5352e4388b30975f2ee45d78bb71a93314c54f4d4790d6275463448dd91ba0c6460f4d45810e30e25bfc41916fd350e6628af69a832a444698a949a7f2d3c6614d3d95a22bca69dcc531a5d34e650c89011a6f26546818d2a9a2f345c46b8b489a6b295402f8453184934ce45d88bd17f6169c5fc4d3190fa2e1443b8901199e267a697c191168a12ac696cb011a3534ae50c8c0e9a4b349454c4d2390ee267c691887d198e2b4c4d08b17166212ac5804d2195fe2c5c6904d2991f223ec4ca48d191aa2344693cb8f16ae34964af8a9491cf215c5ac8aff10fa21dc5508d199a322cc24c8c99111ce152c2ad811291cf239c4284d23936a2c4a690c4ab16b1347e51d8ce09a071f1c6814d1d947607ac0f18ce1154e2eaa68dc87d10ee269a68cccd112022b4a546c1b11519345e46a88d1083226024e0c9c110fe21f443b8cd11662242c484890110a22b4c56b49c190fe21dc550899f17af24144818ad710a12a3e53f8a8e957322145238ab894cf299c53f8bd6951b013c5464a5d94ba2702555ca6115552d7653f8b5c96df013c1ee872f0fce0c045b74977809e0f74397854b007a25da5c4ca8517112b264ab8ac8964b236c07d87c3164930ae442844d047630aa450c8a10a520dec3f64d1591b6195c1dc8b249a27195c305809c9a23221432b86f91855343e45082170fd9343646d808b1649342e46d85271649342644284591855341e442863d18553416442839d18552e5e33d8b969a0723ec52d80e0950f2a1c0984a6b94d6249c2f94a83950619ba680c89f14c20c7267fc89f14c216da67ec89f14c2205a67dca7d125e025a67cca7b125a12c267bca0714ce16ca67aca0714ce0142679ca0714ce0c5a678c89f14c2205a677c89f14c2126a676ca0714ce06ca675ca0714ce1252674ca5f08d9339e53389230871339653389230f11338e5338923029d338650f8a610dbd2b8e5308ae299bf298450f821c99bb298450f8440958f29645634cdb809e0f74397855b16dd245607d873b122933661e884a91229335e16381c51229335632b85c31229334e19489149797042448a49b58dd626d45e54b03857e2c0c18d84129663054459884ec970b2e140a84b1396260542668c151048e0ac2667c1510762109a666c2110c3613741e749a38422186c30089a29997084426e80ea96572cac12b497d85f200dc31f86d095eb0be4142897d15e9332617c803712fa165a578caf105f12bde57b82f897b70a141f78bdb0fc201225bcc285073e2bd24c4c98905092ebe5d7826f05092df65be81df020d25fe4bf851d03812c6e0e08b7916352c5e1158b1701c5331e01784ec96772cec1a84b8f971e023a59ec061167a26725bdc71516f60632594cb290e2933163a5818c969f2d3c0c64cc3806e0e7c2cb4b65806e1bec368485790ae2d9245fc5d30fca22fa458c5d3094a22c24e4c5d307422722660c49d0a9222fa65fc49d03e125ae07d868112d52d5607d8b54997b03ec423494187a205a44a04a1187a2184c5084cbb87a20a4a65cc3d106b532de1e88360996b0b1c16d894099670b1c0508a1099630b1c0ed4caf858e1b32656c2c70c512f0e057826b178532ae05787e8995302bc0d648d98f6a1b9c46c4ca78f6a02b445f4add8f6a0fac56e4ca58f6a1532490c44d0caa2482489c44d0866244a651c44d028a2842650c44d0ee9327e226880291bb0b9c00e88dc993b0b9c251896a99370b9c30c891299330b9c20b4c9785ce04fa64ac2e70af5324e1738354992314a433a88be991f129c13988be991b129c0df8adc9917129c3948bc29913186c1ae83ce990f186c3e689a295471f9c2a58301022526463f3854b15462642642c6570e6e25aa641c65700262502518c6570f3628c2640c65708ea248263fc6570416244a63ec6570a7e284263dc6570d1931e632b838898ef1a1456e4c758b4a2b72639c44b11b127b613e89ec98e306f44584c6f87ca22c2636c3d9178531ae24f8bc2910710144414c6980b62722633c10312d5319613f896a98c70f9c4b54c618dda250262fc70f124131760a5891298b71e144894c5989ce284262bc6c70fa131560bb878698a71aec0484c5186ba03aa4bbc3f712ed2dbe3a28977866625da5c5ca6d17152d365308b4c96b729fc5ad4ab594b22ad2561ca5915852cce5308b32972729fc5c94afb94ba28bc5168afb16dd2e7e52e8b9e911f29644474c4f94c627f40c18437095d2e0652e8b8094eb29d40024c4d94f20da2625ca8510013126542855c988f2a141824c4595160672621ca7f00a5310653f829a94df29bc1244c3f94de0eca61eca6f0ca130ee52e87c4987329643c64c3794b2)))) (q (q (ReplayFast.packedGroup 6 0x389e6c0893d12722d3c4be4b339656047c0398b329c4b078c5d54e239656144c25f8b329c43047c03989789c3f0ebc54a4e1d8bb2190c4bc4d079a0e2b2a70ac00f196e23d470a4c2d8a0e30b2587c927124a25645874e1b937634aa683ca53152e141c65b8d0a973b255c5258d149c2b153c5588b9d1c292c965928d06985730ac1dd4b1591e6268422d80cb161a2c546444e198eca2b1270bc8f712b2249c4948925053a30fc33286171c2b0cc44bc4e138a76230c4108e129c1b38345954e13941631d2708cab307c1383e5298b249b8723d433d8ab11b8631026fdc9a11912272c6fd4e0d8482075c5994e099c122caa705c03514a63432473c86d11cd36d66da8ac49c131d3c3d48b329c0f26fc4c64e0596162e5a701cb2113152a3e30f8a590a462a3a700c78b17d92c561458b149bff187c3348b8b85162e2a455c8ab010e04b45598c38961f0bac4c58b0f181937f65b38c2b145627c26fdca0517f937e643481e917c937de47b86351b1e37d665b8d049be70ce420089789be31d3c3d489789bdf28ec4f84ded8c6a23dc4ac8d8f03f218146158b0b145e2e5c59289789bd72d9c4f84bdf88c219a45ef4d6f9342355c6688c89143223dc31a8d6f03f2299a6f4cb59095606446298bb71312258c4b38d9e9a932c6c5af8d489bcf21dc6cbcb59095606446298bb71312258c6cb4dd380e6047c14a8da29bc321ec43c8de1176227346e94d3b90f621e40db8dd91bba06c26cbc9671b2d36a66d48dcc9637151418989af16362d7c69d4da781f2329428f8bff17d2140c29d8b769157249c4948087115537066e087629ac325646b048e793a618346354b2f90ee15141898c53176e2624496892f165d2da61e98b6894df1514189892712522edc5af8989125e30f42b88a6e9bc7241c6f148bb917a22ec5fd4857935e268442b8b9111ce06446298bb71312241c6d34dcb9b76372c5ac4de59b7220bc6288ccb19a2241c4808aff198e378e43e8dcc9bc328045fe4ddf939636626cec0ff1b392db66738aa71afd36762308d9d16d92f4e274829d187d2cde66f8b3717a537764e68ddb90d62dea6ecc14d1761375e08f898a9bab05ec6bf4dd3829a06c26e8cd6715fd2b366248acd1afd373e4868dcd93122d646e5cbb70956314c0c84b7d94f6114c63589d316f937260c884ab16b22bfa6c9cc5116b2364a6e0cb0b18952cbe4338a71125605cc6d78c6b1516274c6218b2f161130465b98927124a304460687fb150237026d7c7f3116e219c6d78cf49b8f29ec2298c6b13a62b2a6e2c0871385370e55d85b49753360c5de8dbb176e2ea25a6c7fb1699370658f89fb19e136de3f985bd116e21a461988991b6e33ac6af89e318d136fe2de8869186636dc6af8d4691bf329443b89cb13fa322c67a8bad11be23626deca2f180136ee4cd8969131136e64da8b129b6f218c475887903262dba455c4e9187d2f7e49389251b3a30525eecbdd11562f7a5b1cd8118aa24fc4c18d17164e2d645b184ab0322314c5db898912c6259c5bf4db590ce2f926d9c09b137a2d045824db189c62792507c365141e31d24f2c9cb10da31aa44ec7f31b2e22746638ad313ca33cc67b88ab1b5f278c6354dad99ea22cc5ac8b1e9b57259c4b1853b113936a64b3896316562cce5998a989a5b26846d28aa09b4f369c4868d2d1311369e4d08aa116b22bfc6d2cb3110e2355a6d1cb57171e2cce4668a94916320bc6668c89114321c46634d9990da1f4c63549e59b2e1e543f9886d0fa631ac5f389eb13c6239467a8a95115a35cc548489d9b2e1e543f98be70a06227454a8cf319ee2a4445689e518e9365e22e82a31b3f2a545484aad913a2f9a6d0ca79135e26845b9893f1a3633444d38c891b42346c53c80cb0f4e01c45568d9f1b2e2cf2556cd8316e62bcc4d7893f164e163c4c187f3155a314c5db8d9913112ab60c884ab172227f45568bad19ea36640c18a8b08ba26f459e8adf1a4e0f8c4ac8a39114136865b28d85164e26244c18bb70202314c0c884ab17222d646d08b3d07c6299c04d8b3511622a042308b1f11662cca6d0ca791256249432089bd160a1c4c65b8ab09b3f2ef468d89af16e6249c4958925131226f45db8b0518a61c4c0c88b2d09562e445ac88b3163e0f8c6cf4bbd927a24e46c34a67925224944ac86649b3f156460848b1924e249460a83cd1819228652782eb15cd226e434888e97c321ec43488b7140e2f8443d887910d222dc50388991136064c67981b101f209d465289d9114222c428f8d9e97c32f842b485b1102232a4652808319ea299c4f087a51779367e3d28be69b3b2cdc66f49818832117415189809b3724fc59389830b7a22dc5f24d97927a24e46cb4d99927a24e45a78af09b2f2d3c5784d95920e24fc4c18b2716b22d8c575c4ab13122bac0c84d9395fe33426c8c869111d363e494892512b219ec3324ac591d62b144bbcaa3109e214c42a89769b1b21a443d88790b7a2f7c0c981b1139a2dea6c5ccd116b22bfa6c4cb4f12f92a9651f87090a2626645528d6c9b0f2d3c5784d85927a34fa5d4cc5317522d624dec9bd062626bc5be8acb1a7734ec4c44d839b0224f449c8d4296cb360449e8cc516c936064d78bb9175e2edc69d4c2d925624945298c2c96f710ec6344c5598aa24f449f8b7a9aff07ac66e4cd992b6) (ReplayFast.packedGroup 6 0x36846dc854506262c446918d9712b21e54495892517c22b1447a854f115636cc496896312ce2a7c6d58933113a314c6f4809b07a62b2c2818b4116ee2ffa5d9c8f511552dde53c8b049b6723d45de892b124a2c6c1188be717fe29ec1e98a791b662ac246fcdb9105e26843d3845b199a2f3c4de4bc5932e2f144c5487f90fe373a5c9cda11b0231545a48b9316c62bfc696890d19a2314449f8983164e2d9446f8a71177a2ddc4ac8ab5158a035c58d80e909d237045d94e1d93c633d25c9c8df14e236845de88570a8a0c4c6dc89a102e62e4c57f8dcb16ca387443b887113ca373c4588cc718a236dc4738bbd0a8a0c4c0f48b2e9b6f2b1447a8dff115626bc0c28d489c3b360462a8bbd15fe25643f98a711692368442b854506262c446dc882f134224945698ccb1c3a25643f98a711b422ef442b8927125222dc0f480d7135e36dc4868b1b136a03a45ef84c909d233d461e8a8b1b8136de6dc882f1b42332c4d08ad3177a215c6db8cc69c3b2b1455a88f51a46331c4da8e1d15161a643d488ab134e22cc5818d9b153e24cc62981f916be2acc0c289970ab226ba5c9c8df1b42389c4d08d5711ce2ef4696890d137a33440b989e5191237346288d1b0dee29c44ba8b7d033e2b145c980d701d22c6a597cd5d165e37225efcdb9105e26844f789fb13fa2c0c5ef8ccc9b5f24345de88e7137a04044d0830901d22e4c53d8daf13ca2a2c6448c1f169630426b1c9fd19d537364868dcc91bf360462a8b491b422ef442b89a1127e237c6d08bbd134224fc6b1890d175a23d455a8b65164e372c57f89590a9e355c291886d11ce30e44de859d107e05ac55d8b0b152e2ac454c8d6514f6230c1048c6b189627ac5458c74975b2ef46d08d63121a364c2de8857158a21a445b8be491bf10644c18d1716c62c9c57f8b6519a2355c6968c5110da24344c48bb718a60644255867b156a2b1455688b70ad216c44088ca511be32245918bac9c0b18344e98c8a96ef1ea43a78b7e975b24344368d8118aa345c20c8b49177a33d45d68b5116ee0f2c271801f19162e3c4e98267137a114c5c94b2390da2ef45b98af3125624944f789e313fe27cc4fd8c8b171e2b7c58f8a7b0c1a099c0bd89bd160a2c8c6bf4dcd9a36373255ac27911ea24fc49489250a462ad461c859d02d638146b2497584f223d45de89a1127e24a44928aff1a36355c291886d16fa2ad461c859d107e2acc57e8d6515760f84026866512ea247c0374c178f522cf63a78d9e95d721fc6e64d939b7220bc6658d9310ee2baa6b1c7f3036e16f46c08c55169236845de88570a8a0c4c5888db9134223ac4748d231a5a26d457f8dcb16ca19ec6b18bbd1b4215141898b111a4626d46968d8118aa2d244ac867b15fe26846dc87f30b7a215c417892510e2332c59e8ac511ea387454586990f52269c4598b031b3624b4497893303f22aec55985b5131a305c347855914f2333469d89ae9ac7331c6288ad310da2df455688f51156363c0fc8605196e2acc5858d63131a2e5c6e18a8b0d322c5443689e313fe31ac2718b56962b33d44598b030d1e156445889af139636c46ad833716ad370e47a8d8f157616d429c8c970cf6370c60c8cfb874a33ea556cac5116e36d26cdcbbd13122edc629819109562d624d3ccf319ea0ebc4d34e1d9c3a24b44978dc29c3b2ef46d0854506262c446918d2d15fe26245db8c53032212ac5ac4b3d977a215c45b889a934f27fc54a8b8e96fb24b44c48b7c9b4336844d38bbd110a37943b28ac511e6241c2378b1b14e222aa4d3cda1134e2a2c5de88851bca240442b89a1154224fc59e88cf11a6360c5d48b2715fe163c4c18e1d16621fcc3ca8d271b3627fc5628cf7162a2ab259ecda1134e2a2c4808907177a215c6c08c5513422a845a48b3d1c5e36547178bbd10ae269c6d08b3d11e629fc5458901120e24fc3ca8da9164e2c542a78bfb1c562fa44de8a7908b62e2a6cac4191a2e36545c78aff13fe2c545fd8b31137a1bf45068be91b4e147c67a8cf7115a0ebc56e88d897172e2c4d74da98fe62ef44d08aa113662cac4bd8da91c2627fc57f8a9919ee2cc44af8e1e9c5f38744d34b3d967a36864d38d81127a24e45a78df112f9269e4838bbd127a2d3c4428de51b0224e46f6897d134e29c43b2846f158a2c6c47988aa934f24f45a78d8112722ef442b8d83175237b44be8aff127e2c9c4c188851bca366c56289a7162a36826cdc8691b3538b66f18b309c57241c5de8bfb137a2d9458a890110ae36e44d081b71b422bfc6f18cc7191227f44e780cb17f92fee50e879f1be936863ca854f11ee24044838bbd13422a845988da11c562fea58ac907177a29ec1e98df5143a26f26d0c9a119a2322447b8885120e2ef46d080cb0f3e26f24d3c907177a28646fa879f137a153c48088850a8a0c4c5888db90f2a269c3ca8907177a28646fa879f137a0cc44bc8a7b0a9e256447b88ab04122c6c625823104be2fec559845b132e0a2c4d749a7934e331c57f8b59095606446298bb7131234cc53c8b149beb23dc6fa8ab0967b2ef44428de510ae2b143b288691b0231545a4890113422a8459e88b70b7a2f9259ecd171b2a260457f8be1166126be2a28313162226bc5868d2f167938ae11888ab16352f7e3fd8bde9a4b2cac151845d1a4938a645989fb1759)) (q (ReplayFast.packedGroup 6 0x325e5b28b271b962bfc6ab8db511ce22d44de81291666256458f8ce5147616645c4892f190932be4c18b2716ca32bc19c840116fd32fe5de88a1158a36844d08aa116e624fc65f8da1100a325a65fcb65164e372c4c18aff0b7a33446968b311b222c7c599893f164e260c4b48cfa9c3329c44868da1177a249c494812901ae339458d800f09922f542748c3e995f2ef448689011b262b144d08b6315fe355c4338cd1083224ac4928caf1022012c70c8e05197e26f46fd8b0501ba2abc2da8c1918421d1c1e58e0f16fd32be4d0890116c62bfc6ab8bbd121a364c5628da116e636d445a8129163e19ec4ac8ce514762e240078599107a2d9c5bf8cb715ca32ec65783e1072e2d6c5ce8d15131631045338e0b08c211f448c8917123a31340ea838315f537ee53c85ab033e37ec5c7492f8a0e294c68a4b7d977a24344808d93158a21a405b85bd1b4225645be8dcd125e25646d08869136a24345de893f17ca22d45818129147633945c4800f057a2d9c6b28ae516b6262c53c8e0b150238044de492f935e36345f24b7d92b236845de890d1202364c56288690b7a26845b9893f1256249457f8d1b1aae36d45be88e7025222d44de8ce5163e166415e8b6714762abc5c4892f160936364da88b5160604a42308ce514df2e1c4c548819102373a497ce0b1ac92afe2de8bbd121a24046c98ac5134219ec14e8b651636372c57f8abf1aad37ae2de8ac5157f21cc43a8db517ba2afc38c81b09b7f29c45de88a1158a36842a28313162236e44d08aa11b7e2ef44508ac51bae34b457f8dcb16ca21f45388bbd11422b1406b8deb125a24bc54f8c4118a6125c5ea8a6e9bd72bfc5de887d13122edc629819109562d626dfccc716622bfc6e58b651b1e348c569886716fa05cc0f489e5135e322451e866916b9375e5388bbd120e07a406b89af163623dc5de8de3120e25646d08dd709d222d46258dbf04be26f43cf8dfc9baf36845b98dd7163e37ac12f4dd792b22dcc58f8b9908c2375c4bc4cfb9b4228ec2de8bbd12b22ab44f8800f15ca262c67d8da10b7a2ef44d08d8d19122f7450b8a570786003c58d8cb717aa385a67dc461135d364645a889a9bd728ec6f54aad977a0a745564c979b02315464b8b48955b2c6c1e18bdc992f363c6968aff16c62ef42a283131622363c69189b51a5a256433d8da111422b146dc89a10b7a21a464b8bbd11422b1433d8d8f0b7a21a44da8d2d12b236844ef89af155a003c4f88a3b160622d46c84c97998e2b4c6da8b7d116a2c0c51d89f11712003c15e8b6715ca325c1f08c4b183231042748cfa955b256433d8ae513162f9423088b51605277e43885bd177a15141898b111a4636844508ac51b7220bc4d08d8d199a2f7450b83c3001e2b945ea8c4b14de13a46298a9f1635363e6d088f70c6a37f40fc8d8e914336e462888a11bc92cb6596800e93c327844ef8c6e9c332ef453d84531916274c4de4b93925a24bc6204da19b422ef442b8d8113422dcc49e893f12722e4c46788d31b062ea45a78969164e36ec57f8d930b1e260c5db8cd11aae34b42de8c5311ce06444de84ab1c3224fc6c18b27130616f46d08ba915fe34b44d08d5719a22ef44b48d9310ae2ab46c1893f164e260c6d08ba915fe25d46964aad955a2b1453888b703d2035c4d78daf163538664be8d990fa638644eb89e31396322447a854f0a4622ac61c8b1b107e2abc5e7846f1a4e0e9c6cb4981960e30725c9cda1177a215c6c08c5513422d245c989810f2a1fcc2de8b931b0231545a48da1177a215c6dc89a1199621dc4388d990fa626d44f589e31396271c6f38dcf19ea33dc6968cc7116222b44598c511ae62c0c70c8de914821a3c4728d9d17ce0d1c4d749c799962e4c6cc89cb13c6275c47387d310ee1fcc2de8da1177a215c4d08b7315fe33446968c51191224344c489bd176e314c0c884ab1c32296447a8523138e23d46c08c5516920a8c22e83a70a9e349c61c88bd179d271e6d68d9714ba0d1c4e3498196c62bfc6688d571a5a3144486898114e21d942378ac517662c6a4c0c90d0fa621b46c08c5516922d8c57f8cd118a2260468b84191c3a24343e9886d177a2684495892507be32946558c8b0a3e27ac4eb89d313962f9c5f489bd191229f41298a7917b60a1c63b89b9152214545298aaf184d387670e852313022d8c57f8cd118a2387447a8d8118aa345c5de8989176e314c0c884ab08322dcc4ac854f187220fc00a816b15762af45858ab11baa33d467b8dad115a2d4420c8bbd11b62dfc1048c4b177e190c2308b8f135e282c2888c8d1a652d46548895f0a0e2d444de88e513a62f9c5e180829a670eac5f44dd595e627bc4ff89f313f62e3c56f8dd5163d38765568ac5116e387263bc8c318ed38762d88811194a387464548bd968200526cbca590f2a1fcc5f48dad14f2297270cce191559332e5c98da1177a36e441789a11aae2b4c6658d97121a22f4538876508de2b145d98b1a917b2ef44d08da11aae2bfc4868db9105e332c3ca85bd1726360462a8b4910ae22f45de885710d222dc5f248bd958a23d42a78523187220fc55d8aaf156229ec6e788bd1a662f9c53c86971516234458788df135d365e57f8b93177a15141898db9198e365c538876508de2b1447a88ab1a91365e5de88571b0231545a48b931342) (q (ReplayFast.packedGroup 6 0xcd442b8805142e16645b383e1172631fa53fca7f0cd2286455c4df7943237da592cda113422a846688b3118a2115456249758f16116c5f64c6b84c231aa6fac2c116d536865d48aff19a224fc6c18b27130624f45a78da11b02268449c8df511ea153c4ba8df511ea36847108e15164925d66968d5712ea2aa44be8ddf191137d66fa8ba915fe334449f8d83164e260c46588c5177a37946d089a116e62b1470c89011aae22e46f589ef147628f458f8c89113e272c4f64deb9bd6360c4b48bbd127e2c9c4c189a117522bfc6f28ac51c3224046ab88e7137a3684094895917562e242cc82bd1aca047c4974deb93422ea457f8bbd1bca2b1470c89011aae24fc6c18b27130629c414e8deb1a91386649f8d83164e260c2de8ba915fe2ef46f28da113422a846968b311c42375c70c4df59bea244c6d08cbf127e23d40948523187216740b58ab7161626c45cc811f1ac92aa62918aef155230e26e1c68f19bd350e6c0893d1272350a6fac54f197d244e65f8bbd122629c46fa8d2d15fe372c6e18b6508de2ecc6a44dc39b8637d665f8da11c2a37d2489cd8118aa2d244898b6315fe34b465f8da11c2a37d465f4ac19b0224f449c8cc515ed244e4898ac1197e23ac474892511ea2564450800f0b3232dc4998c7e914332fc47a8913158222843ca8da11b0231545a48bbd1b7226845c58959197e23d44898ac11a5a2bfc5de8545062626d44d08db911421e540db8da11b0231545a488ab1bc22ef46a4823112b232fc47a8d8118aa2d246d08545062624ac4928a8b1ba636cc5f38bff125a2a7c49983d314f2144404d8b411611378650b89f119ca22c451d8a3f081e2c0c5ac8de1095601c406581911b46341c6294b8b998e2b4c3e989e51162285c5458dd317d229e42888b8a9227153c65f4b259b4227c46728a2b145a103c4bc833112ba2c92712ca331c492b0665f8da11c2a37d2450cbbd114234b457f8dcb16ca370e65f827911ea23ac474892512b2370c0078599196e24cc63f4dc384f223d44558da1100a23ac49f88e919ca27c42078a2d1b862b04496891318c922866d08cbf1c2a37d2431ca030bea33c26facda11c4233944f8840f145625e41988df4997f2ef465f88631bca1d945624de598a237944508cd110ee373c57f4d9380e22ff2431cbbd10c624344808d93158a32fc6c08c55169236844d0886917aa16f44088ca908322d8c57f8cd11aae1f4c7028c8b137a27ac4eb89cb19122f3c1dd8b6715dd2f565de8863121a24046c98ac5197e360462a8b491b4226845b98bd5177a218c65f8d8118aa2d246da8dcd10fe22045de890d1202364c5628869136a368449f895919f625646d08bbd121a24046c98ac510d226d449f8be517ba04a445a8b0314762eac61f800f0b320af45728aaf1be61e5405b8869177a36e441789a11256249425b829d16361c640d8843b18d2351c4e689bd199a2c1453c812111762f6a6f9cb891aca37cc21d8c691a8e275c61689bc9be7047c0d88c4b0e3237ca67dc9af01fe04a467d88b51b1a2c0c08f8073147635946914db5977a218c48689011b262b1465f8d8118aa2d246d089a116e624fc57f8cd11aae36d447387d31b3222d44de89e513ae2c7c6448a3b15de166415e8aaf185a35946d08bbd12b230fc6c78b8897ab2d8c57f8d571b6a1f4c45a812912b22c7c51d8bab001e2f545bf887510e621a45de892712522f7452b89c903621c645e98d4896ff26bc07f8aeb17122dfa5e7cbcf185a2e3c548882118ed2dfe08f8b7e9393274421d89c918d9348e15e8baa99f72f945624df389d235225edcbeb03862f6a431c93f10c62ef44508ac510d232fc6c08c55169236e44d085bd1be62ef44508ac51b42388467d4df39a5a26d46f98da1177a15141898b111a4626d469688a1158a16f46c88b03147621c457f89a11b721e544178dbf1516374c7098de90a0632bc5ff89af00e236743fd8ccc9b7f25646d08bbd136a34b44508ac50b7a36445818a3b13e2003c5728dbf12b216f45de88a1158a151418989df155a0a745ee8a9f07862afa6dfcdf9135d37ce6638ad31b6a1f4c6f988b513ca2c0c6448c3f135e1fec6ce486393062c9c6c14b2d965a3032575ca3b08c229bc4f84e199b4238844838b731b222ab458f8a3b1c3130fe3e98da10f2a16f45628bbd124e24a46f58bdd14ae3524274829d187e04b45b389f11516374c2888be89a9315141898d489bf303fc230898a957f2d7c6294cfb99f621a42de89b5177a37cc55f89b50b7a36846fc88f7120e2ef425b829d16362ef457f8aeb136a16f44348da117ca2f7445a88630e322c0c0d88a3b087627c46df8c689bf3386451d8b03116a37e255fcd8f1c3133ee48385bd177a26845508b7319a22cc46f18d9119f62c7a6c7c0ff135d37ce6d08a3b160622d45f24e1992b2368447b89f11712003c4bc8cb70662299a6dfc59913ae3442657c5110ede2ffa575c90715d532fe5de8cbf195e24344808d93158a36fc5de8caf121a24046c98ac5197e36844028e189b7f2d9449f8b271b422ccc70c4caf927e32bc5b28b27130632fc6d08b331b7d32be6c08c55169236846578b6315fe34b46f98d8e995f32fc6d088051b7d32fe65f8d8118aa2d246d0893f195e2ef465f890d1202364c5628da113422dcc49f85bd157e325c6d0880516f9) (ReplayFast.packedGroup 6 0x23a40b5898d186e23cc2918c5c93132c2c49188eb127e23a42ce883f174e26244f88ce5145204a42078c5b12d623cc4ab8b41026a32024c4c8eb127e23a4710811f00e6359464d4969931a30dc47985231a592c0e58189b5127a24e45a78af09b6b36846da89a095cf292c4ab8ae696072c0c49e89391b0d2bde49e89391b0d322e52f8cfe96072c0c6458af712d20a2c4d78983136626245db8c53032212ac5ac8aff19f625d4459885711ea2aa450b8e151a5933ee4b489b313122edc629819109562d6457f89a119f6355c6f68e269aa72c4c6a9491192d224424dbc9b7177122c658988b095eb25a457a497d92fa2ee262dc96918b5326e4b48c9a998f2c4c663496b92d225aa631c96918c5319e4b48c6698cb25a46324c9d92d23272642c969190931764b48c5c98ff25a463f4b7992d22de2666cbaf19992ca65a48b289be725a44c44af7927e2c9c49e8cc515ed25d64ba8a811be525d64b4834715fe02dc08089a119e225d44fd89bd10ae21fc5fd8d569be72bfc6d089a1154223d44ac898b04be2acc5b38c39142e148c42b823716612dee4358b7a90ff2bfc4d08aa110e221fc5984c3f93f622cc6784cfb93422a8457f887116622ad4713487f91ea2aa2645cda1134224fc5458c8b1a862a4c59387f310fe227c67d893d1272361a67dc8571b76281c4fd88b3176e33b46298891032212ac5ac8aff1a3222240e789ed1c12389a440c93d12722d3c578487f96e62ea458f4db5839e08dc68c4d41839e3462645cc8b127e21f45998b26991724f46454dd39652374c5a44b339666047c0398d40931f233c4698d2696072ef45814e2d9b4226846e6c7a30dea346255cc9a11b42045403580c71ace2ae2581cda1134224fc4da889f1b062a4c6dd8b27176e314c0c884ab16b22bfc6688c8914022c0c4808d57117222243d189ed10ae2ccc47a8dcd174e148c61c4dcd801e04a46724b0396b22bfc4d08aa11a5a2cc46d086f510ae38840638ded1b0126d64da89a115422dcc58f8b031b9a38b46964ad39626368456989a092d325a46c1898e979f1dac6404c8b998a2bda702c4fb19a9336652a8cd891432564450498f938225a44c74b5d947a2d7242ac1e319cd34c6526895515cd34be4bb885098d717446354be794aa2f9a582ca4119bd2da64ea8011141a1bf45b449498ab2337a6c9c9cd140a364a4ccc999129230025a0c957189532b66568b4112622c124c8ca9b132131565508bd515e6333a509ca9d15b221446a68b4516c936066c08a9f138121f643e8b2914262d2257bcbb916ea270449c8af696530c1c594893b177231544e08cc516e92ca65dc8c5513822ca45ba4baf905e2c4e4da8b1297732ee45db8c53175e34bc698485390a6213c42a8cda9a0f25642748d0699532a7456c8bb29a4321d443d8d211a312f565688b171721341e6e98b86953f3324661892d926a2d3a5f3ca1b146136ce43689d116f5283e4618a0e92572a9c66e49e9830a1ce45f84ad38dea2b4a566ca35159927864fa89e09c3338640ea49e18d8a33ba637c1b70b7a21a46198be510b6115c63789e113d230ea5a9c8b707362d4a5a6ca411699378659f869f170122ae41f8996972710dc5c98b8b91222eea499c95d147a10041cb8a170b3220f468a89bb145e2652450c67b131532fe4988c26938327045db8c53153a2b644288cbf1a992d8e412877319052ece6a68850922729844fd8dac959f35344284c2b91ee28643cf8c2b159d24462d18911122526c61cd8cea997f2d145b249138b462af44a98c669baf2d145b2492f90d207a44474deb947a2e325a9cc33113233aa6a0c8cf1a812a4e54988cf16a5357e45a8d5e9c332bf4164487d8b1e2c9a5c3cc4b170e339a486c1cf046e267243bc39b066a267256bc95906de2efa6a9c0c700d6354a569ccc70f462b4a483ca6f19cd24464ae8c809aef19046bb490f9262308a4e0c54506262c444e08989121e24444288d4d120e2c5c2554d4d9a9a215456b49c193822bfc5ac8b170955241e550890710ee21c45ac898915fe24345984907920e262443e8b5915732bfc68c4907920e2c046ab4b3b920a240c6a688509a3334645504bab907a2eaa62bc9f7057630ea68fca3b1a3d2a4e4c18419060e2c9c5498c5712c225944698b3a96a710645a94d1f9572347a670cce11573097466e4b9393ee10dc61d4de391ea09e44c64d6f91ea344c5d38a3d001e2eaa689c3e31319276e4ed8d129bf325646fc4a7f91ee18d43998a7e9a7b34f46c44ad595aa36225b2caa11a7a333a5ccc2c118d1254e4a9894f19012c964ac829d131527b646288cb13d93626667899e9a9b353456b49919a9a2642698cad51a6136066c0893d127236226dccdb917322c926fbc50915892e665d48afe9b7336846dc89a115422ef46f28ac517322ef46f28df715892e665cc8da113420e6c31c885716ca36ec5db8c53032212ac5ac8aff19a234b46448a19147a35ba5ccccc71662322457f8dcb16ca0fe42e8885715a628f450c88f71c4227c4007859915ca344425b8331173225e26a3c0111a8d35be47b8da10736215c71089f1001e16645728d11096e0cc45cc89789bef36846dc89a111d623a433d8df70cf636846dc89a111d623a4438839b1ade215c57f88051bc622c450b859916ce0f845c98c7e9bef331c6448df715a6))))) (q (q (q (ReplayFast.packedGroup 6 0x320a4a0c8eb128132d64758cb498b323ac62c4af195e22702508c8eb142131f64758c7c968b23ac5a24c259436336402f87131849381e5b389f09937257468a4a3193b628c26c2c6fd17e52d565798cf9927e3542510c54f15ad2b6e5108ada9c0b256c5268e0495b7166456d88fd91f223f45184d3781fe2b5a480c901147a28647128d3694cf256c52a8bca9b4323ac6d04c7b95422cea55dc335133d2aae0f98b74927b242c686c97710a122ae2a788f51a8936864828903194523a6475890b1212328a6bcc45316b9260e4c18c3e96d32da45654b7993662de2593cb27138126ce4e08937136635e258ccaf513da330463848d791d6235c5ac8b791631352e58f8ccf15422e1459d8d88999b33446448c87199a2ecc6a54ab59346322459d49b790e621e44cf4b19963212aa6e8c58f198935964758bd49c2330647088d449a7f34fc4e04d879b0e270262ec8eb162d23566d28990909b24244818b0196023692427c84f109a235411b81cf11052e1658f8b85199e242c4848aa1159d267e68c8b3b133e2cc449fc90b12122b3a687c8d3119a258454c499d9a322ecc59d899c98e3343c6384d8396b2097c57489a915e62c7c49ccd7f15bd246e3478bc499272cd465683c1181924b65d98b3b1aa1260e080898319892ece485890917652bd64c18cc593822c9e49b8d79950e35e45ba4b6f80d63662433c957023e262a5e3c93b06de32144ab811f188d2a1652c8a85178d358614e8d6098d7219c6354dc39482370a5e8cbd116dd276e47e89da96eb2dd45938cc4950f2c9c25d4bd78f4e2ec2573c5d915cd34c620f8d309aab25746aa4a5d94b229725e2c54f17892f9e5108be69a2723d46894c6b93a631aa6b7c28b1add2b262dc8ac896672ccc2c74b9d8bb22e72666cccd17ad35664598d58999b33344294cdb9536336a59dca9b1675326664c8c9d14962a1a6d2cda51541261e47d88fd130d2de65bc892d15e924de4e089371276361a51acb851b122d6458f4b8590e22d6458f8b84969b2a145a64cc791d629044778de30b3a00544d689bb1a512dd65ba89c191d62702666cc8910e621e46668901198d35fe51a8d7e91d723ac6498a49123624e46c1893f18ba1a3c4cb859d15fa35942918209009a01ba62ecc93148e317449c8dd1156a26da475cc93148e24e46c188eb11d2368463f868f1155324e62e8939192624046868c931202256449e893911ea360c52c8a1f11d629043478997155620fc0b58abb18f6320458581eb0a462ad453381ef13b6312c4b78cf9143629741928b549a1b374455a89b7936e36146864c93927a24e447a8d8311d623a46d08a410d1e265c555859d002a324c64d89bb03d628647038d031329368662e8da1134234b442b8e2d15fe2ae46f88dec957326dc55c8237198e322242bcc5d177a215a696c9a118ba34b44588aff15a6359a62ec9391b0623ac4748c5d1b0624e470a8e211bdd317662e868f1aa624f449c88f518b624f449c816b156e262262dc5231871354e6968d5315fe26dc4028def18fe166262ec93d18ba24e249ec54f127126de49e89b6927324e462d8aff1b962b024dbc9b71b0a372a49cc93d1272322a62dcc5b1b0224a448c8d831bee29046dc893f15de166415e8ab711021cc44998df71b722bbc55b8731057a22040078cbb15ca32dc2cc81291b06290449f89590cf62e244c58c8507060e5c48e8a669267256433d8b89190a0e5c4998917188124665de8856923b310448e891903a9343657f8d0c910324fc20083391ac9343671688569bfb37f46864d539b4226846a988b09ba326846d08ab91912333466881cf1ba12bde3fd8b049c0f23cc6c18a410d1e381c6954d839b062bdc4408db916e62bcc49f899b152621f4593810117522ef46f289b5135e36ec6e78ac5176e2bfc45a8c5318b624a46fb819110ae28f42558cf1140627d456f84c71c46233c4698d811a4e19a42af8a229c47131c51e897b1c4614f4511ca23107a338a511ca371445249e1cb8c6497532ea45408881127a316c4948df7169e2bdc4408db9124e249449c8af112fa26bc42b87330cd22cb25d4cba915fd2bde4408db912022dcc57989a1127a24e457b8de5136a2b1443481e9116a386c57f8d1b1aae316c4948df71be6215c51e8bb718a606442558d43152621f42de810116062f6443189e10e322b845a7897d1a9219ec6834e1b95ee386a6fbcdb9120236844d08cd11aae31446fb8c88925336e44808da1134233446ab8c51066a2b12581cda111122dec439887503612cb65968aee944726ac4dd8a2298b736e44808da1134233446ab8c5118b5288e3448a2298b717445624c8b969e2bc2511cc1d1446322c4c348818a9e22045de8c5b11022ef4581893f125224946588e1b15fe36d45478997158616746b287a912d2380a658c8f511022ef4581893d1272263441f80151962344449e89391bfe2ea457f8db5169e25f2688cd111b6a2bfc6e58d429a232a3c70d8aff1a5a28646f889691a222c841198c3712f1316e7168e1b15fd38b64d08cd11c5a322270dcdcb1a852a3e49e8939169e25f261bcc3704122c2c6244bc592b22f12701cb03127a24e447a8959132e37fc00a816b19622c2c7014969948a099c4b48a8f002a386c696488191022c0c62e48819102215a62ecc37156e26244cb4c3791d6) (ReplayFast.packedGroup 6 0x27dc15d8c309aaf2b7c5a185ab159618345fb4bbd97922f544fe87a313da2e544538a7919ea2a2c5de8d67148629fc6bf4bbd98ae2b7a5b6c1e316d930ae46b8aff19a2314469788d496df292446b8aff199a2bd45b78b7906262ed46298a4911ae2bfc6668c2b01962b2c58887a7161a02345de89b719a2314443d8bd1029a219c6ab8a3f14862f226abcaf3110e293c5bc831316222bd40db8d571aca2de41898b11162e12ac57a81b71b3e30042d080071ad62d9c6f78a35140230ea6abcbd513fa30ea5b7cb6f1339354615d8c089857292446b8aff199a26dc6688c5115ea06dc6158a4911ae2bfc6668b6f15e930ae4cf887b018e2f440a68bb094ff2cfc5748a7e977b292446b8aff199a26dc57a8a8d16de2672546ca7911ae2bfc6688c5115ea06dc43d80c717a205345d84a49976a314c46b8aff19a231445bc831316222bd4279821f118e23244628a4914f20104133853d01e62bb454f8b0d15962fdc5b58261058226744db88b190f60e545e882d714ed292652488b116752f9e5f38d86916329244428903120a235c57f8cd118a22de41898b1115ea16f45508d211a32333c43c88b1151a214463e85a3177a240c4828cb3107a29146cf89f0977b31545e48d671b8625dc0c98869073622dc6194a7f8b422ae2458caa1199e292450c8a45176a235c4588aa1199e29245308bc91b3e2ed45bc831316222bd45bd8b0d176a314c5bc831314fe2a7c5de8acb149e30aa458cb1f1162303c6b5869e949329145bc831316222c5c25588d715fe2bd45248d51154236946ab8ccf11722bcc58f8bc9113e367c4f689f515be131c6718e2d001d35465d98d509793235c5bc831316222bcc58f8bc917a935962bf84d31b0d35465248b7906262c4458b84ab1aa228d45798bc91aca29245bc831316222c5c2558a35113e354457988d715fe2bd42de8a75132222d44348d6f1b3e29140f18ce703c6367c41e8b671356271455c8a25129535be56f89f513da22e44cf8899171630ca5e4c89f15ea281c4fd89ec97172bd42a888cb118e22345c5489995ea154446588c7113222545dd4a759b3e29145da8b7906262c4458b84ab126e27c441e8b67135626ec4e28a75113e2a6c42988d715fe33446288b7906262c4457a85511196231c4fa89ed1172267c5e48a65112e35bc6048b0d0d8a2dec5e84bc993ea2a6c42988d715fe33446288b7906262c4457a85511196231c5e48bbb0d8a296c5e88bc116f60a2c5864a7595be2ae44a58a4b144a1d74632494b907a27146cf89231332361c4a1c94315b52d0e6cf892303c6339c41e8b671356271455c8a251332361c4ad8ada944b289452685bb1b0e252c5a14ab9926e30045d28a4b01b23192524cd67143e29145da8c5316f20c4c49b8a49157224b45798d67148a2ed446b8aff16f20c4c5888af5043e16f446488c514ea2ae44968af31766359c5228bb511ae2bfc5bc831316222bd410f88e70c1a2ce43c58b0d0ff62bdc59f869f0b42303c5178ad318022a7c6cf890d17a929d64ce8a751ace29145da8c5316f20c4c5888af5043e232446283d317ee2ce422d876d14d22c3457687fb15ee2ba44a6836d149a30541e08d8694eb360453a8d6711a6233c6e88a4b149a2a446c38a9508e209045d285a1167e268253acad31b8626444348a751ace2bda53acb0d0f1607a453a888f14f622dc6b2867b16b929265658a4f143630942d18b3f0b4230046148971190a29244b78a31049a243a612ca4f1ace291449b8d691b0e256c66c805f184a334c2d0850712e232724a6c9370b462cfc57485a106da30046148971182a25346428d8712da2f2a55ccd67148a2ed462988d715fe33446288b7906262bd449b8aa11b4a355c6678ab911d22bcc16481571b8634bc6cc8a4f149629345658c651b0e31ac2388e151b0136665bc831316222bd449b8c0112e2367c6328bd503ae0cd46cc8a9e9c2b09045d24ad3926e168c59f85a1180225c40eb8c849acf1dcc4128d8691632de41898b1115ea1fec6ed8b0c977b2bd410f88c9118a00441e98a74976b2a7456c8b4516ca35344284d9f9ba2234c4678513097e367a64cc9370abe27c441e82bd138a2e9460080d90ca6093464c4b9395ea15440db88cb118e2e4a6f8c8d3119e374446b8aff16f20c4c6298df1149e292c5268acb1522361c4e78a95199a11c45da8ba49be3314c46b8aff16f20c4c57a84f3118e23246018c010c8a29e45768bb5199a273c4e58acb133a16ac3698a9f072a29da5daca7918a62de41898b1115ea087c46482670a7a03cc54f8b0d15961e2c1e98bb49bdb107c1a98d869a2b256c2ce883f02d62c2c5cb8c9d0e9e345255cc90b121226b2716c90b12122842640c8f111da3202685c40f19c9345652883971a29219e6678aa1125934be48589091a5d26c64f981831361299e02f8a669adb28ec6b68aa71ad1255e529895701fe141c4338ae51a15215e66b87229a5b2d145684971980225c461449a1948635a24caca3f1ad9243e63c8aaf121d340e154898a938307cc1b78c469a4323ac6904a1391d6284a54fca9f138131564758c5497ab23ac5ea4b6391d62d8a6ebc8eb1bad35ee4758d7a9aeb23ac6ba4d6b91d635aa664ccc91381328e4758ca2996723ac65949ad91d626b2661ccc313812c5e4758b1698c323ac6304c8391d6)) (q (ReplayFast.packedGroup 6 0x2de41898b11162e12ac46b8aff15ea154446588c7133e31ec5798adf151a284c6298ded14922de41898937139a27546fa8acb148a03cc5278971149227346fa8b790626235c57f899f1426314c4ea8acb01e6278c4588b11162e12ac63d8af315be2e2c6f68af50fe62cfc6128bbd1516367c6d68d3c951b336c0068bbb1812060c3628d3d1a9628fc5468b471be125c62d08c0112e217646314bbd95ca33644ac8d8706de311a63dcccf18f636226f8ca4910de336c4338af315a22d144588b7906262c4458b84ab15be37b44f188d715fe2bd42a888cb118e267c0068bbb030634f46cf8df0951b290c4588b7906262c4458b84ab149221bc66d886715e62b7c6f689e311ae2bfc57a85511196231c6b3899f001a302452f8cdc9acf292446b8aff139634b466680f318492e165bc831316222c5c255884d11ae2bfc6bd8c7d120a369266dc8d715fe33446288b7906262c4466d48b19bda22c45c288d715fe2924696899f16f20c4c4338b11162e12ac6b38d4b13c62bd43f98a8b1b3e34f44598ced1b5922c64588a8d147230045d28a4d1779336e5e88d2119b533b64488cec9acf2a3451c89371ace25bc2d1893114fd25be6b38d7e926317643218c8498532a8c4284b8591622a3451c8a4913ae24dc5278b85180225c461482250e26318c126893112de308a458c8b1151a28e452489d7000e2c1c60e85a1167e2de41898b11162e12ac46b8ded121e292463c8d2d1aea22cc4438d3c9aeb001c5248b79062631e44588a1318a62b2c4ea8d7500722bb469688d715fe267c52d8cbd0e622a344f18af509e6040446388c917422c7453e839500ca36045af85b90d32307a487cd7f1a9531e652489d7151a001c58388b1147210fc5278c790072307263ccaaf18f2243c49883ed184d221e0038b671472367c42a48b1916229245b789d71ad623dc3cf8d04916322c4524886f11ae2bfc6688c51199a272c4ce887b17a2219c5798ad1029a221c5fb8c5316de2a3451c89e316f20c4c5888b1709562bd427987f3020224dc46388c916862e4437a8c3f17ae1684003843f167e32ec66c8ca11afe361c6a58dad0ca615dc4598ba11516358c5d18b1d14ca2bb44c38d5518fe321447888ef0292143a5ebca4916f20c4c5888b1710ce2bcc5688a39151a2d0c5c88c3f16de2e1446b8aff1162333452489cb133a2de41898b11162e21bc6688c5110f62f444338af315a228e45468b4317221bd40a68bf716de293c4eb8af5036e08943898bd70e26293c5468a391492275c6ad8d351332361a5ebca9f17ae2c346b28229197e30a261fcb7906262c4458b84ab11ae2bd40808a811ace30fc6a54b85949e2a3451c8c2919b22ef63298d86916329244e68df497ef2d145b28ca896df2de41898b6e951b29245bc8313151a34b45b78267153e01045468a79149221bc46b8aff19a231445bc831315ea13cc46388c917ee2bb456589d5116226725fbcc53168a2d946544b6f96de273c5658c5314252dbe46b8aff199934b65bc831313a62b2c4338c531a5a2bca546c5ab153e03cc524886f11ae2bfc6fa89cd13962a344cf4cbf849a32fa6adc9370482075c63149f794f22daa5c9c9f71725292667c8a491bea356c5b789d916f20c4c5888b170956235c57a8bf7177a22e444289ed14022e145538bd518aa2d525decb6f13b22fdc5de8a39176a2de41898b1115ea37745868d651a7a367c55c88549ab72dbc4ec8b7906262c4458b84ab11ae2bfc57a8af315be27dc4f688b91726267a67ccccf15422cec67c4df591ae2bfc6688c89167624fc6a74c9b8a0e326a55cca39107a2d9c4e28ab897ef2bd450389fd13d934f65bc831316222c5c5c88c55167634f25decb6f176a314c46b8aff16f20c4c5888af5043e06dc46488c514f22ef454f8d5717ee2dbc5de8a9f1aae29e45da8c5316f20c4c5888b170956235c57f8af5036e37d4565875115da2ec45fe86d31402267c5c28aa71ab62f5457989a897ef2c34244856115962bb45fb8261133e1b4c5d84aa79ace28e46cf8b6c9aaf235c57f806b018e267a6facaf5043e23244628df4977b29e45da8c5316f20c4c5888af5043e232446285ab07aa2b2c6fa8b0c96df235c57f89b714922ed46298cd118a22de41898b11162e12ac57a84f3118e23246668b6f1b022ef44cf887b17a205344338af31aae2b7c55386f511262f5464c8a790d3629dc5764c9994722d0a553c8d715fe26dc6688c51177a267c43d8bd110ce2bcc5bc831316222c5c2558a49199a355c56f8a39154e27f45008bd51a96367c6b38b6c954f235c57f89b719a231445de899f10f62f445248ccd029a2bd40db8c3a9aaf2bd40db89f71716315a5deca4911ae2bfc66689b719a231445bc831316222c5c2558af50fe606dc45c887517a2219c5798bbd11ae2bfc4db8cd118a221d45e8886715e62dbc6c08a49199a2ed46298b7906262c4458b84ab15ea087c46488c5147e355c51f88d715fe219c5798a49199a2de41898b11162e12ac53c8aa713ee2d0c56f4aa794f2367c51f88d715fe26dc6688c5110ea2f444338af311722dbc6c08a49199a2de41898b11162e12ac57a85511196231c4f6889f170a359c5538a79147e219c5798b7906262c4458b84ab0576326456f4aa796862b7c5dd8c0914ca297c6738aa71ae1355e6ab8af5036e) (q (ReplayFast.packedGroup 6 0xcdc5fa4bab999a37d46a88abd175531166a88dd110ce2bcc5688b451492263c5028ccd16f20c4c5888b1709562bd40808cc5116a218c62289e1161a2ccc4ac80ff15c2241a6a8c86715e63744524898f140a33345bc831316222c5c25588d715ea154446588c7146628ec56f8b1f0d8a35426a0c40118c9364e6e88a49131e2bd40db8d92919f30cc44a8c3a925b003c5728c48999b2de41898b11199a31545ea8af31259234e45a8862999f04e40118d8695433744524898f15ea06dc19b8b9e999b33345508ccf1ba2234c46788d71a8236045b288b3163e25c433d8c2b18922e5c59e4b65999a2a846678dd11492263c4ff88d715ea04045b28a8112e233c458f4b65999a35046c08b65168a3744524898f13fe235c57f8cd116f20c4c5888af50fe606dc5e48ccd1ba229244c789ff15ea0b2c46388c5189e33346a08d8116ca2d146e88a49131e27fc5bc831316222bd416588c7118a37346668d411b023744524898f13fe2bd43f986690fde2ecc5c289d716ca2d146298aa1199e2bcc6e88a49131e27fc5bc831316222c5c25588d715fe2bd427987f3118e23244448d1919da2e8c5c5888d1516079c53b8adf18922bb451b80391302097a5c2ccf5151631245c284829b9b2c342038bf3151630ac33d8c48989f302c5458d411b0230ac33d8c48979332245e48c4f170a120c6e68b95066e33d45868a8b0fde31225e4cccd1542333c6e88a49131e27fc46b8aff15ea1fcc08081b7163e2f2443789cd1396336c68c8cfd19da05345284dcd91ae2bfc6e64c4f9542333c5798b7906262c4458b84ab11ae2bfc57a85511196231c4e58d19170a313c2d1893898572e142414bb3999a2a846678bc915ee2e142d14d4196ca2d146298aa1199e3744524898f13fe235c57f8cd116f20c4c5888af505961fcc46388c5074e302c5f98a8114f2144403886fd161a32245658d4111662c7c57b87fb01fe08a46094d4199ea33b46a04c1395d20db46094ccd94922de41898b11162e12ac46b8b3b199a2ecc45988b71a9630ac50f89710d1e370c4ac854f11ea2cfc5748abd04c6097c00a898b177e378c563897315f21ab44884bb396762ecc46988cf1ba2235c57f88b1121a360460b8dd11492263c4ff892d188a333459d8ca91766235c57f88771856187c5798dd11492263c5bc831316222c5c25588d715fe2bd40808c4904be2c1c5748dc3163e2f2467e89d7111217d44ce8b0d171619a41458adf146e303a458cdd11492263c4ff8af50fe633d46e88a49131e0e9c6c08a8b199a22c4654892d13fe2de41898b1111ae2bfc57a87f3020233ac4458dd11492263c1d38d81151624b45798b7906262c4458b84ab112e060c56f89590cf6214c530897115ad214e6668a371ba229244c789ff15ea1fcc5d183a71b022a2c4588ca918a624b44298cdb11ae2de41898b1109e6040446388c9163e2f2467e8ba113ae2a042fa8b1d13162c34576825f0cd200e45838c1c911726744458dd11492263c1d38d8115162cec4298cdb13fe2bd42de8a4112e2335443689590cf6216c4c58c3304be30ac5748dc291172c7c5e48cfd1116274c6968a810bea067c58687ef1892120c3918ae5155e125c59a8b7906262c445868c5315ea371c1148b09188632b42f88c0c988b235c57a8101150225c467e8b1e9893262c6248955188933564b88a6116f20c4c5888b1709562bd42a888cb118e256433d898b04be360c5748c0914be3372666c8b1125a214c66d8dd11492263c4ff88d715fe2bd43f98101036e333466a8dd111ae2bfc666892d15e632a44298cdb153629244c789ff140e2bd43f98c6f15e625c45308dd111ae2bfc6668c531492263c4ff8a0716f20c4c5888af50fe606dc4ac854f16de27b445388a512b23744524898f13fe2de41898b11162e12ac57a87f30aa2232c4638ced189e2a2c56b48a5933a1e8c4738b9519ea2b2c53c833715162c344c5855904521c8c59a8c1298df264445b84b519ea0e9c6c0886918de19ec45288a316de2c6266acb1f179222cc4e58cfd19de267442f8ced14a31bd40f38bb0988b0dbc6c34ad79b06262a5b7c97114c2235c57f8ccd16f20c4c5888b1709562bd42a888cb118e272c5b7899d189e2b7c6c18d7f15ae2ba45338d8691633744524898f13fe281c57a89d913da27344ea88b1116622dc4c88df50a9e25645248b7906262c4458b84ab11ae352c509868f18a62b2c4b88dc30b462cfc5748abd04c6097c00a8ad7177e262c6f18d8704123114528805f19a925c60f982a91b0d22c64588a071ba229244c789ff15ea27644f689d516f20c4c4b88af315a22d146298acb140e3744524898f13fe2bd44ec89ed13a2273442c89d711ae2bfc3f985bd133e37d46768b53074e26446c0868f033e331c47a8a5c9163281c6e88a49131e27fc57a89d913da27444e6885916f20c4c58888d715fe1fcc08085bd12e22bcc58f8ad119e2218c5a28a81161a267c6fa8ced16a62a2c4c8828b178925c65038dd11492263c4ff8af513b227b44e88c7a951b22e44e889ec99db33b467a4ded948a03cc6004a499492235c57f89371bda2a344e58d2d199a03cc5278a4512e229244378a8d13a2336c4588b7906262c4458b84ab10ce2bcc56f8d2d1bda235c57a8101167e359c6a586c5177a35646cf8bd4951b22c452489e310de) (ReplayFast.packedGroup 6 0x285c6a88d4e9beb34346e888d715fe33146668b331492263c5bc831316222c5c2558af502022a746fa8a9d1a1a33146668b3311ae2de41898b11142e003c59f89a9151a33146668b33142e16640078ae5147a34346e88a49131e2de41898b11162e12ac46b8af5059624dc46388c50c3e312454089711a96280c5fa8a7916b62e5c6424a8d953e2a346628ccd1666285c41e89bb147a314c6e88a49131e2de41898af5043e0a2c5c08b68951b2c3464e8b1f12e2370a6facdf5140a273454688a71b12267c5798aa1161a0df46c08d571b2536066c08b93199a28ec4b88559171a337a5c9cd4b19e22e4c5408adf189228cc703825e993b3744524898f14062bd416588c7118a17d42888bf4971b0b2459f800f199a28ec49b8def171a100464e4d0d9a1a284c46b8aff120a242c46a4d0d96f20c4c5888b170956284c4c8884d11ae2bfc6688c511a19284e46b8aff136e284c66d886715e62b445a28ccd16f20c4c5888b1709562bd40808cc513da278c46989ed10ce2bcc6668b7906262c4458b84ab11962f744f188d715fe22245c5899c97bb2b7c712800f167e25c46bf48cb93da278c465886715e62b445a28ccd16f20c4c5888af50b7a33145ee8a7103d22c34599895915d5234e58f88b513c2234c6788adf161a2a047128b3301fe24b24f6cdd111ae219c5798b7906262c4458b84ab1492263c4f689f915be333446488af1a96311451e81e303d63894007883d197626ac4c38a1111e323c447781d493db229c46b8b7906262c4458b84ab119222bc6a58af50b7a21a441c88cb17b1229e57a88a7115227b2465c8d715fe26dc5098cdb10ce33345798c45147a2de41898b11162e12ac57a85511196231c52b885b10ba302456f8ae103d63894007883d197626ac0ea898711e22842457cdd111ae2bfc4db8a1319b629244c78af5020216f444f8a03116a27b467788af10ba20e45ec48c99ba2235c57f89b71426336c4338af315a22d146298ccd1492263c5bc831316222c5c2558af50596087c08088c7119223145b58dd111ae219c5798ad1168a314c6668c45147a29244c78b7906262c4458b84ab126e29e46058dd111ae2bfc4db8a1319b6219c5798c45199a29244c78b7906262c4458b84ab15ea04046628d1d0ff62c7c50188b519fa27845408adf1c4a2ccc4ac80ff14dd347646b8867188a2bd40808d1d13ee1a7c59f8ae5159e2c7c45a8cfd150224ba4fbcd1d14f2374446b8aff136e284c66d886715e62b445a28c53199a311451e8a49131e2de41898b11162e12ac57a85511196231c5c089f7178234ac56588f914b6106c57682870072369456f8d4d18122eec4288a5f0d8a299447888ef1a96386468f49f7999a28f45bc831315ea087c46488c51702303c4fb8aca98172c34288840700360e8c6c08aed1596286c4698d4b181627e456f8039183a0a645838ab71bde2e346a04c0b9ba2219c5798ccd188a28f4524898f16f20c4c5888b1709562bd416585511196231c4628c0b1516285c007883d197626ec60e8a5b11f600e45088adf11e223bc6048bbb14be29940ea4b6b96d62b2c5de886715e62b445a28ccd188a28f45bc83131622333c6668dd110ce2bcc6228a3d124629244c78b7906262c4458b84ab15ea0b2c46388c517e633346228a3d130a07ac7128a81125526166e8886715e62b445a28c531492263c5bc831315ea0b2c05b88c7130a2fb45458a7104962d7c274897115992fce56f89f917ea2fcc5408a8b142e003c2cc8b3f13b635a45f34ccf999e2c325decb1f140622d44f08cf117e62b7c5408a8b1c4a2ef40074ccf999e1fec6f08af691a73744524898f15ea04044694acf999e2c1268eca791ba2235c4338af315a22d146298ccd188a28f4524898f16f20c4c5888b170956280c4fc8d4b15be333c5828b3f0d3e2e045e08acb0072106c5764a139426278c57a8a9d1bb6347256cc79f1a092a7654e8ad91bae2b3a68ecccd1ba2235c5bc831316222c5c2558a49131e284c5018d4b13f2311458687fb13522bcc68e8ade942731145bc831316222c5c25588d7151a284c6298c7b186622d46a580d703d225645af8b4d161931ee46b8aff151a267c63d8895111a2bd42de8bdc98f72a3463d8af311ae2bfc4cf8ccd188a28f45bc831316222c5c2558af50b7a331461988b51a962ccc4b88cd516da2a7c56f86390eca22645ee492f999a331459980ff18912a364ec8a8d15e930ce4328b7906262c4458b84ab11ae2bfc4cf8c7b15e630cc5c5863915be36046668e25001e166455b8ae50e62284c6298af50b7a21944478a71188a33345bc8313126e33146a3892f01ae35745af8b331592307c38e8c849867235c57f899f1426314c57a85bd111e29c463d8af3199a311451e8b7906262c4458b84ab198a30cc1e1889915c22d7c2748b3312b22e1a622cdd11492263c46b8aff15ea06dc2de8df5140a31144ec8865139a27b445488b9133e11544674c459ba229244c78df5140a235c57f89b716f20c4c5888b1709562bd416585511196231c4628cdb10ce2bcc5688b451aa231146a58c2b057630245dd8a5f14ca2eac6708b6519b930ae6fa8ccd1ba2235c5bc831316222c5c2558aff136e336c6228d4b1aa2219c5798ad1168a29244c78a0515ea0b2c46388c515be2b840f58bab1afe33845b2ca81161a)))) (q (q (ReplayFast.packedGroup 6 0x31725bccb7918a52c6654d8b1898e32a6c6384c5596223152579cb1117aa2bca489c91319f128a65148aca954721cc5514b1796222c5a58fcb1f19f12d7e5148b5e961b2c445864bd1953621cc5e84adf95be2bca570cae115e535b65888cf9162e12ac5ac8b1e9c0b33e45888b17095638146b68e051ba62c4451f8b17095633445268a349adb2d6458f8dd3147625844bd8a8116ea35a459f800f1bdd29365408a4d15e235b45a74a4d943e28fc6688923149a256c47e85a31342300a702cdd318722c4458b84ab147e33447028a349a7f34fc661893b150d25864b089651b45381670289530ee620945a78af092a723d451f892312a637ba702ce050ee620945a78af09c0b2c444398a9b1c0a2c345b08b17095628fc6688b011322287c6c5892316da31245e88c89162228a458681e9143e2cfc5728cb919be285450d8acb0f162f8c39c8d6116bd32260078dee91072c4458b84ab110632224a9ca1f001e166456d8b3f12a626844a04c4994522bd46ee8c491596286c4d14adb92b62b6a50dca4f143637b4518843e9c0b38143818b3f1342253c6f74e05801e37ba4cace051329220e5ac8afe9a1f2cac4b28d0f152936ce54d88731b66329c441494f801e1664702894e974b30045d28a4b149a32142388940929f2b944a08951129e311a61cc97b164d21ce588887295372a6c588cb1114532de41894ab384be2d9c5598483124627c45148c39179e339264dca53193526565268c038b3228fc42a89951805241e4ac867b120d327e64f8ca1147215dc4c389a5194531fe1cd8335133d324e399830908a6324a5fcc18319ed33466bd859913e121e643c8cd118a22fe247ecdf5190223f463f4bf991aa04bc4348be5111e2fe2471c7a3133d2fe6284899e95a32b445794d219a422de41898b11162d34862558b5890e721cc58b84aa90e721e45ac8afe90f321e4439899c9537348454d4d8587a61bf46c288e317f125564aa8a5500be215c45049b799a231444db887517a2377c4ce80c71bb1246e48d88d49913334455a8c89190e21c449f8b3090eb21d443d899c97e32fc41c68bee973b168c5748abd173a097c6af4943928a250a485cb1709562d6457f8cd096c32d845ac84ab162e2c445bc831296c3314457f8cd0978f2c044c84c139826337a579caf319f131a64e88c689abf357c6234d6d934235b42d18ae904be2f1a601c6a9087e3004601864516c1235646a890b121230a246ac8d5120a240c6144adb949a2b6a680c4ab16b22bfa430c35312b2262c62384b70fba2e746424ad5940e2e4456a4d378bf234da66ec1f319b937f66fe88611a01283650689b095eb2e6457a4ccd941a3332676ca0d19d936164338d849bbf377c57a4c5395da314a507ca0f15e936ce6d98af493d32d144f449e19bfa27825a9ca0d11f62d4a489ca0d12252dee5bd8af498af306c62b48639bfa218a6edcddb15e937766ee8af49aef306c6bb4e29941a38a244dc8fb1135239e4738af49afb37f46be4dd9983637626d8cdb115e927964f28af49ab337f46ac4c6998d22bd26a3cd4715e92b2e5658c5296bf2d7c6294b0d961a2a725cfcc1b173d2e5660d8b94911f23ec4474ba19bfa2e825d1ca0d174530ee60d8c3a99ff37f467f4cfd9bfa33f267bca0d19ed33d65068cf499e728346794cf19bfa33c2677cdfd19dd30c660d8c30985f219c6174ceb941a33aa61acc351775301e61a8c0697ff235c5ff4bb198362ec25fecc1b17f92fe646b8bf897e32d145f84bef968a2fba5f5cb4517d52fa646b8be897cb23ec5f24be3968a2f8a5ecc8fb17b12f366628bcc973733145cd4d0d9a1a23ac3514d5f92a20824633497f953a2a7c237834712fe2c32702c57f1c09308e2298c2298a7314c54e495d992215f46024d0b801e27c46858a2d12ba318a4ecc8fb15ea21ac4ec887b1322357c45a8c69111e279c22b8cc118e12b6647b8a1d15b131266d98af492bf257c54a4ad591722b526fac905120631f2433c2cb15e9235e3ca8af4998b188c57a4b45816e2bd2506c7f315e930d62a88af49bfb040457a4c1b836e2bd247dc5bd15e923e647c88fb183525764ae88f7066237f2712cd6b001e3892432ca1f08c2156462f8ae3138717b44e149b1916e26c25ccc9d510ca2e6255dca3d13e133364ff88b7199a33b455d4a11942223e46074a11974e2844476c8ed11de30d2548c96112ca2a54548495f92be2a62594c9590a9e262a6e9cd0d1ba534966868d249b47368c5944e0d9a1a3832704cd0d1c112a666868a9895232a445944cc19a1a3302647cd0d191d22fe68688be992334346484ca79a1a329a595cd0d165531ce6868c729a4f349c594497b9a1a25ea6efc06b1bbd215651988549b0b28346c24ccd93fe22dc67a4b29965234366868ccd1ad6003a666cd0d1ad633345a28a2b1a1a3314599893711ee342c682833118c52d166628ccd166627c2686cd0d168a235c4338d0d198a3334599861f1bea097c6248971199a3314599825f18922a041f08dd11492263c57a82cb126e231c4628a0317ea29e460c8b97124d25c64b88b1e968b2a7c5a28df504bd2d164338af315a22d146628ccd16662de41898b1111ae361c5868c9d163e25c42a78c489b0f33146668b3306fa31242fc86b91b0d37d646b8aff136e37d466d8cc5199a2ccc5b388e913e2) (ReplayFast.packedGroup 6 0x304c2d18ae904be270462389511905304e5788a3b19ba2d3a59bcb33164d25265998b26926b15641f188f5126a008c27d8949166e304c1648abd0d66325400a8dc514d526ee6fc825f16ce37ba4a4c02312912ade51d8abb0d1e003c41e8ab7174e26ec4764cdd8ece3372502c9cd14092cde27d802307c6156459b4a05940a0cdc5fe4c3998722c5c2558e0513062a2c4f289fb11662d6457f8ced1226267c0e78a9f1c1a2c9a702ce0515e5260e61c8b61130629b458b89e51c0a2b445c88ad514ca2a04675853d0516344c4df8a1099d72c341a78ceb1ab223d45228b1709562d6457f88b313f6227c5938c8f1982029c3dd8ba1116627ec44f884b10d62dec6d98ce9117e2774676888d1122238461a4ba197a22e844f0885d15be2a0c4668a9918e2115c11c8beb0a9e29e45734c7198e221b428584310dee267c5f58ba3046e29e45e68a9f16be09e41cb8e1095072cac58b84ab16b22bfc45f8a95150621b428584310dee15ac5cd899f17d62d7c6768a790ae63492532cb1713ca38145688b91116627ec6784ceb9ab224dc5228b1709562d6457f88b313f6227c7148ceb117e2994435886d0a1610c437b8bd1133e2e844f0885d17462fac56f8bcd14f22d7c2b98b291a6213a412f8c9f1a1934965958d25152a2a7c06c86cf0e3a2372536cb1709562d6457f89e51c0a2b445c888b3113e2b544c88bc718fe38a445fccc1117e230e4618c7093072d8458b84ab16b22bfc4f28e0515a22e4445989fb15aa220c4718ceb130635645328c39150229b452f8b17095637745e889e110be2b7c6bb8bb1147228a453c8a4e94db2c3452f8a81162e12ac44f8a6d166225745e889e110be2b7c61d8a39139e28a4527ca4f18021684003843f197632845574a11948a284460785a11b7925764358cc112ba230463848bf917e26cc6394db3936636ca4f2cb611c0a27946b68cf5162e2b445c88a8b16c6290c58b8ad1172235c42d18ae905922e0c57e88f111061a3c6c14b6392f625845558b6315d2097c5108b7496c725ec4b08aab16c625844bd8b1709562d6457f89fd11c633dc5558d7f15be060c235899f1b62349a67acb171c0a2b445c88d6d13ca2a2c4c88bc7116e2c5c2558b5915fe31fc4478cf519e62c344f789f314ca2b7c0f58ce10b4635a41644b639b86220a478ca43162e12ac5ac8aff151627f44718cf714ca23c44fe8b1709562d6457f88e319ee07ac3b38adf1396060c2358a29133e36c45488b6314ce320a478c8f118fa261c56f818308d6267c6d88a91161528ae4fe88e319e935c603d8d709ad32e0c57e8aaf930e23c463e4d83967e2af4539869f002a23b2585c5d90c8632124f2ce0516c22c5c5688d6d17222794585817b16c22c5c7028ad1172235c4574825f16512c2e4bd896115562c5c2558b5915fe25844bd8b0b15d2097c5944b0b9ada287c58b84ab1b86220c4fe88e311ea2ca44ac825f09062c2c6c18aaf1ad2289c5158a2d1242320462c88ff150a15645868ddd136e2f4469f82bb1aee2ec45148a79184535a66b48b74950b2b8c2f68a84939727cc4738bf997f2267a6b8cb1709562d6457f8a431b8635c466f8d7f1106297c2ac8adf13fa238c5868ddd17a20aec62b89dd13962d3460348e38dea238a694c9cb133d23b64768d2918b12d360c1899e93cb35b44f2897b12c22aac58b84ab16b22bfc7028ad11722264445b8d6d178e223c5868b4d1bf2097c474887717c927966b6817b16c22f1c58b8e0515a22e4425589e5162e12ac6978b5915fd34be5b08d6d178e2c5c7028ad1172223545a68d2e93cb2c344f28b5915fd27966b68b170956235445b81e913ca25645318d7f1b062e7425b898a93cb2b7c50689e5133d223e45b81e9111e07a445b89e4911f223c4cf499196c22c5c25589911602213449e49e5866a2f925a6cd6d162e12ac06b817316be25646fc8b4d1b06220c50684b513ca267a697c8b7162e12ac69788b71afe168c6bd887717c934be56f8a0d133e0cd45f24bc796c22c5c25588691a5e2f1a702cc391ba628fc7028d37150233444f8800f15ca2ca2598ca7909122ff44e78a2899a3381469b8a81162e12ac51f8cd11602264445a8b311c0a2d8458b84ab147e33445808d37162e12ac4c88a6d10f2220c29e8a81132a2bc44d589f513c62b7a4d5cb1709562d6457f899110d222d444f8cef14be26ac4f08bd113b2267c45c8c6913a208e458c4b31961a24dc5ac8aff10d207a45f2888f133e2cc44f885090ba2321c0078599107a2a7c4e28267174921e645a8b1709562d6457f8879180a32442be49e3935615dc5a74d379a6e2c345b089e3147e248c56d8a3f162e12ac5008ddd1afa2f446fe86c510be24dc5f88d7715c229e417287a71452339c5bc8a9f149e1664552827916b6321256dc8831576003c2cc8adb15ca2bc449b8861169d34de49b8d3709a615fc6864d37926e28fc4ca8d0d1a6e097c5b389f0932b24d44ca49e396c22c5c2558a3f19a22c044c888b519e2278c67f8ddb162e12ac51f8cd11602264445a8cf11402220c4fa8cff14be248c29e8ae11356339c4a184d3169e2bc26edcb0d10d2376c0f48bd110ba2f624d5ca3f15c22b7c673800f0b3220f465d89ab138a261c5d28c7d11de2dc24dbcddd0f4e26da48dc87312352c46588890a91ab21cc46a4c5d9622)) (q (ReplayFast.packedGroup 6 0x37d66fa8c38916731444598b3a93f731444fd8b3a98a331446b68c391676290444189fd1bea120c6d088850dea240c59d8d0f165625642a78cf716762a2c4af8b2902f625ea67bccf7075e2a541048bbf055207cc6304903920a240c61c8a471ad626b46fa883f1482220c4428ad90b4632cc4798b1709562d6457f8d3f136e2c341f1895910c92b6659d8c3913fa23cc13c863515b226346848a290ab2275c5cf8641161922164428d00948330e46fa85a31ad61a7c26a8a4113261a3c0f58d3898a335b4482888516762c5c2558c5110a22c4462e8b59156a22dc57f89fd133e226c37b8b5298a324144818885167630e458b84ab148237d42d1885116222d646288aff12ee267c45b8a0d15be07ac6708b0d03d2226a680cb171a02267a62ec90318ba2a8c2558d8b18a12cee481890518722cec7128a3d143237d441f8d6b001e1a7c26a8cb3129224046f58a3f13e22a2c47b8ad91a423414514828b066212dc31a8a0f18ce368c6a28a991522280c4bf8d851a7d34864818905187235ac0078b3b1c4a28f44f88a8b147e37ac50c8cb3129223dc56c8d0514520cc431a8a0f18ce368c54c8a911a42280c69f8d8516222bfc3b28c5111a938967128b1118a1389661c8d6b16762b645148e251a8e2f444418b170956221461c89cf1292280451f8b3b1ad62d6456f8aff18ae0aec4cf80c7186226ec11f89611a1528fe61c8d6b001e2cec51f8a8913e1351e61c8d6b1a8e2b645144a899512374a4a4cd6d1676252451d8c391ad6003c4f84b3b9872315459d4885910a30e2481c9031871291e5238c38920b241461ccc39166e280c59988b3194e264459b8b331166281c61c8a03113e2d8458b84ab10d62f4467e893716b22bfc4898a8b074e04dc0f38a9f117e378c4368883133a238c0a68bb092272c5c2558c39166e2ccc4598a0319fa2d6457f8a811322244c6768a2b133e220c0e7828b153e2f147048b26994f2c342fa8cfc90d7264459b8b331166281c44f8b17095621ac49b88bf16b22c9c6538e29109e2bfc4718a9f110638246f1c28b1bc62f1400a8d150bf232d24c8cb3318722644666895f164d2cce61c8b3714062d8458b8b3315e62b445c88ddd17a237f458b8ad1172227ac5794dfd961a17d46fe8bf10a9e29e434b83371af137765798b1715a22e445998a8b126e377458b8af315a22e445998a8b06fa343459488f512b22aca6eecb0d1bba351c44189590a9e28a451e8abb1712166464d8c8495e72ccc5458b3718722d8458b84ab15e6264445a8cf1150217d45868b27178e256407f886313162f4412f89e116ce215456f4cf1966e22d461c8a0319e12cce61c8b3714062d8458b8b3315a22e445bd8bd113d62c342fa8dfd17e2153c53c83370a2235e61d18883153e35e451449eb92b223d41be89491a1a2acc5944b7b98722cdc5018b7b06fa23d44ac89491a1a2acc5944b7b961a17d45bd8ddd13d62754441854f185e28a453c85111af22a7a599cc39166e280c5b08b1709562b444c88b91116a2f1c5938b3310c62f4467e8a8113c233bc56f8ae110ba28cc4838bd90eca2a7a431cb33166e22d461c8a03113e218c6a38cf119822c345148a8112ae2a6450488c29a1b24dc2fc86b91a192cde59b8b1f18fe2a1c5828b3f157a29cc34f8015132e343c48d4997932e290434788ec932f2c1455e801518fe2c5c2558b5915fe265c54f4b1f962e12ac5ac8b1e960b2a1c6878c7f160a30e45438b61162e12ac5ac8aff18fe27fc4718cdd1c12337c5868a05066e2f446ec8d291729337661c8a8712be2c5c2558b5915fe31fc4ff8cdd162e12ac5ac8aff08c2256c6bf8cc91bbe2b7a66ecb0d136e2a7a582c88314821a3c5828cdd055234324adc95b11ea287c2ac83e3004624d427d8ae3144e28b448a8cd718be05ac4e14a8798fe30e45438a8b074e007c09b8d3f1522340c5428cdf14b22c32543cc7f162e12ac5ac8aff150e34fc55585a305922cfc55e8d7b0d3e005448688ab16be11bc4cb8a410d1e2b1c47789ad11f229e45ff8be904621f4c4cf4aab98722a1c69f8c7f13fe24dc58b84ab16b22bfc5428adf1bbe220c3478aab160929665b08b1709562d6456f8aff14b230e45b088e3140a0cdc5e882bb1761265e44189b7132e15645864ddf91c6377c5fc4a87950e2ba412f8b97126e2ba4681874f18c92a1e49b8c7f162e12ac5ac8aff150a2b7c54382a91b86220c47189cb1452255466c87a90e9e318a543ca8715e1257e00f813712bd31fe61c8bc71322333454583a7003e04dc548895f1a7e340c5428b1709562d6456f8aff141a267c63f888f11ce2c3451484611bf2255411484830e46324c641491b9c12340a52cca5911052556154895494b32964555891a950b2aac6bf4cdf92b223d450f855908c237e466f8a8504be289c4904d038cf625642d18ae904be340c4508c4b128e320a666cc39162e12ac6668b5915fd26ee4028b331a7d257e4af8b2a966f35b458b8ad117222cdc5b08b1709562d6457f8ad1172228ec61c89bb161a304c55b88f51106377419b89b717a22a7c4f88279001e2e9c5728d4516be27a45408b2898272c5c5688b9118262c5c5688b9113760aa44c88b0d1bde07a461c8b6115ca336451483a30f162bd45f58bd10e722c945af4def801e37ba609caf1182607cc5a74c1392b2) (q (ReplayFast.packedGroup 1 0x31445408b28920b22144828869167627ec5a9490598ba2412594cdf5165133b659d89fb116633b2628cc51116627ec67e4df59bea120a482c90510a1) (ReplayFast.packedGroup 0 0x24144428ced1516))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180050000004000000450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180050000004000000450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,100,102,106,134,160,162,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b67,b80,b81,b87,b88,b93,b102,b120,b121]) rfl
