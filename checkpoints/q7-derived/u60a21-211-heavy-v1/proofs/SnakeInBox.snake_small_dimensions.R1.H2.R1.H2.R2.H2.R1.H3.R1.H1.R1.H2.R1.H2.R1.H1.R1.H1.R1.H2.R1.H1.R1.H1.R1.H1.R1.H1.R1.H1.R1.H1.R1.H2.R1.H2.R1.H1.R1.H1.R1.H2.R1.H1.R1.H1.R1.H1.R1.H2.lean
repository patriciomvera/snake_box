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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4440501)) (leaf 136904298930377)) (.fork (leaf 44535388905489) (leaf 70925010083873))) (.fork (.fork (leaf 4227393) (leaf 121510062301261)) (.fork (leaf 101716973494325) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 99517815234611)) (leaf 139105067163771)) (.fork (leaf 29138736029701) (leaf 4211027))) (.fork (.fork (leaf 138003407790235) (leaf 140202699579551)) (.fork (leaf 62129453998121) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4440525)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 50601672770) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 70927023808577) (leaf 58384727)) (.fork (leaf 792339658304644129070137081888) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4407779)) (leaf 807196751205625974773244248070)) (.fork (leaf 58399683) (leaf 4465183))) (.fork (.fork (leaf 4489697) (leaf 56498907)) (.fork (leaf 139103322218701) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 106115557138605)) (leaf 629)) (.fork (leaf 140203907735727) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 67627952005219) (leaf 4325657)) (.fork (leaf 4424149) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 70926889590881)) (leaf 70926889394241)) (.fork (leaf 1228113899115946189564484649072) (leaf 53328528793617))) (.fork (.fork (leaf 53017886822) (leaf 128108608643239)) (.fork (leaf 46732801122309) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 836910939368709853920291733522)) (leaf 473443525411)) (.fork (leaf 58022805) (leaf 43354087511))) (.fork (.fork (leaf 4374827) (leaf 698225385127853240133640929290)) (.fork (leaf 141304358772929) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4506029) (leaf 54680061)) (.fork (leaf 56908557) (leaf 4211043))) (.fork (.fork (leaf 469013799703) (leaf 112711552966797)) (.fork (leaf 136905775440087) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1064700371882249584611597336622)) (leaf 4276521)) (.fork (leaf 647) (leaf 4342033))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4243739)) (.fork (leaf 4358505) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1188490447982663666200514658400)) (leaf 599)) (.fork (leaf 4588027) (leaf 50467438656))) (.fork (.fork (leaf 136905372803241) (leaf 4276579)) (.fork (leaf 57645927) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 464584073995)) (leaf 136905372803301)) (.fork (leaf 4374789) (leaf 96218744414351))) (.fork (.fork (leaf 4440523) (leaf 69825498701855)) (.fork (leaf 24740152582149) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 470758843163)) (.fork (leaf 112711552868493) (leaf 57596769))) (.fork (.fork (leaf 51407077454) (leaf 478410187567)) (.fork (leaf 70926620958785) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 135804250415303)) (leaf 141304224555201)) (.fork (leaf 1049843277800734667185862017064) (leaf 4334095))) (.fork (.fork (leaf 4456857) (leaf 1168690358751333830316596461656)) (.fork (leaf 1228113899115955198964373258352) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 473711993635)) (leaf 69823350956087)) (.fork (leaf 4260169) (leaf 460154348287))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4555183)) (.fork (leaf 1247920940039705215139034103928) (leaf 130306155323469))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 437468783299)) (leaf 1109271653573455062324326301760)) (.fork (leaf 128106594902153) (leaf 51132995575837))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522493)) (.fork (leaf 96217938911367) (leaf 56154801)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4506085)) (.fork (leaf 130) (leaf 100615985504407))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 466194883345)) (.fork (leaf 1084509830362490931464203714614) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4505991)) (leaf 4407743)) (.fork (leaf 4276505) (leaf 136904298930389))) (.fork (.fork (leaf 132505178579145) (leaf 141304224751809)) (.fork (leaf 48934106505241) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 87421711769627)) (leaf 4596271)) (.fork (leaf 4358441) (leaf 140204578791547))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 18144022454295)) (.fork (leaf 668530540958600925356459376646) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4465183)) (leaf 58383297)) (.fork (leaf 53330676293663) (leaf 54319569))) (.fork (.fork (leaf 4407775) (leaf 18144022437911)) (.fork (leaf 72019286728707) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4555257)) (leaf 123710025162911)) (.fork (leaf 70926621089897) (leaf 42951385169))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 70922862583841)) (.fork (leaf 4522397) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 58039191)) (leaf 822024830477183337389646970892)) (.fork (leaf 127008828317795) (leaf 41743278143))) (.fork (.fork (leaf 62125695672337) (leaf 1183547452611514839356069757022)) (.fork (leaf 455456154355) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 106115288703129)) (leaf 56138415)) (.fork (leaf 4227417) (leaf 4342021))) (.fork (.fork (leaf 4424177) (leaf 110512261177481)) (.fork (leaf 4210987) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 135805726941411)) (leaf 131407143362735)) (.fork (leaf 127007083520135) (leaf 66528440148023))) (.fork (.fork (leaf 122) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4407803)) (.fork (leaf 935920755438411884356153589818) (leaf 137997233135739))) (.fork (.fork (leaf 62125695672361) (leaf 134702322573365)) (.fork (leaf 693292364427837485998026178568) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 950815326183454880137059500096)) (leaf 1158785629363639204299945443412)) (.fork (leaf 575) (leaf 58384657))) (.fork (.fork (leaf 42334217805837) (leaf 54335955)) (.fork (leaf 871577492225609516479488393248) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 127005338427527)) (leaf 112707257376845)) (.fork (leaf 631) (leaf 134702322327605))) (.fork (.fork (leaf 35738356211743) (leaf 58384695)) (.fork (leaf 4587977) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 54843921)) (leaf 653)) (.fork (leaf 4325729) (leaf 54628696190))) (.fork (.fork (leaf 48453926946) (leaf 18143888220177)) (.fork (leaf 114912724033613) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 139104127393965)) (.fork (leaf 99517816021045) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 623) (leaf 106115288703145)) (.fork (leaf 87420906365063) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 643)) (leaf 138004616012003)) (.fork (leaf 95115071037453) (leaf 26941055115281))) (.fork (.fork (leaf 100616656707719) (leaf 48185458718)) (.fork (leaf 1129071441495703231432567619656) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 109410601984131)) (leaf 473980461859)) (.fork (leaf 1188499817268455153417153937504) (leaf 136905775440055))) (.fork (.fork (leaf 4374801) (leaf 18143888236557)) (.fork (leaf 4440531) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1228113899115955198962762645616)) (leaf 4456953)) (.fork (leaf 136904298930329) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4506083) (leaf 4506087)) (.fork (leaf 99517413531813) (leaf 1143928535577249675704961974350)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 767577834835439091427274276886)) (.fork (leaf 95111849844781) (leaf 67627683438643))) (.fork (.fork (leaf 70927023349823) (leaf 139105066262651)) (.fork (leaf 114912455172233) (leaf 4587987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 34638307581975)) (leaf 120407194820635)) (.fork (leaf 58203051) (leaf 4571551))) (.fork (.fork (leaf 54696447) (leaf 1064700371882249584611865968782)) (.fork (leaf 138003407855771) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1129071441495734758279226654792)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4325697) (leaf 58384719))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 68725987057741)) (.fork (leaf 136905372803303) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 53332555702301)) (leaf 114912858317001)) (.fork (leaf 1079557465668652625655670014100) (leaf 56335047))) (.fork (.fork (leaf 106115288719541) (leaf 4325717)) (.fork (leaf 732911281978543928618877485064) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 140204577906811)) (leaf 1084509830362490931463398277174)) (.fork (leaf 140204578824383) (leaf 118210990497927))) (.fork (.fork (leaf 136905775554777) (leaf 140200551833775)) (.fork (leaf 35736342749201) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374799) (leaf 46173003905)) (leaf 53330676293649)) (.fork (leaf 99515801968661) (leaf 55417431))) (.fork (.fork (leaf 4407727) (leaf 668530539777937239348428750854)) (.fork (leaf 807196751205662006868798095366) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 136904835899561)) (leaf 132506789159081)) (.fork (leaf 57416523) (leaf 4538781))) (.fork (.fork (leaf 31339772813353) (leaf 42414448713)) (.fork (leaf 129208120270947) (leaf 4555237))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 141304224768237)) (leaf 4596271)) (.fork (leaf 135804653084887) (leaf 440556167885))) (.fork (.fork (leaf 4424185) (leaf 1010224360840251973481186525208)) (.fork (leaf 950815326183454880137596502080) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4538837) (leaf 4301323)) (.fork (leaf 48856629288) (leaf 127008962797667))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4260175)) (.fork (leaf 4440573) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 141304358904033)) (leaf 58384685)) (.fork (leaf 57662313) (leaf 4456929))) (.fork (.fork (leaf 51809779796) (leaf 673482905652448238364382052360)) (.fork (leaf 101715094462601) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 732911281978543932467369508872)) (leaf 91819355463811)) (.fork (leaf 52212482138) (leaf 116008879808643))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4358465)) (.fork (leaf 4497955) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4309347)) (leaf 4210959)) (.fork (leaf 141304358969569) (leaf 4260121))) (.fork (.fork (leaf 140203773452463) (leaf 139103053717709)) (.fork (leaf 139103053652125) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 136903762026697)) (.fork (leaf 4211023) (leaf 4342045))) (.fork (.fork (leaf 453979579121) (leaf 136904835899593)) (.fork (leaf 4260193) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 66528037642313)) (leaf 4342043)) (.fork (leaf 44) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 106115691307167) (leaf 56859399)) (.fork (leaf 4243763) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 585)) (leaf 53331750412365)) (.fork (leaf 4538777) (leaf 96216999387271))) (.fork (.fork (leaf 130307497500845) (leaf 757673105447744466510940487698)) (.fork (leaf 98) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 66528305913909)) (leaf 990414901474535384244131266576)) (.fork (leaf 57613155) (leaf 99513654517813))) (.fork (.fork (leaf 4571585) (leaf 693292364427729395758477246472)) (.fork (leaf 4407759) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 24740957888517)) (.fork (leaf 841863304062539150880236142612) (leaf 4260151))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1193447346517305449837751713954)) (.fork (leaf 35737953542169) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 112707257475149)) (leaf 4260161)) (.fork (leaf 457201197817) (leaf 139104127590573))) (.fork (.fork (leaf 58384681) (leaf 119311441764553)) (.fork (leaf 70926889525345) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4260113)) (leaf 4571537)) (.fork (leaf 137997098901619) (leaf 70926889607277))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 56711925)) (.fork (leaf 53778831) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4506057)) (leaf 85214231765019)) (.fork (leaf 4571549) (leaf 125906229502117))) (.fork (.fork (leaf 139104664330421) (leaf 117110136316053)) (.fork (leaf 940910596906454227163330347068) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4260129)) (.fork (leaf 136901614297269) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 134704738771141) (leaf 114912858316945)) (.fork (leaf 4309253) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4211031)) (leaf 469282267927)) (.fork (leaf 4292907) (leaf 53188935))) (.fork (.fork (leaf 4325761) (leaf 136905641074869)) (.fork (leaf 35737953558581) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 657)) (leaf 871577492225609516479488393296)) (.fork (leaf 76425118900227) (leaf 141304358969585))) (.fork (.fork (leaf 67626206978075) (leaf 1228113899115955196763739390064)) (.fork (leaf 137997233119347) (leaf 92919001325703))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 633)) (leaf 56892171)) (.fork (leaf 641) (leaf 139104933028021))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4210983)) (.fork (leaf 5014110) (leaf 57730333745221)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4268551)) (.fork (leaf 4424105) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4210971) (leaf 134702322065461)) (.fork (leaf 4407783) (leaf 4358443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 812149115899509319876720754696)) (leaf 131407277777123)) (.fork (leaf 4530727) (leaf 4243757))) (.fork (.fork (leaf 110511187370119) (leaf 476799378221)) (.fork (leaf 473846227747) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 11545744547843)) (leaf 4227333)) (.fork (leaf 121509793800269) (leaf 123709890863261))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1158778375661147563935220793428)) (.fork (leaf 1015176725534081272640691126410) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 132506252353737)) (leaf 53942691)) (.fork (leaf 443643552467) (leaf 55810695))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 66526963769417)) (.fork (leaf 1064700371365736244199323451438) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 792339655980340863884071403552)) (.fork (leaf 101716972740661) (leaf 29139004497941))) (.fork (.fork (leaf 53330676293661) (leaf 44025258081)) (.fork (leaf 1143928535060736335292688089166) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 140202699514015)) (leaf 673482905652376172523805573128)) (.fork (leaf 70926889607261) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 131404458746027) (leaf 55024167)) (.fork (leaf 132507057627309) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 47832447000599)) (leaf 4440493)) (.fork (leaf 931005867408065628105368862776) (leaf 4571565))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 138004481728683)) (.fork (leaf 98416693764227) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4276569)) (leaf 250)) (.fork (leaf 4456905) (leaf 47782756376))) (.fork (.fork (leaf 134702591025205) (leaf 43085619283)) (.fork (leaf 141304358985975) (leaf 4489645)))) (.fork (.fork (.fork (leaf 56679153) (leaf 435857973953)) (.fork (leaf 4473315) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 444985893593) (leaf 4456873)) (.fork (leaf 4530727) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 5021876)) (leaf 4325661)) (.fork (leaf 100617059377319) (leaf 4391245))) (.fork (.fork (leaf 4563499) (leaf 57269049)) (.fork (leaf 4276533) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 119311441666201)) (leaf 95115071070253)) (.fork (leaf 4243811) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 112706183635021) (leaf 53746059)) (.fork (leaf 54494462076) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 57629541)) (leaf 1188499817268446144018875940960)) (.fork (leaf 99516339658901) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 128108608430249) (leaf 172)) (.fork (leaf 4424161) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4456849)) (leaf 455590388467)) (.fork (leaf 53332287348809) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 54663675) (leaf 4227345)) (.fork (leaf 965653078595662189055595044870) (leaf 4260159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4366867)) (leaf 110512261111943)) (.fork (leaf 4440475) (leaf 4440549))) (.fork (.fork (leaf 57285435) (leaf 136904835915977)) (.fork (leaf 52883652708) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 85218258296859)) (leaf 85218258313243)) (.fork (leaf 4407711) (leaf 112706183602245))) (.fork (.fork (leaf 118208171532423) (leaf 100615582834823)) (.fork (leaf 4391267) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 58384705)) (leaf 99513654485013)) (.fork (leaf 4235779) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4342099) (leaf 62129722466349)) (.fork (leaf 35737416605737) (leaf 57072417)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 732911280207620468745741565960)) (.fork (leaf 4424129) (leaf 4292929))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 442032743119)) (.fork (leaf 58006419) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 53332287234073)) (leaf 114912724066449)) (.fork (leaf 136905641205941) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4325757) (leaf 56351433)) (.fork (leaf 136905372803273) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 54499815)) (leaf 123709890928845)) (.fork (leaf 1158785629363652716749034520660) (leaf 128108474425541))) (.fork (.fork (leaf 136901614280873) (leaf 47245819920)) (.fork (leaf 99509627953173) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 29139004465157)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 141304358985967))) (.fork (.fork (leaf 112707257344075) (leaf 5021748)) (.fork (leaf 615) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 67626341195803)) (.fork (leaf 53959077) (leaf 123709622395033))) (.fork (.fork (leaf 47834058006599) (leaf 4227433)) (.fork (leaf 56171187) (leaf 136904835915945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 693292363247137775041065943048)) (leaf 123709622509769)) (.fork (leaf 58384725) (leaf 57252663))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 132507191861423)) (.fork (leaf 57449295) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 103916265447477)) (leaf 727958917284696619459446849542)) (.fork (leaf 138004481728715) (leaf 679))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141303956119745)) (.fork (leaf 58384717) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 713101823203226734181224775704)) (leaf 42336097181701)) (.fork (leaf 4588017) (leaf 38521659407))) (.fork (.fork (leaf 47832447049751) (leaf 4235779)) (.fork (leaf 54303183) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 4506097) (leaf 55433817)) (.fork (leaf 4555177) (leaf 42280214599))) (.fork (.fork (leaf 461496689413) (leaf 4456897)) (.fork (leaf 639) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 35736342732825)) (leaf 46843117578)) (.fork (leaf 132506789404841) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 136905775456473) (leaf 35737416605713)) (.fork (leaf 4432411) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 56515293)) (leaf 4555235)) (.fork (leaf 123709085556881) (leaf 4473299))) (.fork (.fork (leaf 66526426882073) (leaf 4473289)) (.fork (leaf 645) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 18144022454287)) (leaf 70927023743073)) (.fork (leaf 112707257344069) (leaf 62127843418185))) (.fork (.fork (leaf 53926305) (leaf 125907840344261)) (.fork (leaf 138004481663099) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4473257)) (leaf 53582199)) (.fork (leaf 132506789388457) (leaf 66524816023605))) (.fork (.fork (leaf 4292909) (leaf 54483429)) (.fork (leaf 57088803) (leaf 127005338443943))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4268551)) (leaf 122608365592731)) (.fork (leaf 990414902064898750246514917392) (leaf 84122371432583))) (.fork (.fork (leaf 119311441764505) (leaf 827006209390692394298373619726)) (.fork (leaf 635) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 871577492225609516479219892256)) (leaf 136901614280857)) (.fork (leaf 141303956250817) (leaf 48933972287513))) (.fork (.fork (leaf 57465681) (leaf 130305886822477)) (.fork (leaf 132505178546321) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 118207768879239)) (leaf 4571547)) (.fork (leaf 53823291506) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4571561) (leaf 96217938927759)) (.fork (leaf 139100905971885) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4309293)) (.fork (leaf 4497955) (leaf 4555259))) (.fork (.fork (leaf 4227457) (leaf 39192829977)) (.fork (leaf 127008023060679) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 86322064891931)) (leaf 51944013910)) (.fork (leaf 99509896388629) (leaf 95119232573485))) (.fork (.fork (leaf 42145980485) (leaf 96218610196615)) (.fork (leaf 665) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 7129)) (leaf 4424093)) (.fork (leaf 437334549187) (leaf 69825498701903))) (.fork (.fork (leaf 4424109) (leaf 141304224768245)) (.fork (leaf 132507192058031) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 737863646672391243276268879882)) (leaf 111610833232003)) (.fork (leaf 45636067449) (leaf 132506789404873))) (.fork (.fork (leaf 129207851573347) (leaf 467805692693)) (.fork (leaf 468879565591) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 87421577486363)) (.fork (leaf 583) (leaf 56695539))) (.fork (.fork (leaf 92918464454791) (leaf 871577492225609515379708264480)) (.fork (leaf 443509318355) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 66524279119897)) (leaf 4473241)) (.fork (leaf 4522451) (leaf 4587991))) (.fork (.fork (leaf 476933612333) (leaf 990414902064898750246649135120)) (.fork (leaf 4391241) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 112705378295877)) (leaf 74225826193411)) (.fork (leaf 132505178595533) (leaf 475188568873))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4276553)) (.fork (leaf 124808194449539) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 57432909)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4432411) (leaf 4407707))) (.fork (.fork (leaf 4538769) (leaf 55777923)) (.fork (leaf 58186665) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4292893) (leaf 110510650499207)) (.fork (leaf 4555201) (leaf 53332555735117))) (.fork (.fork (leaf 113811198697607) (leaf 4522489)) (.fork (leaf 439079592649) (leaf 48934106112023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 121510330736797)) (leaf 45631544647683)) (.fork (leaf 141304358985951) (leaf 470624609051))) (.fork (.fork (leaf 4260137) (leaf 851768033450220264447797690392)) (.fork (leaf 57039645) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 132507057823917)) (leaf 4325755)) (.fork (leaf 129207986053219) (leaf 226))) (.fork (.fork (leaf 57056031) (leaf 136903761928345)) (.fork (leaf 457066963705) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 99509896421429)) (leaf 4407799)) (.fork (leaf 139103322218653) (leaf 5014111))) (.fork (.fork (leaf 43756789853) (leaf 742796666782183246296282071052)) (.fork (leaf 141303956300021) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 841863304062557166928214392852)) (leaf 31339772813337)) (.fork (leaf 70927023611969) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 58384665) (leaf 133)) (.fork (leaf 121509793849421) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4260135)) (leaf 67627683438675)) (.fork (leaf 48051224604) (leaf 4555189))) (.fork (.fork (leaf 141304224686273) (leaf 43488321625)) (.fork (leaf 100615985488007) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4342031)) (leaf 119309428007063)) (.fork (leaf 4506031) (leaf 467671458581))) (.fork (.fork (leaf 53565813) (leaf 4325687)) (.fork (leaf 54876693) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1158785629363652716749034913876)) (leaf 52231030431771)) (.fork (leaf 693292364427837485998026178580) (leaf 29140078338053))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4342113)) (.fork (leaf 68726792233005) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58384669)) (.fork (leaf 46734143692805) (leaf 132506252353741))) (.fork (.fork (leaf 141304224751841) (leaf 57826173)) (.fork (leaf 4587989) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4473303)) (leaf 4522491)) (.fork (leaf 4473267) (leaf 136905775554793))) (.fork (.fork (leaf 4588005) (leaf 106115691372703)) (.fork (leaf 101716973658265) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 931005867666333557036501762104)) (leaf 18144022437905)) (.fork (leaf 128108608643271) (leaf 452637237995))) (.fork (.fork (leaf 44964896879) (leaf 132505178579089)) (.fork (leaf 52229017165851) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 47380054034)) (leaf 101717107974313)) (.fork (leaf 4407767) (leaf 66527500509225))) (.fork (.fork (leaf 4538779) (leaf 53002939)) (.fork (leaf 35736342732817) (leaf 4588003)))) (.fork (.fork (.fork (leaf 673) (leaf 1129071441495734758279361364040)) (.fork (leaf 473577759523) (leaf 4424137))) (.fork (.fork (leaf 42334217707533) (leaf 55990941)) (.fork (leaf 45501833335) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 119311441272983)) (leaf 66527500640329)) (.fork (leaf 140204578660475) (leaf 141304224751857))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1109271653573446052925511303232)) (.fork (leaf 123709622493385) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 138003542139035)) (leaf 140204444672231)) (.fork (leaf 105015642808479) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 120407060602907) (leaf 80823165411331)) (.fork (leaf 95111849811981) (leaf 141304224686305))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4292941)) (leaf 55056939)) (.fork (leaf 99509359501333) (leaf 17044242358287))) (.fork (.fork (leaf 49796268086) (leaf 4211015)) (.fork (leaf 53331750395977) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 41877512257)) (.fork (leaf 140204713140347) (leaf 92919001391241))) (.fork (.fork (leaf 106115691372719) (leaf 4424081)) (.fork (leaf 140202833862815) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 57219891)) (leaf 4588001)) (.fork (leaf 4522423) (leaf 463107498759))) (.fork (.fork (leaf 4489723) (leaf 4260225)) (.fork (leaf 85214231748619) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1105924)) (leaf 452368769771)) (.fork (leaf 58384693) (leaf 124808731320451))) (.fork (.fork (leaf 57729796874309) (leaf 46732801155093)) (.fork (leaf 29140078370853) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4211055)) (leaf 891386950410734484999266664488)) (.fork (leaf 57105189) (leaf 476665144109))) (.fork (.fork (leaf 52228882915343) (leaf 14844413698051)) (.fork (leaf 55401045) (leaf 4358523)))) (.fork (.fork (.fork (leaf 4276485) (leaf 4456945)) (.fork (leaf 655) (leaf 4555249))) (.fork (.fork (leaf 4276503) (leaf 931005867666333557036501631032)) (.fork (leaf 66526426865737) (leaf 53332287348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4555261)) (leaf 4456879)) (.fork (leaf 137997233119323) (leaf 53328528777233))) (.fork (.fork (leaf 4325659) (leaf 38655893521)) (.fork (leaf 68727329169461) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 33538661785629)) (leaf 671)) (.fork (leaf 18143888236565) (leaf 136905775325399))) (.fork (.fork (leaf 123709622493337) (leaf 470356140827)) (.fork (leaf 48934106603603) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 110512261243017)) (leaf 30238650343447)) (.fork (leaf 31339638497305) (leaf 4440499))) (.fork (.fork (leaf 95111044505613) (leaf 475322802985)) (.fork (leaf 787387293610801321311109234718) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4325655)) (.fork (leaf 58384761) (leaf 48930482233367))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 91818415939715)) (.fork (leaf 43432789811215) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1010224360840251973481320742936)) (leaf 87421443301511)) (.fork (leaf 34636696870935) (leaf 4260119))) (.fork (.fork (leaf 53330676293657) (leaf 141304358985919)) (.fork (leaf 1059748007188411278803332268172) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53332287348761)) (leaf 53332287332425)) (.fork (leaf 68727597867061) (leaf 4407687))) (.fork (.fork (leaf 4440533) (leaf 4440517)) (.fork (leaf 464718308107) (leaf 141303956299993))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 137997098901595)) (leaf 134705544077493)) (.fork (leaf 136905775308983) (leaf 4473271))) (.fork (.fork (leaf 450892194535) (leaf 141304358969537)) (.fork (leaf 66526426767385) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4522465)) (.fork (leaf 83022322917507) (leaf 4456895))) (.fork (.fork (leaf 105014032031895) (leaf 35738221977645)) (.fork (leaf 70926621139049) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 53762445)) (leaf 140200686117039)) (.fork (leaf 117111747322053) (leaf 120406925860891))) (.fork (.fork (leaf 140204578889951) (leaf 1247920940039705221737177612408)) (.fork (leaf 56531679) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4489665)) (leaf 4473301)) (.fork (leaf 100617059360903) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4571545)) (.fork (leaf 53332690001951) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141303419248833)) (leaf 841863303177095435342177665044)) (.fork (leaf 464449839883) (leaf 132506252353681))) (.fork (.fork (leaf 40132468775) (leaf 66524279119913)) (.fork (leaf 4227353) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 35736342700049)) (.fork (leaf 4506001) (leaf 4489647))) (.fork (.fork (leaf 70926621024345) (leaf 58384765)) (.fork (leaf 53332555767885) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52c50749f98f0a274c4eb89f915b619644a3894d15c927e62f383e3040a1474130831d13f12b961c1826b13e62b8e130831c95c32b6c32c4adf840a098418e83910666134442187851162274c56ec3e30a3a0e0a56dc89b0ba127ce4f9813a93eb27d40474ad98e52283a506c09f1419282e3c68a0a95af02244124ad58ad2096a569c6b307ad2b4606b8772959f12bc0cb4acd863600aa565c8ad0bb92b261678724958f11640a34ac58fae149a561c2110cc12b061c5809c957f20e42be4abd84da1b2255dc3f301dd2ae6195803a956f21b42d24ab585321bca559c42102352ac63d584f6955f07643144aad86a601c2555c0c30eb52aa6248817e954f22d42f54aa585b61cb2551c7dd0a5d2a8610c86729403117c5004a9f829a280254ec7db14012a6e2968a009533084c5004a978cda280254ac5c70c412a4e500836b0a852a4650080850a85265e4cb8a00951f12ac5004a8d83262802545c31714012a260138a00950f22a45004a858bb22802541c2cd14012a063918a0094ff115c5004a7d828a280253dc2451401280e5008699140529e650080c1140529de500817d140529d65008301140529ce5008013140529c650088b3140529be50085e9140529b650082d9140529ae500864d0a8529a650083790a85299e3ff8a0094cb15345004a6384862802530c32f1405297e43a8a0294bb0a7c5014a5b940600b411a492f925e280a52cca030bbe08d252bc83b140529562bf8a0294a709bc5014a518d96280a527c3f5140529360788a0294971e2c5014a49898e280a523c1a5140529161968a02948728042f68a029483280416e8a02947f1cbc5014a3d9406118c5004a3b9406086c5004a39940619d45004a3794020e4c5014a359406211c5004a33940609dc5004a31940622045004a2f9406199c11a49119222280a516ca03044a2802515c3a1140528a60548a02944f214c5014a258b1e280a511c2811405288636e8a02943f171c0c44a1d9402280c2b4839308c6096c33485ce943715ec22984a90c8a07cc3b881150e3e1e4c1c3806c9433004450bc2eb087527de4fb89f3113600bc25c826104d6081409d85d113f928563b187b50341284e4f9889b129e252c102813b0ba227ea508c7dd0a5e08aa507c583141b069c505ca0b141a233c4474a0d92ba257c20588570aae0a6c3164a0b91a2223a504c261063a0e42502c7630a061ed43538a04940f14e44738226940b0c8c4d381a09403200c5004a038aa62806323836c93ff0e0c4a3865893fb25244a689fb8706274432c49f984d625243c289d3070527de41489f58f9a27ce44d82c093e30b1423e49ef8e3211f24f6c13f08f927ae28f847c93d3081c23e49e78ca611f24f2c37d08f9278e019847c93c3219423e49df8b3611f24eec1c908f9276e23e834b02d1276623e823702d1275e23e868902d1275623e874b02d1274e23e848102d1274623e82f702d1273e26c8542939b06d42a149cb8c1a150a4e4c33d0a85271e0258542938b221c2a149c38d0e16f423e49c18d0e0acc23e49bf8d0e1c0c23e49bd8d0e10e423e49bb90d21a1a4dcc5a10d0d26de14b8686936b107434349b38d261a1a4d8c5f50d0d26be343815b076926b63438229076926ae34383a5076926a634382870769269e34386e50769269623e81810171268e23e83050171268623e80170171267e23e88b701712676343868f05e1266e34383bb05e12666343875305e1265e4108542932b0c7c2a149938a8600c411a49918a86186c11a498f8a86018c11a498d885602e24c5c1df017126261ce80b8930f02e42028746930b02e426d8746930702e40db8746930302e4026874692ff02e4444874692fb02e434a82f092f702e41de82f092f317842a1497785a2150a4bac7270a8525ce178845b017125c606382f092df1d74178496d892a0bc24b5c01905e125a645c82f092cf17bc178496585be0bc24b1c73305e1258617880470001257e17885b70001257617882ad0001256e11e816892b31a340b4495782d2231423e495582d217e423e495385d205a24a8c1690fde11f24a7c169045e11f24a6c169075a11f24a5c16910be11f24a4c169051a11f24a3c1690dd211f24a2c1690df20ed24a1c169084e0ed24a0c16902420ed249fc1690f660ed249ec367046924ee2b18234927306f41da493782d203dc3a3493582d21e443a3493382d2134c3a3493182d206b43a3492f915e08d2496c129046924ae2858234925307a411a49278c7208d2492c3630469248e11a80670a8524862a38234923f08d411c8542923b08d41db8542923708d42418542923308d40b78542922f08d417c8542922b08d40048542922708d4058854292230e3c11a490f88ce1d1a486c14f0e8d242e3f087469213087c3a349078cee1d1a482c3970e8d240e05187469203212c3a348ff8b121d1a47ec5b90e8d23ee157874691f31d1c31f80b891ef1d1c03f80b891eb1d1c40d80b891e715843a348f18e8e034c05c48ef8e8e128c05c48ed8e8e0c3c05c48eb8e8e008405c48e98e8e228c05c48e78e8e113405c48e58e8e101c00048e38e8e1e5c00048e1823208d246fc7a90469237627a823491b7075c11a48d986a208d246bc0010a9e1d1a46ac89d0001234e00084bb05e12346000834905e1233e000806105e1233600087f705e1) (q (ReplayFast.packedGroup 6 0x2ce659c8754983f0b841cf4b418eaa2d045734c27984e26ac1528c1f06b60682613cc270b5e1e12613c80f183d30962e08c23810630862548bf588a615ec60ecc1d069e2fd260fc3070a6a03f42e080830952114c2bd8c1b0eaa2ce4194834e983b0ca44b08240973b179c5ce83e2983725841204c19919e223a588c65510561d945884a07956214da5f7c6b50a362aac5348aa317de1cfa48fca23123e25445178a1f093a098c370893893fb25444a7894b13f92b6656b863c941b28341134b21954e07c258bc9610482130c3128aa702b22c5c59087ad05c92b9e0ac898713060f6c5738ad9140d2cde05f8b36933b2afc3a6899c982f25dc4e4859702ba0a8460acb5302f5304e47a81b09823267c4d286cc981f190c53a881e981b24dc498893b08e610a2605c87109f93026415861d1241301e2728410980b2ab427c4c038db6222a600c6450ee127d64fa826a97ff0fa451b857493fb2b7c5048ae0973b27f45ce4bfd898607525a4cb490a312fee55b888512d2135a5bec3830cb21c545be4ae3932e2ac439e4a1392a2284c571826a97f3265c55887e697ef016c51c870e968302fc5a04bf596721d525f9cb470bed2fc61fe82fe97df2bbc3a24bed876229dc3f8490595622964482890f09b92fae55586f717c52f965588a5917c92fa6361854901cd2f9e56889c90442205443c4be58ebe293c26e4be394d21d145778a1097c31e9c3484bdf840a15ba5eec1430e261fca5edc9970a6e03fc39e4bab8f3a2eaa5ecc27b118226c25ebcab1132e1cf25eac2eb0e8528264e889d7070628241354b2f965e1d0a5e9c30b05452eb609a8bb697532ac44cb887f17522eb25e8cb2d00152f3e1ed8ad90a712f3650b88be9797008c2a5888497572ac44cb843107822eaa5d0cba1128e2b7a5e4c135176e22fc1ca88cb0a362c2a5d1c14317452dce4ed878509a22dcc1c84b69874e2da41724bc78616026a5b9c9d916e52b6e53287930ac92dce5b98947129219641358adb168b0c74102826096e72dcc5a24bc58f262d425e1ca61118d27fe1f1837b0a3a1c544ff4bc18da6207a5dfc60703c12ef632280d4940b28142364bbb8ec611b25dbc997176d2ee64df89c30a092ede558873c973701645cd4ba1973a0e4419984d110861e145d0826a976b2b0417a4b318a962cc25d9cac1118d2ec62328174973729a429984a5173600fa5afcb5f04812ebe28986b103a12dbe5b78784975b21fc2214bab88862ea6586853696af11a45ab4ba78eaa1a5c23b49f3812a0e0c4f9856e96632a642ea8b30974b189c53d4b578f06196c5ab8048974709a40244ba19162275c1f18659173f1c541bd4b9d88920814130831d04d52e0e5608b829673123c59c4b3782be2cda5b0cb610035283e0fe8a0e93ef27dc2ad49f993f210b25cdcb0f04612e1e5c3877a9733210c458826a962f2c5c31284c312c209025c5cb8b11092e5e12084c30c492e5617584be97272a2c2b2874517231c145c7c3fd00052e365c08b5097170e6459987f296bf0cfc5af4b898e3e0e1a5c3c659170b1c543274b83927e250c0024b81957e267258bcb17141d2dfe175858a96e725344ea89d913b60e0c32c8b730f092df632788430ef61caa4fec44906f6147438a89fc93f70f8c1bd851d0e2a27ea5bdc87b03c20682598ca6b16612c663fe8b1896f30bac40b4adf95be09aa5bbc25d0bc52d165a2826a963329ac500871d16612d562eb8b549643283c5908a0b163219f25bac21d10992dce56d84d10a3a0e441f185e696e3181c3194b6f8722134258acb150fd52db6549877e96332c2c58c82e4961729a45854b6b8616095a5b4c10500ae1f125b3cac301c52d96428888a96c72b0c0ce4b61849e27de09189f993f227dc10a4b5181321c7c5a8877096bf144c07683d316bb175c32e4b4b969614625adc33f16b3144c1e94b57807e2cbc2c54a15942a1ce401b4b55841a01b24fac31d13ea02525a9c7df0d9d2d4628987bf07a604542eb8b4d041a08fc0364b4f88ca16fa5a6c867140616725a5c0570eaa041434b8477074d2d261d3810500ad2d1e1858124968b27544ed838314131e144f98a0909a12c5e58b81fc933b25f44ce89a302e12d0e06687e496831fac59fc649015e13844494b3d8d4e11b24fcc1ab01ea27e41c84b3b83362652598c06f110a2cc43114b398a7a2cde42c81c30b960dcc5074b35822a01b43df83870ee21c7a599c46502d52cc6360827c965f0bac3c74b2d87fa03ca583c977160d2cae5348166965307dc593c75502ee1a5c3a04b2592aa0d32591c47b12ce08c2480c133120207d2590c83f08ba0f6c58fc6490eaa224c05f84e10fd602ba58ec95d08152c6e2658665044d2c660fe8b179126138405787eb162b02fc3aa4b058d6a076c28d897714d60b2c2cb8b0502cd2bbe57788ca96272b0411f879314ca0442588ca2311be28bc2398a1e960b0bcc582815c961f2c0c3c74b0d85f6040c3cc4b0b95161d1257fcab115fd2c2628d8744960f165c0ae4b058fbe05ea581c2eb11952c06360884095ff04d439e4afd86160dd257dc7df05f52be6232848c95ef1b040cf4af5833e1b0423c4af38c2a1e6442487df0ec20bec0c28a750a6d2bc62c58aef85d60042576c2ff07fa002a575c8cb05d622fa574c83f09952b9e506845d07b60562507c1590eee) (ReplayFast.packedGroup 6 0x2ad42604dbb956a0c926dccaaf06dd238e55288e30ea136de52c8ab10c2536d652c8ab100a936ce52c8ab1068136c64888aab112936be4888aab09c536b652c8ab1037d36ae52c8ab109b936a655484b2957f2afc4d184849b4f2ac44cb84709b4b2ac44cb87e69b472abc0dd4da1959226842944d9f94d22aac3a24b2b95562caa6ceca6915561fca591caab14d22c8a4cccaab14d208c255ccaab14d211ea583caa3160d266e4cd8ab9134a19e2472cabf11ca218254acab313322a52623c1030f4a311a6cdc3fd09e2311a6ccc6c10c46311a6cbc117188d2cde3aa8b3702ed283e1728a0f015e13825bbc15916ee14e25e7cbcf02b136560ac825d05a5309e0ac83db08b9282e113867d0cca282a5c2c26b0706025432c8b85184e037c2304c278da2309a5a2cb4504d5364e13582d704e927de19180370d4e1ce260fc323052a27dc60f4d91864600dc4fb85f0967b2cf41914b4396860c8a611c2950836308c428804e96c30a5401b8b61073d2ff614a83cb183d2d965b28294984b309413f829497eb04540e88bf50f7e0352610cc2103e604525dec1d1177a2fd259cc2410d222ff459c4b5d84822d740764d8f8706025428e86ba970f2e1c1c14b9f812a19645cf86ba97bf2f7c04a4d8d8c1e106a5c4c06d171230725dfc785177e06825b8cb710f09362e3c2804300ed36263da81a093f327e40d04d87806e0f2c2f84d85806e1d8c39c49398c62215449c49218c6213ac4904a1f8c620f3450f4d8389ca164449c4a3f89ca0c0c51f4d8189ca033c50f4d7f89ca21f26bec4e50b7535ee272808a9af313941044d7789ca073a4eec1030dd627724d8c103091626c25d2c103174935d608188c89ae7040c2d84d7187fa15e40754d6f87fa05e44d8499587fa03844ca4c8387fa20246414d6d87fa0a9a6b5c2eb05fa26c26b4c2eb0e61359e175868a9acb02b41288a1e9ac702b40dc4d61815a00924a9c8230e9e254a6afc823015624e26aec8230f4624826adc8230621356641185949aaf208c1444d5589121af44ca4cb58912181465a4989891211ac4c44d5389121f526a8c30b09d227726a7c30b07da03aa6a6c30b054632d26a5c30b0cf626226a4c30b0d3e320a6a3c30b088d351618581489a870c2c05d4d418616102269fc5730dc224e2479c57303da23ca69ec573105934ee2b982d49a7315cc2bb4d378ae6115269ac5730d0134ce2b9856c9a6315cc4274d2f89da0a0c49c4d2d89da005451f4d2b89da14444794c1389da1e546094d2989da1d9450f4d278cfa0e341fd4c0b8cfa20fc5054b1d90ae164c6058b1c9a4b1b043d089dc9a471b0400789b094f71b044008a7a9a431b0425e89949a3f1b0411189889a3b1b041dc4d1b8d82054268cc6c10b3d2c960898b249a2f17fc5924d15817a254a689c48712a534461d189389a1f0a3c51f4d0d83962482685c4151241342607d8c129a0f100c6094d058daa304a681c4e7182534063dd88f299ff04bc4794cfd886a23ca67dc6a9143d33e624e8a1e99ef017c50f4cf5821e2772679c29113b933c620b89dc99df025c0754ced8eae26c2675c77d132933a60208cb499cf055c4c44ce58fc62622671c72b1085338643d863299bf061c3f24cdd8e3e0262507c893141d336e551858b072a004423a4b9b95562e6a5d5cacb17552f2e55b8bca97832a9c5e04b31956e27345984be9954e2fa2480caa3120133665568a4f033211bc27c4cd79596224256dcaa715b52f0e5608bc295872b0c35f4cd595820012669cad110f1334656885ac999f2b441984ccd95960ae2665cabb07b9332655d86b6998f2aec3bc4cc5954e20ca661caa308e9330655187e8997f2a8c29d4cbd95461cfa65dcac50a0d32e656b8818996f2b140f24cb591ee1bf2659caa30e0d32c6561801c995f2ab43c44cad955a1312655caa70d8532a65608418994f2a440c24ca595aa1a0a651cac10dd932865608110993f2b041494c9d95961c3264dcaa706d132665538080992f2b2c2214c9595962242649cac30ed13246561818c991f2adc19c4c8d956e2212645cab70365322655b8048990f2a9c2b24c85956e135a641c8d30785320656a889698ff2b5c1b24c7d959a113a63dcacd0e3531e656a853e98ef2b5405a4c75958a14c2639cacb115531c655380e698df2a9c1334c6d95960652635cacb095931a6565831898cf2b040b64c6595aa0af2631cad50b9d318655b881c98bf2adc0f74c5d9596176a62dcacb0051316655181f498af2adc3204c5595461f02629caa3087931465518514989f2a8c0994c4d957614aa625cabb0fb1312655d866a988f29ac0374c45956e182a621cad1007d2f4e551815c986b296461a4bad91ee107c5438371026a2eb437e8bd305c5281e4cb8a06988326845648662982724bc6094bb7950e2eda5edcab117b52c2e5558b0a969b2b045a64bed95aa2fb252dcaa7181d287e5178a1e964b296c5924bf795aa2fda5ffcaa717fd28f65608749147a11fa57fc99715fd30fe5438bac987b2b04498893505ce28ac23f4c3b932e2a1c5034c3995a20a8261bc1150f7e1dc261acab100aa07e426e4c33955a1b1a60dcaad07e12d065a086250986306a584ca691556076c5844c31917e30be175865e985b106c3b8860f0c8930ae06480d101cd30a655d80d8963b155c58e88cf111d))) (q (ReplayFast.packedGroup 6 0x382477e4f27963e3bf2792cae91e4738246134f219e2e3c7e3d6851b16153c763d68b0a9e372d044af895d0bfa2e3c68f8a6312f21a746e24f19963e2f3a78bcb15141d3c561738cf69e27270c4de8d209e2321bc6f34f0f94ca06bc6434f0d85ce34a2785c9c9057630e2784c2bf18652f263d68bc89e0f364c5bd4f05821a33dc6d88ab3159a323275dc7ad083e146c75d8a5a992f28ac64b4c4d83a631324fbcd850a0636244d389f69e072e741198b831766297c4fa4f0184d2352277fc93f128a343a74cc14115c1325e1738a1f19f215145c18d3e993b15ac4bb828b19822be42078c9d1d32325a77ecc2714193bee6d586011b593be63158a8b17dd3bde5208a4d16122da250cc62b181e286465e4ef5972e385c5748b15167e309a70bce1716393bce58f8df89de32e5c58a4eef86aa374a708c00d1c213bb62998bae9dd70b9c5da4ee9958e375a773c56b187e2bb46604ee594da30ca771ca87187e3b865e68ada9dbf2d3c56d4edd986e3372759ca7d1d653b6e5298dae925324a40498db09db3295432b8db09daf01ec6384ed5944e11cc769ca1f1a0d3b466e985fc9d9f04242528c389d9b15743e88c729d97374c13e4ec99d4230ea763c1d318bd3b164cf89a119993b0e5a78c9a9d8337746ae4d059ab23412514c6711452304a75fc7b71cc93af65778d9e9c9b24f47264ebb97222c2a75cc925149a30d275bcb45024e01f47344eb594ea374a759c1f715c53ac65a2855f0a1239a2757cbf119793ab65d78b889d572bec61d4ea9942e37d2753cd4d05c53a965b68dc89d47329c1f34ea195f6372268bc585127a228452e8d16993b15ac1fb8cc1193a3a7e57c840e9d373a6c5a24e9d806a2a7c6e74e8d91c23a3274dc7b7102a39a2579caf3192d3a661e08cf29d2f2ec46538a75140d3a5646d820118b13a4e5428a069d2301f409382ab1cd53a3e5138d029c8327247204e8d945219c46814e8b87fe2eca744c933126231b273ec619038e39f2743c793186d28865108e669d0b0aac0c88e839b4e2bac72a4c31986232b2740ca231cff237c4d74e7d98a2241c5ff4e7b824e30e273cca3719ed39de64c8a0318ed39d64fe8b7316c939ce6b987c69233112c186876b1bd93146628891918a539c651088e11a0539be6da8925174e2da2734ce6915c939b65bb88e71c4139ae4f98bdf1cd3251c5704e6791c221146814e6595c22b72731c8db120139864068c5a9cbf00347084e5d944626ba72dcd95174e2d2272cc9f9167926be2398cf6932b374c4618cbc97d729a454889770dee374c6e28beb118626543288cbc935b337c4d689af177d395e6628d790dc539561018ab89ca727340358d9a9ca3269c59e4e4f93fa140a726c5850942345a725c56b1979392621f8da69c8f261c6a84e4594620bac10b80a0965f31dc5978c389c87309c5e78c0b12fe202c5064e418a66334a71fc1db0f5a349c58e48e5971230042c68b65067e2d045ac8b549a6b236445d8900996f2ecc66a8cb7075e0aa469a88e4996f2ecc66a83af196d38f650b8dc69c772ddc5064e3989261e7411f8c8b169a1b145c04b35984e2f3c4bf8a0c983b307400684731669286e50d8c1c9c6f20c46e14e358b4604e43d68a8b1c620adc5858a6d05da38ce5e38c329c63146c54587ad1b3e2e445904dfd9b2a37f2717ca4d1b5d389e7138b0a9c5b2e645b84e2b98022ef40748b8898d315446344e29949e31c2713cd4905d938965268dae9c4725e46e94e219b2a2c6a70fccdd1c3a384461b4e1d99ba003461b4e159b2a385270dca8d164538665e78c2711ce283270aca0b1c2a302a70bc8d1111d38564738b76984b300c6128c0119ba2d02709c863127a16142128d17147236d2708c8df145633da4ffc44913fd383e6c48b429c1b2b744a68ae09c1727e46c34bc399aa2f0c1d788e49c132c5459f4e078d8a324a702c9fb12a2253c4a58ce116e2364c4e989d7170d27ee4fd89511731380e6ca88ef11d237f2700ca0100d6124c6504dff926224cc636860118d537f66058a0b12fe2dda6fdc937126224ec2144df991de2f3c474897f184e28326fbc961172d37d65318c869be725846914df191d22834477896116ba2ddc2798b4a9bd723bc6058b7712c22d245ae8dea9bdf253c4a58ded97be27cc4e88ae09bc337845bb4b1d92be2c726f5c4f3174d37a61ec841f197a28645904beb94c625e45858beb0bfa14046e94de7950a367a6f2ca85040607dc6f1cd9f15d62b8a6f0cd9512fe2c6a4fdc94f129611244fd48f191de23c458e8b7715d12e2e55b8a6917152d5e5688ab716ad2e4e5558a6917252bce558899715e52f8e5558be297532b2c5d44bc995562a145e44b19938a2c62582caa315562c125f5ca8b17d52e8e2118ab717452db64aa8103105e2db26efc913015a058442d4ddd9226208c3f6885a994f23d4244824d194d376e48985730752216a6ecca3109da0cd42da4dd792aa1b041f28b6c9bab1b0433780a09ba723d43608761194d3746489822d10b5373e4aa809116d937364aa857116d9372e47a849b194d372647a86a5194d371e47a80cb194d371647a83c9194d303e553862b083e303a5f3c6e717cd303632588df18192f765348aab08462f726e1cad3026d2b3e56786d89b832444555834491af235c55083889b7f235c55085249b7b) (q (ReplayFast.packedGroup 6 0x2d946008cdd1c2233dc4d786a311ca286c681811d06ae2f3459c4faf9966242c6d54d7397320cca738cb97148e293459b8b390a2e2eda706c9491c193e963158a631b8a374c5f881311986343e4b58b209d53201c7544ba18b462c8256fcadf12922e827d0c9fd16e62d946008cdd1f42275c5cb8b15167e309c5748c0b111e237c5118b6f173a3a044728fa912fe0dc477e8fad1c2e25dc27d841317a617dc0bd8bf1168e2bec687805306e2202c59c8bf913d2279c7d58ce89a1f340c3518cf69f5725b44084fa9838e300466e8c2715d2223c5118b971e622f3c50689791f523c5c28d84231f56385c35a841317a63af4461801114822a1453f8b7f16722cdc5e5875f08de2b146374fa193fa2dcc5b28c0119ba2e5c58a8b3f184e2ba4605888f1f42343c4bf8efd1f4a3a047d688e51ce2385a687c9fd16e62d946008cdd172e2c5459f8c2715d2223c7988bcf141a25e47d28e8111ca3ea478b851b08463eac70b86b508262f4c0088b03094a2caa7d0c9fd16e62d946008cdd172e2c5459f888f144628bc1998fa1138626fc4de8b99127e25144a48adf1d0223947d1897f06e23bf44978d0f149e294c59c8a0f1926146c6b9835c9ce30dc427d841312ee2f4c0bd8afb118617dc6008cdd172e2c5459f897f1dfa288c46f8e1119ee308455986a31ce2202c59c899715fe29cc53a8a771e2626742aa8d50933b230c57b85f71a8632a44ce8ca09f5b288c46f855919ee1a8c6814fab88463a040e386191446237c24b8cf71e8e2acc45d8b371cfa314c53f8ac507de367c5de8e2b166611141cc8c8a9f5318644bc888f1446237c7088cf71842201c5338fa71c2e1ad427d89949f4f249c69a4fa593fe255456f4d73968e0bb27d1cc0119ba309c5748b971e622f3c5068a9112f23e8c4bc810d0c32223c51188df145e294c6878e1119ee245c6108d351b5e201c5338e171552372435a8d7306b93e8e78b8a690a36108c69085fd085e1b7c6498d9f0c6a29fc6d14fa18bce2dba7cfca8516453e7653c8dd297a3334c5e88da6991f25bc6474e3b83ba092471d4f9b878a0d5c71d4f99956633da7cbc6a10c5e34aa614c533185125a64e4839b18852e4e5328aa7035e2e4a5dfc9db13b227545bec949129a2df466f8bbf16e225a261ec6ab18793e5663887fb19893e4e5438b2716523acc7c8c8bf142e30bc64d8a6d1e5d39d66018e7513ed3e3e0118d969eef25447bb8d929f1b254476c8d3f0f353dae5158f6a9f171c1464c4f8996d23e1e545851b1b3e3aec5c78df10e0a37d27c2cb81193d3e0e5628c01067e0b0c24f8d8d186e21ac5328c989f0325441738a2b1a7e33e27bfc9790d3a3aa27bec51b1b3d2f3620f8c3f179a296a754ca631d52371a7bdcbc9146237c27bccae91eea23a44738ba716ca2d244c38b769e0f2e1c7834f778892253c4a58b9f13a2363a7bacf7516ca23bc5d38b491bc13dd64c18b4b1c412e8e4bb828b1eda17dc6604c938a363d525bdcf4717fe2c9c552825f1959338666f8ce116f625a64d38b4296f32c0c5bc8de712d225946494bcb88462f2c5d18df29ecb288c5718f650be63dac7b9cf45186d3dc6542813515c6002c28d8b8f1ea9381e6018309102636346c281a31ecd2e163888c5918da358c0434f6b85ce30f44c2cd6500c932d666e8c01067e2d645aa8cb5067e2d645aa8cdd18022b144c28d8d1ed6062c2f98da506c210c45c24cb5995622f46c68433130b068c26489849bc337845744985930a3db465a83430ff218ec64a8e0709262afa7b7c4311b9d23c64988b591be226047a288f1186e236464b4f6986e22b8c45f8c2f001635b417185f31bf22cfc66e8c01180638146c28f6d1b1a3dac6558aa5117a2c9c7b48f09139e10c41e08a6f1bad3db60d184c91a993dae5628af71a3a3374600833f1b1a2e0438b8c3709262d427b4c371064e0afc6a68bb907ee34925d5c97915c622fc61785f31bf22cfc4a889971806337c7028d850d3a1e746e98a7914da3c4c6c58d9317562b142198cab1b1a2a9445e8f09164d3d9e2648ea69ecb25e46008c0310261aac6c28c370d3a2f5c5338ea09d4f3a9c5eb4bab92f2253c4a5869d17562bcc1b08b869ec73bcc5b28b1f15cd3d8645f8ae29ebf24fc4a28d2c9d7b25dc20985a91d7a2f4a7aaca851ea93c0644c8f009ebb25dc20984fb0d8a3304671caf119152b7e5ce844906662dbc56f8ce313a6275c4a68b869eb722947accb231666365a5d0c449174128fe49f8945147d39ce7398c289eab3d546f34f579b3e3d561388ab89d6b28445f18eb511853d4e4e48d209ea3308471cc3371c713d3e0ed8a8517dd3d362648bd31d3e32527a5c51b14d225dc20984fb17a6230c008817b16062c245958a711e26050c01189b09e93294c6d8876d17d13d1e524846f19893d164bc8a67100e374a7a1c75f08de395e5278e571b553d0664486c518453cfe65e8bf1150e002c5714f3d95ba007c5ef4f3b88262842757ceaf0015311e4e6854b188d3ce6253896f19113cde5cb8f239e46302a79aca5b12de322a799c96519353cc64738b971e31320e07481fb19053cbe2d18f089e1b28ac7864f2d979a2c82518c97914c62a1c4cb8a690a363c742fe8b03171e3c4c6e988bf06aa2f6c6784dd594623752767c9c91d9d3cae07481fb1a913ca678f8f169c13) (ReplayFast.packedGroup 6 0x2a1c239820114c6309446f8a2f11a2233c2e1888d1ac63c346948087184228ec7a281310be6376c64d8c3b181227dc5628ad7101a3e5c62e4c7d9f422f3c58a8b3e9e432ce47e48f1b1e4238bc5e78b15167d31260cc8daa970b24ac52c88df145e233c5268d7d1bba32cc24c890b124236aa6eec8df124e24046becd5f0c21356e0118cec9a731f2462a4d31971e2f7459180231add35ae571800b117e2e3c5ee8b23004635aa717ca4d125623341e28fa10b8618446998d571ab238bc6d581991b513f267e4892b14b211cc1008ef3184a237c51788d1119e233462c85c30c2222340288d311a6634e469d8d571ab2356c6948d7d146e37746d58c351b6a35747e1893b101a054c4798199120a27dc6d48acf07a22e147178c49058631f46dd8c56962706bc6108f0d111a13347d0887318b13b0646f83ff192d34f64478b971c1225e45318b411de62d9455388df13fa2adc08e8d3d14ee29045458a871e2e2ce44938ea3184200345158fcb19f2041c6d88acd1d821a743ce86d31b8e285c5bf8b129d833bcc46888cf1d820f144794d3d823a2adc4478b971c122a9c5a089fd1f8e3f0459c8fc91d812c4e79c8a5a9d4725e453188071d462c4a760c92b14b23bcc46f8a2f119e3b0452c8c2511be28bc46888cf119a170c308888d00a2358c6988d391a7634f46ac8fcb1afe021c6ed8c09127a24ec24c880d0496054c6948a371b5636d461a88f312a624144858909128625044fb8c6d159e0f4465d8b630eb231225b1cdbd16c53b0662c8cb3117612644908fc31b5628dc7608cfa9f87242c78c492182020a146ed89209f83382408e8fc7156e3bcc5b28fc11f86237c5158fcb111a33e47048ef3184a23444678a311e2e249c7e687c913ed3f3648088f29f8725e47e14fcb91be00345158d289f930f145e78b15167d3f1e3698f7e9f8b0f146d54fc39842286c7544fc1950e25e4239800d11ca308450d811d1d513eee5cb8f249e472e5c7918fb11c2e2e5c7dd8b15167d3efe46f8a2f119e092c69a86111bba35727dec473143d3ece5ff8c5f18e2074c52488e29f772e5c5e18ef316822d9451188df179e3bf478b84970a363eec534897915222d9451188df111a01446948d79156611cc0068f4711ca308459b8423100e299c53f8d9f0bfa347457b8f131a4a2a7c7da4fbb9cae24ac59c8a851f7629a44bc8a9116ca2acc45d8473001a31444728c2107de324c4038a67177a17f45998b03088a347457b8f13073233d45e58a9f1f653eee50f85211e8e2cdc0fb8fbb03ee2a1453489791522324c2fe8b031e2622fc69281271b4d3eee472820118a22a841f78bbd1f7635b429988109f77002c5eb4fb98bfa2c0c7898cf49caf146c24b8a23172e237c5178fa11cc632cc69a88e509322a84485890719f6287c72b852116723d1c6628c93166e28d417681f71aba2d1c7dbc91303c53ed66508fb3995214345c04bc39e322c5e4938a531446237c24b8b17092e249c5298a23119a170c30880511a66355c6bc8bc31b5d2c5e6598fa7120e287c2908cc497873d1c6d44a09824e375a7d8cb971e4929861258d2895bf107c029837115163be428d8b0913220bb45a38d4d13de1412675c61911c2340c39a8c589f43236c100890093fb27f45b98b65180233747d08ceb172e2c5459f8c2715d2223c51788df15be29844bf841f1dfa24bc5138fb11c2e25dc31583d91df2014c65e8a0f1e7e17dc59c8b471a9a249452689ef1dfe01e45048913127a342a7d8cb3f12fe3bf47d8888e94c327f45b98b65180233745cb8b15167e309c5748fa11e6228344bc8a611e2e2f0c4fe8b7316ca300466e8ceb172e298478b8b15167e309c7988a0d179e2b7c4318619111e237c7d0851b14622c5c59c82ed078a24ac5a38e2b177a07ec39b8811155e17146d58a45166d2f0e77c8e169c57036c1f78c5494c327f45b98b65180233746758b97162a2cfc6138f31141a25e47d08a6315be08cc574888f11be28bc60c8a61162a2cfc5e78adf021a18644fe8b7316ca223c46f89271f4e38444808cf718422af410080db146e239450d8bbd1c5636c408e823f0e6e322c56680a513922faa530ce170c5639c459c8a59124a1ad44ca8ac7100e30840068a2b1706282449e8a611786342c6ee81629ce3298c7388d7297432a045d04d73950e2f6a738c979001617cc5f88dd30a0228425f5cb53188533ae56f8fa113fa2dcc5b28c0119ba2e5c58a8b3f184e2ba44478ceb12fe3bf47d88e1712ee2fac4fe8b7316ca300466e8b97162a18ac4bb8371197a05ec57d8c3f1672286459f897f1dfa289c4978a2f15be39c477f89251ae63ecc5328e1118413ece56288c30c5625dc513892f11be28bc56f82331bd229c45398a77151e3ecc46f824b19ed3ece68589131a4216ac01e89cf133a39ac6108a5f0ce200345d94beb9df2283a675c9fd16e62d946008cdd172e2c5459f8c271e6228344bc8fa114c62a445e78ae9111e237c5178adf0c3233ac4bc8a6313fa2dcc5b2888f15be2fac4bc8a6311be2b7c30c89fd16e62d944938e111202308455e820101b6201c4728a1b1c56047411f8c8b194e0e625f5ce170c561ad44ca88071c223082675cf1714d2146c5188b17167217f45818a591e2634944e7835519d62fac4898e171256342c24c89009f63289c46f89fd16e6)))) (q (q (ReplayFast.packedGroup 6 0x17dc595820b17b13c3628d81db12ee165c5868f0d1429356652c88df145e233c61a8551058e3564490856709323982786c20b165531f649e84a1124236d2716ce2d1b093e065278a591f023ae25d4c2c709422e1a71eca631ec21a7471e4d6b950a35aa586cb0300223e6e35a8bd2972726ac50a4f118d6a32fa66bc13914fe3d5a7a0c4fb14a625d45118b6508263cec46180111e8a2dfc6108fcb020e19546d88be9159a2b1438b8f409f03288c517840d1ebe34ba757c6b51d5e3aca7ddc88f1f76163419f8b5916ba13cc7c08cdd18023de470b8cd70b1a0cfc5ac8b5d09e633746008ba711ce2f3c4748b6516923d8c47a8f1117263e6c3178be1161a39d25c9c4f318022e9c470858d067e2f9476a8927108a19c45b48e75186e146c3d68b929e2323a466e8c0116ca239c2c6833f16b22d742798ba71692267c7b18bcf11ea2d547888f9b0c5e2f8473a8a870da61e745d44f118b1a0cfc5ac8b5511d233746008b6513b6268c4d0899f16ba13cc5d38f63144e23845f28ed3124e24ac5b48be10a362a2c78889c9094a042469885fd16661e0426f839904e62f1463e8f0d179630e433883d51cea2b144c04cd789e62e9c4738bcf11d22d947bc8b491c2e268c4d0899f1ec62cfc51388cd11c223d42c68e150ab22f94769892712562da45f0851b19ae27244748b650a36385c2ac89db11c2324c7aa84a5021217f45998b29073209cc5248bcb18722b1443f8c711cea19544228c1299af23942398ed51a522114158888d0caa1c8430f8e7518a2235c3738fb3158a0c2466b8d8d16f207027c0cf311f752c3643f86e71619260656b8c5c961b3b145868c3a9dbf3b7c1f34c7d9f9634a461b8ab30f262d326e5c4731d2a23e66c080509ec304743698a5a9eab2a147aa8b031ec12f9651388e11da631644468d290d46304a769ca2711c2060c45d8ed29f77223c7dd8cdd18023d8c2c6833f16b22d742798f791c2e2f9447c88ef1bf237c47028ba715222d245bb8dcb1816298c4bc8c7d16b237c44bc84f3174e37e44778b4916ee302c5318a9112a223e408e8acb16d229a428d8b0b0bfa3ee41aa8dd298fb2d5463e820112f2298c4c08a911802300c7028951129e252c46f8cdf124e3dbc5a18c59135229ac6c58d93170e0d5454e8dd31b92329c6e385f307ce2e945f084251f0236147228c3698fb2da453487ad0a362c2c2fe8fb906aa374a5f2cfbb19ba30042c6833f16b22d742798c0316ca260c4ea8bbf141a27fc5d38b4916ee2f9466e8c0116ca300c5df858d067e2d645ae84f31ef22e9c57389a51342385c46f8f6318fa33746008c03177e35f263ecc7d1802163419f8b5916ba13cc5d38ae71692300c5df89db1342267c4c188df1ec62e1408e8ae71802300c5df88df0b1a0cfc5438f231bba24045b4892d19262ccc4e484a5021209cc5cd8c39175e21fc1f78e750d42314a5c2cbe11f3624ac5c2890116d22af43e48a8b1a6239d426f8f2098fb23941008fa11bba24ac5b48be11516146c78e82ed16062bf445f8c7d18a61a84503887f1ce92f9666e8c0116ca260c50684f3174e2d245bb89db17322dc47bc8ae7167e26944d088cf1c2e237c5178f630b1a0cfc70a8a23092e2c5c5b4851b17ca288c46f8cdd1802300c5ac888d00a23f2c6948d79186e2acc2398f4716aa2d0c5938a01139a008c53f8f5897cb2f945f08e731446237c6008c03150a324c5998b031ec22ca47a385210caa287c7e58ab3186e3e3c5a14e7391ca08042398c51143e2a841f78521175e3d1c15d8533165239cc4084e45835e38025d2ca871d6639145d24d639ac6021c62d8ad71d9d2b2e08e897914c630046018f6f159636ec08e8979150e2c4c7544dbb97c236ec55e87c901b636145d786d30d3a03a46e9827d1916152c5a14dbb924e2b2c6008c0311be31645898425186e36147518a771f8d2c4e46f8a2b1abe33ea7b7cd5f0c2139ee7b58c369d5330dc3c98ea895973004601800d186e2d0c5008ea29b9733746008c030b1a0cfc5ac8b5d09e62e9c7028df912a224dc49888ef11f2237c7b18a2312f2372c4bc8a2319ba30042c6833f16b22d745488f63159639ec51188df1802300c4938f970f5e36147b784ff16262f827b7ca231a7e33e273dcb6918ae29a464985fd05da2ccc78982731cf635426e5cb55040211cc6948d81143e223443b8545085230f448d8923186e3e5c5a18a67100e13fc3d789a91402329c6e58be11b0a3dbc6a84c5797c213fc4958f969cf7273c25281091cf53e5e46f88cd1966316406d88bb11ae34dc67c4b139802300c559800d186e2d0c5338337018a26a45008ca107ce039465389dd132610c45b64acb9a7e170a786c79d0da6325263ecaa107de2ebc15d8c289e431b4c64a4f23950e267c55e87c91e4639d25e2ccdd186e2d645e28b549e471b4c5d44be5892e2964495890119661264485892117c93e3e50089cd1f1d3eee7dd888f1c2e3c8c4478b971de62d044fe8d3d11ca3c841008e091de62d9455388df15622a1c5188f17124e31f4435896518463c345658b131efd3c364938201184a237c46888cf162a2cfc5e78fa1111a358c7868087184227dc7a28f9705860efc2f98c7315ae30ea63ec9271c122a1c558820112f2298c55388df18fa2b2c34e8dc7142e2c4c64d4c7d924e38247798c7d124e) (q (ReplayFast.packedGroup 6 0x2e5c70488df0c32397c6108cf7178622ec7a28f170bfa324c59c84ff125631625bcc88f16f23eec5df8c0119ba3cc27ddcfbb12ee34643158b7911ce2f3c59f88e9184a337c2c6833f16b22d742798a2711be3cc45d38b1519ba300435a8ef916ca32f45b4899f134227544ed8af91b16103c6c98b250c5625dc35a8cbd0022285c4748c2519be30045b289db1b1626844cf858d067e237c5438c7d1d3e3c3c4728c370ce2325a63ec62b12ee1ad465e817b15f630ec56b8a8711d230045b28d930022285c2fb8afd13aa289c46f858d067e39d463e884511ca11cc1bb8f83143e165c61482ab173e2eba592cbe1164a2e9c5a488e7179e23d44228e3b175234147374b259cea0a2c74f8c9511ca06bc61b8671192d39be5558a4d1cdd2e7e12c8c6b0d362e1c5cf893d14ba2c9268ccb7911d2163419f8b5916ba13cc47a8a271f7634645b28f311ec62e9c4cf89a1169238544bb86b51d8a163419f8b590d6a25dc4748b65144e237c03a88451a0e3ef45aa84fb08262f4c461817b15f22c045a989809d8b39d41458cc1118605ec57c8b0116a6103c7628c95158a21fc5f0880b1302336268ccb791802337479849ff944e24bc46f8a2f119e11cc76a8d81101a37446864de383b6146c5428de296f3163419f8b5916ba13cc7dd8b7919ba30046018cdf1ec62efc4bb89ff11de252c4a78df11e0e2e9c6c58b491b262ddc35a8b8706aa34644a7894b19ba30046018f0719be362c6c98b8706aa273c35a89771d120a2c66088c315f2374c50187b71b9d3a26511894f129633746008c031e0e337c6c58d93170e38145ac8d851d12288c35a8df9129e252c498893312ee237c5ac8ab11e9e2da46fd835512ee13ec79d899502f629d457d8127140d37ee5aa84731f7a204c1bb8d6504b204b419d860318d631846fd865718fd3a265f08a4f023e3a245888b551f7a204c5044d19981618ac531899493ff3eec5bc8cdd18022efc4bb858d067e237c5b2899f13421ad44ff862b197a2be42078d191d3e0a2c64a88e5035e11cc61b8a2b1a7e33e268ccfbb16f23374600858d067e2d645ae84f316ca2b9c5df8ba70d6a25dc4ff862b197a05ec5a98afb00222c0c50b88c3160234642fb8b4715f2260c5068b4916ee276c6018cdf1b16364c4ea895f1ec639d44cb8b491c763bda4cbcbe1132e2a1c79f8c7d0b2e27246088a9514d626cc690813d18852a566768a9511320e6c532835d190e263c0e68ba498fb1ad44bb862b197a05ec5a988c316022be4209898193b62724608854b19da0e6c32d8c4293ff3eec5bc8cdd1802163419f8b5916ba13cc5b28ae7177e2e9c35a8983141a2d245bb89a1133e25dc7b18e15144627fc6008b6515ce163419f8b5916ba276c5df8f631302032457384f3174e276c6008c0319be362c6c989d512ee13ec79d8011160631f427d89770192288c5738b3f1d5e2c9c7aa8f4698fb2f845278c7d124a2da428d8f5e9303260447249ff9cea0a2c6608af9081e325456289ff14463d3c5b48a531eaa2fa24ffcbe10ebe33643af801116fe230c57b85f71a8630045b28ae70b1a0cfc5ac8b5d09e62e9c5df89db1806337c6c58d9313aa27fc5cc8b7109f638e461b800d1f022da45828b4299b323947de85211c513d7e2528b2a977f300c4a88bbf16c93a7e31586d31d3d30a64d289a118513a7e0598c951d3e3c426accd3f19f13bde77b8c7d124a2da45458b0898fb31f46ac8b8693033ef42908a2309e62e9c4098be914a62c345b44f8194b2288c46f8a2f119e3e044928cf919f62e1c6ed893d1ab92c467838e051b0a1ad44bb84fb17a617dc4618b31949e288c66f8d8b12a23d546388cc5158a01ec5528f771e022cc46f94c1397223e0a7cecbd31ab7004457c8b031656050c6ad4fbd9446237c7de4f559a7e0dfa783c951129e252c66f89ab13a63c1a744ca2311be2af42098b5508e6204c6b280871d1128262908c7096f33eec5bc862b12ee2e5c5a08e0914c61ad44ca8cbd06aa17dc0088b471a82285c5d08b7d1b463544707c9c3137e01e25becb47150e2c844b68d511c5b270c4df835c96f33cdc5118fbb12ee2e5c7798b41145e234446788cd13fa2de435a8e0912ee3bcc6128f4f1e2e38b458a8b3f179e2df44d489ab1c1d2df64bb8c2516fa273c1aa8a0914a6288c46f8473143e14845f488131eaa27da504c8e509f63cec4ca88c314062822716c9770d6a38245488ef316ca30947168f9d01922f3c58a8b3e9f3b3e744bb8f4f1e2e294c35a8a23182630845338f45100e26542f984fb1d66239459b8b111e8d3e765e78b15167d38b67168b9305161a7466088c31f3a3c4a716cf5512ee38b44ff89cf06aa26025bccb3914b2293c5bc8941128a3d7c51f8827020e1bd46808cd9166e36a47228f1703b629fc5f74b799f762e5c35a8e09152225dc5a08b791e2e076c7308bef197a29d42fb899506aa35426bec6b512ee29a40ed851b03c610bc5a38d210bee1ec45e94e45949e24946d74b79924a2f2a609ca2318563f2c32a4f5592ee0a2c34e8cc1118605ec6e98afb14ea281c2188d249303049c2cb8e971982373c4618a031ba52f2e7048a231de6237c58a8b3f179e3d0447284731a7e33e2730c9bf138629a428d8f13085e0d7263eca5911be28bc4678c7c961b146c0ed86b512ee165c5828b07161a) (ReplayFast.packedGroup 6 0x23344228d851a0a35dc6bc8c07198a3e54722880511c53b4e45e8caa9ebb289c46f8d8500ea35e46c08c711f2a2acc5628f5d184534166828daa992f30843388c969347237c0ee88451da929e65398a791bd1378e09a8de299472e046514d8580ea21146844b9397262dc46c24c5796f22e5c4bf8efd162a2cfa4c0c62b1e7d3d46239800d1ea2239277acb79172e3bd44fe8981162a315c6f889271256268c5074c5796f22e5c4c08b15167e309c77a8a2706e23d8c6008ef3184a237c46688f712fe261c4fe8c5718162f9476989271256283c59c8a85026a3dc45c484731f7a3b5469484ef0a422114158888d0e42314c46b8fb30612308c0d18f6713ed37c620f8b97144e24bc1b88f6318023bcc61288df145e233c46688f7130e2f94317835716722a1c61f8135175a22fc1718ac9142e37c4053888d0e42179479a8c3f117e285c171841f06e23bcc612811d1ec23c046c48d849e6b2e241008473189e36046b288d71ba2343449d81531e6a074c6118f6d13ed3cd66258d11129a2b3a4d1cbc9167126065bc8b9712fe3bf458a8b3e933f2c7c6134ae7944633da6f8c8df1f9634a4610847314ca286c64d4dcb91be372a5a8ca8515c63a9c005896d171e379a62bcc271dfa15646054b7996f2223a592c8df16493eee5668c4496f3163419f8b5916ba13cc5bc89fd1f763d8c7bc8b9719ba315c5a88e170c5625dc6f88ae7174e1ad477c8cbd16d217dc461801115fa2bdc50b899f18ae3eec2c6833f16b22d742798f7916a2385c3158b791ec62e5c6f886b512ee32f40bd8b5311862c0457c84131301267e5aa858d016e13cc7bc8e17133e268c239833f11be26bc5158c371e6a28b45d38b4915ce26944d089830c563d8c6648a77150e327c5f081af1cde38ec73a4cc998060cfc5908c871e1e21ac4b78ac513ee363466483771d8e2eba79ac33f157a17341ac8baf169a2b140958c5f03a63632737c863021a24945268e6f1b622b5c5668381182d37c64bb862b19ba237c119858d067e2d645b28935126237c453186b5197a26540088501053a201c50b8b7f186e00345158a3d135e2b1479a8b5496a3315c7dd8f63172e33742c6833f16b22d7427988df16f202dc5a887ad15163ee44d089a50a362c2c1768b8f15fa1c146708b790b1a0cfc5ac8b5d09e63eec7b18b9718ae2d447dc87ad1346267c5458e111dbd33865aa820108e626bc5168e31190e21ac4b5896f158a363462f81d3175e0aec6644fb98f5a29a42c6833f16b22d946f88a9114c625e428d8fb916152d4646f810d0c32163419f8b5916a2337460188df119a1a141d9810d0c320cfc5ac893311de24dc4a5894f12a237e46f88ba715c2298c4bc8b69124e384461b88071e8a37140988ea316aa080460689af1db2313c51b8db119c2357c6978acd114e029c46b8acf1896074c6c6886b0256326c6c98a77151e394c6f68d8f16862e644e98b7096a32d944c1899f13462b9c5d38b69124e38445a88cdd186e2adc08e823f0f262f1476f878107ce29045ba8b4f1b62296c5668c8e96a32d544d78fa1144e2d2a751cf45026204747518a7715b5315e7dd858d067e2d645ae84f31ec62e5c5bc89fd18ae25dc5a881db1d6a260c4ed8ba71692385435a851b1d0232f46ad8b549d6b2d440ed89770b1a0cfc5ac8b651be237ac5488e8116aa1ad428d84131e76398475a85f706aa35425a8c97711be071c2c6833f16b22d444bb8cdd16b237c46f58e8116aa13ec79d8e111ee6230a5a8cb651306267c4d189a513b62b9c5d38b4916d2385435a8a5314463a047088cf716aa2acc27d84131e7617dc4618b0115ee1b345a889cd158a37cc6558aa51e013e762098f9c98af13cc7bc8f631806237c0e386190b1a0cfc5ac8e171cbe2d944c18ae7167e2e9c5a48e1514463a047d68b5519ee2d2c69a84971f4e3d1c4958b69164e2f842118de49cbf3374279861916b223bc6fc8df11bd62e9c5118e811cbe2d5461b8f450bfa09f45a08b690846146c6f38c569683288c11f810d0c32249c5298f971b621ebc56689f70f3a0cdc5fd4fa3914a1f4c6914b4b941a2d2c5bb4edf956e337461b8edf17893ea64988935158a1e4c51e8c369f772de41198c0119ba3cc47d88b971c123eec4bc8fa91e6e298c7d18c0119ba3cc45cb8fa91e6e2c5459f8bcf1682237c5bc861913fa27547048ef3150e28c478b89271f823e8447249d59672296449583c51f7e27527d1ce170c561ad44ca8ac7100e30840068a2b17053ea66008cdd172e3eec58a8b3f128a24fc7798b791d0223947d489c3137e26f47d14fbb980233747988b971c122d047dd8f3714c634644ba862b0d6a32f44ca85f700222fc41aa8b471a82285c5d08eef14c62df2777cda31c1e33c268ccc0119ba3cc45cb8e091f763cdc5318a911f622d045bc89fd1c2e25e468c8e091de6300466e8b4111a2233c30c8a8714623c5c4938fc111ca3e8449c8cfe9a332ce468c8f1714d2146c78e8fb98bfa3bbc7dc4d1991be24ac43186191a320f145e78b15167d2c961008c5893ab218c30c8cb319ee3f0c51b8daa9e57047479582ed1e3934665268cb31f8636aa7ddcc0119ba3cc45cb8ef31f6238245bc8e8111ca3eec70b897509f6104c35a8bd311863d147088c20977f293c51181c7124a38a45628f049f77288c6008cdd1e62))) (q (ReplayFast.packedGroup 6 0x2de42c6833f16b22d742798ef519ba30047bc8da11c2e25dc1b8898716ca2e9c5a4893111d224d446f88f7147a2de42c6833f16b22d742798ef519ba30047bc8da11c2e0dc427d897708262f4c0088b7f0bee230c4c38b65174e37e47b18c0313fa33ec7a58a2302f62bec2fb8b4706e2254446f8987026a2bfc7078a7514ee2efc0bd8ab3001a30dc4ce855513b92efe69f8cf89e972f847a5811f11be2efc7838b309e973d2c5b44cfb94460dc427d897708262f4c0088b7f11862bdc2fb8d430b1a0cfc5ac8b5d130e33746008b651ec6300c46f8a2f119e33ec511837109f625dc2098bd302f62bec0088b7f11862bdc2fb8d430b1a0cfc5ac8b5d09e6261c66e8c0116ca25446018aff14823d544fb8e391e5a3da267dcbe114b227dc71c8c37001a360467d8dd1123e357251ecdfd14322b143c98c37001a28f27c6cb551f1a11cc4a888df144634fc67c4f8d9bfa107c3158a1914f23be465e8ac516d2230c008817b1ed6285c57d8c37187e299407c81af17c22c845388f131b1627dc1bb8dff1f1a1fd47bb4f2d9c2230da598c8df177e2cc25dbc135176e2a1c7964da196f2163419f8b5916ba13cc4c38ef519ba30045b28ba7169237e449b893111d23d8c46f88f71b42246c493892b16d22f847bd8dfd14463dc462f8b549b432de44c38ef519ba30045b28df90b1a0cfc5ac8b5d09e62e9c4fe8b491ec636845f08e0716d223a447b8dcb1bfa107c6a48b79130e3bd466e8c0116ca300c4fe858d067e2d645ae84f31bf22e9c5a48f631b422f847038b690a360dc447b88e91b9637f478e82ed171e1c145998273083e1eb454589311266237c7958f0117822ebc06d8a15084a358c4914d4996aa35245168e3098bf08042398d650c0610a26a4c47304020dc420f851b0f5a3c741768d49156a237c6b2833b18be2b1475d4ddb953a36626e5ca5911be28bc4678a231b96170c308888d1bb629846ae4e0786e2253c4a8894b126e23a44998cdd1802300c46f88cd11ee0cfc5ac8f6f149a372c6fe841f1c0e28b45158c3712462d0c4a88c0118062c4c4fb4b4396aa080462789f7035e124c5a1810d10c60ecc3428ed91a7e30346888d2f03d635840538ad911ae2b3c6d68c4b155e074c6c68f6d09921ef419083431936325453b8abb86b232825a1c49312a2253c4a58cdf1c0a3c1c5a18d8b1b2627347008a01170e03943db8b6c92471f242128c589c0f25447b78cdd1802300c47b8b591f2e10944fb8b13130a2d52589c41f023a3d84382813116ea347457b8e39186e00345894dcb944613fc7cb4da18b1a0cfc5ac8b5d09e6261c66e8c0116ca2e9c5a48951126223a449a88df119a23dc6d0813506e2163419f8b5916ba13cc4c38cdd18022d945d38df9126e24c460188df144635645b48a851ee22d5410084731cba372c6b289fb1c0a1ebc19d86031c0e2b8c5c9842918c2002c43f8923159a2cb45a04da19bfa107c5438c3f175a22fc1718f6f142e35145e68b550402313c4c28a2d1456326c61b812b035e368455d88d71ac234424c2c47311be35946884bcd987e22fc50b8a87083e237c08e8ee3179a2c8461b8ac5145a00344c24b418dce30e26acca23130e33746008b6512a2300c46f88f70b1a0cfc5ac8f6f1eaa3e5c3d789f71ab2294c511813506e2261c66e8c0116ca300c2c6833f16b22d7427988f7156e3da47088c3716820cdc249827d0dae347457b8f6d171935665aa84731ab13da63ce8ab7026a0dc46fc8b3f12a2253c4a589871ed22a2453e8cb5164d28f65158985930a28f277ac8df16f223dc4c389fd172e3bcc7b18c2518023bd41ec8c57144e2c5459f8c2712ee27fc78689ff1dea2de45cb897718ae2c5459f8c2707b23bcc4fe84fb08262f4c2fb801102f62d1c5818c0707b213ec4bb841317a605ec57d8c25130e04d47738aff17f2302c5208f5d10fe27da603cb39124a283c28d8e2d1656050c01189b09e1b2e24786847312ee289c1ec88df026a360450f85211b0a301a786cb39124a283c0ed8ef91816390c5278fbd1daa268c2908ac71c523e545628c231e1a0a2c7a64d85962a378c507813512ee0f647798c25130e294c6c289f705162e8c6608c2302f60c2457d8cab1d6622f459b49ff9dea2de45cb897718ae2c5459f8c271ec6300477988f713fa27fc77a8b79172e25dc62b8b15167e309c1ec8ef31ec627f427d841317a617dc008817b168e2c0c69983d909f625dc2098bd302f62bec0088b7f11862bdc2fb8d43144e3bcc6128f6311be261c09a8eaf187e2bfc59b8c0b14823d744fb8f511c722e8c50f8c211846148438b8ed29a672ce469983d909f625dc2098bd302f62d4c0088b7f142e230c57b85f71a8a2adc5138c2511be23dc5268d09083e286450d88831ec23c043388a1503ba28a4682840d155e36d46a68ad71c823682684cd43144e309446f8c0b1c8635dc4fb8f511c72360461086711a1134ce507851b165638b40a18023136127fe5c489ff12ee0f6409a8de3141e34cc60349ff9672238c5078ef91c8627fa471c97707b2309446f89a313ee238c50c81af192d238e52688df08e6289c6c086e311ee302c7218d33155e36aa603c981181534ce46f8473144e33ec6ab8a1f0a4233e46998d8107b23094466898714a6361476d89f71b522e8c61183091da535de5268a2711be) (q (ReplayFast.packedGroup 6 0x30dc7a288c30b2e33026f5cdeb14c63c5c4038c37001a28ac69f8cf89f0f288c46f800d1a7e33e26c0cbcb0b1a0cfc5ac8f8d13b22d944478b5d09e623bc4748b4b1eea2e9c7b18b9719ba237c6fc8c0313fa385c6c08deb1f0e13cc5d38df911be25445ac811d1d4630dc0068a2b1c22287c702854515963ea47c44f8796aa3e1c46f8951124e3dbc4c28a2b186e3d142f984cf1ae62f844918be713ed3e1e5b487ad0a363e1c78e8ac50bfa3dac7b94c1398263c726c0cbcb1f1a163419f8b5913b22d9444788e916ba13cc7ba8e1711de3d8c6c08f8d13b22f2c5b2858d067e2d644478b5d09e62e9c6fc88e91eea385c4778b4b1ec62e5c66e88df13fa10fc7b284f3174e10fc4bc8a23154e2d2466e895111de23a4601833f16b2249c7b78a531eaa3e5c3d78e5f13ee0d8434e8da50be623c46e98b5514ea2eaa7b2cb69150a3d9421f89d71ad53d965aa8e5d1c0a3d926c0cbe11256372a5e5c88f1f1a300466e8fb1172e2f2c70b89771b022ce452c8bc300a60dc477988df145e23dc46989d9177a3e346008cdd1f622e5c4678bcb1c2e25dc6c08b391786014c1b88ef3184a234447b89d713b227f45118a4f1f3a293c5118aa712ee0dc477988df11ee25fc4928b15167e309c77e8e4311c635dc47284fb08262f4c2fb88c30022350c57b8b7f1f7a3d445d18d29184619547ca4fbd93ee30927cecdc103b6146c7ce8b891f7a148467f880b13463e546118ba313ed2ef64cf841f0c562b7c50c8cbd1b8217dc4928b471a9a2b242c0883d13de308c5de80791022244c5548e250f36041c69b8d3b1f9630246df8a1b0932054c6264bcb980233746c08b3912562f0c4bf8bcb1dfa3bc459f4d819f1a300466e8fb1172e2f0c1b88ef311be234446788f713fa36047c68c0119ba2e5c5e189fd1b0a37c402983711de6309446f855917ca249c6e08a851dea2e2476a884513ee0fdc5a84df1933e2f246e089271be136166008cdd178625fc77e8ef1167d360670b897713ce32f431584fb133e2e2451184731f7a360467c85211b0a23ca4f3c05306e217dc0bd8b4715f62fe44f489e71f5635325a8cb5112ca3a9a5e5c35717c9370658a8a0e933f267c6054ec192ea3be2618ceb314fa30c278cc1991e31311650b8ba09e2f25d431589949787223c7c68c0119ba3cc45cb8e091f622f0c70b897513ae27f478b8c0119ba223c7d88bc31c2e2e5c35a8f311c1225d47798c2513fa31145c48ec1111e30046228b8908e63e3466e8fb1119e2f0c70b8b971e62382446f88d111a627645118fbd1a52360429085a7104e041c6e0892514a6288c77988d1119e2f2c6d78d01128225147dd8da89b83294c6008cdd172e3bcc59c8dc118421aac5f48d009d833cdc3158a63132a1a744038c211d8227da78bcf171cae30044ba8cdd172e1ad40ed851b1f3a2e247a78b391de630945118fbd0a422fbc65e8a751186374c7a2869d18421aac6238e289caf3be479b4c47823e27da7a7c9751e9d370621f86b512ea299c4038f45132a10bc2f989671022279c6d24fbb88de3d1c7a0c903180931167c68c0119ba223c7d88bc31c2e2e5c35a8f311c1225d44eb84fb08262f4c461801102f62be450b8b7f188a3e346008cdd111e3ec45e18e17172e3cc47048ef313b2294c7a084fb0d6a25d42098bd302f62bec0088b7f0bee2d1c461843f17b63d146d28a751842279c6e98fcb10220a740838aa912e23eec6e04f419672249458a8b3f1e822f3a622cf3714c639c46e98ea316720a746108925149a3f2c0838db1159a31144b78269164233b453b8c469787223c7c68c0119ba3cc45cb8bc31e6e395c5c489fd1aca2ce47e48f1b1e5238bc5e78b15167d35967048a6312f211cc46f8d730be63d146e98c21158e28ac6b28065170626125e1c88f1802395c5c4847319ba3e345cb88df11a2233c7988a231f7a34a44468bc31e2e3a5428d852104023bcc21f8a8519fe3bcc4ec84971e8e314c59b8aa107de241c5de8bff0e6e0c244088c230dfe02343c38c2f19593a5659c892b09fe3a5272bcc0119ba3cc472b8d3d1e6d395e6008cdd172e395c58a8b3e9caf2f3c4478a23180233747c68b971de6237c58b8f171cae146c24b843f19262a1477a82ed16062a844b581fb178e22fc5de8da713ca036c6568c53166e01446bc8f469caf2ce452c892b1f7e23e472b4ef58a3610fc6498a8505da2c0c5a388bf1022279c6d34f8d9f1a223a5bcca0316413e367c68b790b1a0cfc5ac8b5d09e63bd466e8c011ef2368470b8977130e2d945d38b491bf223a46018f6311be23dc4fe8a3d1f1a2de42c6833f16b22d742798ef519ba30047bc8da11c2e261c5b28ba71bf23d8c4d88b6906e213ec4bb841317a605ec57d85f7168e24945f081351b4a383c0938e46947b2d5451e891b12ee0dc42798ba7169223a447b892517c204d44c0847312ee25444a7894b126e24c46008c0319be237c4c38a231cba3ef46b289fb1e0e15143018d8b187a10a46c98c37157a0ddc5c389c919822e4c0938af91d3a32724c0c9811bf928f65b48ef91bfa39747838b0c93630dc427d897708262f4c0088b030bee2d1c0bd851b165638b40a1802313613e365bc858d067e2d645ae84f31dea33746008f791b42385c4bb8371130e2d945d38b491bf223a46018cdf1ec6237c47b89fd1f1a) (ReplayFast.packedGroup 6 0xfbc5d780e9088a322a776caa107de3bb44084e67944e077473349219ca2248255fcabf13f939464fe89a9142639424c2c9731dfe360c6e84b5f92c225445d3892116bd259e6138b3515d2302c7d68e1696bf2d7c2794bcd8bce25ea6acc96116c9337e27d8f109c17382c4fe4e599cb227f249ace6d1c2d30064b086e71392274c3db83c11b9a2cb46b78c39136a300262dc6a31176316a686cb691df9251e4a6894713a62b926e8cdd11a193cce5318f331be92dce46c8e169b13349c70b4b6f984e302a642cb7f169a0fac642499b951e2a346058b69184d2e760868b9d12f525ce5ce897b93fa2afe4d48e519b1a39445dd49c194aa01ec5f44b01961e2caa7cdc4fb1f35346e68d8b0113821b327dac78104763ed260fc9fd1356269c59e8c1f142636324e3c9ab073634944e38127199d305e44c82691ae130ae49f8d2e95e723d45794de98c5637a2618c1f7186128965538a2518552fbe0ed8bee95a32a8c5688c1694f318ac53c4e4185763902742c1f7151a3a12709c92b0942384a6ecc9451bb125f64be8961157d37564bd8dd4938327044b9899a97772eec5b78d889b1b2dbc2814c219b1a30827b1c2bb1ec52e2e5558b8a9e730c5479c499592ea26525abc05916ad3c5e5318f169c7b25e471e4e2b91b638aa7d2c9751f493cbe5408f2e94330f6450c4a3196e628c27a1c1991e853cee4bb8f3a9cfb125c73e4b19956e2c62598c4ff16613ade75b85e695cf236457349318c5e340a6e1cd471aa22a5c6e14ee59dca3262736ce6d15d1388e53183551c4524865fe8921183d26a64fe89a9135639626e5cdcb1dfa2e9c5b44dcb91ce2e9c5b48bce9bff0cfc61b4bbb977627f64b089fc973322fc5ea8c769cab29fc72a4e979d2e373a725c9771c95393e09a89770ad63cfa756c86f1a513c2e4e48c391e1604247564e69968a1ab431b8e6896c32dcc2c68b611c9e361a60fcb73183d26265b9898899cb2dcc6724d4b96e6352a4eecb7313b933c65b98cf099eb2dcc67a4cf396e633ca6a8cb731aa134965b98d2499cf2dcc6734d1f96e6347a5fecb7317f92dc65cc8b709aaf2dcc22049af91be26ba712ca4d124a36c2706c1dd1bc13a465b88e91173124a652a89289d6f3adc093807d1c1927be2f38b9d021a24a44fa8adf929225346f64b7392c22dca598c92b11b2186457388bb18b128162a58d989ca728047294f5b951a2a647ad4b4193922d025b9c9fd16e6281276bca570f5e3b5a4fbc1f71b4d3e1e35c852317d936065118cf695e313ec35a8c8915e22f4a694ca8b1331380e5fd8b5494bf28ac0068a5e9d173a045aa4a5f94be1d9c74548ef9446295c76b4b4b982a28466608963142132fe3158cbe9f333e646cd4df783b6146c5954c258c563c42600c9c719a52d366b38b9517022d324d6cae916ca2cfc6134b1d979e309c5748f751bc62c72475c8e711d6309c77e8ae91e9e2c72704cf31172e3822601c96113b227f25b8c33316e226ac60189ad13fa36245dd4b71980626b44fe8b711775300e6018c0119ba3094779cdf71de53dd6468888e9ec727242998f62988327b462048e99d422f5a5b2cb1516ba2f827b1ce9117a12f2e7928bcf092e385a4eccd911b0e24864d389f891c3238451389ae97e72fcc0f14cb792ee0a2c6604b83970632da675c92b11be289c1ab8cea9cf3218c30c892b14b2237c7df8e791f5f24ac1e28fae9edf24ac52c88df145e233c5268f6f120232cc24c890b124236aa675cceb19ed3e365c7870515b527f62c6833f16b227f47c689d91796300c7b18b6511d237e45ae8b9709e633747ba8ba716922d2c4778e1707b225dc0298e030b1a0cfc5ac8f8d13b22f2c5b2888f144623a45ae84f31eea23bc70b8ba71bf22d2c029897707b23d8c5cb88df1a52163419f8b591f1a27645e58b65111e23a45ae84f31eea23bc70b8977174e37e45a583d91ec62e5c66e89511806275c4fe84fb0826330c6c085f7118600444f38b691a862bdc5bf8be11f0e30dc71c89f7023e2cc2694cb5508e634a408382210b2e33042fb89e7168e2f844088aa90a3639145b44e039c06107c3158adf14323cfc65e8b69158a2f842fb8b471a9a0fdc41e89ef175e204455489251c4a27dc6ab84b50ace37fa598cb3113ed330e4bb8413198523be7c68b4b13b22f2c5b2858d067e2d644478b5d09e62e9c5a48f6311de300c4fe8dcb1f1a2d2c4ec8bcb16ca163419f8b59111e2d742798ba71bf2014c5a483711ec62e5c66e8951126224d466f8b691ab2380c20f8d73175a2f3400589ef16aa35b44088967130a28b45db4dcb97c224ac6e58e03083e24ac029837111be25447b7892313ee0fdc6a681a917cd35665e5888f16963d8c5cb89fd124e35626c5c1391e39337e5a58f8d13b22f2c5b2858d067e2d644478b5d09e62e9c5a48f63172e337446f89d71806337c6c587091ad62a145aa8bdb0402002c2f988bf171e285c5918acd1f463974701841f0f5a2c8452d8a65158a39ea72ec47311be288c72e8d291eee0ac41af8c609bd7275c1108c430e3a196c6914d818d6a146c6ad8cbc96972f2c2c6833f16b23e344ec8b65111e2d7427988ef11d22d2c7b18b9719ba237c4a88d810d6a37ac6c08f8d1796163419f8b59111e2d747b18b9713b22d9427988e90d6a23bc5a5897519ba25442c6833f1f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7472c82b515c235d425b825517d93b6e4d485fd171e17ec63b8f9d03ce3492742c7d3114a39624fec921067e2d644b9886f183b39fc5aa4ab592e608cc4a1893f001a0ffc66a4fbd972e3ef459c888f145e25cc52c8eff149e267c5228b370b4629346e081390f5a2ad460e8f1f05da2e3c5e387051dca326415b89fc9f7b2e5c4478a2f156a2c5459f89731f7a34dc60e8f91140e2cdc00588bf171e285c78f8f331b823bf45238d3a9f7b2e5c58a8b3f184e3c944478973038e302c7de88f71d0a2e5c58a8b3f1f7a239c77e8c271816223c5178ab512e604340e389a91db62c5459f88e71e9e3bf276dcdc114a63bfc5f48917123a2b1476d8db11b022aa45668ab31f762cdc6e189d90192289444f8cc5154a3f2c6178bd513462f34490894d1292037412f8ae118422b740398b4c9347268c6524fcb917e281c5ed850919e93a1670b8bcb1e8e2c5c59b8e851b8134ee4978efe9f23168c0fb8f911d6534de5e6894d1292157c2848e64934729bc6574dc3935216cc50388bf05c62f545f68c7701ba1ae412f8dc29f7725cc2cc81c7128a25047dd4fbd972e2c5459f8c271816223c5178973179e2cd44978eff14a637046f18b97162a2cfc447896712e5343e3158a6312ea281c00588bf17e2285c6878cbc956b25cc5208a891dfe296459c4c1d91be248419f89730b0e03e460e8cf69f332e5c58a8b3f184e248419f89730fea150430c89411286288c5158a27133e3bf459a8a8f1f322a3c4a68949179a25cc2a089211282250c5378a9b152e2a6456e8e5915c222640aa84b717da2b140228279184227641df8ac316ce2ad455281731ae22cdc10785c51e113e6663c8c770d5e2b1413c858701f230844ec8c37077e2e245618b6706ee074c47f890717ea31b462881fb158e2b2a5dcca991cb1271e4f6894d12922f341ac850104422b8456e8a971b9a366c1cd8e5893db11441c28e5897af27342fb88c302f62d4c5f38d510f6e2f5a618c327057e0dc428b8a7d175a30fc618800b0be622fc4f68b2d1ada30bc4e38bb91e12348c53789c51f313d6e03e81271cc93e5654180dd18f135de21f8da496db1c7461c48e592ba257c6724bd7953a0f046eb4c138a46175472c4d9f92be25746fa8a5b1dfa107c4b68b691a3e17f46cf4fc5948a06647e24ed192f21a747684c239846361c6fc8bfd067e2d644bf888f179e309c46c81c70c3239e47088f510d3a304c6058a2315ce125c7408f47183a22ec6288b55167a39f44838b39172e2b146628dc1166e29040fb8bd698271a744bc8b5916ba374c0988ba319ba30dc0d78f3315162a1c5f08dc0984737e45fe833f111e309c4bf8bcf11b239e47088f511846201c60e8c3715ce33745d18c0a984725fc4478bcf0d4218643e48c51121a25e473c8df917fa309c3fa8c2315ae316c6398ae7158a302c6098a871ba604c47994c13867e2d645ae8c129847223c46c8df917fa25fc5e786a10c3239e43e48c51121a308c4478e11067e1fd44e7835511ca33dc5598c5b183a1a8c56b8a9f14ce31b45b68ac51aed308e4838979067e2d645ae8c270fea308c7ca8979111e37e45fe833f16b22d746138ac50e023d6c5118fbc9eb72d644478cf71cfe2acc60e8b55167a2ce45cb89cd140237045e68ca1150a3d6c1f38e6b176239227cacc5b15ce3ef2611c97916b22d7461381c717fe302c7648be11b82146c78e8dd30bf92e8e59c8b97146237027a8ca2d14ce307467b4fbd98163b24609cb3917c233745aa8dc10a362a2c3d68c129aef039465048e586aa25e419f8b59111e309c5168a23181623941aa833f16b2146c54587ad14622c2c59c85fd171e33745aa8705186e3e0c54f8d7718e523965078b65150e374c09885f31e66281c5628ad718e535de56b8e5e9b2f01ac6cb48e396b233745aa8c3710ba2c624d9c07b18c52f5e5008bd7001617cc5c78af7194226cc591499589f6299c35a89949f3b31dc4f28ca4977b2fc44694f2f942e3cba469c62b0d6a25d465e4bc3951239227c2cd1d15ee3e125d5c2cb187123c6105839b199d27f65318e089ab725846ad4e0992c238224ecc9d913f926b64b089ac96cb25845b24fa392c23e8a586c96116193ec64b08fb09ad725846b54d3192c234c2798c9611e613cde4b08f369de325847784d919b2227f26c3cd8713f92d764b08b5c99db25846764bd992c22f62691c9611a4535be4b08d6e967b2cf44fe4b9792c22e5a59cc9611671397e4e78dd69eab04d46d24f65962a2cfc59a4dd594ce03144ca4a7b9baa29ea7b9cac5113e329412f8c2c9ed7100408e8a8f1efd3e2639d8c2c9f532ba470b86b515972ba46058f171c2d3b465318ed11e39389e3d68e269c972a047254e0592ee3be2577c1db04162c1c5778df6943f108c5954cf98ffa36626edc9cf0a96376a719c109139208846214de98cfe3c42725c2bf056e107c4bb862b1bd2392a797c2b7174229b47974f77973a3dda6f4cde90bee29b47194f77949a36c27b0c41f1ec128164e68a99140939ee08489689b2f27345008d969cbb050c5dd492384162eea776cb9d1c492ede4b08cdd111e248419f8b59162e2dd46b68e8116622d545db8423141e2d944b0888f16b22d742798497144618640e38ae71e8e22ec5948b2718a20afc7764bb7892e223c30c8ae7156622ec73e8c51158a) (q (ReplayFast.packedGroup 6 0xcfc2fe8b8f1c3a276454c8f45186d3dce5b98921067e2d645b28b3f179e27f45ae8be1133e3ef466e8bc31c3a276454c8c37153617ec4f6888f12e6071c72a8a0f1ee6294c5f44a99956a223a70ec9a904aa079c6784bc396e627b46ba8a91111e27f47de8cdd12420cfc4b98233128624fc5e18e5514d238744fe888f16e62f0c72a89ed1f7a3374490833f16b22f344a6894915362a5c54c8c3715ba39645708713183612dc4478fbd12420cfc5ac8b8f166617ec5f68ac51dd62d541348cee9837306c5ee8b549c3b386c2fe8b8f14f617ec5338c77186e38745628bb499df05546774e55945e248419f8b5916ba268c6138bcf18163e4c5f08fbb166d306e60b888e97872dcc4f6888f13fa3ef466e8921179a25344a48bc3171e29bc60d825f0d7203746168e5915c22b744e58d9b15663374490833f16b225cc1198943127e395460b89a316aa309c3fe8c0b186e1c5c5da4c1b93da2f0c5378d75135231e423c8bd518362dcc4f68bc314de31e40038d5308f235d444789fd1f7a3374490833f16b232bc5b78b8f158a299c4908e55057e17144d18cad184e1e1c6058c2d1f0a227c0628c0296df2dbc26a8c1716a92dbe5338b8f12e6150449089411286395415f85c5134632b45e78aa50f0e30b47c28b67018a0efc4ec4caf96e627b45e18a6f171e3ef46578ac513da31e423c8d1d12fa248419f8fbd19ba30dc0b28b6b000e354c4fe8b6f124204e44b68971134632446138c2d0e2e302a5b7c5c5124232b44b287871b3a30b44d1871716dd32be490833f19ba30dc44789730466250c49f8e1d1769306e67a83551cbd305e73f897294df3ef466e8921067e2f344a6894914de2a6c54b8a99186e2b7472c8ae10d72017460b8ac517da001c6a98c1b195e27c44b78d70982f223c490833f16b23bac5aa8155182d2f0e4d4820f178629bc54b8a9919e2396406e805d0b8a306a5e1c5fb13da35d47de8cdd12420cfc4b982331352250c49f8c7718f23e5456286b919e239644e58dcd158e01cc633cc67186d2dce69b8b731f0e2e3c0058e9296e72d7c5b98d75111e28bc4fe8fbd12420cfc5ac8973021a071c5e18d751a6e2a244478a2f1f7a3374490833f16b22d742798973021a32845a6888f1f7a248419f8b5912e62ee44d78b54969b223c7de8921067e2d644b98b4d181226bc5aa4ca1964e291c77f8917123a36c467b8acd156611cc7088b55186e2a6c26a8a67100e32825e1cb3f184e2f3c5748c0b14a62fa477f8ac5122e24746d88cf7159a2acc7a48b5517862fc45ba8e0317f6385c1fc897515e92f0e69b8a891352002c2fd8c77152e2f0c6784b7396d22f3c4fe8b5f16d2309c6058a0f1a6e2a244478921067e2d645ae84f31f762c9c59489f7057e22fc6178b73158a36fc4ec80c91f7a3374490833f16b22d742798973038e2ffc5bd8f8896e7223c7de8921067e2d644b98c3f18123a045aa4c3f9a6e2a2476d89f69f7729247dd4af58d6a32f2650cc7715ea3282731c9270f92398a5dcc88f1f7a248419f897309aa387a5a6cd3715123b6c5a64d75911e28bc46888cf12be25744fe8fbd12420cfc5ac8b5d09e62d7c5a48973021a071c4a88e151c3223946738f93167e2e3c6ba8b651a6e3e1c5b48a531dfe245c48e892f1b02355c7a48fbb17d22d545938ac517713e1e5448e8516452ee66048a8318ee3e1c5dc4edb950622fc5d88bd51db53e4e4b98a59149e3bfa775c9730466250c49f8eea9b7f2b147de8cdd12420cfc5ac89730466250c49f8609080230dc7758b549d0707dc7414e6d971e2ccc73649fd9f7a3374490833f16b225cc1198943127e27f4562858701f22d5461b8bb505ce223a652ca630c56321a7bfc8d31c2d27f64fe888f151e3ef4490833f16b225cc60e89af16aa37d460482b51aea04c43828fbd13fa223c60e8a63151e3374490833f1efe276455a8c371536201c7298f851b7e3292736c5fb1db535662d18e3093fb248419f8b5916ba13cc5af8b4912e627f46ac8ae91cda3884613892f167e2da44d189111dfe291c59386f11f2535664fe8fbd19ba248419f8d59111e30fc4d18efd16e6289461b49a396be248419f8b59167e2da44d18b6496e735647de8a8f16e6248419f8b5914ca33e45aa888f1cfe25ca7ceca9b056a35d409889a918ee32947ce825f1a4a278c7c24cf995360ad46ba81311352302463b8ca51f3a34944f089e319f23e146dfc3e11cb130262ea85231cb12dce20f888f19ba248419f8b5916e625ca61fc41f111e2a3c7de8cdd12420cfc5ac8973187e22fc50b8b7394b6326c08e8a6516aa30dc1738c0f16e633da60ec921067e2d644b9811d183935664fe8a8f12420cfc5ac8b5d09e638646e58b3f134635644ae895f1a3e17cc5a6cd37140d380e48889731dfe247448b888f12420cfc5ac810d0c3236c467b8901159a2acc55e818f1c05268e488897314b2293477f4f4192e616644a2894111fe3d027e5c9730b3225144a0890b120e30124dcca6f1532185c72c89b918353b6e4d48c7717da2a5c06e8cf29a531f3c5598bb493fb27f44474dc391b61a8469c49fd9f7a27f47428a8f1b863ef44fe8e85151e3374490833f156a30dc5328999171e1c146434dc39806370c76d8d28944b25cc1198943127e00343388cd49b872a3c5e6894d1292280c54b8a99190e) (ReplayFast.packedGroup 6 0x365443186191baa2f347c38adf14a225cc1778941127e2a2c78f8b8f190e2b140d78c6307a227626eacdfd1416240c7d783d11c2e300c35a8dd496331eb471f8faf1bf9321e3828c8692d3248419f8a59179a3e1c56f8a5112e628bc77f8a2b13fa2cfc58a8b9719ba30dc5ac810d16be2da476c8b551b622b345138a2311aa2d24431861912d22f347c38adf14a225cc0868a59145e3bfc6d88acd144e288c5af8b4907561ad427d8b19021a36c4566886312062b5c5684b199bfa1e4c58c8e5904d20e6c6448af1014a264c5f549699c2e3ebc6fe811d0f2625a455e885d18b210944ec4969963239641348c89014a2d4c4b449fd94b22f347c38adf14a225cc5178eff144e288c46a88630c32309c59a8efd12063ebc1e88fa90d3a300a4f6c92f144e3bfa7c3cf8713da27f42fd8b2d1392333c4e38c389f33249c70b4903920636d24fec9fd111e28ac490833f1f323e1c4f689fd111e289c5118c3f146e248419f8b5916ba13cc5af8b4912e6218c54d8a831b7e37f46058cdd184e2cfc5938f4116e631dc544899b16ca24946244f99986e33747cc4b7393fa28dc4b98599124225144a08ac50f7230b40b98b7318093e667c389ed13fa3e644474a83951e03e463b4f87979a25344a486370d5a3992481c9031b5930fe61f8f87150627f451685a318423a143d6813919322e446ce4c2193fa223c5158c3f0b463e1c5418a37145a248419f8973021a308466e8c37194a3e444938db1159a3e7464d4f91911e289c46a8a3716be248419f8b5912e6218c30c8b69141e2cd47d78f9116c932964fe888f1842289c61f8f8715062d7c6528921067e27f44478a2b19ba30dc54d8a27157630fc7c38a83177a27f461f85a31f0e2a0c5168973021a38945668f9d19352ef65de8d3713da31da652cb69184e3bf45748ca51c2d2ef6490833f16b22d944d68b3f1c2e3bf4652cca5177a1c12610c9fd111e289c61f8f8715062e5c7d88b15167e3bf461089fd111e289c5cb8b15167e2cd446a8c3f1f0e2a0c51b897310c618647d78f911671308670b8ca50e0a2fc44694abb987e3e1c54189fd145a001c5a78c9b0b4630fe44789fd1dba2d7c5a48d9511aa288c513899f1a4e282c6fe8a9b1f0e27f451b8a2d12420cfc5ac8b5d12e6218c30c8c3f17c23ebc70b86b5100e25d47a28ca711860f9c55d8cc09d433a845034c3f9f0e27b461f4dbf972e267c511888e9f0f27f47c38dbf1dba3e1c4fe8921067e308461b8a2b111d308613c89d90b0e01147c38ac513fa28dc490833f12e6150443186191282250c66e8b89172e3c9458a888f167e23545158b351dfa30841df8b7316ce2b0c47f81d317ea39b45418ad5179a07dc7b14e6d967236ac7d789251c2e3b045074edd9dba288c4474edd92420cfc447899f14563b726dfca27111d3b7676e8b969f0f2b144fe8a3716be2d246ca8921067e2d644b985411282250c07c860909aa1ee44ec888f11aa288c513899f1816349c6fe8b97184e33745aa8b3f185a2dcc1df8b67158623fc0e98baf1f0e2d945418ad5179a07dc7b14f8796be25cc4318619135236ac7d789251c2e2c345b44b7392e615044a089431212243c5b349fd93fa223c5178b7311ee3e1c6df82b71cda3e4c5c78e1d13b20bb45e385fd16e627f44478a2f11ee3e1c6df8327134604e47428bc31f7a3374490833f12e608cc4d48943127e32b4619879f068e279412f86b914da34946168e5913c627847c28d991a5230da736cf9305da2f1c2fe8b7313fa223c51788f71f0e36fc19389a302723a145e18fbd19ba248419f8973046626a44a1893f1cda27f44478a2f16e623dc7c382b71b7d39b67368ac5195a071435c80dd1cb234944e58dd718ce36627c9c9a31d0a386a6dfc921067e2d645ae84f316be2d244b98dbf12420cfc5ac8b5d12e63e4c5b28be1167e2cdc59a8a491a7536fe4cf8c0b1bfa2f84613892f167e3bfc5228b269f0f268c5e18d371f0e2e3c0058a0693472f0c5b988f712fe223c51788d1119e27f47de8cdd16be2d246ca8921067e2d644b9810d12a2268c69b8dbf16d23b6c5058d0114a628fc48b8db1159a305c708813516aa30dc6d38a9b09aa2e6276dcb5f1b7e2da459f89fd111e28bc5b988f7134634dc5e18921067e2d645ae84f312e624bc77f8a47164e27b44fb8bc31f7a3374490833f12e608cc4d48943127e002c2f988bf05c63b6c5378bd5158a31e47ca86b91aa239644e58dd71b36319e563806918cd36fe4fe888f145e2dcc47b89a31a6e2f0c7de8cdd12420cfc5ac8b5d09e625cc6138b35181624bc46e8eff14a629245078b27064e145c4fb85f3117e36fc68e8af7185e30244dc8b5519ee0afc7848ab305ce32b45368ca3186d36fe44788dd178625cc4d4800b0be622fc1718edb14de2f546df8c791f2a276435c8d5100ea39644e58ee91a05328e085825f1945268e490833f16b225cc4d18c27166a302c4978f931dfe2d945298a0e97872dcc47b888f145e25cc5208a89151a3bfc4d1892f16692dce44789fd16e62f0c5418a8d1ca92f0e5b989ed111e28bc7de8921067e2d644b9810d038e2f0c6ba8f9316ca26b459f8bcf1c36283c7b98a5316ea3bfc5f48917123a2b146c08e0315663d2470b8b5508262fea6bacbc316e627b44fe8c0b184e386c4d14bc3978635d47de8cdd1242))) (q (ReplayFast.packedGroup 6 0x31453388f5166a2cfc46788d112a234ac3e1896912420cfc5ac8b5d09e62ca44b48ab112e616644a68945128236e46024b29964e29f459f896912420cfc5ac8b5d09e625e459488e89f2f223c51789731dfe245c47a89df11b223444678b5f169218644a888ff1a5637f42878f971e6f25a45588bcd1f0e2b7c4b982ef129a25244a0893f0dde1ebc6328c63059232e247fc8ff120e32ca6dfc8d9145e2a8c5e68f8715be25cc0e38619172e36fc79b8b1514ae2cfc77f8b351796245c65989071989277e4b48a8711ea223c46c8bcd1f0e2b7c490833f16b225cc086861912f638444ef8a55124e3b646d88acd1d6e30ec00588bf165a285c6688f33157a240459a8b3f162a2e5c66e8e8716a9277e4b9888f1c2225a45588ba312f2298c4b48921067e2f344a6894919ba30dc4038f5b1d9125a6490833f16b22d744b48be1179a26b45b28b3f111e277c511899f167233745158c37184e289c5068a2d1f0e2b7c4b9810d1e3a300c0d780c5159623543d6811d141e25ac5aa48d592420cfc5ac8969135a2d9459f8c2713be28b44478a23144e28345ae8be1133e2ce466e8a2b186e3c7460181af018a2b2c59a88d5146e25cc30c8ba112420cfc5ac896916ca2cfc61389df111e289c5068b3919ba28ac61b8f4502612e865d08df5166e2a2c7e58f41141e249c659496b924e3b62565ce17159618ac4ba896b1ba604c452d4f1d92420cfc5ac896916ca2cfc44789df14462ce466e8a2b186e289c59a8c27141a25cc30c8f1d12420cfc5ac8b5d12d22f844d68b65167e223c4ef8a23133e289c59a8c27141a28dc4b98619144a25a4490833f16b2223c4ef8b5d17c2288c4cf87ad151628b42d1813916162e3c3828b20944b2cdc7e58f41123a3b0470b4f1d941e398c4038fa8923b1f2462849df92420cfc5ac8bcd12d22d9459f888f167233745ae8be11f0e2b7c4ef8a4114aa295c5258a0f133e2cdc48e88e7179e107c3d681391e3a2e3c3828a25186e2994590491d92420cfc5ac8b5d12d22f845e68f8715be277c52b899f16ca2cfc6138a0d1482298c5258b370b46295450787ad02723c745c787051641277e4b989df159a248419f8b5912d22d944478a2f1dfe245c59c810d123a36c45aa8a0f156b050c0118e5893bf248419f8b5912d22ce44ef8b55123b223c73f897293bf248419f8b5916ba25a45f089df133e223c51789731dfe2ce466e891d0f261b4c61b8ab513b124764b4892f023a248419f8b5916ca2cfc59a891d122e26b444789730c3233dc5598e0d157a0eac4808e169c1b32347068969125e0474490833f16b22d9459f8b35184e28344d689730c3232341cc80a516ea2be45a98cd11efe26a440a87b719e13dfe4ec8e631efd38361cc8a0f16663ab24efc921067e2d645e6896916ca2cfc4478a2f12e63bfc4978b35184e283448e8b3919ba3e1c56f81c713522bc45aa89df12420cfc5ac896916ca2cfc4478a2f12e63bfc4978b35038e38345f449df941e27046c08c0317d22acc42e8ac504a62fec61b827d014a2dd453380c516a63ed466889df102a3492578cbcd1f0e2b7c4b981c706be2fa27ddcf8713de25ea706c921067e2d644b48b65167e24bc59a8b5d17c2383453f8fbb166d38364b4842312422ce466e8bcd1f0e2b7c19f8253186e01ec60189a9164634c4599823b0f020e6471c4b91979a3e1c56f897305de250449f835f106a31926cfcb911b3d25a64b48ae9184e2f347c38adf14a229644a6894916be2d246ca89731c1a300c5788915124a3bfc5b489fd190e1b9c6938a8b1eea33445f38ebe95e325a45748c27179a3e1c56f8a5116be25cc0868af1159a27f46d88b6895e325a45e68f8715be294452c8b5f169236544b98af112d22ba46138bcd1f0e2b7c5288b5f12e60bbc0868941127e264c4b48e0d18063c945cb8ae9184e2f347c38adf14a22d7c490833f16b225cc1778941127e2fac4b48e0d18063c945cb8bcd1f0e2b7c5288921067e25cc4318ab70da621746ea8c89145a3c945cb8cdd15d2309c59f8bcd1f0e2b7c5288921067e2d645ae84f316be2d244b9854110c625044a188fb1bc2240c4828f4111fe2b5c0ff8b67164e33446168a8100723b0c1394c899b6a2b5c668878f16fe223c08e8c89145609a44718e5897d72d5432b843716d2318c5458ad71eea1b9c66849939902264c56b8e0d18062a2c7ba86e719a1264e6d88b6895e3349c6438eff145e223a643ca23111d3dd61398b33164537565e68f8715be294452c89731dfe28bc4474e0d9e4a2e5c66e8ae9184e2f347c38adf14a22d7c5a48d9512420cfc5ac897305de218c4a0893f07a232046318acd158a157403d876716aa349c61b8e0d124a2da4756886f021208fc6ea4e0d9b6a240c7064dd596660e64646496992d2223a668cc3919a227141cd8e5892d32f347c38adf14a229645af8973135228bc77f8a231456289c4b489251256385c6ea8f7511ee248419f8b5916ba13cc58c8dc11b962e5c35a8f1719ba201c61b4dd59816309c5868b6893fb082c1658e5896333c7c7608b8f11c93dd65af8b351c0a2da24b4c96914b22f347c38adf14a225cc5178eff144e288c46a8f7516be2d246ca88630c322c64490833f14b22f347c38adf14a225cc5178eff145627f459f8b15172e337461b8a27144623545168b5f1692) (q (ReplayFast.packedGroup 6 0x25ec4b48eb7140d2d7e4bd89691d6e2d7c4a28b69150a25044fe8969150a2e3c59149418016281a4a2caeb12fe25ec4b48eb712420cfc5ac8b5d09e625cc2cc89451282309c5e78a411a72302c57c8aeb111e309c69c8c0b148225fc5e78a2315e2277c5748e1712d2248419f8b59165a39645aa8b971e9e370257cc00b140e3a4c6d28a7d141e2abc593846f180934e6575896913be309c5748e1712f63adc5438d0e94832bac4b489df184e2ba470b897b1d6e2f347c38adf1482295c6878c0a95d725ec4b48eb713be2f347c38adf12420cfc5ac8b5d09e62d7c57589fd1a72385c57c8a4114aa295c5258a0f16d2372c5938c27140e302c45f862b1e5d2be64ef8d391c2e2be45758acd111e2344467895f12ba25ec4b489191d6e2ac45e68f8715be25344a48b5f1692248419f8b5912e60bbc4a08951127e27b46408c651dfa1c0459f8cb9162a07ac5cb88f316aa23dc1af8ce71d563852797cc2f1e5d34e657589fd111e2f347c38adf16be2d245748d391c412bae447897b12d23adc4ef8bcd1f0e2b7c5af8b4915d625ec4b48eb712420cfc5ac8af917b625ec4b48eb707b225dc2cb8cc1182a33425edce0911ca2d545c78b2d19a219fc4ec8df717b630c2575ce1715d2388461389ed148229545b48b2315d63a4a57cc3ab09f639641398af91e2130c64478969179a3e1c56f8921067e2d645ae84f316be25cc5078b691b96309c77e8a2711ba27b452b8a4b181630c45934e5992f625a475b83ab19a2196c38e8e5897b72f347c38adf14aa25cc1778941127e195c2ae8c64923324645ed89ef163a2f347c38adf16be25cc086892916d2309c77e888f0c56302c52b89ec92332f6c48c8c031cca25a44f7895d12be223c6f18c3b001617cc45f8bf11a3e285c612841f14b61dd45d64de39bc62f6c58e8bcd1f0e2b7c5af8a571f7627b46864de397b62c745e68f8715be2d7c5a48d951816282c69ccd39184d2f6e4f78919180625d45ed828b14212f6e4f789751232300c73289691352230c0bd8afb140e29d46e982471aee3492732c969179a25344a483611cc927be58e89df179a3e1c56f8b5f12f6385c5748c2716d229544f74b1d979a277c4b48b1d167e2c545cb8a851232300c7c38adf12420cfc5ac89a917b6002c6f18919180626cc78f4de39bc6295c5c88d3116a92f6e4b48a85179a25344a48e9317b639962188e6493670bb45c7800b12d22a144d48e9317b610c46a84919979a3e1c5af89191366245c55a8f87179a246448b8b5f17ee23ac5b4862b0d6a25a44d489771c9e3cfc65e8e19087e17dc4618e231aa12ad66058c2716d2378e4ef8b5f169236546938e1712d23d3c6f18e1491d725a44ef88eb17ee1bdc4b48f87179a246456f8921067e2d645ae84f312e60bbc4a0893f162a2e5c55a8c631496379459348eb967e2c764758b1c97ef3e1c5e68919122e277c4b48adf12420cfc5ac8b5d09e62d7c4b982ef128224fc70b8ae91e4a309c5cb8b3f16d22ad46318bf7149620d45938b5510de379255ac96919ba2a1c5e68f8715be248419f8b590aba1d9c5aa8ab5186d245e5e68f8715be25cc1778941127e29540498c809a7327b452a8b6893672f347c38adf12e60bbc4a0893f14ae26ca46dc8db1a7124564b98915122e3bfa55acab510de3e347564dc5900e37124f6ca2f13da25ca4efc9df12d22d7c6798d4b1aae362c77e8c1d1b16277c6a58efd167e3bc466e8969150e223c5e68f8715be248419f8b5912e604344bd89271db22d547088eb7023a30dc7708c3a983b2f245b44d8b979a3e1c56f892f111e28bc4b98a271dfe29546c58dc1172e33746a5896913be33cc6ab8921067e2d6470888e1183a30dc7718b549b17352c4ef8cf31aae2f244b44d57911e28bc46888cf12be25745e68f8715be248419f8b5916ba13cc4b9895111ca38646ab8b8f167e24bc5138eff14aa292c6e58d8b164d352e679888f145e2a8c4b48bcd1f0e2b7c5af8b4912420cfc5ac89731352259c59f8b15172e352c09a88ef129a2f3459f8b15172e33cc44788d9145e234446788cd12d22ac47c38adf16be248419f8b5912e616640868619135225144a0895114ae288c7d68ae71d023bfc6808d2b11762d5448b8d7b0f86143c62c8db91e6e35ac6028b691b5236ba477cdfd125e289c4708eff16aa29546b58b689a97277c44788d1119e257c4ae8b5f169225cc4a88d571f5a3852679c9df16be2d246ca897311ce23dc4728e0919e6352c4ef88f711ca2e3c4478921067e2d645ae84f316be2d244b986190d4223bc7318e151e3e372a6a5cc0313be23dc4af895d1a960b8c4c48d7299e72edc5054d7392d22a1c4d48d73140e10c467948ef979a3e1c56f8973038e23ba4efc88f11ea25fc4ef8dbf16be2d2469a8a3714463b746058dfd184e2cfc46c896912420cfc5ac8b5d09e63d142f984cf1cfe25a45af8921067e2d644b9861912f63f2c7a08c51196608044938b5516d23adc7674e7f9d662c9a69ac88f11ea25fc4ef8dbf179a3e1c56f8921067e2d645ae84f316be34d452a8a571496302c6138b3f16d22c9c4b4888f12420cfc5ac8973135239fc5aa81f71ad534d644788d912e633dc51786191dfe245c69a8f97111e25cc47a897f13be36fc66e8bcd1f0e2b7c5af8b4912420cfc0e38dfd195601ec1298c03186e) (ReplayFast.packedGroup 6 0x2762576c9770d6a165c576859714e629c41ec8977198217dc461817b13ce3c4c57d81351aa2049c6d24aed99822bb457f4e97886227626bbc00b140e35dc53b8e9719e13ec67388b15167d2e8e5d1888f1f62385c4978d03172e3dbc61589bd12e624bc4478fb11c2e24ac52c8d0311b22e5c51788ff14d23c7c2fe8b8f1f6e382467289791ea626f444788ff1e3e2e3c5cb8fb11c2e23644978d0312562c942fe8fb719ca29a470489791e26146c7688b3304e629445508fc318aa236c06d8b611b0e0cfc6c689f31cd206447854aa1937a30ac4b98f8714a228dc51c888f11fe3c7c5c78a2f172e3ec470b88d9125e340c4958b250bfa2a845628fb719ca29a470489791e26146c7688a8b14b2233c5538ef31b66313c2c380f917122c5459f8b351f7e377c4de8f8715be12644068c551bfe24346364ddf9a16244c6ef8d211b0e37fc4e78d8d12b62b927a9cdab1f86315424c8d0b12263d4a7b7cdc11ede3d925d1cba316713ede4bf8efd162a2cfa550c88f11fe3c7c5c787050f5a2a2c7d88e17125624bc6818b97154225fc77e8b15167d2a866158b971c12298c64c85a3166e291478c8daa989f30ac6d58db314a227cc6c382c7094237b251aceb7187124be7d88e17172e2e8c59c8357078a2cd458a8b3e97472e5c47f8ab11746223c7d88b9711fe2c544978b3f026a23b45e7492f937a25cc5438ae3001635b470b892711b228bc58a8b3f125e28d451b8a4719ee2cdc45d824b057e313c6858aa11f6d24be4b98e17124e236451788cf11da2cd44978a27130a33da5d1cdc117462f24704498584962612681c97311b2289c68186a319ed23fe4de8b3b12e6223c7d888ff172e385c6e0899f1e4a288c58a8b3f1e723a0c4b9888f172e2c5459f88f712cd3a0e5e78e091e8e39e459b88bb167229fc6288eb1120e331452b8e9113e63a0c59e8023184523fe59d89bd12e63ec45cb8e17133e23644938a5314462c5459f8f39198a23fc4b349f393ea27cc4fa89551b8e39aa4f9c9f313a636326cfc7ad1516367c7be4ed79676288c76b493192e623644228a271261343e6158425170539c63158e71150e343c5518c2714c62a9c46986b51f5217dc0088bf113c62d1c50b8cf1164225b471648ed937a25cc46f8a2f11da385c7d3892719ee240451d84991b06374254fc9f5153e28047358b3d1b8f275c6c64969924225cc4b4888f067e2d645ae84f3167e25e453388071b8e359c5438f4502623ccc0958b81158a2e542f98ac1162a2e5c5038eb319ba2f1456b8b27185a26bc50e8e9099532b7c66e8a87100e299c4bc8dc7172a359c7a281311e6604ac5c08ca906b23e9470b806b035e2b142f988f5166a24846c88c2d0d421f241df8c7315ae281a726c973111e00345598e8119ba2d6461b8b55153626526e2c97914ce37124cac973184e2ba459a8efd14ce201c4ca8fb5176e385a745ce8b12e5307e4e48c1e9e0728ac7814e4991c225ca4abcb4513a327445704f27925e3c9a6efc9730016244c6ef8d21139e33c44ab8e491c9a345254bca9718f13c964b98f25133e2b9c70b4bd392ee1ad41458bd293bf25cc4478c271816288c67b496985de25ca56fc7f512e53e1e1198972979b02dc4b94c2b90c625ca696c59912e5376608689729677071c4b949bd8c3225ca4b1c4131f35386e0aa8899102129f66138ae91422385a7cdc9771f352e765ce89251e85379e1b881351021287e28d8a1e9d2f273c4bc83551d2d3ac65428a691d62146c5a38de7150a2a4453485fd171e002c7248a7d1a4a25e47894de79bce386c4b188a50fa638b45ec4eb185da386c3e98eb11522270c4de897916753ac61718bbb1d62281a53ecb8f001614245034e498abe3922484c863038e1d7c6db890918dd266653889989d97288c0648f469e73125c2ac8b349f8b24ac7e24f159456236478a4e639cc6385a71ec11d12f2298c7e38e3d0d3a3b2c79c4df5950e37d452d841f1c313cf65438a069ab338645318d589d2717cc7494e999cd63a6479e4e4f8c56393a698ca851a62002c5034add93a6275c5708adc99cb257c4ae8a9119c92dc65ae84f293a327445724f5b9eb62dc2734c97b1cd13cf679e8b709d2325ec7484f6f92f63dba735ce6b16e13ac64bd8eb09d3725ec74d4ae592f62b924f9c9f316e12b7656e8b709b0725ec6c1493992f624e269fc97b1a7d357e4bd8d5e92a725ec4a94b4592f62d12689c97b1a2534564bd8d149bdb37b45b84bdf97be2dc24fac97b13e939367268b38944301d451049f794fa27da5c1ca51125636d2634c55118d21bec6394c1f92f234826f7cb711bde307c4fc8bfc9e7713ec79d4dff96c22e0c6ff4d2f88262f8a5b8c97b16e136a670589ab1a4923364bd88cd1b5234bc4134b9d94a6288c51788d1119a29645ce8e451b52209c6ec8c2b1a5925ee4bd8973179a071c0868f8715be25a44ef8eb715d625fc5af8a55129a309c5e78d3915d2223c6058e17144625d448a89c11b62300c566867f169633424a6caeb129a223c2f98bcd167e2c545cb8cdd12f625a475b8f8715be248419f89730466250c49f89791e8a30dc52f800d145633546018bb5158e1b9c5628af2929b25344a48bcd167e2c545cb8cdd15d625ec4b48eb712420cfc4b9894514ea29dc4478979139238446bb8c3715c2201c7528adc928b)))) (q (q (ReplayFast.packedGroup 6 0x3ea44f94b6b9f422d5261ac88f184e2ba44764be99256249c5f44fa99f8a309c5748e171f522e0e1e28b83186a007c4ab4c4f984e2ba44b08e17179e26f43508a0f16ca24ac627890b1b853ea65f08d2d1b81258658b89610d6a38645538aa3184e3ea434e8807007a140446985f7168e2dac0088d6902f62d4c6a1897d11860d546228d411b46349452d822119a61ab44f589e513d231d4408883712e232c252dcb171c32234c4618aa71546309c7d48355188a17dc5a386b51a82368c692817b16a6004450b8afd0a020a7401e83c70c5625d452d896f12da08844088cd3199627ac69289cf13c6346a5f4cb65141d258670c841315462a9c61386b511a63ea462285f7118605ec1aa803d168e35045a98da312c234925d9c00d17652c5e5e78c2716ba13cc4478c0b162e288c5f48a0f16ca293c3af8e810d6a2d5427d841312c617dc461817b168e2d4c6378b5d162e309c6058bcf111e3a045aa896300222dfc2fb8d41168e230c35a890912c605ec5a9801116fe17dc5a388c30d6a0afc7168f9b0a9639ec6f94909921213ec35a8f0112de2a9444789cd19562b1446f8e811b022d545598ce2939b223c5118b5d09e6283c5b28b270ebe3d1a484cda31be6152c7cd4c6f98de2424552846f15ae3c0459382bf1c5a37cc4e68b6c9b47275c6d18e0e9f372b1420984fb19c63234134871d1a452fa65ae8b17111e309c6058a23179e294c5f4888f1d022d54209888f11be36045598ac50d6a338c7cd897104d217dc0088b4716fe38b45fd871d17b12c265f88dc4962f309c6058bcf15d2223c70b8b171cf22c22731cc2715d2385c4478c0b1e722cec45d8c5099c713ec2098ce312c532ae5118a5319553f1652a8a5116112f460fb853317a129f66138ae91c2e25dc53e4d899e2a3a046c44faf824e01f46924e3f911e36543d688d119ee28dc5118a271c7e3ebc6fe4f2794b22f847934e7b8cb639ea55cc20b15713a2e7458ba2921324244b94c2b98563f1278acf1512e526f64de8e6298d32b7c6344b8398562e0a481cc2b120537666ec8db0944328844b9491d937a24724b3c96712e530b66168cdc98b72b7c62d4e679cce25ca5dbcba3176e25ca6c0cd8112e5297e7c38a5e91c323844b9496192c237aa7d7cc2b137a3eba675cceb12e52cc659889729cf339e44b949af935e25ca715c9bd1c553e864de8fa096772b9c4b94fad9f5a25ca782cf0512e53d1e59d8f469db3376476c4e819d0225ca75ccc2b1d71345e68b89729d1b3a344b94e7d9cfa25ca67bccf712e5384670889729c27384c4b94c37986e337261acc2b18692ebe5d78cdc96ab2d545d14be996762fa2685cd0b12e5387e5d18e1f12e524064de8900920b30ac4824cc5967633126dbcc2b1b6d36ce6158db29a5b37646d84cab967632aa6d6cc2b1b5930166968c0497673e1c5d94c7395be31ca5ffcb3b17fd31c659d8c7098df2cec6374c6d95be31b25e6cbcd18c1317656f8c5c98b326f462c4c51937a31424bdc97b12c21c2a67ac9bf044233d2577c6b515dd28e67c38a39146e2eca502c5d514092c265f08dc098f733ac4b94dc3937a370a66eccdd17472e8c4bb8c7b18562e8c4bb8b09155e2ce45cb8b190d6a36ac556888f172e2ce45d18ab103b637044928b1f1e852ac65d1897716122ce45cb86b5156232f42fb817b1a822d4c70488f7162a30ac4c5898d00a625dc35a8cbd17e2137c0bd8b530022285c4618aaf16323be450c8a7714f237044928dad1df62b5c6d48ad7051609e466683c11d3136a66d48a93139e397c690813d0a02334a58ace43162a2cfa704ce091b4627ac4f88cc1133e3c5c01e850119a536ae6d589251b822fbc5388e61161936a66d488c2961325cc5848ba31672223c5cb8b191afa244c4e189910d6a28bc52c88df1de6233c6e089251a1624f4406824b093236044cf8f190d6a18ac65e817b16a6004450b85f71432107c5628a771a9a2b246da8bd717ce30044ee4db595be36d425885c912ae31ac6c34f199c123c6478b869d1b6b249477d89d8919f264477c8cc1133d3bce59c888f17462e5c58c8d7d12262c244e18ef3119e24945868dc0919f30ac4b988df145e23444678a591a1630d46da8dab12b220340cc89531d1e33f2584cba316722e5c58c8d7d132231ee6ec888f17462ce45cb8c7b166e1ad465e801116062c247258ba29613267c5848dc1119a3912584ca7f1611392e6228e4b1c1133063af880b166a2c5459f4b19948a2c6459b4d7d9afa2e8c35a8b971982361c554828b17392aa66ec8b39172e2aa428d8dc1124a36ba53bca7716f12e7655181e312ee2d1c2fb8b1f14f933065d186b512ee165c660889913f133060f18b470bee33024abcadd12ae36327a1c62b133e390c5118f4298f737640ed862b1b82267c4668e44988b18ac4698a63188a004269fcd3f0ba631ea6becb9716722e8c6be8a4f149a267c7028dc09afb25cc5d18b39111e399c5cb8d7d15223bf458a8b3e9afb25cc73386b51afa37044928efb162a2cfc59a8efd173a06644cf8b3711a60afc5f94b19949e29344cf8dc11c6a2c6277dcc2b1df52e765118d7d173a370259ccfb116713cfe3158f3e9f632e8c57689a9111e2e5c5d18e091f62267c7988b15167e2cd44bb8eb317e2165c5084eb39676002c7598b371d9635dc74b8cf106c2) (q (ReplayFast.packedGroup 6 0x281c7488f4512420cfc52f8c369c332c5c79d8e191676234c79d4e199c9e386259dcf3b162e2a1c0bd8afb15c62cec7388e18967704d458b49619e762c5c4b0817b16762bec79e496194222584490833e92c32d6479d8c2715d2385c4b08e1914c62c5c4478ca9162e3cec5438f391c3e0ad47d78afb1546281a70fcb171e7604744478a8715b6387a654cb551e2a30dc6548a0112f2201c6c88aa31d9132a66548ba29e732c5c79d811d150e223c0988adb1c3d3ebe58b8f3b150e0ad457d8a071e723eba4b0c88f162e3cec543897f083e3bf47248e1112420cfc5ac8961186e2d54532811d19361c140988b751a3a2bdc71c8d910e3a394a79dc88f1e76386447b8967184e302c4478f111e763bf46138a2118153c4678884fb1d162d64490833e942325dc2cb8a109e233cec70c8b17184e302c788817b15f62cec09a8bf89e23223c7888de907562d845ad8e8a9677230c58b887f1f5e3ce64d58e0a954721fc58b4f3b984e302c79d88f5166a223c6138c0b14462a8c79c8b3b1cc6241c7088e81198a295c5598def174625cc4478ae711ea3934490833e95670cfc5ac8b5515662a7c7268ba2953f30dc54f899517453cee79d8921067d3cee4478e8111be309c5748e1716b22d5479d88c31e8a30dc0068d80934f10c41b08d24962f2c5c5ac8921067d3ed650087fd1f692c5e58b89a7184e23645558c0b1ab2309c58b89a711b22aac6058df917fa0cfc574888f1d7a2a9c70b88f516762cd4559800d176e2cf461b8a67100e28047da4d599ab22d52555cd871bf22ff419f8aab184e2ba45ae84f3174e223c7028e1712623bf46118b55111e309c5748e051c2e24c478f85fd166a23dc4734c23956e308c4b948d9962e146c6fc89a717fa0cfc6138ae9111e23645aa8bcf1c3238c446c8d5916a938c66058e05083e385c7188f1514ca30da5e7c88f184e3b447408c0a91b32c5c28d8df9134e2ff419f8c2715d2223c75e8e1711b22f3c47a8ed1166a398c60589df092e2edc483800d0f022ffc59e8c37158a299c7004bcf962e309c70c8aa718161b4c75d4aa79c3223dc58b8ebd111e2a9c4b349a7962e309c4d38bcf111e3f1c58b8423134e1e744478a23154e2d746138ae917c22c5c21189a70f3a2a8c53e8d2f0e2627e2697c9771a5e29c46ad4be19c2e2cc479c8b3b12ce2f8455988bb1cfa3d1c5628b370a36129453f8b8a9f8f3a045aa4bcf98162a2c3d68bcf0da63f1c75d8e18979f223c6138ae91c0a385c3d68a8b16aa3c5478f8b8f0e0a3c3c61b8921067d3566740888e9d7b1ad475e49a7934e2c5c4478c271ab238645e78ec10d6a3af46058e8116a92f3e58b851b1ab22f3c4478b5d184e2ba470b87c91c262f847928f1f1666316c56b8273139223c44fc4c5b9ab2386453187c9179e1a8444788df123a3c7c5c7870505da1eb454586a10a36223c483890b121a316c6398cf7158a28cc51b8c9912de168c59b8c0515a627e4105839b1a9d3c966058f251d023b5c73e8ab316aa27cc5628423151a1dbc0848b8a9b87376c6914e138d4224ac7098dc312ae242c1638db29ab3223c6138ae912fe3bf44988a211c2e38146054ebd8a3625dc75e8a7103b6146c6ad896291cf38645318a8b12f22a445e788e7155629a44478d591d46367c6e98a7b186e2b145638a4314562eca6adca6911863c4c6ad49a79b22269c4fc49619c9238445aa8793186d2c5e58b8961141e3eb45628961111e2c5c4bf8efd144e309c529888f162e25fc77e8a271f5a223c4d78e1116aa1e4c61b8921067d294e6058a5318e201d44ec4a0f941e2d944ec888f12fe399c77e4fad9f5a2d544478b1712fe3bf451389ae9f5b2c5c7d68961082613ec1ec888f12fe3bf451388dd184e33dc5598cc30022285c5bf8c0f17f6322c60589b71442382a7d6c961162e25fc77e8c2715d2223c70b893113b125864478b1712fe3bf45138c2715d225844d78b551f5a223c58b897f1dfa289c5ae8ceb17c237044d78b5512c223746138ae9023a1b4c7b0870502622fc45ba8d1d15ee337c71c8e1717d2384467b8f05186e2acc7e2833f191a304c6f74fad98163eb470b8e1107b213ec4bb8cc319b617dc4618d4315ee38e461b8921067d33ae58b897f1dfa25844478c2715d233ac70b8e4311c22d52721c97707b225fc77e88f709f6330c66d85f7118600446a18af7142e38e47b08e431d1a30dc490833e99d7223c58b897f19d63bf24b0c88f0f3a39245aa4b17962e2f3c6138ae912c2385c5f48fa116aa04745b58e1916ba13cc71e8c2715d2258470b8be9111e2f3c5ae8b83162e2f3c6138ae912c2385c4478be91f422d5408e88d91c32161c7b58c2b137a24045b089f901b60cfc4e48b57175d30ae58b8bcf184e2ba44b08e1717d23e845aa8587151e047470c8a6316ba13cc5078b65078a30ac7158b270b460afc6414b8393e63f145c18be111da370271ece3d141e2d941e28c2b1c562c9c54085a3057e3f1c6274e3d911e309c5748e1711b226f44808d87157a38f2641cc990e0a320c5d78921067d313e58b8bcf184e2ba44b08e1717d23e845aa811d1c32298c6fc8bfd1b0e0cfc6278baf0b0e320c7c54b6b984e2ba44b08e1717d22f3c5b58b17184e2ba45e789611c2e2fa45668c35141e2d742798b6518562c9c5408e19023a0c4c7e38c4f1b0e) (ReplayFast.packedGroup 6 0x2d22758c93d152225e47588a69111e324c2fe8b331e2609cc4d38e7b13f2274c6918d870046365c52f49d393a627d45dd49a7992617f44d38d309e072d742798ba716d12b1e49e89f5158e201c61b83cf05ce3c0a4bfc97f127923d647a893c95232a4449ec88f127a26bc4928a59127629544888c7b1ca2344c49c8d831d7205046e88903049623f446849af935e2d9435a8597111e2d742798aed11ca396c5f88963197e37345aa49af927a24ec5ae84f3111e2afc5d38b65169226bc75b89c912be25744d48109146a09cc5d88f55131126a64d4865b0e3a25ea4d7cb550cae26ba4e1ca69138626fc6218273166626646aa4b01894a1f2c5808e7a927b24f458b8b5d09e62e9c5b44b17962e1ad4702888f1d7a2d547408b591416399c4bb894715dd274600f814113a12bbe0ed8aef160a23ec58349778a36076c4bb8a691c162f4c5f188c314e23c4c5864b1792762c5c56b83d1003e050456e89d11c162eac59d8e48962f223c5ae84f3157e251c5d38b5916922c5c72489d91d362eaa58bc93b1cce343c58b4e49911e3c7c7248b55094a287a5d5c6e7139217f4599827317562d0466989b51a452d1643f8eb71c1527464e88b44927b24f45b28ae3171e3d5a49ecb5d09e62e9c5b44f3b9d6e2afa571c8e500162a1409a8ae29eaf2d647ab48fb9a46230a55cc7cb1571297e52f8c369eaf2a147ab48fd91fa23ec67b493b92762b5c79d893d149a2494481888f179233f45aa4bc99e7624f45ae8bc91e4e24444478925156e34fc49e8d2d1e7524f65e48b649a27360c689893d1ba124ee49d86b51e7627cc547862b124a3ddc5668ad0951f223c5ac8dcd16aa2d744478f3b13e624944888bc91e4e2adc69f8d2d924a2934696493b911e27cc49d8f3b151e2d644708cfd163623b2547cb551b2a2a3c4af895d023a161c4e48109062630e4597827314062d3c4c4841f193124ee5ae8b591e7624944888bc91e4e39247768d3f91be360c69f893b1ba1344e49c8e511a2533f67288cfc93e72f245b24f3b9e7627cc5ef8bc9151a2d944fa8b3b13a6223c35a8e051d7a2d547408a0b1cce382c65b80111606248c6fb4bdf97922a345b28b5d09e62e9c5a489f51676274c5ef888f11be257c4ae851b1c5a17f41768b8f1666347c5e38b471a8e1c1413983711c4e274c4fa8e5d1c6639ec6e18e6a9c4f2d542398e491c7e2a2c20f8e27148a0adc4088ee5195a0e6c1108e36948b2c9c522892b1c2e38847338ecf1c1529165228ad71b5a2abc2588ce913d22b82767c8150f6e39aa716c88f1e3e39245aa8e5d143d2a364ae895f151a2d647ab85fd1a3e0dc41768b470a3638b4692c6370d5a34927abc51b111e3c7c7ab8e4916a927ce5ae84f3174e2da263dc8df111d3cee79d8b5d09e631ec4f98ba7167a2c145b44f3b9b2a223c4af895d17923cec767851b0f5a3c7c2fe82ed171e347c5a387050bf60dc420f8e2d1cee3e8c5aa8a83186e3c5470b89ad1d762dc263dc97718f62a345f74c7b96ba13cc5d38b689c933a047248a0a9d77223c7338ebb04f22762767cb5d09e62e9c5b44f3b9e76146c4478b6516b23b3c5aa8e811416349c63d8e169d9f2a347ab8b3304e63b3a79dcb5d09e62e9c5b44e77951e161c3b78e7696b32d6479d4b3b96b22cea5b8cb5916e238824b4c9691be92a7654e8f5112e5374660c8dd0935b2d644d64b6596b22d9459f492192423e0c66e4c37953a30da5aecb5916b92da65b48df4975f2a745d74b5596b22d52593cb27167d234660c88d119fd382e7058d87135636324e9c9d313ae39aa5e4cce71791251e5a289d7128e2b8267ecc1911a223846af8cfc99cf339c7488d6d1b29339e6738afb1d2236545448a069adb2d6454e8135159a223c5448d6d1b4e2d5445f8e8117aa38444708f3b186e282c541ca9b15052f265e48e9111ed2f265e48e91126923de5ac8b5d09e623dc5d38b4891ef2d6444788f711ca339c5f88afb12c63cf45aa8e811c2923de5ac89770d6a223c47b813517f23cfc0058bf112c62d5474088e11bf924d65ac8b5d09e624d45d38b48926b2d6459f888f16ba13cc4d78b55126a36545448d6c926b339c49a8afb124e27dc6968a47164d26be4d788e1146e38847cc8dd89adb0dc409a8da7001635b470788bf17aa0b8c2f98a051ade22642918e1b1bce391c4dd8a96962f388470b4d9593ea2afa5e4ce9116b2223c5ae84f317922d646fa8b5d09e62e9c5b44bc9950a146c5e488e51cb62e3c78f8f571b9a2d525e4cb590a362a144478b5d09e604d45e48da700162e3c5d38f5716922d546ca8dcd9d0223845054b5996b22a76490833e97f304d45fc4cf58f3a0cdc2498c84938b27141658b8f16662c0c1398ccf175633d454e85011b992346468888e97c70a2c4bb81db17c5339e4ae895f19cd3cee5b88d9496772d742798ba7169236525b8cb7116912cfe59f8df59bea2cec79d8b17150e223c4b08c2715d2386470b89311dfa298c59a86a112ca326c56287c9123a24347644df5911e38644b08c2715d22c5c79d8a871c2e24c459a8efd1676298c6fa8b21158a21ac3e48ec9077e24846164b7196e22e9a764cb171e76223c4b08c2715d2386470b89311dfa25e45318b350d4231cc6368ad7158e3b2259dcb171e762a1c4478961184e2ba470c8e1712623bf409882b515f6))) (q (q (ReplayFast.packedGroup 4 0x365c6368c3714722412478cb3304e623c44e28cec9c7f2d945b48f1f171e1c14545888f08e6237c5a48e3f1e2a30dc62c8f0f13b131665b28711084a3162580c93d12f2272458084a502122cac4e185fd05da2ccc67682731bb638cc6a84e5b91ea2d944478b5d09e6396c5d38b4916d2349c47a8b65127a223c5ae84f3174e2d247088c3716623a045118e1716aa37843af8f47164e335c7a285fc9a4f349c6fe8e791c2d296652c8b6596ca24f44478f031c2230dc4b4893d111e2d742798e5b1f6a2d547408d271c2230dc6ca893d111e3ed47088c37100e25e446f8a9d15aa2a247488ea09b2b365476c89271c2e2c245084fb59f6a24f44bf8269113225e44478e11186e201c11f89a91392042473d839b099e1e3c0d48d4f1a36321467a8afd1a8a07ec663826518813ed64478fb5127a27e44038a67167a26a47294fb59c2230da729ce531f693c0e5b2893d12fe223c5ae84f31e0628c47588b551d02302c5bb893d111e237c7588b5508e63d3c5ae84f31cb628c47408d271c2e33dc51b8a331b1230dc79d8b4504022a143508c5112160fbc4868907175e39042ae8d17179a2b7c7664bcd979a31cc7ad89c905762f441ef8c05164d39065428e911c822c3c55c4b45968a3d147494f3b93f23cec59e82cb138a3e7a5bbcb77174e) (ReplayFast.packedGroup 3 0x396c5268b649cb7396c5ae84f315222e9c5b44a91927a2a4435a89751cc22bba72dce5b16ba13cc5d38b690a361eb45808e5b16ba13cc5d38b691e3e2e3c548893d14d225e42fe8f13111e298c4e488f11cd22b1c6e94b0196022d525c7c93d152223d45b28e5b16d23c7c5c7870514d225e42fe8f130a363b443d68a8b1692382c1bb8921166624ac4e48e171bc209244788ad71a4a31a46398c5d121e16146db8a511bd92cce49e88f51cb62da454587ad1e3e2e3c382851b1da2382c4908377111e11cc59985fd1692237c5178e3f1c2e3784548893d14b22d941248a6912f23c4c6c68c1f1246244c6858b3d101a)) (q (ReplayFast.packedGroup 1 0x2d9456b8abf128e27444fa8e5b16ca24f44e48979111e3bb47088acd186e299c4038dc5153637246538b2d1b9e333c11089dc924b396c4928b64949b) (ReplayFast.packedGroup 0 0x5268b6511ea249456b8903157e284c49c88d095af))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180050000008000000450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180050000008000000450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  exact peel_all [8,34,46,58,66,77,100,102,106,135,160,162,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b67,b80,b81,b87,b88,b93,b102,b120,b121]) rfl
