import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 2163392811492445440261135065858036871672676356)) (leaf 45501833335)) (.fork (leaf 53205321) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4538837) (leaf 841863304062557166928214392852)) (leaf 4309293)) (.fork (leaf 119307280507029) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4506057)) (leaf 134705544077493)) (.fork (leaf 45636067449) (leaf 440556167885))) (.fork (.fork (leaf 450892194535) (leaf 26941189365777)) (.fork (leaf 940910596906454227163330347068) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 35736342732825)) (leaf 4358525)) (.fork (leaf 4530727) (leaf 4456929))) (.fork (.fork (leaf 132507057856721) (leaf 440690401997)) (.fork (leaf 85214231748619) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4260113)) (leaf 53331750412365)) (.fork (leaf 96210556149775) (leaf 131404458745903))) (.fork (.fork (leaf 4440533) (leaf 1158778375661147563935220793428)) (.fork (leaf 57645927) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 577)) (leaf 4530727)) (.fork (leaf 100617059377319) (leaf 139105066262651))) (.fork (.fork (leaf 28039358603267) (leaf 56351433)) (.fork (leaf 130) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 633)) (leaf 4596271)) (.fork (leaf 439213826761) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4227337) (leaf 140202699579551)) (.fork (leaf 5014110) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53331750412305)) (leaf 1188499817268446144018875940960)) (.fork (leaf 95115071037453) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 476933612333) (leaf 172)) (.fork (leaf 68727329169461) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 657)) (leaf 67626341195803)) (.fork (leaf 123709622509721) (leaf 4456935))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4571545)) (.fork (leaf 98) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 15971647750865510403)) (leaf 4587989)) (.fork (leaf 1010214688548219814063071363096) (leaf 44535388872717))) (.fork (.fork (leaf 4506097) (leaf 822053845287149898848545570828)) (.fork (leaf 56908557) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 137997098901595)) (leaf 990414901474535384244131266576)) (.fork (leaf 96214716899371) (leaf 38521659407))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62128917192783)) (.fork (leaf 822053845287203943693542785036) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1208304440598833875863278780520)) (leaf 822024830477183337389646970892)) (.fork (leaf 990414902064898750246514917392) (leaf 4440549))) (.fork (.fork (leaf 4456857) (leaf 132507191861423)) (.fork (leaf 473846227747) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 53332287348761)) (leaf 455590388467)) (.fork (leaf 4489693) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 67626206978075) (leaf 4243789)) (.fork (leaf 464718308107) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1247920940039705221737177874552)) (leaf 120407194820635)) (.fork (leaf 55528894341157) (leaf 136904298930389))) (.fork (.fork (leaf 51809779796) (leaf 141304358985919)) (.fork (leaf 4325725) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4571567)) (leaf 132506789159081)) (.fork (leaf 4456905) (leaf 134702322327605))) (.fork (.fork (leaf 18143082831881) (leaf 4473289)) (.fork (leaf 141304358985975) (leaf 5218508))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 66524279119897)) (leaf 70927023743073)) (.fork (leaf 57105189) (leaf 4456911))) (.fork (.fork (leaf 139104664330421) (leaf 53002939)) (.fork (leaf 69826572574767) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4489665)) (leaf 46440415236)) (.fork (leaf 4473335) (leaf 13745036271621))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 478410187567)) (.fork (leaf 911196408632676376074215096368) (leaf 141303419347177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 58219437)) (leaf 53331750412361)) (.fork (leaf 469013799703) (leaf 134702322065461))) (.fork (.fork (leaf 455724622579) (leaf 41877512257)) (.fork (leaf 4211023) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 47380054034)) (leaf 56892171)) (.fork (leaf 1143928535577249675705230868558) (leaf 139104933028021))) (.fork (.fork (leaf 58384741) (leaf 1010224360840251973481186525208)) (.fork (leaf 615) (leaf 131403384938543))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 53332287234073)) (leaf 629)) (.fork (leaf 99515801968661) (leaf 95119232573485))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 68725718491165)) (.fork (leaf 871577492225609516479488393248) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 123709085573321)) (leaf 4440493)) (.fork (leaf 128108608643271) (leaf 62129722662957))) (.fork (.fork (leaf 140202833862871) (leaf 4522461)) (.fork (leaf 1168690358493065901385463300184) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1109271653573455062323789299776)) (leaf 955748349207967563039883952259)) (.fork (leaf 4473239) (leaf 437737251523))) (.fork (.fork (leaf 4489723) (leaf 62128917192781)) (.fork (leaf 4555201) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 713101823203226734181224775704)) (leaf 911196409186092209084383756336)) (.fork (leaf 99509359501333) (leaf 124808731320451))) (.fork (.fork (leaf 57056031) (leaf 68725987057741)) (.fork (leaf 53331750395977) (leaf 127007486189767))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66528037642313)) (leaf 58383297)) (.fork (leaf 14844279480323) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 43756789853) (leaf 452771472107)) (.fork (leaf 123709622493385) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 473711993635)) (leaf 87421577486363)) (.fork (leaf 53331750035473) (leaf 66524816023605))) (.fork (.fork (leaf 123709085573265) (leaf 1188499817268455153417690808416)) (.fork (leaf 98416693764227) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 827006209981051255601953849414)) (leaf 639)) (.fork (leaf 113811198697607) (leaf 55530236715013))) (.fork (.fork (leaf 67626072629275) (leaf 141304224751809)) (.fork (leaf 935920755438411884356153589818) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1158785629363652716749034913876)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53823291506) (leaf 47782756376))) (.fork (.fork (leaf 49796268086) (leaf 4235779)) (.fork (leaf 141304358772929) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4366867)) (leaf 123709622509769)) (.fork (leaf 1049843277800734667185862017064) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 54352341) (leaf 55024167)) (.fork (leaf 52883652708) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 136904835899561)) (leaf 4456945)) (.fork (leaf 1228113899115946189564484649072) (leaf 96210421899279))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136903762043081)) (.fork (leaf 48934106603603) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 125908377215173)) (leaf 114908697059469)) (.fork (leaf 40133852274697) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 55827081)) (.fork (leaf 1223161534459014884902752075886) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 119311441666201)) (leaf 871577492225609516479488393296)) (.fork (leaf 464449839883) (leaf 432904823479))) (.fork (.fork (leaf 4489613) (leaf 46732801155093)) (.fork (leaf 457066963705) (leaf 4292897))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 57629541)) (leaf 653)) (.fork (leaf 4407767) (leaf 54628696190))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 467805692693)) (.fork (leaf 54532587) (leaf 4276489)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4456849)) (leaf 4301323)) (.fork (leaf 53332287348809) (leaf 4424137))) (.fork (.fork (leaf 42334217707533) (leaf 70926889590897)) (.fork (leaf 4588031) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53331750395921)) (leaf 443509318355)) (.fork (leaf 822053845287203943693542834188) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4473257)) (leaf 55433817)) (.fork (leaf 655) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 464584073995)) (leaf 4596271)) (.fork (leaf 113809185431687) (leaf 66528440148023))) (.fork (.fork (leaf 4424185) (leaf 698225385127853240133640929290)) (.fork (leaf 55401045) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 88521357615247)) (leaf 87421443301511)) (.fork (leaf 140203907735727) (leaf 4260217))) (.fork (.fork (leaf 57285435) (leaf 136905641074869)) (.fork (leaf 458812007165) (leaf 62129856716879)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 1188490447982663666200514658400)) (leaf 473980461859)) (.fork (leaf 70927023825015) (leaf 136905775325399))) (.fork (.fork (leaf 53017886822) (leaf 4440517)) (.fork (leaf 569) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4563499)) (leaf 53332555767885)) (.fork (leaf 4334095) (leaf 4456873))) (.fork (.fork (leaf 4563499) (leaf 54335955)) (.fork (leaf 140204713140347) (leaf 128107668971721)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 110512261243017)) (leaf 452368769771)) (.fork (leaf 22541129293829) (leaf 226))) (.fork (.fork (leaf 40132468775) (leaf 69827109511255)) (.fork (leaf 54303183) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4268551)) (leaf 62128917192777)) (.fork (leaf 50601672770) (leaf 141304224751857))) (.fork (.fork (leaf 57729259987013) (leaf 742796666782183246296282071052)) (.fork (leaf 1228113899115955198964373258352) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 980510172086854270676569718796)) (leaf 4227357)) (.fork (leaf 18143888236565) (leaf 43433863553039))) (.fork (.fork (leaf 4489697) (leaf 4227345)) (.fork (leaf 70926889607285) (leaf 767577834835439091427274276902))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 457335431929)) (leaf 4407783)) (.fork (leaf 106115691372719) (leaf 4456897))) (.fork (.fork (leaf 470893077275) (leaf 57269049)) (.fork (leaf 4227429) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 130304812884013)) (leaf 1148876064014398190837610709072)) (.fork (leaf 693292364427837485998026178580) (leaf 4505987))) (.fork (.fork (leaf 4571585) (leaf 66528440164439)) (.fork (leaf 122606352326811) (leaf 44531361898505))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 26940249612297)) (leaf 469282267927)) (.fork (leaf 4243795) (leaf 55417431))) (.fork (.fork (leaf 106115691307167) (leaf 57731139264581)) (.fork (leaf 139105067245805) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 70926889590881)) (leaf 123710025162911)) (.fork (leaf 437334549187) (leaf 136905775440055))) (.fork (.fork (leaf 107211712913411) (leaf 141303956119745)) (.fork (leaf 54876693) (leaf 79724190736521))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 58384737)) (leaf 46843117578)) (.fork (leaf 106113677861009) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 42334217805837) (leaf 15976151900248694787)) (.fork (leaf 138003407855771) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 141303419248833)) (leaf 26939175854089)) (.fork (leaf 4506093) (leaf 4972590))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4588013)) (.fork (leaf 54494462076) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 53762445)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4571523) (leaf 4227441)) (.fork (leaf 80814775779332) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 55531042086981)) (leaf 54680061)) (.fork (leaf 11545476112387) (leaf 123709622395033))) (.fork (.fork (leaf 51407077454) (leaf 131403384971311)) (.fork (leaf 105015105675311) (leaf 141304224686305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53332287348821)) (leaf 58006419)) (.fork (leaf 4210971) (leaf 91818415939715))) (.fork (.fork (leaf 123710025097375) (leaf 435857973953)) (.fork (leaf 101716972740661) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 54843921)) (leaf 64328209031237)) (.fork (leaf 4235779) (leaf 4440499))) (.fork (.fork (leaf 4571561) (leaf 681)) (.fork (leaf 35736342732817) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 62125695688749)) (leaf 110512261111943)) (.fork (leaf 48051224604) (leaf 4227453))) (.fork (.fork (leaf 62125695672337) (leaf 99513654550581)) (.fork (leaf 4440461) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 127005338427527)) (leaf 4473301)) (.fork (leaf 95117218521101) (leaf 679))) (.fork (.fork (leaf 4424177) (leaf 53401953)) (.fork (leaf 4587977) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 990414902064898750246649167888)) (leaf 4292939)) (.fork (leaf 647) (leaf 470624609051))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 476799378221)) (.fork (leaf 4506001) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4292941)) (leaf 53332287332425)) (.fork (leaf 4432411) (leaf 116008879808643))) (.fork (.fork (leaf 70926889525313) (leaf 136903761928345)) (.fork (leaf 58186665) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 43433863536647)) (leaf 66526426882133)) (.fork (leaf 53008689) (leaf 5014111))) (.fork (.fork (leaf 94018647187587) (leaf 69825498701855)) (.fork (leaf 51129237069845) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 138003542139035)) (leaf 14844816416771)) (.fork (leaf 931005867408065628105368862776) (leaf 4555249))) (.fork (.fork (leaf 58384665) (leaf 931005867666333557036501631032)) (.fork (leaf 965653078595662189055595044870) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 123708011454617)) (leaf 114912455172233)) (.fork (leaf 44535388905489) (leaf 4424081))) (.fork (.fork (leaf 69826438094895) (leaf 4243739)) (.fork (leaf 4424105) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 135805726941411)) (leaf 841863303177095435342177665044)) (.fork (leaf 122609976598687) (leaf 132506252353681))) (.fork (.fork (leaf 4506083) (leaf 55777923)) (.fork (leaf 1010224360840251973481320841240) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69823216607263)) (leaf 461765157637)) (.fork (leaf 44) (leaf 53328528777233))) (.fork (.fork (leaf 62127843418129) (leaf 1247920940039705221737177612408)) (.fork (leaf 635) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 106115288703129)) (leaf 470758843163)) (.fork (leaf 4506031) (leaf 66527500738633))) (.fork (.fork (leaf 56548065) (leaf 18143888236557)) (.fork (leaf 128104447402121) (leaf 4292989))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 5021876)) (leaf 4522491)) (.fork (leaf 68725718556701) (leaf 463107498759))) (.fork (.fork (leaf 435992208065) (leaf 1183547452611514839356069757022)) (.fork (leaf 4432411) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1129071441495734758279226654792)) (leaf 4505997)) (.fork (leaf 130303739076653) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 139105067245789) (leaf 47245819920)) (.fork (leaf 53778831) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 99509896421429)) (leaf 53942691)) (.fork (leaf 56187573) (leaf 55810695))) (.fork (.fork (leaf 55530505183301) (leaf 66526963769417)) (.fork (leaf 72019286728707) (leaf 53332690001999)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4506065)) (leaf 72018749874179)) (.fork (leaf 70926621089897) (leaf 29139004497941))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 106115288703145)) (.fork (leaf 56171187) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4538831)) (leaf 123710025179297)) (.fork (leaf 4358513) (leaf 4260175))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4555257)) (leaf 4268551)) (.fork (leaf 458543538941) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 120406926254107)) (leaf 99513654485013)) (.fork (leaf 69823216672815) (leaf 29140078338053))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 4456919)) (.fork (leaf 1119166712108040132263515553860) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4260209)) (leaf 51944013910)) (.fork (leaf 1134023806189555049689116655690) (leaf 132506252353743))) (.fork (.fork (leaf 122606218076303) (leaf 827006209390692394298373619726)) (.fork (leaf 136905372803273) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1105924)) (leaf 140204444672231)) (.fork (leaf 1158785629363652716749034520660) (leaf 141304358969585))) (.fork (.fork (leaf 69827243728991) (leaf 70927023825007)) (.fork (leaf 68725718556749) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 99509359386645)) (leaf 123705863954577)) (.fork (leaf 58203051) (leaf 4522489))) (.fork (.fork (leaf 141304358510783) (leaf 113811198828687)) (.fork (leaf 4555177) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4538845)) (leaf 4571537)) (.fork (leaf 4588017) (leaf 58384719))) (.fork (.fork (leaf 134702591025205) (leaf 53746059)) (.fork (leaf 96217938911367) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 58039191)) (leaf 931005867666333555936184696888)) (.fork (leaf 70926889607261) (leaf 57252663))) (.fork (.fork (leaf 140204578889951) (leaf 4325717)) (.fork (leaf 4342093) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 33538661785629)) (leaf 136903762026697)) (.fork (leaf 76425118900227) (leaf 455858856691))) (.fork (.fork (leaf 7194383321030331514884) (leaf 56498907)) (.fork (leaf 4440531) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136904835915945)) (leaf 127008023060679)) (.fork (leaf 461496689413) (leaf 466194883345))) (.fork (.fork (leaf 106113677910161) (leaf 122606218076311)) (.fork (leaf 4424129) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 836910939368709853920291733522)) (leaf 55056939)) (.fork (leaf 4211071) (leaf 99513654517813))) (.fork (.fork (leaf 4292987) (leaf 475322802985)) (.fork (leaf 132507192074449) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1010224360840251973481320742936)) (leaf 122608365592731)) (.fork (leaf 137997233119323) (leaf 4440469))) (.fork (.fork (leaf 56367819) (leaf 1109271653573446052925511303232)) (.fork (leaf 1059748007188411278803332268172) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 1262776220732490710621275799678)) (leaf 5218380)) (.fork (leaf 110511187435657) (leaf 62127843434569))) (.fork (.fork (leaf 123709622493337) (leaf 1228113899115955196763739390064)) (.fork (leaf 46732801122309) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1049843277800703140339202981928)) (leaf 45631544647683)) (.fork (leaf 136905641205941) (leaf 51129237069837))) (.fork (.fork (leaf 55450203) (leaf 70927023808625)) (.fork (leaf 593) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4276569)) (leaf 56138415)) (.fork (leaf 4342091) (leaf 69825498701903))) (.fork (.fork (leaf 136901614280873) (leaf 70927023743087)) (.fork (leaf 135804250415255) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 140202699514015)) (leaf 114912858284231)) (.fork (leaf 131403384741935) (leaf 62127843418185))) (.fork (.fork (leaf 123708011454609) (leaf 18143888220177)) (.fork (leaf 56531679) (leaf 802244385921482852506127581188)))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 4276581)) (leaf 4522465)) (.fork (leaf 58399683) (leaf 68725987057749))) (.fork (.fork (leaf 4243837) (leaf 37933755179011)) (.fork (leaf 57088803) (leaf 469148033815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4366867)) (leaf 136905775440087)) (.fork (leaf 141304224751841) (leaf 4587993))) (.fork (.fork (leaf 42817151055) (leaf 110510650499207)) (.fork (leaf 583) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 125909316690019)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58022805) (leaf 472235418401))) (.fork (.fork (leaf 122) (leaf 460288582399)) (.fork (leaf 434515632827) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 141304358904033)) (leaf 4210999)) (.fork (leaf 64328477483107) (leaf 4243757))) (.fork (.fork (leaf 141304224686273) (leaf 38655893521)) (.fork (leaf 665) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 931005867666333557036501762104)) (leaf 139105067180253)) (.fork (leaf 118208171548823) (leaf 460154348287))) (.fork (.fork (leaf 53565813) (leaf 110512261177481)) (.fork (leaf 4497955) (leaf 1218209169838954549289179250796))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 46734412161093)) (leaf 4325661)) (.fork (leaf 457201197817) (leaf 64328208916533))) (.fork (.fork (leaf 4374829) (leaf 96218610196615)) (.fork (leaf 55530505150469) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 66528305913909)) (leaf 96218475782191)) (.fork (leaf 136904298930329) (leaf 128108474425541))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 99513654485043)) (.fork (leaf 99517413531813) (leaf 66528037642341))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 119311441272983)) (leaf 105015105904687)) (.fork (leaf 1079557465668652625655670014100) (leaf 56335047))) (.fork (.fork (leaf 4407775) (leaf 14844413698051)) (.fork (leaf 80823433846787) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 585)) (leaf 463241732871)) (.fork (leaf 1188499817268455153417153937504) (leaf 53614971))) (.fork (.fork (leaf 4276601) (leaf 54483429)) (.fork (leaf 134702322458677) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 139104664461493)) (leaf 140202833862815)) (.fork (leaf 4489679) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 136903762026649) (leaf 119311441764553)) (.fork (leaf 4497955) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 70927023824991)) (leaf 250)) (.fork (leaf 641) (leaf 54893079))) (.fork (.fork (leaf 55531042021381) (leaf 4506087)) (.fork (leaf 68726792233005) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 46173003905)) (leaf 4473241)) (.fork (leaf 58384725) (leaf 53188935))) (.fork (.fork (leaf 4587983) (leaf 4276563)) (.fork (leaf 455456154355) (leaf 55531042054213)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 458677773053)) (leaf 106113677910169)) (.fork (leaf 4407711) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 80823165411331)) (.fork (leaf 1247920940039705215139034103928) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 4440501)) (leaf 58384685)) (.fork (leaf 4473267) (leaf 139104127590573))) (.fork (.fork (leaf 110511187370119) (leaf 43488321625)) (.fork (leaf 105015105871919) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 51129505521691)) (leaf 671)) (.fork (leaf 29138736029701) (leaf 53328528793617))) (.fork (.fork (leaf 44535523156041) (leaf 4276579)) (.fork (leaf 645) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53332555702301)) (leaf 111610833232003)) (.fork (leaf 68727060930605) (leaf 132506789404873))) (.fork (.fork (leaf 48453926946) (leaf 8246941245443)) (.fork (leaf 114912858284177) (leaf 134702859460661)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 95115071037483)) (leaf 58384669)) (.fork (leaf 85214097530891) (leaf 56695539))) (.fork (.fork (leaf 4571573) (leaf 55990941)) (.fork (leaf 123710025179351) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 127005338443943)) (leaf 1143928535060736335292688089166)) (.fork (leaf 105014032031895) (leaf 39192829977))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 24740957888517)) (.fork (leaf 53959077) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 29139004465157)) (leaf 131407143362735)) (.fork (leaf 443643552467) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 62129722466349)) (.fork (leaf 24740152582149) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 12644987756547)) (leaf 663578176264681548157429039108)) (.fork (leaf 464852542219) (leaf 58384657))) (.fork (.fork (leaf 4407727) (leaf 472369652513)) (.fork (leaf 101716973658265) (leaf 653673446877058986332691415044)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 54499815)) (leaf 74225826193411)) (.fork (leaf 52212482138) (leaf 85218258280459))) (.fork (.fork (leaf 55614063) (leaf 42414448713)) (.fork (leaf 99509627953173) (leaf 123709622460617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 56875785)) (leaf 136904298930377)) (.fork (leaf 132506789404841) (leaf 58384765))) (.fork (.fork (leaf 54696447) (leaf 4506063)) (.fork (leaf 4243835) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 437468783299)) (leaf 599)) (.fork (leaf 53332555767837) (leaf 4243797))) (.fork (.fork (leaf 138003407790235) (leaf 40133315338245)) (.fork (leaf 4407759) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4555261)) (leaf 4407799)) (.fork (leaf 51132995575877) (leaf 4587991))) (.fork (.fork (leaf 128108608430249) (leaf 117110136316053)) (.fork (leaf 4538783) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 53975463)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4538777) (leaf 42951385169))) (.fork (.fork (leaf 54663675) (leaf 133)) (.fork (leaf 124808194449539) (leaf 1178586625400023222798062420060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 649)) (leaf 1005271996146377638875499642902)) (.fork (leaf 42686259806) (leaf 4243813))) (.fork (.fork (leaf 40133852209159) (leaf 1064700371882249584611865968782)) (.fork (leaf 55073325) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 141304224768237)) (leaf 4456953)) (.fork (leaf 127007083520135) (leaf 59930430972003))) (.fork (.fork (leaf 4391269) (leaf 4522493)) (.fork (leaf 66526426767385) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 106115557138605)) (leaf 141304224555201)) (.fork (leaf 1247920940039705221736103870584) (leaf 24740957921293))) (.fork (.fork (leaf 141302345441441) (leaf 990414902064898750246649135120)) (.fork (leaf 4424149) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 85218258296859)) (leaf 53582199)) (.fork (leaf 68727597867061) (leaf 4465183))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 757673105447744466510940487698)) (.fork (leaf 132505178546321) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 72018481422339)) (leaf 4588001)) (.fork (leaf 57662313) (leaf 62129856700463))) (.fork (.fork (leaf 42145980485) (leaf 136904835915977)) (.fork (leaf 51132727140365) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 99517815234611)) (leaf 136901614280857)) (.fork (leaf 120406926319643) (leaf 4407687))) (.fork (.fork (leaf 44964896879) (leaf 56711925)) (.fork (leaf 136905372803303) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 69827109511223)) (leaf 101717107974313)) (.fork (leaf 141304358969569) (leaf 125906229502117))) (.fork (.fork (leaf 140203773452463) (leaf 88521357615255)) (.fork (leaf 4424161) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4407779)) (leaf 132505178595473)) (.fork (leaf 96218744217647) (leaf 4407683))) (.fork (.fork (leaf 47834058006599) (leaf 66526963769431)) (.fork (leaf 66526426865737) (leaf 4292891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 70927023808609)) (leaf 4440573)) (.fork (leaf 4473321) (leaf 4587979))) (.fork (.fork (leaf 53598585) (leaf 4391281)) (.fork (leaf 83022322917507) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 132506252353737)) (leaf 42336097181701)) (.fork (leaf 4489725) (leaf 51132995575837))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 96217938927759)) (.fork (leaf 4309361) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 68726792429613)) (leaf 436126442177)) (.fork (leaf 127008828317795) (leaf 51272843340))) (.fork (.fork (leaf 16079800114231795843) (leaf 1168690358751333830316596461656)) (.fork (leaf 141302345244833) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 7129)) (leaf 135805190037671)) (.fork (leaf 631) (leaf 96216999387271))) (.fork (.fork (leaf 88521357598865) (leaf 66528306044981)) (.fork (leaf 132507192058031) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 55040553)) (leaf 4440557)) (.fork (leaf 53795217) (leaf 13745036271623))) (.fork (.fork (leaf 119311307448517) (leaf 96218744414255)) (.fork (leaf 101716973494325) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1228113899115955198962762645616)) (leaf 4210991)) (.fork (leaf 4374813) (leaf 452637237995))) (.fork (.fork (leaf 136905372803241) (leaf 4440451)) (.fork (leaf 4301323) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 643)) (leaf 96214716899343)) (.fork (leaf 911196409186092210184164016208) (leaf 54319569))) (.fork (.fork (leaf 53926305) (leaf 5021748)) (.fork (leaf 1129071441495703231432567619656) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 56924943)) (leaf 125909315919971)) (.fork (leaf 62127843385361) (leaf 123708011454623))) (.fork (.fork (leaf 130303739125805) (leaf 62128917192721)) (.fork (leaf 52822711) (leaf 822053844696854088489839919116))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4571571)) (leaf 439079592649)) (.fork (leaf 1242966761957119472988094644342) (leaf 451160662759))) (.fork (.fork (leaf 4243787) (leaf 4506089)) (.fork (leaf 58384761) (leaf 141303419314385)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4292877)) (leaf 95115071070253)) (.fork (leaf 128106594902153) (leaf 4211027))) (.fork (.fork (leaf 4538769) (leaf 43085619283)) (.fork (leaf 139100905971885) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 443777786579)) (leaf 140200686117039)) (.fork (leaf 140204578660475) (leaf 4334095))) (.fork (.fork (leaf 100616656707719) (leaf 58384727)) (.fork (leaf 437603017411) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 871577492225609516479219892256)) (leaf 40133315338247)) (.fork (leaf 141303956250817) (leaf 53689057392))) (.fork (.fork (leaf 4374801) (leaf 128107668906121)) (.fork (leaf 58384717) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 53025075)) (leaf 1158785629363639204299945443412)) (.fork (leaf 575) (leaf 4342033))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 85221614641283)) (.fork (leaf 70926889525345) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 56515293)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4588027) (leaf 467671458581))) (.fork (.fork (leaf 96210421899303) (leaf 141303956185305)) (.fork (leaf 827006209981051255601953816590) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4465183)) (leaf 53332689952847)) (.fork (leaf 4325729) (leaf 43354087511))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 141304358969537)) (.fork (leaf 4227373) (leaf 40266702889)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 140204577906811)) (leaf 4407803)) (.fork (leaf 16079734143533146123) (leaf 4211043))) (.fork (.fork (leaf 92918464454791) (leaf 871577492225609515379708264480)) (.fork (leaf 4260193) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b661358a429483290c3588a4095af290c1f58a4095ab290c06c8a4095a7290c3bd8a4095a3290c0d18a40959f290c1978a40959b290c33b85609597290c1d585609593179c0394ac78ace290a562c5e711c92b0e2f3842906412b063158a40957f0d845204abd8086290255dc8ab14812ae62e78a40956f0b5c5204ab5948200b412e496b92d62902559c87114812ac63748a40955f1ecc5204aad948618245204aab94860c345204aa98e9a2902553ca410906290a552ca411046290a551ca410a9a290a550ca410d26290a54fca43078e290254eca410172290a54dca4110fa290a54cca410b56290a54bca410552290a54aca41116e290a549ca4104620972548ca410d060972547ca410492290a546c3d314812a2e0608a409513221c5204a878b722902542c2bb14812a0e37e8a409503167423a84b30cd6084c3c981310e7e1f041dc806c94ff1b8c1324a7d94861c6c1a3875d0b12004c534c31b08b528de51b84c50531299e18389b1135e26ac53386811112135c4888a570b9a29a421a4a7994aa11f443a80ad09ae229c51e4a7b8f5a16dc2448a7109ba0f0453d8a37140a29bc16383d105320c4426283f3046e045453c4a7b85160d4414c4a7988aa0712538c787140a29c253bc22d0cfe27cc4fb878c94eb08240e24a738f0e29c63f981c494df28cc4678991131e088c0b085f1147129b64a38a6d1286299c1264a6d938a2222535ca310f06230c4a4894700b20dd43e8843511121ae41af8a698fd60e2a533c3070d02135c45389c70402297a532c6bd0dbd298e28a84dd07820d4414c4a619042152c1284a5f907e297c48389090fa210d403d83ee94bf28c43c180df0d7201ec3e8890d0869297652a8a5d08fa21d426b80ad1489297652a847d015a25041264a5b8b4629560e58a598e3a080441f8a5714b224244868a5494b32964136865b0e3a0b54100888900f626b421a4a5981be0fbc3c18a31120e1f444d389a9086a22242b882d50cb5295e485890f14ab230c51887d114a71ae43c14a5185160d441e04a4f946e071c053873f0f2619ac45f88850912293c1b9852107fa17ec33e810904ca28140e28299098a08dc501811506b2115435f4a4f946e0f441888a49022a08dc2628298949b1eb42db8489148e13741e083510531291e3c385150fe61afc5234a4b871610d2524c14507e615e422a8a4786b228040e24a45947a271c4538435040201ea521c83d147d29062b78a3f8cda0e8251ec9c5049a24fc4444a3b876a263433c4a39876a286433c4a3790c628d64048a33919e0bca518c5e709e128be0b1849a945b14c424d4a2b8762126a514c4cb0935289e0de849a944b0d5424d4a238066126a510c8970935287e0f8849a943b126c12f818a9437126c3b6818a9433126c192818a942f18ec2b04a1580a61582509c4cf0d49284644e86a4941f0b243524a0d8e221a92505c6ab0d49282606986a4940f186c3524a058d4a093c1f04a038d4a222c1f04a018d4a1c041f049ff8936069c06749fd89360cd406749fb8936006406749f9893623b406749f78d4a1aa419049f58d4a0f9c19049f38d4a034419049f18d4a1dbc19049ef90ae15824f6c3530ac127ae2b0803104b927a62b0889504b9279e2b082bd04b927962b0870904b9278e2b081ef04b927862b0864904b9277e2b0806704b9277622980ce93b7050c06749d98a26033a4ebc207019d27561ca80ce93a7020406749d1908a033a4e7c577019d273606788830ed1272e06782b70ed1272606784310ed1271e06787cd0ed1271606784e90ed1270e06786ad0641270606783e9064126fe06780d5064126f60678777064126ee190847b019d26e6190816d019d26de190853f019d26d6306832093670c3c19049b186421f0c00049af8642075400049ad86420dac00049ab8642013c00049a98642176c00049a786420b8c00049a58386062a4d1c89b031526862e1818a933f0b140c5499d80d6062a4cdc263031526661f2818a932f062c47f849a932b062c310849a93270c640c549918316094c24d498f8316224424d498d83161c1424d498b873609724c4c08d04b9261e427825c930b161c12e498384f609724c0c6c904b925fe24683e092fb15541f0497b84960f824bcc69707c125de1f084ef0d4925d60f083e092e7062c08c876892e3062c3df876892df062c270876892db062c0e8876892d7238c12e4969829a09724b3c84d04b925962c0825c92c70974034856092c3159412e495f84ba09842b0495d84ba127c2b0495b84ba23ec2b0495984ba03242b049578c661da24aac36d0ed1254e45d876892a317743b4494f85ca1da24a6c7690116033a4a5c5850ed125263b486c7019d251e3b480ed019d25163b48341019d250e3b488d7019d25063b482fb019d24fe3b48739019d24f63b48433000124ee3b48121000124e63b487cf000124de3b484ed000124d612e82cd0ac124ce09a825c92631f8412e492f8a0e0972496c1f904b924ae32b825c92530e1c12e4927800201d43b44925800215ac3b44923800209a43b44921908e000248fc57b0001247600f8000923717cc000491985ea000248bc7330001245600087a10641244e00084c70641244600087070641243e00087d70641243600084fd0641242e000837d0641242600080650641241e00088370641) (ReplayFast.packedGroup 6 0x282c345862d0cc61e1c073848906b216dc1b985210ffa0ff409885fb045601b441c88c9178e2fcc0e04a0b8dbe154436f89ff13fa27ec053873f0f26190c07b83a70ce20ab443f8357039a00445c28a4d06e614843fe83fd026217ec5e3822b141601b433d8a06982f0b1c60b8bad0dbe30340fa8baf006e309c5f486df0c86029c39f879318360d642bc831107a20dcc3fe8131185228cc1458351053130a61da8aeb16de1fd457b8c18984f0f0426e87ac984b1ad43d88a3e98471ec460a8c21947e1b9435a4c1f881a28e61d6852d0e6228e260ecb5d06ad306e321829906a20a2c51983b515d62dbc3fa8af5183304443d282410b2d305e053873f0f2619ac45f8885148e12225f9c02317e530564b589431232246c48b890903ae1394215828d044a1f2402287ef18272c4c31c4baf97d62fa4053873f0f2619ac45f8885003a184c1e8857906e60d6429087fd07fa04c42fd822b00da017c41c8bae98232efc5ff4ad38c862bac5b787f509b221fc1a684c9081e1e945698c0f936e2b12606cbed17d62fa412381dd014e1cfc365852106e60f44188801d0af200dc6068358981725ac48d89171522258460587db1626202c1b18510981b054c053873f0d96162c22e85fb026208ac0368839111e2eba605c96b1286246c48b8a91121225841bf87db051a202c3e483630c721442604cb3b0531301e34586de97832f0414c4c0588ba0ff2601c6d90d6a1ec451f4baf959a290c39e8bae980317ec5e84bff96fa296452b869897fb09044404bfb8c5a198a5fcc3c109b92dd65ba882e97ef2bac3d24bf58dae136252bcacb14ad2eb651b854717592fce43f82b111792fc619e8278963b2c7407e4bef910a22fa5f6c8ef17d709c45f4c145176b2ed451b823697cf0ac40ec4be58a4204241fe8be38bf619f25f0c3bd060e0a1c5e2cbc50a492f7e00e803697ab029c39f87930cd622fc44283110c260f4401b83730a421ff41fe81310bf62f525eec5fb06e62f6e29083fc97b3011c5ca85b097af1cfc24487930b6e19ac1b988bf0a421ff437d83fd02621d542fd803717ab08ac1b4806c97a729cc3aa803697a308ac0364bcf86a228d40514bcd904a1bb25e5cacb15be09625e4c4850bc12f1e44c8a410b812f1602e8771024e1abc24983d497870f54093805c9783286c1da8a518f5a28cc52884dc977f14ac5c049c3938627dc4fe819095a72b4c56b89ec977b039c4134bbb94d207925dcc66f018e13d44634bb78d7e12225dac1150f592ece0a38bb1867a0c4a5d7c071117a2e665cc8650975b13743d64bab940609940bd84d10caa2e025d4cba3094a1dc25d3c0e706b12e9659583f09747156452dc88d03ce17ac1d28a5a9743230c3e84b9f87722e763c9873e973712140c64b5b96ca2d6a5ccc6d705612d6e3d88a3f0d6a2c2c4f781b90f4623c45628b5a972f2d4430a4b9586361eea5c9c42102212e465658186971f28140e24b8d842a2e2e3b881990d5e1d7a5c0cb81120e1f441f78a5d080a19bc46384f5018e20bc06b8770971326541c04b878b6e12243c386630c5a21e4474840d170e19e459a8b3b0a5a14541da83f314360c441e882c692bb1e144ae826e970f286450e83b5058e28cc1e8828b06220d441f983c109ba14524dccacd14060c4c30a82ad10fe1bdc2648ac3136e26e44f64b85808e1b7a4dac499136a09625c1c96b151221ec0eb4b8194621e0c06f8a5d080a19bc46384f5018e20bc06b877096ff2d0c4444b7d90ea11f42028b7b8cde1dc446380d709ea20bc0634b79934e10d25bbc4d70d0209325bac0d70ee12d2e5a5890496e72b2c56f816704b12dc65b287ba96df2cac3fa8551115d295e5728764949724445258a5696c32c2c0898b6096db14ac3b24b6b8f6228fa5b4c9ab135e297a5b3c407090a056a5b2c31b12092d8e5708b6182aa1d5a5afcaeb071a19742a98457006d2d7619e83a696b71d5c23589ec96b3134c51f4b57904a0ca25aac48509452d4e35a8a3e96a31b5c0e04b4f819a070436b8496969b16c45a5c31b00252d26196842100152d1e4828a67863623c251eca67147929e601c865506b609944d589af14be05ec1008a79080a19bc46384f5018e20bc06b8770968b21d426b4b43914e080252dc17b0f3205bc52d4b41876a0a645198b3f85160d4259ecb350cf12cee111828b06a20f0426e87ac9673103429683b4966f071c053873f0f2619ac45f88850912145453883f306220f441b9852107fa17ec33e810904c92cd646785f0946728cc0b04a35946a027252ac0ad14a929663db8a589667179c4004a3f842e28fa598c09710b52cbe2c68280965b1b342004b2b81e21e5a594c4bb036d2c9e1a5802a964b23843004b23860a1d0a590c47902d12c7e40b853a963b08b433f4b1b877602aa58cc86f0b3d2c5e14d86e6962b10640854b1386ba00f2588c8a10b8d2c3e1678716961b112409b4b0b8fc61422584c38900f12c1e06e877e960b129c0d24b0386660052580c8eb0c0d2bfe185874a95fb20842a54afb847e1a4257cc3c5016d290e2408a4295ef05c45214af59036290a579c54514852bc61198a4295df1a245214aed8bce0e0a575ca43073e15824f7c9ef14852ba625b8a4295cf06cc5214ae5868e290a571c02714852b8646e8a4295bf17f45214add8e82290a56dc4771485)) (q (ReplayFast.packedGroup 6 0xc444a186cb0a420dcc1e889c9058d310e28a83f30622250c11585fb07fa14841b983d113920b1a620c0bf17da0c4416383f31782145261fcb2d0ce930f629086cb03e9308e51a8c2305312fe65fc87ac987722d440e846097b3121c5ec4c398ee21abc2494c3781460ed45198592986b016c1a788c4986728cc1454c31965612c40234c2f9466052c1da4bd98f5219ec5ec8050985b28cc1da8aeb15ee30b426c887f081e052c3d24c2d844e011a60ccaeb0fea30645b74c038a36138c22180a301b6203c46f4c2b88d2088c14580a7128630ac4c6864f11b60ff429083730b6e12243c3866318060b1c1e88c0b062130ae23480a71286305c1b9852107fa236c3274c03943a19e414c87ad0e6218b41d68c029853103433c873107592ed6234822305160d4414c4c0b87e6302c28a4c17981214541f983110b6e0f4424482c70f0e305c3314ba3894a2e8a52dc18114b52fae5f5801c946f28dc2a34a49976a29225f6cbed048d2fa65f48578984f2ed422a4baf85b22dc65b8825896fb071c2828be11216296420f8b7d0caa134413289b116fe2da251cc4691471307643c88e9053130561328bf589a219525ffc31b099927f63938b9f8842000a5e8c5fb084e2f42606cb250bfe268c0da4c1b874e0cf41bb4c0b8532308e3d68bdf86a22fe2610c3cd173620ca60bca1b076a0a643d6852d0c5a300e20688e910f12f961b98be4922f18b43d6491983621e5425a86f1054a169c57d8919122e2a446018c1718422f7c3d88a3f18461ad4590887b0d1e1b9460589631312261460d8489181a2eb436f8be9038e14144a1890b17820b1c5cf8af9120e13440bd8be90caa250c5e082c717022efc5be89fd17fe26ac52c831d0c4a1a64156887f11ee103c5fa857906b21eb426e83c1140230525cfc265135626c45018b69111205ec1ac820117c22e042bc88a70caa184c20f8039006e1a6437a8bf5173e01b2606c51507e60c444a186f1054a169c57c890714e205ec1328ba9139213441c282c70caa2e141e889fd16fa22fc1b987fd14b2221409886990c26074c01b4a0b8e7e0ee25fac3110c260f4401b837303a61ff40984c1585320d441458a33076a2bac5038af502961e9260dc9430de2169c0bd8ba913920e141638bd797de2e1259dca7116760a625c2c1c70a0a2f844858b8509a20d6c32a8a8117ad2e1613289ab13622da45c08889040219544538039083e2a0434c4bd796fa296434c4bdf98461a3c5f68be917d61ec451f86b50dca029c39f879318422a4448b8919096a06c46018c1712861e542d38c2318162c8443d8963131226145ef8bd71782291a5efc2c717aa091c1f9857903ba14541ac8bad159a1b7c3d6829909ba0f041a8828b14660ed457a8bdf0bf608ac036873d170a306c1b481f5182a04c25c2c037003a0f441b985210ffa1b2c09881f51072154402f8071170a2fd43284c1588ba1b2a5efcbed17d6091c0ee815307fa162c29081f506e6306c5ef83d097af2f5c0534c219522245c48c84b50362300c4b58c210d1e075c272842b051a089437f850112c226244ba4bf3817a30960928322984706c43ca8c229843245c0d88c21131230945c184e5051a1bfc4ba4c2597d230844c2898912c630945488917123212d40d88c03182e250c3ca85a715f62be45f986e5182a2c845058265135627c44f989f513ee280c0bd83590f5a0a644e48b810af20b1c53d865506e600e42ce847517ce29c45d684dd0dbe0f041a8828b14660ed4606879301de1cfc0fa83b90aa201b4258805f183a0dba5f9c6b50f6228fa60ec40716ba1be2606caeb0cd61ff445f8131110a2f1c57b8613099a00dc1e587f5051e1e925f3c59d08ea12cc04885e3057212243aa8885006e22fc33582130f2603bc098873f03ea2f1c1dc8be694172fac4a186f1054a169c57c890709a219544e482c702f62e045df8b7d13fa296434c8ae514ae000c1208727088a023c4298ac70f7a04c401b87fd003a0f441b949fd8f261cfc5d48b81177e2df41c28a5906b61a6452b859d07720c7423a806d055a03bc35b81f5020611141f649c39632270a610cc210dca1ad43d88a3e984312d4601879518153096053873f0f2619ac45f86fb104e2a4448b8919096a06c46018c17128630945018299184226243d6835901ce198c316887911d210344fe8b8309f611a459d852d14e20ed42448a1b141527f65f48a91122e246425a81b11806305c6128c21014e1cfc3c9866b117e280c4c483590af226144b189f713ea27cc4f889430f2a169c57d8af90f6228fc35a86e5182a2c844fe8a71175a2f0436f82c714f63034442837303ea184c3fe8551006e04c43218bc7183a101a526c31b0b61282e44282c693fb27dc4f989f1014e1cfc3c9866b117e1bec24487550b6e00dc1b985210ffa0ff436581310bf607d45e3822b17cf0704036887f11922f9a610c4b50f2a1ec46108c0a982f25ac4c5854912c2075c280865f08553096601896b036212d448b8a91184a2e0c272842b051a089437f850112c226244ba4c259806250c0d88795096a169c57d8af9184a1b9460589631312261460a8b21182e029c39f87930cd622fc37d882713fa286c5e083b505321eb4519828b06a2282c053873f0d9614845268372941707d450580a70e7e1e4c33588bf0df6291c3aa4a0b806e) (q (ReplayFast.packedGroup 6 0x193a622cb1f128631040ee80a70a2a0fcc1888c45130230b42fd83fd0a420dcc2db8a47091130b6115806d0f8e193c46d83fd0a4211741b984eb0b6e305c1e88613166a0b1c01b8a1d054e19e409884711859311628a83f30622250c053873f0f26311462081dd02a609f41a2864e988b08ac0368c450f8e07d402f864f0dbe236c1fe852106e616dc1e88613058e1eb401b8a1b143a0a9c1da8c030531310e053873f0f26250c6218bc1058e308c5ea894317820b1c4b1822b0bf60ff4290837307a20c4460c898114912f560368bd513022ac452787ac956319ac45f8885163e250c52483110c260f441b9863d0ffa2ac42828b2b163e250c37a8459084e0da434c8443014604c452c8abb10ea11f42028acb15be19bc46384f5018e25d42dd83af0326264c2d2853312ba17b44f78b0b164e2abc12c8b8d120a0f2c478848b02ae1d5a558c037054e04c428d84e30886028c3c788df01b62ac25eac9631832236c3274c439286029c39f87930cd622fc28a83f30622310c0368c4503ea2f5415389c9058e22141e8848906e61ff4098812f15be30845394bd9951224bc4b584fb03ae1d9c4b180a7128627241638bed03ba054c13e864f11b60d141fe858b0456148422e81f500da0dcc1e8831117d60fcc5f48515175a2f6402f847311921b7c01b8981054e0d640988acd148620e43d68299170e11c44ae8b2700e22e641b74bd987e614545d68c271492258c4c081c517b21b7a62ac469182e0dcc29083fd11b6193a615c92f152225ac25a891909a628fc35a86d912c210ec6154c4f93920b1c6278c55125e2a244b58987133a075c272828d0dfe25d262ac9610a0210ec1128c4d0856075c59080b5047a05ec5d48b7d070a1a6453c8ae518aa134413289f113e627dc5388be709122f5a62ac655182224144f783cb11e2055462a4c4f989e250c4e482c7185e260462984d104ca280c1ac8c5b0cd622fc4428489140a1afc61381c498a705ec5d4838514f2167423a8b7d0d322b944a189c9058e241c32a8bbf1702304418e8905055a0f2c35b88f118a6302c18883d106e6148462e8655177e304418e82ad13922e045d487ad16fa1a645728905079623c462986b7070a29e4483891700da0ee439f87930cd622fc62f80a118b1317e4a182c7110a122453984dd07820d4414c4c5d83ea03bc365866b0e7e22fc1dc806d18ba0a5c62c4c5d92862724163888509121eb453984dd07820d4414c4c4f925e25ac548896106fe192c21d828d10ca1bfc00488431286264c0bd84691812250c4e482c717522df41c2869914f22b2c572859d189e2cac5d280e3164e2cc4238873704b224141e588f118ba14541f98613006e27bc40e855298bb221445f866b0f260c0c3274c5b8f262bb65d4838514f21674181864e98b311141f64c5793de315248bcb7d0d32241c081844507d9314e1458a3318a530be0bd89631392241c5d48b7d070a1a6453c8acb15ca30bc1b98521122e0ee40368c5716e2316450287a902ce201c132825909a20c7432a82ad17021adc5764c59975a2ea41c28a790b3a250c4e482c70c9e0c0c3c9866b117e2214539848898af2ea41c28a790b3a07d436583030c9d314e1da8aeb161605546294c559616314e26d875698a327c44f98634922f272461783730a420ff446d864e95db11141f64c2f92860b1c1e88a7b062209941f984d10a2a309c32a8bad18221b7c48283cb0f7607141e782270f5a0d945318c2f05152dc65b886de989f250c4e482c717520e1453c859d16fa1a645728469181225d44bb8c4f08d2305c1b985210d960c0c3274c4f83ea313c1dc806d15da1b7c48b88bf0cd61e4c181864e95db2b2c02f84b10c9e0964181862506461e4c43f88250cd6171405e88bf110a12245388a730f523084028812f15d9313e2348c1706e614841fe88db0c9d2dc602f8b70989b2ed41e084dd0f59312e58d8900922f11a45da86fb104e06a4041868b122e286c1da82990f5a14b4024840d1895245e163888509121e1c48b8662989723a40574c49814e312413e83450c9d3126115806d00be193c0fa858b11b530b628d8c2d11bd2ac64ba89930b7613e40c94979890a0652618c52106e60f445248310941f162c36585fb1797148433e8373021229ec1324c2d81b6110a60cc94317820b1c1fe852106e60f4418883f3184e31040ee81530b1607d422e8bad16421b7c2a88c19054e04c40e287ad14c630b41454c19928631040ee81530b1607d42a88bc1058e0ff4290837307a20c441f98c2717d600dc0e287ad14c60a2c51983b515d630645b787f515a207343dd8111055a0f2c12083a7120a002c585855308062f2c507879a98432b2c3d4880702ce308431a4b71959615442588b71008d300e519828b06a219ac45f86fb104e06a40418049164a2c7c057868b11d218b420685930cc614b43c38b35091219e42db83730c7a1ff46018130988f29c42444bd58a2a0fcc4b180a70e7e1e4c33588bf12862724163888517aa1224309803715be311c565855109622dc46184c47988e2b7c56584270f0e1fcc3318b1f148e2b044bc81c5090e1ea4403816705321eb4419862d063a241434582ad07960d441d3841511e20a2c51a879b020e28cc05180f308062cb41da82ed15d62ac42a94c478dbe26045234be597ca0992622c51507e6) (ReplayFast.packedGroup 6 0x2dc65b88a150f5a0ed46198a6296e72dcc0e24a99962e27bc40e8a9914ae0cec62788f106520f2c412845b0fa6214c4ec8c34953320744f7890500060f2c12088f10e4e313c4eb885292b729c45c24c4382ce29ca5c1cb83189a2f64053851507e60c441e883730a420ff446d8c4312ca1ad43d88a3e988724645df864e970b27144e3815518ae0c4c47882ad07961bdc4828ac30a56295a5c1cbed03ba054c13e8bd9014e246415285a715f22bf44978a8912d6191c27d81d717060a9c2698a3f0d6a25943ff8b170bde21845c28bad18221b7c290845d06e604c41e8831107e6309c621806d04560d143274c4395961f0425882590646209405e80510c9e236c0e2858b0f5207d25c2c0a70a2a0fcc18883d106e614841fe88db0c9d31065ec80a70e7e1e4c33588bf1286122444289c9058d261e43285d107212b165b281e497831eb426e8bc107812eae33e8108978328745e04c1197b20ff405388db09f624bc5c1864e960b2b1c3e0858897832f044c6867905322cd45b1c35104460a2a516ca2d143d2df655f8900977f2bf4497880517061ffc3e2850311812f661528af90de22f64581838d177e1344132817b16fa1a645b18039012619744a988551286272416385a712362bf4497896b152229d435a87b1147d29d6502859d08ea12cc04885e30572209c53a87ad0c5a2b2c56f88f10796241412c8b270eca16c430a887f09920d344f789f313e226bc2978b0515be2b2c47883cb120a1d9429787ad04b22c9c4d7861510fe13241a689ef140a280c21d83df03121d9c6088bab14e20a645d684dd07820d4451a8ac5130e0d6435f8c2703892b164b08291174a1b7c0d780a3156e1d641ac86bf184e0712608c76707be10ec3d689ef15be2b2c4d7861511e221fc1e5834d0992241412c8765164e14bc5d58a7105322eb426e83c106a20a2c51983b5182227bc5658963158a27b2608c96105222e9436f8a15158a27b2582cbb507821a2c26e8a7109121d545d58885006e174445f88650cd6210c3c980ef0e7e0c0c1dc806d09621bd436f81d91192193c0fa89850c6e0fc25b1c9ef16c52eae2ce8489110a22fc33587930606193c562839112c627b25dfc65502f62df45df869914ae2b7c4f78905079623c40aa875697b32f644b286b50f6228fa53aca7503512f660bd890717b214ac3e883ef14ba101433788c709ea031c5df865509a209945d58221160a3044620833b128627241638ba9070a29e42ce8475096602442f182b90f5a24644f989f1054a1bc45be869915ca071c28285a715f22bf44978a8912d61dc4357875f03322e1453d83730a420ff42ce8ae51596250c1638afd0c8e1ffc62b80f9013623c41e5890504b2193c18188db0f260ee4335806d117e12c444286df188612225c2cbb507822e1426e8a7109121d5444288bf0cd61e4c39f83b900da256c0eb87c510ca23043ff8c57162e2184478803707961bd42d881d892b72ea41c28a790b3a250c4e482c70912221445f866b0f260c0c2a4864e970b167423a84b30122178c15c882717ce11a41118593081a2ed429687ad0b4e2d9c51c84890eaa0ed44428aeb117e19ac3c9873f06060ee40368b8501f2193a5c2c91918820a0c08e8ae515960a9448d8af915fa24bc54887ff170a1794460863f11e20a34432880b079612bc2258617040624140d5825912b62c9c2588791174a1b7c051868b155e21dc31687e50cc62a64073875906b1311620683ad0a5a1cc451d4be78f5a28145f381a898872eb45384bd9854a05ec3788b7d0d322b9457c8acb0eca24141e588f115ca055462b4b85962a2bf4497894312121ffc2f288c1051a21943e483090f8a313c01b8b830d661a1c58981da95db1ef437a8852982330440bd8c4115da12ac19d8789177e1954268826513e227cc4fa89f716ce2e12576c155054a05ec3788b7d0d322b9457c8acb0eca24141e588f118ad2d9e2348b3a970b2ea41c28a790b3a11d43788b7d0d322b944a189c9058e24642d38af915fa24bc544896b0912221445f866b01de07d45c281d70f8a219446087ff18ae2c5c5b38194970b2ea41c28a79128627241638489110a22fc335879316422e145764c418d6a1ec451f4be7853223a40e2887912eb18b41044b8590f62e12608c7b1147e1ad448c8afd125e191c3ff84fb054a05ec3788b7d0d322b9456585a715f2304432a84d104ca05544ba84ab0eca24141e588f118ad25d64e4815514f60dcc4fa89f313e22a24497896b03ae2c5c5be869915ca2ea41c28a7912ea1e245f38c5692eb2df434c8ae515961d9448283cb11e2315a615c66b01dd2f9e290859d08ea0c4c47882ad07960e9c2d8840703ea03bc36587fd0e7e0c0c1dc806d03b21f04098868f0c9d2e163478b8517cd304657c82a50de205ec6088905079623c45be869915ca30aa4cec28d0012264a62ac787091130ae0aa8c5696a7134c5a94c4f961620743ab49199232134c51f86b50db211bc37281b10f2a12d457d86f1054a169c48d8af9125e2a244b589431522313c48c84d3147e1ad423786e503621e5457d86f1054a169c57c892f151225ac6158c55130e26740eb84e5051a1bfc4ba4c5582f6029c4a18c55128631040ee8153014e24bc544896b09f620d43b3831f03ae2f646218c45175a2f041638c490dbe260461883fd11b6)))) (q (q (ReplayFast.packedGroup 6 0x14140e380a70e7e1e4c33588bf110a0b1c537ca6f167e0a62627c6fb117e19ac3c987710e7e1abc0538ba9838e14125b9c9ab170205ea51dc06115421cb2519ca1d1436088c5198b3514752e8e5d18770988710841964b378ce62e92626c71b14ad2d7e02b87530a2d2e3e1ed8ad110612ebe5658765169629825d8cbb1074d24be5448b4d14c12486580892105292b1635a8b6a988327246208ac50126254c5ec85a7123624bc4a182c717da07740a9827d175e2b1457c891b0b4e0a945ec8b03071a254c0498c41171e029c5af8c4d07be250c163892f166e236c1fe852106e60f4418883f3184e310c1e5890516e52d7e39f87930cd622fc4a182c7110a2d7c2444baf80da08ac2fd834507fa14841b983d106220fcc28a8c4d07be2cda5e5c2230b25310e4ca88f102522f8450f4b5f98862d7a5c7c0a70e7e1e4c33588bf12860b1c4428beb0c260f441b9852107fa17ec115806d132a0fcc6138acb171e23c40948be1143d2f960b3872f10652e3e1e5890504b2059c0e24b378c9e262c1c84be193de154c0918756988327244a18bd9014e1cfc3c9866b117e0b1c4428c410f5a2b1448d85a712a619745f681dd02a609f40128be100da2cdc26e83c1171e31341ef8be5006e2eb45e58093054a2be4497864f0722258c4c286df111e2eba51fc1c5184e1afa544c9f113e607625f0c22b102a17ec08483fd04ca148453d837298832b1432e8943058e2f642d38c4100da08ac2fd83fd0a420dcc1e88beb006e141457c82a50de205ec3b88be117b2169c620806d045617ec1fe852106e629ec57c82a517092f865f086989883250c5ec80a70e7e1e4c33588bf058e22144978af91236169c1528ac50126310462683df175a254c1c68b0313de2a245f5861307a22fa41b9852107fa236c327839112c626144c486df18160d641458acd0e7a28cc1da814b15ea154c30a800b10fe090438c8651081e044403887a505b220e444787e695132be415286f102f62b143b885050cba00dc5448ac50cba00dc3d88a3f17b22be448d85a7054a1bc442a8093188231343b3843b175a254c5818afd17512a265f0869894f30ab447b8a0693bb27743954ba98dea27bc5658943058e2ea41c28a79125e25ac54886b515120f2c05d845b120a214c12c8765137e2c9c258833b0a5614bc36f8c4f0c2a29d443f8ac3099226dc4f6896312c20a441f84a8991e205545694c41814e1cfc3c9866b117e250c1638885091214541f983110c260f441b9852107fa17ec115806d18862d7a516c9ef07321ca40bc4b5f9596197401b838d160627bc12c831d120a0ab41e584ff11e22d7c5698a2d0aa52b1656289650d6a1ec451f4ac593922b1448c817b0de2310434c8bd9014e0a942d38af915fa24bc544896b12860b1c5f681dd02a609f45df8bad189a1dc432384fb0ffe075c05a854914c62a24497896b09f6075c05a8b7094c701b43278bcb0a0a2f845318036977f2b145ec80a71232246c57e892f151225ac4a189090a2a0fcc18883d106e614841fe88db0c9e15244c581d709ca1f14215828d10ca08943e488c1008a1ffc33080f918252b164e48ac4948b056442f4ac592321bc4620869915fa24bc544896b158a313432384fb0ffe075c522892f12322b146268afd0c8e1ffc5df85ef10c23042522cbd9014e250c1638771175a05ec15285a715f22dc40368a63006e283c5224b7192860b1c5f681dd02a609f4012822b102a17ec1fe852106e60f4453d8beb04ca00dc0848a458a0a2f865658b0b13de2964484890717c21abc20f849307aa049c02e8525050e0c1c3408a450dde05541f787570fa223c42958b650ec930465d686df12862f6405382c7189a2fb40ee815304fa0a942d38af9182214841b983d106220fcc32788db068a162c11581f516e201b2562c2a512860b1c57c8acb17b2029c39f87930cd622fc44284890b4e14541f9831107a20dcc29083fd0bf608ac0368c4304b224141e588f1063a0ab435b86f70f0e1fcc5388b0b13de241c0e28807138a271c0aa8ac30eae0a5c1d189cf07d92b4e58589ef0eae0d3c2454a0f8f6228fc35a89651642250c39f8c4d08762eb41638bed03ba054c13e8afd125e25ac54887ad141e2f2c26e864f0782006c0ae80f9171e258436f81f5142a25645694bdd86361d8a5e5c8db068a2f2c1fe4a638e7e1e4c33588bf110a2fac30983d107e60dcc29083fd0d96298a53fc2c717da07740a9827d004a14e43d78a7f0cfa29ec5ee4baf95961b7c25887f5175d294650c83b514a20a625cacb950ec52e3e1da8a3305160d4414c4be597d6184c1e88be507e6309c5c74c3b82aa315a54ccb0b13de117c0438245091622bc5c1cb93001530ce108895b94d223c2620c9c918822f6415285a715f2256c6268c3318822a244978af9054a1bc448c8bd912860b1c5c1895b175a2fb40ee81531596029c39f8afd12d6191c27d81d716422a6439f879312860b1c37a87c1006e2fac1e883730a421ff41fe813111b61a3c3274a998f6228fc35a89650ffe2c5c54c858b0d96236c290864f06e605741e886df17d612c401b8259158a30ea54cc7b1147e1ad4590873f0f2619ac45f8943058e221454c803717d6184c1e883f306e614841fe8a62986701b411585fb07fa14841b98a7b1709298e46d864f0a92057407c86df03ea) (q (ReplayFast.packedGroup 6 0x14941438a63136e258c4c287a50c9e1e0451e8302936f2e8c50c8b3b166a19e45b5858f0d6a259c2d98c83140a29cc5d68b2b139229ec1b98521174a28e433986cb0606193a51ec1310ffa1e4a641c105147d277631b89670da62cac3b38a05130a2e9407181c5020a2cc451f8489140604141ac8869164e26143698b2b0ece1a8c1ef89c9169e0b1c4b7896d12e620640b2813e969f31bc53f8b2502f61eb44fb89f10572221441388bf01ce2cfc10987f309262eb426e83d50782049c616805d014614945778ae7050e298c09887810c622d3c5e34b7194e2272453d83730a4205ec4d580ef0d9619ac39f88bf014e22140e38771058e14143578b7114d9298e5d18bf50dbe2dac35a8a19139226ac53682c71496135c53187ad13ba2f9c1ef8c8317ea28f418383bd021e0d7c4e489ab14da0b1c5b586b50dbe27745f383df12ce2bf44db8a4b09ae298c53d83730a4227cc4fa8371174e2e8c5fa89dd0dbe27244d58a6d058e29ec1b9852107fa29945fa86df16d61ad451e8307077a043c1af89c9135629b416389dd17ce0f7c52584d714c62bf44db842314f60dcc29089f313ea24cc3478c8100da0ee439f87930d9619ac45f8885091231fc58b879d03ea043436883a7067a187457c855698ff1b7c4c2839111ea28fa532c64f0606236c3c983b90cd601b445f8105110a28fc2444ba7974e193c49989850d1e0fc45328c81162e1e74598873700da0ee439f86cb181207d4194810d024a200c3684c838cf22cd4111828b17be122444288bf0cd61e4c39f83030772193c03689330d1e32025d3cba317ea1b7c35a89c9135629b41638be7031229ec1b9852107fa280c18188db0f260ee4335806d117e22142448a3f15262b043ad89810eb130262118aeb02aa20a251cc6df08462bac4f989f507e2299458b86d316621cdc0fa810d02aa1b445d8882896cf1b1463c4be798de2e8c5fa8967132a0ae44138be7081a2814501846916ce28e4604848906e2221445f866b0f261cfc18183b90c9e01b44c28673038a2e943f98105174d27766378a7117462dac35a86df12ce2bf451e8307077a043c1af89b70846265457589c9135629b416382b9104e2f9c20689f313e22c4406589dd1746292c18383bd083e108c57e8a3d021e0d7c4db8c830d3228644e489ab14da0b1c18f8c7f1496135c53184fb18420c7c0658b1115fa28f418383bd021e0d7c4db842315d627cc4f8884115f2155c009832d063610842d8800b03b231442138b2701462acc6308155166220a263fc64f06061e4c33588bf110a122459d8b350cf22be40658b1115fa27cc4f8855700260c6c2d881d918a2109c5938c7e93bb2d9c51c848906e2221445f866b0f2603bc181864f13ba2c9c2e58557169a18d24eec6df130a27cc4fa83f114ca1e7459887370a6607d4051810d084e1b44642800b09e627744144c858842149a641c0cb16222bf44f989f105a61bd42ab8b4d03b132064c2882b0ce60e4263fc0a315662aec13a8c61133e0bb263ecb010aae004c196831b0842116c279885313b21caa610c9331841316e5638c5a98f7292c26b8a63050e05ea63cca05187d31de57e839304e6155a63acbe7104e1bec45f866b0f261cfc05381c70a0a1abc3b84c7391e227bc16f811318bd2db65658b0703fe2db2533ca670ec52de61a2822a9743110c3c9863d0cd5241e2b8826d07de241c48689091741241e5bc8906948b1a6c3818379148924560128a3384fa302e0a98bed83ba2fb405f831118160a2c51983f3122a1452638c31107a131be2f18c6d812229fe2598a7188ea2e8e2ce8bf597ea0e145d14a31826628c45388bd714fd24565eb82c694632f045384bf5807219541ad8bf497032e0432a84d11362099252ec17b135229725c0c17b13522e025facb7304c926be4d78bf5146126be4d78264968705ec4d38a5d920e101452e4a3182f6269c5c04a5394a628c261acc6b186a135a635cc6b168624544848c6898d72444633888898d3230c52f4c6798ce31a406787f9064131a663487690e76033a634c00110220c82633cc6718d2000429a832098d31da417f80ce98cf033c0a7832098cb2cbc12b4a4b96d208044d889af0b9a229c3f58a4b1111318e4d5890714ba10140bd4c61957609d42314c59964e214262fcb0b0aa5245e4fa89f318bb2c5425f4c5b963627dc4f8811b15e61c32629cafd00261eec2ab8273008d30be2b4831697af26444c78a0e94ab29541264a3f9406281451f835897332c041084b8786e20fc252dc0d714b5290e5978aa7153e232a610c96b15161a3c0eb4b8d979a067a527c669159e214a558c9830bf21eac2544a4992e625b44c2848f08a13066453850c97ab2194325896098471ef4389839c98071bec45f4a478cd61e4a616ca3506a20a625e7cbcf05312e76053866b173930c658a89f313ea0a22624c98f132228e2626cb07189930d64a08a6301ea19bc46384f5018e20bc06b877094e314541f98311017e07740a9827d004a14e43d786e30cfa09942fd8a7107fa122429085b706e5241e06f83ef0f061f444838a30941f3024608ca5116792dc6143849317872f0c2924a63860e1a041264bdf85322f7c5384bbf93060cfc07149b7938e163c1d185bd027a297a53ac9ef16161d5a59fcc2713921afc07384890fe613741e087710d5e) (ReplayFast.packedGroup 6 0x1f442e68b7c95932a3c36b86531591358649a86d7069a303a518c771033228c42b4861e94b71dc452d8198985f1dc45188c2e948b29140bd4d5f82f60a1c1834d5d82f6101423e4d5b849a1a642a0841e94b3093434c868114b12eae1268541021d2d8e5b1829897d30d6401b86bf0ea931c61ac82c717d231c25dbcbb706b12ef65de835898db0b1c2218c6d110a01525f5c2c7006e2fac1e84bed858e0fcc6384bef97de0b1a637cc6f05720b1a538c13103ea29c43fe80ee94ff29fc1098130980b04c45f68c049817302c2c581f4985707d46158a70946709943278a33068a2eaa48ac26500da245440a810897c709945f1810897972f2c0514d598c7a110a5bcc64f00da28cc5bc4d578c9e01b45fa88db0771355632788db014d2e8e5d183030c9d282e0368a0b17e925d63d68975038928de3d686df146e13725fdcbfb0f59354e3f981c4984f309c0e24d51806e0fcc3094d4f806e1e1c3aa4d4d8cbe0e3a6a5c4f903d5352627c88b29a8f13e42ad4d4589f201ba6a1c4f90ef131d609280eb18e9287e092870b143d350609289029a7f10842cd8106940f10840ce8a0693db108407d89ec9587108434a8ac29a7b10840724d3b8842147a69cc42111f934de21082dc95b30c6c03b8ad89a6b0c6c1784d338636083a698c31b0e9d34be18d822892c3030c09589609837030c1578c1a9a5b030c0ef4d2b90b21f6c4b04b8990b211045c44d29894207ec56c4d27894205d45614d25894222c2691c33d004231d2690c33d09fe287a658c33d05b632c2489c33d0d6e244a68fc33d08cd347619e816a94e716641498a7292971664106894a9a3716643e44d198b321a7a68bc5990895264e281832713252aa6281801715513456281851d1295344e28181f31711344628187c51835343e28186a69a1b140c12a4d0b8a061742684c503023d341e34c822f0541341634c83bd083d340e34c887514b1241e44485bd06be04f260cc8890b7a30644834d018dae1f6450f4cff8dae00445034cfd8dae20ec56c4cfb8dae13244f64cf98dae16bc5614cf78dae1c6267ac6d707c533ce3878b8899e31f745c44cef8c9a2e22676c627171133ae21d896099d3139460d4ce789f6306a672c7f71295338e1fc8c7499c30afc50f4cdf887a287a66ec0a5020d336e3ba8a0699b30d9c6584cd78352209a66ac73f014d334e1de810e94a7113c5294b7d8fd6294e1c58a5298672bf42d883cb0026108c2484c539656314a497cb11125d2bb65808aec98772c045208ad11876136c6194bbf96562efa558cb2b15612c165808b0496372c6c5be4cd196360012667cb1f0791333659588ae99972cac2e94cc996560d92663cb2505d52c5658a8288998b2c542034cc3962a1b42660cafd105932fe57e8556997b2bf43ae4cbb92c61f2a65ccb17030532de49a8446996b2c0c4544cb3963e0522658c94d0e412cbe5978462995f2c6c21f4cad965e1a82655cb1b0e1932a658d812c994f2c6c1614ca5964a17a2651cb250e553286580839c993f2c040474c9d964a118264dcb2511893266588836e992f2c440ec4c9596021622649cb1109cd244e48983ec99232cbc4654b09961204e2647cb2f0ab9323659780cc99172c7c2a74c89964a237a643cb010529318659281b498432c9425c4c7f964a0d22532cb1b031d2e9e59782ec936f2c541df4a639656038a604cb2b095128d659285fe947f2c940144a39962e12525accb2b0d792eb64bb8758966f2bf43ff4a73932e1b6a5efcb170ec1320e58a8542967f2c543434c49962218d2627caf90e8d30b657e817e98eb265c4694b4f93f22c843f34c5f93de317a60dc96b03ad315e5708c5698a32c446284a8996222a225f0cb0b17c1295e5838a56978f2c6c5e34b8f965e2e3a527cb01149d2b264de8ac897132ad45c44a3b965e28ea59acb1b0ed62a9c24e495d965625725b0c9ef16c12dc65708c3a98cf319c1ba49dd93de2b8462f4b3b967627742448b7103e92f9e59582d896d72c5443687df0376150a536c17b139229ec1b9852107fa1eb450289ab140629b45d18b1116d61ad45f38b3b166a12240f48b71110a07d445f89dd0cd6193c3c98302966b29fc5d18b3516d6163c35a842315fa27cc4fa83df167612245b88885117e19ac10987930606193c4c286731836280c082835918de0ae441380e7166a2cac3d68a05164e21a40e28b4f0fe631d426e8c2d078131d65958b31041612a443480a298372e9460d8b290c6e2c843c081f50262101c64083a7126a0cf430e882c94db0b1c3b8896d12e629b4143852500ba049c1ea849318ea313c357840d104e141462481c707be029c46d864f130a19cc09f817d06b22cfc0e24c1b96562c944f989f509522e945988b290c6e07d4086840718360baa59ac9670d6a2daa59dcb2b0ece286459d8b350cf2320c5ef8a73130a19cc1378371166d29ce5d18a0514e61d9c6418a1916762cd433c8bad1656272453d83730a422d6432786b50606259c1b8858f0d9628e44c08a3e966f1ad45b54bdf9906286459d8b350cf2272453d83730a420ff42d98b6b0d6a259c5ef80a711b6193c4c28b3697bf2e8c59887ad17be28d450c899516762cd433c853301462bbc39b8a0514e61dc45d68b2b15d62c944e48a7b06e605ec0e3850518121abc30a84930dae0f54207812700ba))) (q (ReplayFast.packedGroup 6 0x335c0898c1d17e22f0c6fc8647163e26c44d58c47178229ec1b98bdb1bfe376c57c8a67127e25046ee8969146e2b7c6208b7d09be380c6004a67988e30bc52288e717822fe466a8a4b0dde299c6d94e058b6e38144b7894312da2f5c6d088e713a6273c4ea84db0dde356c6a788d1010a28fc6ac8da3166229dc571866712f235c2702ccd5148e27245f74e03896237f268ec6f11a39299e26d8a671ab62b8c0428bce94cf30bc52288e714f60dcc5238b1f149627dc4f889d3139e275426d8d5b01d223440428a3d1ab22f3c53b8af30cce160c4bc8b51178e299c5118d7094cf299c6804e018aa233126ffcc47185e29144738bc114f60dcc5fc8a47163e27dc4f889d3139e275426d86ef1a0e36cc07488d1010a28f46ac8bcf14ee2b8c5798a670cce160c4bc8b511a0235c45118bc6935b11c419f878f135937f64f989f11bc232626fdc63714c537e66ea8cd7176a307c5fc8c39188e14140e38cd5148e2fbc50d8a1d18892fc66ea8cd70226307458f8a4b1b2a357c5bb8cd31392274c4e789d51bb624ac5f881131abe334c6ed8a4b16ee191c6ee896515892fc62348bb517f2311c5f78a4719aa136c3778d051a9e2a0c468808517e231b45e58b2114ee2b8c6888667118225e46ee89691ae20b7c6034ddd9256250449f89b113562cdc48c8ddc9bef152456bca831266339a56ac9f713e2002c30a89ed16a22b5456b8caa9beb287450d8df396c637c66f88b40986f30dc5e58df1931a2cf26f7c93310f6339a6f6cb3d16712fc65b98bc513922c7c4fb89f101d223444f48c6d178e29dc5f883569bd727cc4f88c99083a324a6f4c9f313e2172c3c88c989bcf26146f2c6371749378e2d384df16f937865f98d66973b14145f78b9d038d29ae59b86f1123e29aa6efcbc31abd377648f8b7c9bb726c45b489ab1847241c485890f1222308a533cae30f3e15fc6328a671a6537666138bb69b6728146d949fb97fa2be454449e994f60dcc5b98a7f147a36be6d78bee9a3b18bc5be4d4f9baa28146a98d4e9bab2dcc6018c6f148e36ba53ec9f713e22bdc65749758162078a66bccd7140a25d261fc2211ac933e64e389c519f1347e5008bb694f3294428a495597ae14526dec9551b792ebe5738d649a67117c6b84a09900e35924dfc9eb15ca1c6c530801314d226fc572871b13d629840098b651ace28245aa84371a6623e467b8baf0442187456287890676201c2558a791a3e30fc5048a291442285464e82ab0dea316261fca2d0fe230fc57e89ff158e00d453e4c3f998e106c6e94d1f95ca2d946b38a091a6229a468f8c3f143228b43f881af0962375c52782cb1ba930fe4fa8b5d13e633144f88ae516ca359c5ee8d33149a29a461f8a091a6634744f489e7139234845128a1514ba2b641808cb113f6013445c8c58987f282468f8ae5149e325464b8a4113920b2c6908c3f144228546328c5894f32b945b28d67141229e26e9c9c91a41375e68f8dd7158e0c046e98c8a9baf2e644358dd593b235e46714dd38b4232c252eca95063608ec0594b4398c62d0c52e8cf8972b32345ca8be69ba3282c52389c917dd373e5a58d669503357452a4bf595022fd252ccd5f14b137266e48a569b9b30745fd4b1b957e2c6a6e5ca3d14153726489831c96ef357c5bb4dc795ce26d25b6cae716d93716485890f1186358a637c9c918dd370e3d58d7c9b8315245c44dbf958235f26dec933072136ee5238c2b174606ec5054db99a460ddc6514db781323302622c469188936d66a98bbc9b67309c6a84b1b99a22c6c1ec8b189b632dd45dc4daf99aa2f1260fcc1f183936b66af894314b136ae4b9896d12be35526d4c97312da26142284da79286357452a4bc5838e30542828bc51b2936962828bc49b3f2f0c5f18d9e937f26f44df8b989b4726444c789ad979630dc50c8b3c9833136c6d088e7128e250c4e281131ab630624d4cc19135216f42e6813c935326a44d68a5e9b4330bc5224d9f8a0a30e26cecadf1ad5257e09f895f0fdd366e3c48cc49b332b7c11082151b2f35ac5a38a749b2b250c63d4d939abe2dda599c949128e319c0f18b32983f26444c78469183d2c064a389431abe271c4e28c6916ee2dfa63ecb250f7a31f2529c059086a1f4444485bd045e1bac3148a529667230c02c8b3294fb2c0453e4baf960e2eba5c2cb0715be2e125bec059086a1f44444835f16f9308e02c84350fa216f40208a5295bb2c0456e8c2295332cac54c4b6f942a2dba5d6ca930cbe00345d64d919246197c01d8cb69b1f2a4c27c88f317592fde4ca812510ce2fda65dc421056a32ea6c6c4a1103e02ca6c5ca950b32012c2eb4d899526140c30b8bac9b0f265436b840f17ed361636b842f1975360e36b868d016536065498197175935fe5498315175935f65498189175935ee4ca809f17ed28b62da8cba949319cc4988a4897cb2b2c583844d17c92c2e58586ef145935e6596821e9aef2c343b94c1392e6304a6bac96d16421d226b9c9bf15fe105a6b8cb0b13de122a6b7cb0b13de20a26b6cb29067127ee59189fb0a7935ae5658b070ec92e465838b909ad32b2c5838832936b2c1c56589b49acf2c1c56582589acb2c1c565849893f32c844fc81fc93ff27e45908658962727d458989ff04852c6658c893d1125303e49a8421097a303a6b1c059086a) (q (ReplayFast.packedGroup 6 0x38b65628c47178229ec1b98bdb17f22ed43b38a05140633546008c3d0c6e309c71d8bb69c8b02640ad8b551981389e7138e451b66389c6238bf916c638144738e2d175626846ed8c47187214140e38bc114f60dcc5ed8bf9176a1d9c5b18e1d12d231446ed4969946e26144b4815d0472300457c8e369c5b311c6d98e27187214140e38bc114f60dcc5ed8bf9176a1d9c70288e7149627cc50289f114062eac6ad8ddb1c5a2cc445a8a37130a25a40ae8c091c6a2c9c57c8c01184e1bd464c8bb705621eac5e7827704163402716c92d188e38b451b898502ba380a722cc47178229ec1b98bdb187214146aa81c69c8726845b14e4192f205546b74e3f85562f3a71ecacf18bd38ee4c08105174926861cc84571be131464968c47187214140e38cd5178229ec1b98bdb17f22ed43238e1d158a38ac11c8c0102aa35bc0058bfd15f212c46284e3795be317c0058b9f1ace2c9c3c88ba518122f3c4d08e369c7314cc71bc5f9182138d66238bf9176a1d9c5028a03181238ce0828dd89c07311c5fc8bb50c8e25a457c8b370ece3874562846f14c62e9459382fd179e2dc457082ab11e229a45ee8e03192938c62918cc49c5b24b46238c390a0a071c66a8bc114f60dcc5ed8bf9176a191c4f989f5158a25947158e2d166e03e410e8af9187a300437a8a890df22d74717c523021a330a716cc47187214140e38cd5178229ec1b98e1d13e627d457d86e5187a1544662815b12f22772715c965162e190c59b86e5187938a63cf8d589c4f292c5e18b769c4b2b7c62f4a1d89621bd46fe4e1d8226387250dcc390a0a071c66a8a4717de286c50e8dec9c1b30e428281c719aa291c5f78a1b143a3832703cae71c0d388e05a898319d9384e238833f182138864e48dae9c1b11c419f8dec986f021c0a582df186d385e1eb8adf0b9627526facdf51c2d2fc66af8d049b5f16dc1b98b73185630f46d74e0193e627d404c8e009c0f1e446f04e1d9c3a381c4a18bf113922fbc7064e0797e2381c52589371bb627243778b77178629fc6a78e211c26071c2828c389c43375466b8c1d1bf220d453b8bef148e33540e38505187138765f88a4b1c3a250c49f894113922fbc5238cd5038e14146ef8c391bb62f0c6af84db1a3a341270fca8b0d1e339a6a0caf3020235046464e1d97e2381c6ea8cd7149624dc6ed89c916ee2f0c60e8a7f1bf220d43778d4f100a29dc5f78a4719aa071c2828c389c372b944ea4a7792de25b46304a7f9882385461c49379c0a239c5d54bf19496311c5e08bf1127e250449b8a7f1bb6136c53b8a7b06e62f6c6aa4a77838e141461c8bc31abe34746824a7f988e2f0453d837317b6377c2828d55038d24de49b8bf114fe376c40286ef1b6529fe6238bf9176a381447386ef09b636cc6838919950637ba49bcbf1128224fc6238bf9176a191c49b892b1232311c5fc8bb50c8e38144738a7f1bde2a0c26d8d071bba25945624a7f8dde36ca48ccb5312ca2cdc48c891f03c524de5f88c47178229ec1b98bdb17f22ed470288e71bb6377c28281c70dde136c6d98d07150637bc6aa4e0f9ae22d1c61f4bf1988e2f0453d837317b6381c70288e714961bbc6d98b7717562f0c6ed8c390a0a136c0e38d5b17e220146aa4bf1988e2f0c61c8505038e2f0453d837317b635545f88c47178229ec1b98bdb178630e428281c717f22ed411c8c01125a33543238c87126e383a4eac4b11bc337846284bf192ca2b12643cb37124a347249bcbb504b607b449c893d126e321c5508ab3179e138c51e842514c9383e6238bf9176a07b43238b3715f218bc378892503c624e449b8adf1bfa321c3c88ab3179d34764d889ab1a39381e0898e071286383c5f88e1917852fc63778e0f1c0e250c5f88b17163e292c6af8cd31392273c4ea84db1a0a29fc6a787fb11a2374463689fb011229da70cc9c91c2f2fbc61c8e15948e38442824e138b6e0dcc5ed8cd5148e31046a788051aa929fe541894317de291c49f8b691362241c4958bf9176a339c5908a7f1745384666a81c69c1f381c49f8bf1162e2c7c70288e7136227dc4f88b69188e2f045fc8a7b176a0dcc5ed86ef1b661fec0548e0f178630e428281c719aa300452389cf13aa136c4fd87a7011229dc6ac85f7101a23445e78a3d1a0e2bcc4838cab12562a3c6734e0f97e202a45fc8bb51c0e24fc52589b116d2357c66989071256339c54184db1a0938365238ba29bbf334c61c8dde9c1730040e349d1951628f2703c1131c0d29fe5fc8bd7162e2c7c4f989f713e2057410e8805146e36cc6208dd113f61e9c3118bc714fe09d439a8bcf18da2b8c16f834319262e3c64682b10f3e2bbc6804e098686324a703ce0511ce2eac5258b771c0e382462385b706e62f6c58f8bf11bb627446aa4e07838e141461c8bc293a327444ea8cd5188e16dc1b98bdb162e27cc4fa89f1043a03e47038c009c13376c5e08a4b16ee2f0c61c8505038e29ec1b98bf1163e38245e08a7b06e62f6c5258b77178630e42828d55038d38264e889d519aa2f6c58b89f313ea27c410e80f91802381e61e8cc30436293457c8c969c0729046464c4197ae2f045f74e05985e29126ffcbef148d2fc65f88bc31c0a37fa533c4df0b4e078a6ffc1c70a0a30e2702cdd519ae30745f88bc31bf220d458f8a4b19aa291c7028cd51baa) (ReplayFast.packedGroup 6 0x311c5e08a7b06e62f6c5fc8bb5106a2d8c4fb89f118b62f3c6288a5116822cf457b8cab163e1f0460683a9180127464028dda92f7311c5fc8bb50ece2d8c5028a030a52384c4b3898514c630241b88c27167a2edc528897b0b5233b2713c6e5166d31462d4898b11aa31425aacb5516c5314655b8cec93f726142a48e03956e380a507cc4717f22d8c71c8a0e9a3b250449f8a4b19a6341468e8dda9ca736cc6238bf91c8636cc6238e1d1ca627ec2c781551ade002c6218c511ca638746238bc114f60dcc4fd8e2702aa35bc0058c431c820a8c21b860b13a22e8c5628db317f22ed434e8e4d13d624d46668be7048a31dc2ef8ce11c5628f45458ce71642331c6bd83fb15de1c6c6674c51946e314457c8cbe96ab09dc1058df095132a245b149d19ca6389c6238bc114f60dcc4fd8ba31b662fe45da8e1d13a2394c7138c47178229ec1b98bdb13f635540e3850518722f0c2c78d5f174636cc5fc8bb51c3a292c4fb89f10d3a2d546d98e530d3a311c7138bf9176a38745458e411c9a10dc49a8c7d19392d5651e8b551a0a2a0c7208e4d082224d463e8bc693a328dc6288e411c9a10dc49a8ca3193a106c5908ce119ce1e044e84c51958a259c5d18c47178229ec1b98bdb17f22ed43b38a0514062c5c0f480cb187a355c31b8e3b184e2eda63ecb2119cd27ee7298c471c3a27ec51b8c7d18a22b144b38985188e2fe45da8e271c3e36cc5e08a7b06e6292c58b81e9019638b40e3850518722f0c6af8b3b12ce2ed43b38a3d187a18c431b89209677282c59d8e35168237dc2fc8e3e98a3163c0aa8d6f0016310c57c8cbe98fb311c5fc8bb51c4e27ec51b89851c3e24cc7298afd158a36cc5e08a7b06e638745258c7d188e2fe45da8e2713f628dc5628967130a394c6d98bc11c3a292c58b81e9019638b40e38505187239045e18411007e10dc6af8c5112ce26146238bf9176a389c70f8db30ece2f0453d8373149627dc4f88a3d187a2f1c31b8b210f02298c56b8b410bf237746824c5194162cec71a8b4119c217e46fb841b179e34146528c5b13fd31f67208411007e10dc6518c9d16422b5c6738aa7151e31f45908c4717f22ed44fb89f10f0232ac5a08af319da17e45e74c7d947a27fc66a81c70a0a30e45e18d5f1a0a163c0868ae118fa2cec1698a0a9c7f38fc6824921979e2e9417e8a629bbb316c5e749fb9ca62b146d98e1d0d3a390472682a313d6333436082731ade002c6218af9197d38ae01a8a2d95ee35ea6d2c1c71b4a357a5d4cba918712d566238bc113ee27c45638b55082210dc6558ca315ee106c6704b5596aa2be465f4e53988e2f0453d837317b6394c6aa81c70a0a30e45e18d5f1c4e377c6ed8941127e36cc5258a2d14ce355c37a8e2a945b389c6238bc114f60dcc5ed8e531aaa071c2828ddf1bb628b44a0893f1c3a05546b78a67001627ec6ab4e2b9a3a3412729ca2d158a389c6d98c47178229ec1b98bdb17f22ed43238e1d1c3e394c5168ac51c4e36cc6238e1d1c5637747158b1f188e2fe45da8e271c3e250449f8db3178229ec1b98bdb03da381447389b11356334c6ef8d5f0a0a2f0c0e38cd5147a18c40e98369179e341c6008a83156631444904ddd9bb625946ee8e411861394e51b8e531bbe14140aa81c71ade33544d0800b147a30041b489fa9ca7376c0ae8e4e9bbb2fe45da8e1f0c8e2f0453d83731bb6377407c821d187a29c41b48a0a98630a8c0ad8c47178215445b78c310f6a3382715cac51c5625947298dda9c57311c5fc8bb51c4e387c5168db30c8e2f0453d83731c3a390472984371bb6377465180f9193a106c0868ce10f0229c2516cac51c4e311c5e08a7b06e62f6c5fc8bb50c8e2c5c7278ddf0a0a071c6aa8e27162e311c5fc8bb50c8e2b147278ddf1c3a05546b7800b181e39042088505038e33544f7896b1b662f0453d837317b627dc4f88a031266387c51e8a2d1c4e311c5fc8bb50c8e2b1458b8e4f1bbe14140e38cd5178229ec1b98e1f147a24cc4a0893f1b662f6c0f68e0511ce26c44d5888f1c5630047298b1f03a618c46838bcf15062acc4904a2d946e26844c2896718020da45e38b210f02339c5168aa515aa25646754921924202c45294e539c4e377c28281c719aa311c5e08a7b06e62fe45da8e1f147a387470281551ade23c45348e41082236cc47389f713e22f1c590878115ae33846838ae11c4e24cc0318437007e10446d98c4717f22ed470e8a0514322944122841b0a92338c6528ce713fe2a3c62d8e509c3f24cc70f4e5195ba3284723c2cb1af1393e6ed89651bbb37746ed4e279b66311c5fc8e271c86311c5258b77178630e428281c7178229ec1b98bdb1c9e3552544c7f5109637c2727cc471c9e28dc5258b77178630e428281c719aa2f0453d837317b62fe45b18bb51c3a2b144d08c01019639041e68a89084e0da45e78a3d141e391c2998c1095132be45444e4f8d3a38745628e41054639344f58ccd17ce1b046b7800b18862be463b4e4d8b1e05546608b491add283e4c28c4717f22ed43b38a051406259c6138bb70f562ae46be8c0916b21d441b88ced141d392e3398e349c931eac6ec4e47957626141e18e038bf233b271bc273198125a65178ca29343311c51b8ac512ce26145fc8bb50ece281450186731c6a309c5db810502fa2e1c6be8999141d))))) (q (q (q (ReplayFast.packedGroup 6 0x259c5e08a7b06e62f6c5da876716c6292c5028a031aaa071c2828c3917862ddc7118a51167a0dc46138bb713021eac5ac4e23956e388a6f8cb630296021c6f84e49940a280c7248981184e2eda724c967188e2fe45da8767140a280c7248c089c63311c5fc8ce71ca6375466b8c1d1c622ed40a58c51186d38c651b897b158931ee5b1857f0a3237c2628cc511681339e6738ac49c23141461e8e1099cf311c5fc8b631ca6339c5e78c1118f638c45ff8b17178229ec1b98bb5063e1d9c70e89f3140a27d45018ba3172e2ec46238bc114f60dcc5ed8c7b1aaa071c2828c39178638747298e3117f2339c5e78b9717462d8c6088bff162e2ed441a8a4b1c8239345bb815b13d628b47008c7f08fe30f25d8ca3712ce164461e8c2701322edc4c087ab15722d645978b29155633145d88c5e99cf31ec7188bff162e394c6238bc114f60dcc5ed8bf9176a38745258d551746071c2828c3915c62f0c62f8d5f001625e46218b93190a339c5d18b1717b6380461e84091aae0d0c71b4ce7946e16442328c3d1aae02646608cbf13d624d41698b771a0a28b45418ce69c6f2f9c66589eb1c6d38c65ff8c7b1ca6311c70e8e4102b62c5c5e08a7b06e62f6c4f989f51aaa2e8c0e385051bbe376c2f78861146e30f42a88e3097ff394c6238bf9176a1d9c5b18a0514062ffc51b8e1312ce356470e8c7b166a39040ad8c4717fe28dc7298bf916c6384c5da883515c6257458f8a35164238245fb8ba292bb056c1e68967188e2fe45b18e13176a1d9c4ae8a5117ee260c6048e35164e37ac5054d599ab22f3a5cbcbdb149635546d28b969c13259c6238bf9176a1d9c5b18bc1167a33841b88aef14c6258c6bd4ce5987a282a5cbc085172e34141738b5713b924f63a98916966b31ec59a8c47178229ec1b98bdb0a0a35540e34bf792ce2fe45da8767178229ec1b98a51177e2ca431b8c3d10e6148c48b495d800e311c5fc8bb50ece2d8c5e08b3d19c20dc4577895d164e32326accc27176e26043d58c0897ff31ec7298c47178229ec1b98bdb17f22ed441a8b631c3a292c5ff8d551746071c2828c391786357c7208b77079a056c208858f02aa35bc30a88f1062629a46ac8c47178229ec1b98bdb1aaa071c2828c391786357c5d18a471ca62fe45da883516c62fdc49e8ba317b627cc4f88b1f19ca355c1eb8e08927b30346308b3d1646091448b893d1a4535665e78b971ab202d45168a1516812e5e5d18bdb010a15f43c58d051aae28f457082d3160933965258849095a33946824c1191aa203c6084bff98f6311c5e08a7b06e62f6c59a85051aaa071a516cb21054e02d451e8a2d16812fde59080b517ee2d0249ec79f127a30f259acc4717f22ed43238a4b1bbe30e47278bc316ed35666068a35167a23545284c7b9ca6311c5fc8bb516c638744bd8a3718f635646f78e1f154e2a3c54f8b35162e0ea42608bff188e2f0453d837313e627c45cb8ae3187a29c46398a0b149a0d0c7144bff979e31445288b41167a203c50a8c4717f22ed418f8bc114f60dcc4fb89f11c82056c20882a31c022f9c5388b2715ee2cbc58f8caa966b35647298c4717f22ed46f78a9f154e21ec4bd8a3718f60c7c41a8bc114f60dcc5b18e1d166a35647298c4717f22ed46f78a8f1c3e21ec4bd8a3718f62c945e08e1d15c6317c639800b0c2a0c4c5ff8c4319ee163c71e8e53164a311c5fc8bb5106a2d8c4fb89f115e632bc65589f9163e28644e84e3d969e2fdc6908e3d188e2f0453d8373147a25ec51b83d71416311c5fc8bb507be28145018a51131636f40be8c27176d38f666089eb15312cd65e78c5114a22d0459e8a15101e303451f8b1f0afa1acc4d28c91164e39041e682a31bd62f9c59a8a0a9c53138c6494b3589ee30f25fbca1515de361a6accc471ca625ec51b8c7b178229ec1b98bdb14962ddc5e18c390a0a071c6ac83a91c2e30026accc4714962ddc5e18c390a0a071c66a8e5312f628dc63d8bc114f60dcc5fc8b63176a38746ac8c471ca625ec51b8bf91c3a2b8c62f897917ee2c842d48b41142a2bbc6bd4bf7988e394c4bd8a3718f638745718c5f129a002c6218c7317fe0c4c0aa858f17ee311c5258b77178630e428281c719aa291c7298bc114f60dcc5ed8bf9176a20d412d83df16c62f5c70288e709ee0f5c61e8c01166a28f462d8d5b109230346308b3d16461df41228e2897ef2be465f4d59979e31445288b41167a28546ac8b21084a28f457b8bf71af604044bc8e3d14f92e5e5718c5f001632147004d599ca6203c6238a4b16ee2f0c61c8505038e33545238bf9176a20d45e08a7b1c3a38144738c0d147e02142fb8b231ab635644ee82cb02aa163c6a3ccb1062538a67148d2299cb316c51e493d8efa356259ac4ad105631844af8b350efa249c49e8b191a8e33924e8cc0d167931ee6238e5312f628dc5e08a7b06e62fe45da8e1d1c0a239c63d8def10f6387c5478a8313a2377c683850515c2071c66a8a3d172e38aa4e8ce53188e2fe45da864713a2393a63dcc4718f62f0c61c8505038e33545238e53178229ec1b98bdb17f22ed441a855f0c8e2d8c70e8e0511ce27cc4fa8bab1bb624b44b28805166e2bec49286e5187a1544720815b122e33145918873053a017c59e8d5918020be45338c89127224f44cf8b1c972f2e5c62f4e2b9ca6) (q (ReplayFast.packedGroup 6 0x16fc6bd4e31958a37d44b38ae114962f0c5bb893316222cac58b89c918fe339c5028a0316e2002c30a8b9f1a762d447278bb517f2353c7188843176227a462d8c5916e5393e5b8861516a2002c69d8b9f1bea2b845258bc316ee2c4459589c918fe339c5028a031c3e27a462d8c5916e71c6c6b34df5962e272463f89ef19ce375466b8a4b1bea339c6ff8b17139231fc6ea8cd7183a339c5b98e4f1bf22ffc1ef86a3180e13dc5628e2116d62f1470c4e4f9c9e292c5e18d5f16ee341449f894112e937d672983d7083a032c6ff8c07146e163c5da8a6f1bea353c5f78bc31abe2ddc70f887b13d22b5c6828b71127a2fd44ef89e713ca2b52727cac5162e272463f8dd519ae30746738b731c9e37e45ff83df0d46301c27b8e2116d62f1470c4e4f98fe2e740628439126a27947278b171baa335c5258bc31b2a2ddc43d893d176a301c2348b7111e234c4534800b173e25e4189861502aa2c945708b11162e31fc6ea8cd7183a27bc70e89b1140a36646268d6714ba1e2438f81af179615f46eb8a8f1a2233a41ff8c0c9baf2e6464a8cfd0596375c6458af7188936fe4c48dbe927b292c5bb887b1b2a2dc44788a69001632144bc861515c227244f78ce71c3a26c441a8e1f1bde27a45478b99192a276438982cb163e29746368c6119fa1df457b8e21127a33825cecc7f1c3a163c5b8800b18862be465e4e4f95c22c444e48c7f13de339c70e8a4b136228147278bb5158a29bc6fa8b9d1786279421c80c516ee387c0aa8b7113d21854478831312f22b1c5a88a691a62316c5cc8c950e26074c52e8d4f19fa28dc57b8df11ba609146eb4b9d9392339c5258bc316ee31fc7278bb51c3e27a4563876715c22c5c70e8b9d146e2f846a788f103a629a457c8c94973b31fc70e8df113ba002c6218b9f1739393e6ea8cd717f2301c34e8d4e9b6b37545028a03020a36d251ac96918c9289e51e8cd499572ad467549f99baa335c60e8ce717fe301c4d68ae318fe27e420e8caa93f32c9463f8e1d17be026457c8cbc99571e446b34c7792ce37545028a0314c6302431b8d531c422ef41bd81051ca525d608b897493ef27cc4fa8b290c6e388404c8cc49a5b2b144b38dd5140a280c06581e91ca6388431b8e3b1b6924ae5798c8c9a3b2b8c5e74be196c6387457089dd17c22cc47218b3d1a9e28dc4c289671a392e7638d8c4d095632f263fcce7126e31fc5ce8ddb100a37fa49bccd3126e357c4a18e1917852e766738dff19ce27245ce8ddb18fe375466b8c1d149624b449586470bca23046968469183e37e404a8bc31abe2ddc43d8bb11a2227a45478a8313ee3412495cdd519ae30744958df9178631dc56249f7964a375466b8c1d13ee27c45b8861516a233dc62d8bcb181a2c7c5e38cab144e27e2606cc0d146a23544ce492b87be339c4e48b9d1bb624b463f8dd519ae3074562892b12ca393c63b8b371786249448f8bff128e078c702891b180e36a47064aa788e20cfc4ce4e3788e234761b88a629a2f16a44c5820493ab017c4ea4c7f99ce31fc4e48b9d1bb6345c67389c9173a376c63f8dff1baa335c0ae8d1d1c6d345e6a78d1717f2057471b8df1146d345e6738dfe9a3b390c45a8c0698ff339c4e48b9d1bb631fc6ea8cd7183a292c5628dff02aa24b44958bb51bf22fe45e18b7718ee18fc4608bb113d2353c6fc8bc31abe11a470e89f713e2347468b8b210f02344459c8aa71316370268bcbc7082225e46b78afb8732115c622492b99ce27245ce8ddb1bfe24b456289651baa335c32387671c9e31dc59b8bc308de2ffc4a38e05180e26145314c7f99ce2cc44e48b9d1bb638dc4e48ce71baa335c63f8c1f17de291c66a81c70a0a2e746ed8a4b183a37e45e18b77125625ac6af8bb517f2353c2348b311c3a318c5dc89f713e22b146ff8afb12ca05542f288c11ade345c30a88f116a229a45d889e91a3a2f1c59087811a222ce45528a8f152e2a7c541898b195634145ea8ad119422b740df80ff15fe2c226acc9431c3138de58b89c919ce38744f989f51bfe05540ae80f91ade36bc0058523190a33146618551021a28dc6a74b0996122e2a68ec1d31a3931fe3238afa93af275c5764a2d9292386257dcce713922e746ed8b311c3a27cc4fa8ac51bfe259463b8155125a2cdc5e18d6f15f624943728a7f128e002c6d78d4f14ce32140868e531192330a5c6c96d12e6081254eca9d153633aa6ffc9c91bfd386e3728637167d321e3898cb09c0b38144738bab1496339c4968b37190e24943728af914ce356c6d78e5300be386a4a3c9471c31314e2e58e52937f1c6c4df8c53171a35aa726c10d139227cc4fa8523198619c44018b5d19ee2f341bb8b6f1a02212c6518cc706d227fa5d8c68f151634425cbc84b0fea31125b5c5b706e62f6c5b58cd498a327cc4f88c5097ff29bc6fa4b9d9c0a239c5d58ddf12862e7263bca4b1abe2ddc6698e4e943b2b9450e4b8d8f1212ac6668b8d197d314e5cd8b650546004c6298c77199937fe2db837317b62dcc6aa8ba3178a37fa497c5cb125d30de0d687371339314637a8c969c6337545028a0303d2032c6d78e530c6e38ec6da4e538b6e0dcc5ed8b7318022f146e84b6b948e2fbc4b78947129225cc6d58b6b091e078a50ec8a51439339e6238bf919ce37c451b8e53166231ec5e78e3116a6) (ReplayFast.packedGroup 6 0x301c66b4c1f983e335a522ca451a0d287e4e48a1e99bf272466f4ce193923382690c9c91a4134064e48d00975729145d54c6d939231b261ac9c917d9356e5228d5a983b307466b4bef93922fba53dc9c914f536ae525893f1b25320e52589411b252a3e4e48a7b06e62f6c6aa4e0b9c161412725c9851c95277e66b8bb513be31125f8ca5917e12c3e4e48a7b06e62f6c562897b1aa9244e4e48a7b06e62f6c5628a0f1aa9296663f8a4b00fa364a6dfc8f51b7d36be40e8c4093532e7c4d44e039306380a634cc2318d1358e0b98c5e95832b044c0875b122304146be4bc58c32370a6d3cae51acd31be2e58d6697cb2b9c5f24c2f8a660dc45ac4a0d98ca28346464bfb82fa387264bcd7106763592582c1ff0a562e426e1c9811572370a6fdc79d1bf5310657185d518bd2dfe50a8ccc9353188c6464deb98d637aa6efcddf1bb52d165f68bf90a292ece56f8bb31ae135766ae89c7138a2d1448789a916fe365c52f4dc5935e2e0452f8dc5182a27e26e8cdb31a9e2f5c5e08dd1188224dc63f8b0315be2c5c0aa8a75001632145828c41148e08745d14b059bb637fc6dd86731c0228da5e0cc41148e33540e3850514fe2f0c6af8ad7063e2f045eb893718fe2c0c6318bb917f2292c4f989f115be2c5c5bb8155169229d46ed800b0ae62e7c5fe8d051b06229458282211bc2325c4f48b8b164e1e4458f88b9179e31b455d8aaf0d0a2e9a5decc0318aa29545018bbc99af300c66b8a5517f63152522c8e7185e2912601cc03148e33546378bc51b4d243e487890b118624446b149cb935e2e046eb4d9f9282367c6c94c9b9402309a681c2cb1915262e4c589991b11315e5148cfa93af1b0c6224ae195c22e744528b65173e23c439389d718ad2ece5d9851696f72dec6814a5594aa326c66a89cb148d326e4e289c714aa31a46e28c1513f12eee5278bbb1935277e0a58c0694ab16dc1b98bdb17c6141452a8cd5148e277c4848daf1bd6271c4e28dc51b2e297a4adc15518ae2b844ad4daf8b6e0dcc5ed8be30a0a295466a8a4713be2b144e389c51b8a297c1d185b706e62f6c5f18505139233545238bef18722f0c4a1897312de36bc29586f114b211143f48d2d063a244c58785a7123630045478c3d01f21b946418dab1a16180a52aca55138e271456a8dc514be365e0aa81131b2d295652a8bd91869295660a8a5516ea2ee25bdcb7b1ab92f864c5899b072130364c48cea99ff23644098cfe9bf726144b38dfa951f04ec727831d1a59389e4b280f91c4d375e6e28c689b2f07fc2958adf1b2d29766e28a5e9b1b26142948a62985b1b3c6164c9f82761bd45274d6995ca2b2c5cd8bc91a5235a464f87151b19281e5cf8be5136a008c5034ad5982a27e24f2cadf136937966f28c3c97072e0c6664b5f8a462d7a5c1cb831ae1273635d865d1a29329e4e18ca69ad714ac6b549cb8b6e0dcc5ed89e717de272c4e68c691b8a277c5f185049b8b37144888b7e93cf2c045e18c3917c614124efc9df128627245f749df98722f0c6c94bf5938e27146e28a5e9c37026c70d4d478dde351c569493d95f236726c1cadf1b0534764668d1c95af2ed45fc499d933a2dae359811d167d360e6c18d9c973b35ac6c1c29f1ac92e6611a8cbd18862b840058a749b6330546d88d0292b7256c5cc4a95952a360a727c1030432244a4fccb451b6336c46ae4c778fd214ac52b4d2d8fd2295a5bec8c316f92a9e56381d319292e163f48b8497632ed412d8c4b15762f3a68ec297122529566ae8a549b8b37145bf4c35982a30d46f58b4516ea2ee46ae4deb9b8a26a26d3cb7b1b4d36be2db837317b62e8c6aa8a4713922fbc6d38bb9182a2dd26d0cda111ce250c6ad4d11807e29045638b4f1af533a62b98dda9bab18543128ae11786375466b8c1d1bf21d9c53f8c7f160627745988c09164e36d472988a51acd2a2e45285ad1bf9387e25888a51bc138c636e8e1d931235f2673c82b13160f0c1c84c7f98fe163c6738e1d1c622be465f4b498b1e2b7c2e58b61169232fa718cc7f033e2d5c56f8b609beb0b4c5824ce799ce37fc6fa8b1718fe375466b8c1d19ce38744c28e311ca61074065837b158a38844b381550c6e387c5e18a7f1bf2353c3b38ba514c62c9c59889ad1ade2b8c0058b9f1acd387e63f8ce71c62394c5628df506f6388431b8967083a261458b89c91c3a292c6ca8d5f16ee24cc70f887b151627a45828d05150634446744e1f98fe339c7188e53158a37d41bd8e210c6e259c065898516562c5c4e48d4f17f22ed43b38e1f1b5e2e9453189e900162c9c17e8bfd1bd6138c5e74daf98fe339c70e80cb06f6353c6d78a370c6e26144b38a63174a2cc417e8d1d18bd2c165708b7112b62c12545c87b126626145458bb119d333a44218aa714c538c66738e3114fe31fc6fa8dd519ae30746fc87671a5a353c6da898516562c5c70e8a0514062b144b38c7702aa2e9459882911ade354c0058bbd18862e7c69c8a9302fa35f45518ceb126a27e2696cb171a5938c65258bc31abe38c46828a4b17862ddc49f894112e938c65628e31164a2c446fa8b2b18fe2dc4727800b1a722f7c5ce89eb018a2dc44788a690c2a33dc5a8800b1a7632145cf897918fe163c5708dd519ae307470e8a05140631346b3878918b2245c62d89d910e62d3c61d8a4f188a))) (q (ReplayFast.packedGroup 6 0x2fe47218e2516ae1f4c4788bdd1a6a002c69c8c851886185456f89ef1c3e26144b38ad70ece2cac50789a1179e071c2828c3917862d9c5938e0b1656387c4f78adf17f2390c63f8b031c4a002c30a88f11a6a2f745078bcf16ce2c9c6428c43130a259c5b18ad70ece29ec1b98e4b14f60dcc63f8b03162e1e743398db719c9392e7258ba5170e282c5948637167a30f40f48b149c17382c65c8ba5161e18dc51a4b67973e2b2c5018d65187e14bc67d8cbb14322bbc6478b67191932e667b8b51159631fc5818ce91972043429182ab18b6245c65285f518ae27fa587cc7f160636dc674810d161d387e5fc8e4318fe2c0c70f898512ce2b5c3b38bf9173e303c5eb80cb03d22c5c0628a351bf618dc5d28b2705fa359c5738bce97af303c6428c43126a26144b38bf916c6292c56b876707be2f5c63f8b031256259c5fc8b6318fe2c0c5078bcf151e2cf41b88d3d1c8210da69ecbf916c62a3c59e898d16822bbc5fe89eb165631fc5818c0f1a7a32745778c7f160600bc7208d7a993b327469b8e41000d34de573898515ae1d9c53d8373005e37a46468b27174a1e743398a0b021a30f269ecc0f15ce34f46428d371886278463f8b0313e628144fa89ab19460aac39189690faa05547128cc31a8e23c46b68d2f0a2e08846b9492b94fe2fbc4fb8bc3148e25a45bb85cb12a6282c3398c8112822e944f48adf1c4a0bf459388f1179e2f74318892a9c3f002c7124b0f8556328a705ca7b06e62f6c0ae86731c16377a516c8a51b4d28d64b38a7b06e6388461e8e4b1415268653d837317b62682547cae718fe2c0c50c8a8f12f234ca547c03f086e001c54789ff0c622bcc51a4a8f98fe2c0c20d8cc6934326846004e4b951e392a641ce0114ce394a58ac9f313ea2c52547c98517f22d8c56b8767165638cc5c38a8f167a26645284a8f940a280c5fd8dd89c6728145018e32962b1ed458a4941930a27cc4fa8dfb14c638845948371162a1ed459e497b92f636ca606ca9318193806700894117562a3c6ed8c831786292c5168c47187214140e38cd5183a37e43b38a7b06e62f6c63f8ac51aaa25945878c3d01f22be43028d5b15ca387c6418bc3145a30e428281c714f60dcc5ed8d5512822eac5478ddb19aa2c3c61e80f9183a37e41ef8927124628145018bd49c3f300470f8de1146e2c9c6f34b0f99062f0c5168c47187214140e38a7b06e62f6c6aa8e0112822eac5478ddb18fe2c0c5878db3179a08740ae8c011c9a28da5e6ce010a4627d44f98a4b19062f0c5168b0f1b6604346618803179a086c526815b179225045d58a8f1bb6311c61c8505038e29ec1b98bdb1aaa33545fc8c1d1bf20f7c4918c7f16062be43028d5b15ca31445538c01147a2a946738b6f16812c3e6418bc3145a311c61c8505038e29ec1b98bdb1aaa38044a08bab151e376c5fc8c1d1bf20f7c493892318fe0ba456f8b0f1a2e28dc5a08df102aa154450a8b829c0325045d58a8f1bb6320c5e18a4b145a311c61c8505038e335453d837318fe380457c86051ab62b944ea8c83178628b46238c390a0a071c53d837317b63554562890918fe25045d58a8f1bb62c5c60e8df9124624947008605121a2c1c5888c4f1a861ee40d087670d460f7c4938945129232d45628d17133932d66d98cb5111e28dc61b8dfa93ab30f446489d51c0d2a966418bc3145a30e428281c714f60dcc5ed8aa49c0329ec1b98bdb19062f0c5168c390a0a071c6008b17183a37e41ef8927124628145018bd51aa925565578954951f320c5e18a2d188e30e428281c719aa2fe45b18c1d1bf21a8c1ef8927124a248c53d837317b62a3c58b8e011802244c54b8db3198213dc5b58ac49983320c5e18a2d14f60dcc5ed8c390a0a071c7008c011342244a700ca8f19062f0c5168c47187214140e383d70196381e51b8b0f1b65244e6418bc3187214140e38a7b06e62f6c6aa4a8f9282292c5478d5b0e3632ac5ab8b70951f320c5e18a2d188e30e428281c717f229ec1b98bdb151e28dc6aa89a1122630045e785cb1c0d2a3e63f8b0319062f0c5168c4717f230746f88e25001632145c98c4314f60dcc5ed8c390a0a071c70b8c0115be2a3c66a8b631bf20c7c3518927124a163c7008cc1187a27ac0dd8be7199a2a6459381af16522cf45e78b3f072e268c4d28a3a96d730f468b8a5116d62cf25eacc27176e26240be8510925f31fc581892e952f320c5e18a2d187214140e38a7b06e62f6c34e8aa5934235526e0cae507ae387a70acda318722fbc70a4e0d93d2354c6df8bbc923f31fc4d88b691356247a702c4251841247e03e87ed1756308a674cc7f1496357c5bb8cd319d23412717ce2f1879335e63f8a4b1abe2ddc6698cd69a0f31fc5258d5b148a335e32e8dda92ab2cbc6138ab9176d29e66ca8bef148e33540e38505187137ce6558b5718fe2c0c6f98cbf158a0fd453c8d6e995731fc581819f0b1e32fa53cc14b010e287a6f9cc7f160618745a281551add2d160a580871ba525a663f8b030b1e32fa6a0cae91a82316a5cacb6318fe2c0c5ca8b41131a2cf44b48245199525a63dd8b9317ba13cc4b48b8e972b2bbc50a8b94939327246f98b4497db27245f68b4514f232ac5da4bd393922d12601cbd3180527a64e489e897d727242db8beb12aa3542638c9c918e12fa65f48c02980f) (q (ReplayFast.packedGroup 6 0x71c2828c39178636ac4bd8a371c02377c6ff8c4714f60dcc5ed8d55038e141461c8bc317f22d8c56b831f12f628dc63f8b0318c62ee44aa83d70d3a355c6d98bf10e3629e46cc800b17162e7c6088da692ab37fc623897b146e2be46f94ddf9bbe335c6748db3143a299c6ab4c11964e06bc5e78c1112a92ea653d837317b630045d44a7f940a29fa5caca8915ca2e5253fcc031b6629fa5ffc97b146e301c6238bfe92ab15f45028a0312a92e560d782ab1729374e22b83991ba529e663f8b0315be055453a497b92f629e46a78c47126e31fc58189f3136227d45b489ab1bfe385458b815d0ce61e746118e531c4202642e58cbf0c3a2d740868cc29c2b25ec6238dff130a2b144b38a791a9e24dc60e8c7f1606292c4d88a0516d226ac70a82910c6e0dc47108d53177a2a4c5c68e0118fe25ac4a889531a560acc1b18b4c971b2ddc5e18df9171a24d44968c2303d239144fb4b8d87be2e346068ab5143538564bd8c471bfe2614562896714f2353c49b8c7f149626c45028b69135638545e18b7712a2254c6a98bbd169225ec5028c4718fe292c70a8bc316ee25446a98bbd12a637fc4c28ac512ce29e46a78b0315fa33a44a08ae5001623c45cf8a691b6a2e944218d0b15f20e4455388f513d12d266118b491ca638ec0be8987108536d66238b271b6a36546d34e1592f6311c6ff8985158a259c53c8d4f183a37e43b38ba514c62c9c6da82fd1ca63854573842715f237f24a3cdab128e2f0a5a6cc13040931460658c51169a25a253cc97b188e24dc60e8c7f14f2335c6ed8bc305d237e41ef8dff130a24b45c68e1895171e445454d95914a394a53ccac5164a25ec6238c1d18fe2c0c525896714f22f0c6ca8b7717e2254c572871b1bfe247c2c7815516c226142948b99001618544788b5713d62e7c6428d391a7629a46558b73189a1e246ea8cf716a225ec6238dff18fe292c5bb895312a230745958b03140a280c5888bdf18b2245c62d8c8113b221cc5a78a4f187631142df8d869bab394c1bd8df50e4a1e4471089e9149e26b41658c0918da3534406877d1ab309fc6104a7992f6311c6ff8529130a30746fc876714f2259c5028d590e3637545a8891f1c19356656f8c1d1bf225ec6238a4b1ab2251c5b08d5b00162e7c6428e1f164e36d46298d669c3f311c6ff8529130a1d9c4b38e01174a25d431b89f71ca60dec7104e0d981226b462d8e0c923f2c9c6d38b9f00162dc24bdc97b1589341e48f8d0692f725ec70f8bf916c62cac53d837317b6384c5d18d55038e141461c8ddf1786335c6748db316e227bc721800b0c2a23c46428c0f1a6a2f7471c8a7b06e627cc4fa8b17013638ba71cce3919d22b946d58a7b06e62f6c6aa81c70a0a377c7008b670f22299c6ab4e39979e38e47244e1392f6387c5fc8b6315ae1d9c53d837317b631fc5818ba31aaa071c7098db315be2d84721800b0c2a2d5c6428cf70fa62d246ab8e3314da37645a08d011c72260c20d8bcf1bca331c651863113fd37664bd8e1f14f60dcc5ed8d55038e384c6d98ba30b1e259c56b876717f227cc4fa8e3314da2d044c18c0916b22c5c3a28b291bb137964b38b1703d237925a4cc7f1606032c5a44dd9998a30f2709c50518722f0c4bd896717f22d8c56b8767140a280c7098bf115ca1c6c5b0800b16ae2e7c6558b73162e2c9c60489811bb12fc65f88a4a92f737fc70fcbf916c6292c70f897b14fe2f0c5308bcf13f6387c2948dd093f727ec5bb4a6194c2387c4bd8bf914b2394c3398ae714c2387c4bd8a7f17862b5c63f8a4b16ee25444a98b61001618545cf8b511902394c3c88c6e94b32b9c63f8b030f22172c6b38b9f001631ec7124c8187be26141c88d5f12f6292c5028a03190205f44f48c5b1a0a29646138be894c3387c4bd8a7f178624dc4c28bf916c62b5c1ef8b2b18fe292c5308ddb19d2002c30a88f1125a05745728c0f16ee2d4469a8bdd13de254c1c889fb179e31ec5b38c5b0f2227a44158e5293f726144b38ad70ece27ec5288b3d06e214cc5314e1f930a2fe45b18ad70ece387c4d08c33125e337c5cf8bfd141e259c56b876714f60dcc4f989f115ce1e442138d671926229458b88c919d22e945e186371c2230e2507cbcf141e38e46214cdf925e26845fc800b14c2283c5e7879119bd298653f8bc3128124be61989a11c3e26144b38ad70ece2fe463f8b03019624bc2e5842714c22f3c30e8a0f16ba27dc5e08ba49867268470f8ad70ece2fe44f989f1164e30cc59389a11c3e2fe45958acb14062e7c6f48a0f179e2b9c5aa8427173a14bc65d8bf9141e2f3c5738c7f16062bbc6468e41000d32ee65d89ef13d937a65fe8b9f164e268470f8bf916c62b5c3b38a7f1786310c17e8bcf15be109c6b38de9114a33a2619c00b19be2f3c50782fd14fe37ec5e18e211192250404c85cb186631224a0cb7119d1337e31184f30b9231fc5818ae716aa109c6468aef15e6337c20d89ff1949310e49b8c851886259c63f8b031bf6388446489411b6e05746ed49a19c3e2fe45958c7f160627bc56f8e431c4a002c30a88f11a6a2f744d08e53146a2c9c4348b67179d28d64d08e530ce631fc5818bf91c8638940058c8513de387c4c2896716c62b5c3b38b2b1596280c5d28b87165218dc59e8a3514321ed465d891705ee27b24d0cc7f1606) (ReplayFast.packedGroup 6 0x26ee6038a3714de30d2662c60f02b626ec66249f99b5630544fc89ca9937265c6228c1c9aa7364c589c9c7138a29726c5cd931bad329e5da83b717f1368e1058aef15d20aac5064a01976a28045fc4dcd9b562ed460f8bd306e62f6c6cf8c6a9baf271c4e28dd6921f364c4874d1f925a347c5fc4ded943230a460e49919392263e4c789911bd930b62858c2c97cf28540a58be698ab31546e68bcf1b462f4a567cb8f191a102c5678ca692930f3c6808a1502963322633c8cd052e34fa58dc98f16352e1e4b38b2b170d38c655c817d1c612df66338b7c97eb25245fa493b9276362a54ac9c1152926ee4dd8b12963325c458c4bf998aa2fe46a94a37946e1452496cbf90a2938de4b38e369c4f24b47134e238f1e388a638cc35193631c2523cc350a2a2d045fc4c5598aa295652a8dab9b56291c2c789f312f626ac6038a6f146e311c5f78bf11b561c6c5ff8bc318a236ec7298c2b176a1a8c5b18dff158a31fc5258a0516ee25ac4a88a031646135420d8c6d167a07dc08e89b705821b646068d531779280e5018a78948f2fc46d5871b13e62b944bd89ab180e29bc51b8c4717de291c66a81c70a0a2ed418f8c7f1606318c5dc8d4f1b3229e45c5800b11e22d5c5cf8d3914d232ac5b98bdf164e29646fa8725179e27a45278aaf15761e2c1658ba70d0a31b2501cc7f13562ffc5e18a4b16ee25444f9897b180e29bc51b8c4717de2fc46d5871b18a236ec7298ae5176a0f7c6ff8ac516062814501800b11e20c4c5cf8d3b14d234d45ee8c4d16e62a9c110833b18b227a46588b550556339c1658c951682290450c8c7918c936ae5f88ae513562ffc5e18dab12f628dc6238937158a31fc5818a051282335c6ed861511e20c4c5ab8c03190629a46e987d313de2a2c37a8ae1114a2bb41108789095614bc4ec8a2f1ac232945148d0093e725ec4d58a37188e24dc5ff8bc313e628144fa8cc317e22b944d5897b180e2b144f98a0513ea280c38d809912d207a41bd8a7902aa002c30a8b99173e321469d8b5119ee27ac6268b730f12316462e8c7b18b621cc4ec8b4f1a0230ec6c3496981322fc438d8ac513e627d46558969184a18746268b5d1b35330e4a08cd71bb6148c0058c03190a043466188c914ce394a5f8ca0512f626ac51b8bff17862fc46018a4b1abe34146748c471b5638046f980cb12ea394a6f9c97b1356301c51b8c7f160628145ff8bc317e2300c7218e2516ae33a457c8caa93572b1463f8b03135637cc6658ce91a0e2f0c5a28a7f13de2b7c53c815500161854478831316ae2e7c69787d31a4637cc53c800b173e18544f78ac5142a3584297893c9a473404122841b1a46321c11084ab0a5e351c6b08d730766328c0a08a56990f29e40058b9f1279295e57c8d6699972d146f98a7900162e7c30a89ef158a332c50a8d610a5e2be452b4ccb999606bc53c861500162e7c189815518fe2c0c6808245190e091466581af136237cc5448a7911e234c469a8a69001634e44bc8b5702aa2b944ed887314722a644f18bb307ba088456c8ce2990f321c56284ab15f2295a665c9b11be62a2453c800b1a7232145c98b9f12f218545728ac513e627d46658d6514721e242558cc918ba28544398d00936329e40058b9f096228b2533cdab1c02299a544cdf31512311c49b8ddb1362251c50e8e531c0226ac6f14cfb91e22f746464a899be62b1463f8b0317f22d8c5448cfb131a2cf4122841b00ae350461f8b9f001629e261fcc3f028227bc53c86150626358417b8c86987f2fe46a08b63131a2cf420d824515122b945628c3f1aca12ac5178a78990f321c517c05711e20c4c5ab8d35145e348a6a0cbf916c6263459e841b14322a2463f8b03035e0aac6a089ff086e25e453c49ff994a27fc01f897914f126365fc898d168228545758df3158a29e40058615173e35842978af914ad33ee67d8bf9172a2a245b18ae518fe2c0c5028c0f1682263459e82450836015c6638ac703a6328c6dc843703ca2f2469a8e50998f2fe45448b95173e303c5a08b63131a2cf41228cc700ae106c63f8b0305a2228c67b8d3518ea19046bc8ca2998f27fc5fc8a8916c6303c5a0898d167a091402b841b173e2e5463f8b03198e07943e98d3518ea35e457c8c7f1606281452b8bbb0442391a67dc00b14f135865658d6119f535e650282e11af2088457c8a56981f37cc6078b93158a2b2c5758a1516fe17d44f64df39be61c6c5728ac518fe2c0c6e0869d137e32ac42587f5143d370663f858f1be61c6c6e08ae5158a2c0c5a28e251b320554005861511e22d5c4bc8b99173e29a469a8d3113d6295c6d38789035e2b646718d011a22256c6818c9499c731fc5818a2f19c627642d08c8b149d2b665628c7f160638940058b9f14ae1e244788d350c2a26c46cc8a9512f205544f78ae515962814563895b15b227641658af71af2338c6804a2f98fe2c0c5028a2f1c8e33626f9cc7f160637cc5a28db3178629fc70b8e251752002c5cf8da115f2311c5fc8b6315be30746fc831f18fe2c0c6cc8d67182228c26d0c9471b4238044ba4db39be638045258d5f1b562fc46828db31c2e25d47294b45968a0c4c53c4da1949636845f78a4719aa071c2828c38987f2b6c61f4ccb85462f9c6658a15048a33826f9c69d15f237ca6ffcdff188e29ec1b98bdb1aaa)))) (q (q (ReplayFast.packedGroup 6 0x27e45f78b7517722d0c4da8b7b173e2a143118b1b1b962e3a4c5c98b065623d44fc8cd518022b8c51e8c6d15e624ca4e6c00712f2265a499cc4706e62f6c4fc8c01132e109c67d4d15980227e26e5c4270c62372a4a6cc1f1326254468f8a0102fa262a6a6cc1f1a9a11c419f89929a9b25446e6890f183e353443d894d1a2935364a8890f1b9a307c6a68933129a34526a6c90f183e37346a689cd12a214a44c28cad132638dc2ba8dab160628042348c1d1672259c623837317b62f8c2828c391786342c5258aa115563624586817d065623d446189f912f633546008a3d15ee1f045638c2305a632540a882e716a22d5c6548a2313b9342e4a88529130a2804685897d0721353650089510a52261460f8cad132638dc6a6827f0a1e11a460e8b391a1634244b3890f1b9a28fc2b686b31a2a304c4998451183625f454f8a4a995b25444c28d13157a2802515cc8d145632b2693cd271ca5243e623837317b62f8c2828c39178624fc4874c4b9a1a343c625846d16323342693c9bd1296314469380069b9f311c1b98c1d12a211a45568af315de28f459c83c31a25282e623837317b62b9c5f28c0114162fbc56a8c3d1bd60a140ff84231b9e32fa5f2cae71296109c646800717ca349a4a5cc1d04ee082c6224c51976a2fe41558c1d1b4631445c749df95ce28224cbcae31a65280e5018951176a265c6038985185e210c5548a00932f326c50a899712a228040be8ab9140626246c48bb5183a210c61789df180e2fe456f822715f22fc46b34d499aca2fc65cd82a317e130be4b38c2e97e3089c1e78cc8955326245544a438d823322539caf70f02361a525cbb51bda25444968c1d08d226141b88a4b179614cc5ac807f1a9629cc52a8a4317e22c446f68469183a292c5e58a7312a226141b8853316b201fc6a58d49108615d44a5896b18fe28024a5cded1b9a25444c2837108d230745258bcb0a662d642ba8c4706e62f6c5f1850518722f0c4878c1f129a252a5f8cbf117fe25444c28ded06e214cc5ac8843188e0dcc5ed8cb3180230545f78a5b15f6057c57c8d9d173e002c3778e2499672bec4a88bb5188e0dcc49683f7147a2bdc3c08aa9176e285c6c386150dde3892554cab902fa36225f8c53317e12ffe66a8a0b182a27e456a8bef14b6242c5ff815f15f62b7c6f58d6303fe002c574cb9f1b3925ae4b58ae912a216945008ab91b122cbc55488f5150632ca49dcab906563622521c3710a6621dc63f8a0094e725444c28bb51bda0dc42348c1d14962f2c2998b5900fe352c421857515d6311c1b98bdb17c6141461c8bc31b9a307c53989510a5237b42348c1d14962f2c299898506e22d6403f8d4b15d2353413f88430aea25ac43d8a4315522ae45004a73921e252c42e856d14e621dc2d2893b14022fe455c8d89159a2cbc586832b02fa23d458f89f912f6300466a8ae5114a36ec5d08a3d08262bdc5638c991a520f32521ca43129e269451f4ae995262802525ca4b15ce2ba4623837317b62f8c2828c391786357c6698dcd13e62ba46368aef1bda2b9c6a88c8d1ab2335460a89f915aa2fbc5bd8a070de2002c5b08dea93e7270446189f912f627cc600811716f936ae6e68c1f01c236aa4e0c9bd138226d45cf800b1c4a274c6b849c1988e0dcc5ed8bef180202c47294e05937a188c5cf8af91acd36ae03e894a9aa32b9c3118007173e25e46c1833b1ae12f963118b9f176a2f945fc4d5992a226146238373176a24b458f842709c6176452a8a3d174211c42948e37084a036c6a68d5898db2ed46364ae9937a292c5748d5115d22bbc5da85ad191a188c5cf8a0917f135466a88951130a2ed46f68c4706e62f6c4968b75182a33546008673170e353413f8dab163e0aac026811b14aa2e8451e847101b638126a8cbb91687136c4ee800b0c2a2e7c4da8b429b572ba45778c8d000e25e43118b9f1ae20cec6b24d9f9b56367a6e2cdab1b8933fe6d58cfe95ab36ac56a4a079b56281a4f3cdab13cd2e166d58b849b6336ac6d84cf99b5633e2519cdab146529566a88a5497c736ac5f14cdb9b56336a5dbcbb714a92b0e6d58ac2922b36ac48a4c159b563052694cacb1a5227046b44d6f82aa1bbc6b74a8196ea2ee45404d1d8276347257dcafb183925466d589511186311c1b98bdb1aaa30545ba8bb915022f646ae4cfd952a33f2636c53717f12d2e5da867b17f137263f48dc8960b2d2c5824b23889a2e42554caa9192221dc49d49d793ae3072501c6dd14012fc65f88b2e993f111464f4951988e0dcc5ed8d5517dd28162388b58959b02144078ab9165d26e656689b8949730742bf8519188926f65da881317f126e630a89b9137a270467e4c7f93022ae45ac8c911a9601fa6ffcdab19f218545b84c2b8f5628026c0c9611b01394e6d58c4706e62f6c5f1850518722f0c6af8d05162536ee5da816717f131462618c4497ff36ac623837317b62f8c2828c391786357c6698dcd09be169c5be4c239b56311c1b98bdb17c6141461c8bc31abe334c4e289c71846297a5f8cab914012fbe6d589af17022b5452e4d1f820a2802693cdab138e271469349d78cca275a537cb2b183a021c4ef4c7198e229545378d1e940329545da8a01125a2eda623cbb5183e2f4a4d5c6ef0e5235ba4bdcd5f1a0a375a4f9c93f1aa5272e6138a6f1869) (q (ReplayFast.packedGroup 6 0x271c4e28c68988b14dc4e58bf8949f11145274b93972630746228bb51a9a301c5e589d7194e2d1c5fc4b9397962b8c5da8d4d180e275c6538a1915de2fe45c98bb517f22f2c6a68c07142a2b8c4eb8ca71422284c66482a3173635925c9cc8f0c46125c5c98948979711a45da8c1d179625446a68c07183a31145378bb517f2089c5a3cadf1a662d1c5044951976a2fe45da8d4d180e29bc4a88b2715be2fc457c8d6697e328545f8495192a237b44c48a009bdb2ed46f68b9715be280c623837317b627e46008d4d180e28545fc8b4b14de0f3c66482a3173628225cbcb9712a224ec5004b9795be2ed46f68645125a2e5c52a8ab314062ed46a68c07188e0dcc5ed8bef180229bc5da8d4d180e2d2c50a8a2d1ca626d45f88bf8945b2ed46a68c07169628545168b9f1736002c1518a431ae12ace5598acd14012fbe5da8d4d180e28545f78a6f1a912e5e5da8d4d180e285460e8b9717ce2fbc56f8d4997f21cbc1138d4897cf2b7c5da8d4d180e37b45018c4706e62f6c600888f16962f9c1518b9b15f2359a6a6cc1d12a211a44c28d4d108637346f68c2b176a24b44a88dcd1bda26146a688431a3e2e1c2948a5506e2259c5ac8b310ce6262a615cbcb185630ba68fcdcd15ce2bbc5da8ded125a2c9c68f8b3108e229544a68bd118a230544fc8bef15aa2dec4da8b9f0016358c3788dea9a3f347c5938dcd15de2ed46f683711a9a210c4b38951130a24b46fd8a631b1a2c5c0ae8a0b14a937366a6884312ce25444c28bb5125a30746e68469167236041e18abf19de17e46158cf299df2f2c6778c1d188a26f4623837317b635fc6008c6d084e252c60e8c4519e2001c4bc8996937b2b8c4de8e0499df29542948bbf067e18dc6798cef1712280468d836312fa304c4af4cf192962ed46788b8e9aff11a460e8b391b022afc4a883c3130a347c4158a011afe2eb468c856316362a3454388c31a4d36062348bb5183a2ce46228d4d1086259c4a88985125a37346c0833f1332266c2fc8a55179628f45988c4706e62ed45938d1f1b962584573800712f234ca51eca3d0ce62e9431b8a0102fa363c456842d1826257a51ec9bd15ce3814623837317b633546008a3d15e62f926c0c469183a2ce467989511a9a210c6fd8469176a307459c8c45130a24b46e68d8108d230746158bcb15ce11a460e8c2b1796252c5938c4706e6381466a8a3d15e62f4400389791a65360652a85290b52280455e897d19de2e2468d83631826257a4b0cb8f19e3130c5fc4cf3956a3534421896712a226146048b5914022a4c55e8c9b19e633c46c786110522258264dca93130a259c6048c9b066e1d446c04d4d976a24b460e84691a9a2954614890f164e347c6158bcb15c6373c57d89c09b9f31147028469183a30ac5e58ae315f625444c28cd51b9e2f4400389791a65243e4878469176a30746898c1f1326270c5e5892d1a9a295457d898a9c0b2fbc4da8b9f00162c2a4c5c94d1315243e60f8bb51a26264c2348c1d1672270c5e5892d1a9a295457d8e05121d344e6898abd1401344e5da8c1d132a311423489c3179624b46a68a5515f630a44a88985188e0dcc68983c314023624195817d13f2372c66a89971b9e2b8c57d88f117ba26f464649c39852259c4a88985183e270c5da892d1a9a295457d89ef1852259c4a88985188e0dcc60e8c1f08d234545da892d1a9a29544b38c1d183e11a45258b21183a25444ca8ab7078631146a58bb5125a353452a8afb188e0dcc5ed895115562acc55786ef194a38940058bff147a0da40e98db118022aa45004d4b98522ed460e8995188a254455b807f1a9624b46a68a55130a311c1b98bdb19222cbc596859514022fe46c48aa9065627e466a8c0102ee117c4038adf174236ec2098cdd15a5292e59c89931496280c5508aab155e1bbc5908afb12a226146238373176a24b4712800b0c2a2e7c5ff8a171b0e29cc57a8a3d176e099c6c44d159a2a2ce44c98a4b14062a845558a9f155e1bbc712800b0c2a2e7c5ff8a1714e628f462588f5001e2edc46189b8938730246178a0113262af46c487511a2926e657a89b89a2b2adc6894a17988e0dcc5ed8bb5125a254450b8bf9176e201c6c48d8306563452652cbb5125a353452a86ef176a24b46a68a5515f625444c28e250c2a2d5c67a8b510fa632940e489c31402311c1b989511b122c341958bc7144e27e25ffccd517fe281c5f74cdd92f2337264dc967130a0a445ac4bd19296311c1b98bdb164e347c5e88c8c98532ed44968d4d14aa30742348b311852326c2998bcb12f62c9c68f89c092f711a45da8c1d185214cc5e58c9b166224b46a68a5512f63814487497b985211a45da8c1d0a662f2c598892d1a9a29544a6898a93832b9c5778c4706e62f6c4a68c51191a109c6008c1513f22fbc56a8b7b0de226d46f58b9f0016358a487cb1112ce292c555890f188e0dcc5ed8be30a0a30e45e18d5f19a637344de8c5113822df408b897a9c0b326c4b38a4b155638124c5c9bd1936259c5258aab15de311c1b98bdb18a232342138c01138227e24a6c00712f21bbc6204c2996622ed44968d4d14aa311c1b98bdb183a254460f84691852264c4cd85f917962534500898b176a2fe42618a011a1a343c623837317b62c9c4be8b751802109c4e68b8e96eb2b9c6238373182a) (ReplayFast.packedGroup 6 0x315460c8c391466141260ccbc316022f146384c2188ca30825b6cd6300162e7c519850518722f0c5b68bf49ac726a4571896d12de2bf462f8d63160630645f5884908ca31824d4c57f0a323072718cc551c6231c2610c57d135a3082670cae31726358c478897917ba338430a89a914e62a446384ce199c231c45da8bfb1b7e130c5568c050c623192548cdbf180924a64dd8b930ce624c42478a4917c230d2527cabd17f52f864c28ac512ce2e1c604892d149e2f825c9c10518e125964b289bb15be2e4a4b2cbeb118625942f7892915222b9c5938c7113022e941488ceb12362a8c6be4ae797d62b9c19f8471125a30d44618adf1a66265c5568aef18e22ed460e8911119a30b426181770016319c69f8a5f1801265e5f58ae7067e11c44968c3515be2cc46998beb0bde265c58f8a771606317c0058b9f1b8d297e0508a5e932f32344cb8007030a34844bc815514552b9e63888c312522fac2f789651a662604604897d15ce2c9c5318e371522269c57e846f05222cdc6758af916062ad44968c351b52278c5658b5b1acd265e2bf899694bb146467d8a5c9a67230c62a8d33137631c448d8dc29a672b7c5c94df19be2052c0438c1d17a538761958e1c97272ed43978227172618945cf8b9b19fa002c1518d331291389e1138bb499fb052c0438d009703059c5da4ae98a56390c5748b8095d72bac5658ae715de33f25c9c2271ac924764c08b5312ce2a446e187ab123a2d641488cea93af2ae43d585f9165d326e4eb8c9a923324645c94c2f93ae30ba701ce031725387670e8b929b7f36fc5c94bc5978a2e4a718ce311725370e6e18b9295832b045c94bfb97f62e4a6fdc9d71bf5274e4e98e26953b2a745c94e3793ae38da711ce23172537be6f78b9294ef2f2c53b4d7d9afa2e4a6e2cd551b892de65bc8dc4987b30f466a4c01980237126d4ca4f1b5133b66768b9299d733ac5c94ab193ae2ac25c3c9d7170d29265278a48965f329c597495f949e257a630cbcb18c130865e58c20980f301c5324a6393ae298a604c9d718112d664eb8b58974b275c5d24b3793a62cda4f1cdc5146635544f589e30a562cac58b84650bde16445bc8a19181627243a98219020633146928b5e965737144eb852b1aaa28cc5a98967165627ac4b18b291b0a25dc6384d8593ae230c494852b1466141461c8bc316a6259c5958a9113d6258c4c88d850c4a34b45358a4717da0a445df4b29943230d44e48a47067e2efc6048b290c6e2c9c6388c27181625dc55880a11b0a315426186e1020d28662828c391786364c6cb8dea94d729ac6d649eb9b8a27ac4b18a19132a28545108a25158a31c44dd8967176a354c5f58b0d1186233460b89d71b8a2c346a98beb176a2b1450a8c711376259c4b183711c6e11c458b852908ca16445ac8d5516f2302c59387ab052e121c10c8c55198a2e6c4ef4c17967a24b460b8a11146635542828c391786364c6e48dc5162e11942f78b0516f137266e488cd0d9e07fc6ce8bcb12da25bc4f58b9f16ca188c0098cbd160629dc51f8b1f135a2b9c5064dc99bd6297c49480a1043229ac6d684451b9129ae4e9894317561fb45354b059bd6059c5824b0d9726354c5f58bb5142a31c44dd899512c62c345d789d7158a259c4be832b1466141461c8bc317ea28125d7cdc318aa201c4098baf19f21892586cb93176a285463889bb100e2c344eb8d5317d62b1450a8c711376259c4ca896312fa2c8c5c989d718e225f44bf8bb5100e354c5f58ac5142a26ec4b38a25144228a44ca8a1912c636fc5fd85291c6e302459e89ad182e204c5d789e7160218945cf8c05178633d45a8862318722b3c28284e312292c8e519850518722f0c5808a04961b370c62a8813175e33e43124bf59b262fd2502cc35125a0dc45024d5393ae285463889bb158a265450c8963135231543d58c2f167a305c4a18d5313ae2e4c6e28c71132a286450a89bb158a26a462a87ab12c630bc59e8c171b862c345da88c314222f140cd8d5516f230141b48167052e11345918bf31931354e6a98bc3187214144eb8a33142a26ec5628a1912c631546238c2f122a2cf45b18bf9100e360c67c862493532ed45128a21100e26a44098baf0c4a2e7c3118da31592323a508ca4f12e625b45084b419b8a2e4c6aa8b4116f126a640989df15ce18c44d44923924635146bb49239246227c65b4b419582301266accd51b8924b65a0892c9b8b37146cb89ae9b8b371456a8deb17b230545404dc59186371252fca5f17b6302c1b98c3512de25cc70d4bcf979e24b26c9c9431b252b963f48ae513fa35aa5d8c7ab18e12a365468bb096832d045b14a1398f635c25a0cb41167924465c989810c322442508c93106561982647cae71596323c26186d51a022bac67e4ca7863e2e4a4ebc76717252f2e41a8b92980f096c5c94a5f8d462e4a527c3df1725274e3238b9397262b12712ce2513a635c2591c52b16452976571851918bd30b62bf8d3296c32b0c0058b60960b2c146164b81801635ba4c7cbe30a092d0650c8b40983b263c60e4991932230724d6c9ad1839246603e8918945714646b84997932e2b8c4788bdd145526be4d78b8115aa29724fec9fd149d241e4838a5e9c1f08547074d4d898609dc5c74ac3938e27145614bb593962fe2623cc4718e238c462a4c699186))) (q (ReplayFast.packedGroup 5 0x2b924b8cc71166237c44dd8bb112e2250c6238981158a259c6e185ef1811370e4c08dc31536259c6048b590a520a4448e8923153925c64b6897115761e2c6038a9f165d311e6238c71199226ec50a8bc313be31545498bc51601285661c8a330a0933265da8cc9142a26447138df1168d33265da8227176a201c6648b6515f22e42664cbb5079e1eec6f88cc899a7334c48c837317b62dc24c7c98f1abd246648c894317a61bbc6b789c90e52106c4d5800b16ae2b0c1d18cd913662ba24d5c9431ade27245e989191c8626aa6b7ccd31abe2f0c4a18919187214145e986ef1c8635bc67c8adf18be29246698d5f1786250c48c8c390a0a2f4c3778e4318be23c45198a690c2a27ac4a1891919a6357c5e18c390a0a2b8c5f186ef17a6390c61a8cf914e6230c602868f001e327c5e78a449493002c48a8b9f1492389c4da4d6f8c2a35ba571c6ef17a6390c57189df122a31142138b0b13922bbc52e4b0b95c62c2c478897917ba32346a68af119b52dc65f1850518722f0c6af491999a6357c5e18c390a0a2f8c5198bdb06e62fac6238bb5123224545228b711bfe0c4c1d184451a39311e4ef8c46931f2f0c4c78c38957b115c1cc8d009c6f26142948e369313262455e85a919d92f3e5e782751519387655c8e1c9293169c6f549df9492389c6f88bb513be2d1c3128b9b05462522524c9bb1492284c5718a9318e1284e5248c3517a626ec5098b5315822fac7218d6f00162b0c5cf86151376292467f8a9318e1284e4dd8a4914262e4c4988673186a123c5f049c7938e27144834a13918629244dd8c711526284c561800a942729245e9815514252a4e4c08c35172631546238b5312ce2b046178a93125a0bbc5584c1d88ae0e6460e4a499492272c6c98bc3187228cc28249cb939637ac2d38b3299ff33fc4f24b3389be2cca524c9bb139629245998a4912862eac26f8c68939726ec4e5896f12da308460c89cb1b26358c60c89cb1b262f0c61c850517c626ec71889a919c1358e5e18c3914661412610cbeb1842358c5b6800b1252230c5614c21984231524e5cc71186a26ec5c98981139619cc527892d170e2b124e5cbd3139630d457e8b1116a62b045f58a931c8605cc62a8ae3188223c45ee8af31681306657e89bb162230644948dd698332d4c60c8bd3186a26b45718c7b15822fac0b98c4111e22f7463889cb16822bce579863114192b065c98465158226046384ac192ce38dc604833f125926b65a98967172631546388981152611944d68c0895272f4c5b18c3516a6259c5c98a93178a26045608c2f125a2cf42fc8e0316b20a445f689571b220cc46ba4c1996da) (q (ReplayFast.packedGroup 4 0x2f0c62a8c71188e2e0448a850518722b7c5e1897d13762de44c28c7b158a28445da8bd3100e204c5b18d651c1e25c45a38b3d0c4a2e7c0038d011c6e002c5c78aeb17d636bc3188ac898ab31545d88c7097032e0456f8a0915be31ec5cf800b02aa35c2504ca0917692ec64be89bb176230bc70e8b01186930be4be89bb158a2ec46178ab512592e3e5da8b8f191a130c577899092e325c44bc8b9b158a2b7c64b4ab592fa26ec5d88ac5156a2adc70185f9193631c24becbb5100e25f46f88af917222fc45a3899094232844580497d844e2ed24b8cc7112e22fac6f889bb16622614294897d1812259c562497192e2082c13b899098f725c463d89a917a525f66f889bb12fa259c562497d966225f44c48b311be226ec294898514c625b461a892d06e22b124b6cdf1137614a44b6897312bd242e4858be30a09242e4858c391785242e485893f1b15334e6698baa9b3f367c6354971958a25c461a8bd31be226ec62a8e4317d6388c4c08c709c4737c44dd896717622cc46238c09185e31c42f7892d1c06388c37980a91b86275a4b8c971183a2faa4b8cac518aa25c45988df113762ec44b38b25187214144a18a32964b2c946f889bb18aa2ec45988bc317ea364c4b28deb18e22ae45978b1f010a2b946d64943930a14a46044ae5839e) (ReplayFast.packedGroup 3 0x158a334c6e28be30a0a30e45ed8bc31c4a2cc456f88c31b2e14ac63b8625063a2e7c0058155170a2af467e8a7512922c0c4e78c01089a393c61e89d31bf634146f58a37150a2ddc6f78a549c4b2f6c7128b9f18ed334e5f1850518722f0c56f8cd31b3d31de56f8d9718ed34166cb8deb170a341263bc52b118631dc5ce8c01129302c4682894897b72f6c4c74dc597b637125f1cbdb17c530f66238c3c98032f6c6004d9f9b3e242c6af8b131bfe2d846828b7d138d38960058adf1c49242e5ed890a9b3f367c5edcbdb188f311c1b94b7d8de218bc5be4c47988e25f44dd8b81122a2de428289851872))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001002040182049000000000040440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001002040182049000000000040440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  exact peel_all [9,34,58,66,102,106,114,156,159,162,169,175,176,186,193,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b96,b102,b117,b121]) rfl
