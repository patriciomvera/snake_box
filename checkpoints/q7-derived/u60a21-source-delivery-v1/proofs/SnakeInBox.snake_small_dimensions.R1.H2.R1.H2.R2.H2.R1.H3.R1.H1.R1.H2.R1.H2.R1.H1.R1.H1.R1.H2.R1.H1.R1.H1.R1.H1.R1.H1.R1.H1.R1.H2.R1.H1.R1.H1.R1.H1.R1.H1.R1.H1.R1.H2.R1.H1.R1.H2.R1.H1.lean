import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 134702322327605)) (leaf 52232775721031)) (.fork (.fork (leaf 118208171532423) (leaf 140202699514015)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4555263) (leaf 56154801)) (leaf 47833655336967)) (.fork (leaf 123709890896077) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 70926620958809)) (leaf 70926889607285)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 30239724199943)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 58219437)) (leaf 18144022437905)) (.fork (leaf 83022322917507) (leaf 4342085))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1084492905179650891422031331382)) (leaf 4227353)) (.fork (.fork (leaf 42334217707533) (leaf 437468783299)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4563499) (leaf 72019286745091)) (leaf 135804116164759)) (.fork (leaf 4210951) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1109252612881106658073752371264)) (leaf 693292364427837485998026178568)) (.fork (leaf 53330676293663) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 48934106112023)) (leaf 470758843163)) (.fork (leaf 136905372803273) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 34638307647519)) (leaf 35737416605737)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 54843921)) (leaf 4506063))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1084509830141125496230477217846)) (leaf 4342043)) (.fork (leaf 4588027) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 70927023743041)) (leaf 4588031)) (.fork (.fork (leaf 137997233119323) (leaf 58384767)) (leaf 4522493))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4571571)) (leaf 140204444672231)) (.fork (leaf 841863304062539150880236142612) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 72019286777859)) (leaf 4497955)) (.fork (.fork (leaf 461496689413) (leaf 54499815)) (leaf 58384727))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 822053844696854088489839919116)) (leaf 55056939)) (.fork (leaf 53332287348809) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 85222151577731)) (leaf 4292939)) (.fork (leaf 4235779) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 46173003905)) (leaf 132505178595473)) (.fork (leaf 713101822022495500225963294736) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 48933972287513)) (leaf 615)) (.fork (.fork (leaf 67626206978075) (leaf 51132458688581)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4489645)) (leaf 436126442177)) (.fork (leaf 29138736029701) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 123709085573325)) (leaf 139103322218701)) (.fork (.fork (leaf 59929625469003) (leaf 4489665)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4571543) (leaf 15971647750865510403)) (leaf 56138415)) (.fork (leaf 55073325) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 56695539)) (leaf 4505993)) (.fork (.fork (leaf 469013799703) (leaf 141303419248833)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 51809779796) (leaf 454113813233)) (leaf 134705544077493)) (.fork (leaf 105015642808479) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 841863304062557166928214507588)) (leaf 35737953542169)) (.fork (leaf 4325729) (leaf 4358465))) (.fork (.fork (.fork (leaf 40132468775) (leaf 53332287234073)) (leaf 463241732871)) (.fork (leaf 1059748007188411278803332268172) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 96210421899279)) (leaf 54303183)) (.fork (.fork (leaf 4292909) (leaf 1158785629363652716749034913876)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 14844950634499)) (leaf 445254361817)) (.fork (leaf 631) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 99517816152117)) (leaf 53331750412361)) (.fork (leaf 4522451) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4424185) (leaf 64328745918563)) (leaf 25839664226311)) (.fork (leaf 138003407855771) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 42280214599)) (leaf 54876693)) (.fork (.fork (leaf 100617059377319) (leaf 70926889590881)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4325659) (leaf 16084304263614980227)) (leaf 1153833264669796396540917596242)) (.fork (leaf 112711552868493) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4243717)) (leaf 114912724066449)) (.fork (leaf 4473319) (leaf 4243789))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4211031)) (leaf 1119161876109595754168954421316)) (.fork (leaf 132507057627309) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53328528793617)) (leaf 4424165)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 57629541)) (leaf 57269049))) (.fork (.fork (.fork (leaf 673) (leaf 4538765)) (leaf 866625127531766708720460546126)) (.fork (leaf 136904298930329) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4522393)) (leaf 98416693764227)) (.fork (.fork (leaf 57662313) (leaf 138003542139035)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 135804116164807)) (leaf 4489727)) (.fork (leaf 30238247673863) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 68725987057749)) (leaf 136905372803303)) (.fork (.fork (leaf 92918464454791) (leaf 4292941)) (leaf 4538755))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4342039)) (leaf 101717107974313)) (.fork (leaf 128107132035209) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 451026428647)) (leaf 1005271996146377638875499642902)) (.fork (leaf 35737416622125) (leaf 56711925))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4440501)) (leaf 89620063739907)) (.fork (leaf 665) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136905775440055)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 58384705)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 67626072694811)) (leaf 673482905652376172523805573128)) (.fork (leaf 52212482138) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 101717107974297)) (leaf 4260193)) (.fork (leaf 44) (leaf 4211015))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 34636696870927)) (leaf 846815668756404478836625424406)) (.fork (leaf 55530505150469) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4391293)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 113811198697607) (leaf 127005338427527)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 57285435) (leaf 62126769446957)) (leaf 1049843277800734667185996464168)) (.fork (leaf 132506789388457) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 109411541508227)) (leaf 46843117578)) (.fork (leaf 693292364427837485998026178580) (leaf 4522461))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 140204310323383)) (leaf 4309293)) (.fork (leaf 123709622493385) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 85218258280459)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 130307497500845) (leaf 4309347)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53286355050)) (leaf 469282267927)) (.fork (leaf 4358441) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 127004935774343)) (leaf 57088803)) (.fork (.fork (leaf 99515801968661) (leaf 140204577906811)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 649)) (leaf 4505997)) (.fork (leaf 4424105) (leaf 141303419363537))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 54712833)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4210971) (leaf 56515293)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1178586625400023222798062420060)) (leaf 56892171)) (.fork (leaf 4473335) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 688339999733990172990103502854)) (leaf 4530727)) (.fork (leaf 44535523123217) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 812149115899509319876720754696)) (leaf 792339655980340863884071403552)) (.fork (leaf 455456154355) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 66527500738633)) (leaf 135805189939383)) (.fork (.fork (leaf 51407077454) (leaf 633)) (leaf 4555191))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 123709085556937)) (leaf 127005875314855)) (.fork (leaf 121509793800269) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 708149458509379421723259224078)) (leaf 4440573)) (.fork (leaf 14844279480323) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571561) (leaf 1049843277800703140339202981928)) (leaf 970605442699177659059233914888)) (.fork (leaf 48934106505241) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 53332555735117)) (leaf 98)) (.fork (.fork (leaf 4473239) (leaf 871577492225609516479219892256)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 2163392811492445440261135065858036871672676356)) (leaf 452368769771)) (.fork (leaf 99517816021045) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 1163730740281207899548793618518)) (leaf 96210556149799)) (.fork (leaf 31339638497305) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 119311441272983)) (leaf 41877512257)) (.fork (leaf 792339658304644129070137081888) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4407687)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 42682916941) (leaf 53762445)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 35738356146207)) (leaf 87421443301511)) (.fork (leaf 57613155) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 136904298930391)) (leaf 44535388905541)) (.fork (.fork (leaf 55528894341157) (leaf 585)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204578889967)) (leaf 96218475782191)) (.fork (leaf 59928820162629) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 66524816023605)) (leaf 62129453998121)) (.fork (.fork (leaf 623) (leaf 112713163448397)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4260137) (leaf 4358445)) (leaf 136905372803301)) (.fork (leaf 141303956250817) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 55531042054213)) (leaf 62129454227497)) (.fork (leaf 4374789) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4391269) (leaf 4243781)) (leaf 4358451)) (.fork (leaf 101716973658265) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 54155709)) (leaf 68726792233005)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 137997098901595)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 438945358537)) (leaf 4473241)) (.fork (leaf 70927023825015) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 16084238292916330507)) (leaf 57730333810761)) (.fork (leaf 1049843277800734667185862017064) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 141303956119769)) (leaf 74225826193411)) (.fork (leaf 4243835) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 96211495690287)) (leaf 4587977)) (.fork (.fork (leaf 106115691372719) (leaf 123709085573321)) (leaf 4325717))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 851768033450251791294591041560)) (leaf 4391251)) (.fork (leaf 70927023611969) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 40266702889)) (leaf 45631544647683)) (.fork (leaf 96214716899371) (leaf 42414448713))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 443777786579)) (leaf 72018749874179)) (.fork (leaf 1228113899115955198964373258352) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 26941189365801)) (leaf 4571527)) (.fork (.fork (leaf 107211712913411) (leaf 120406926254107)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4522453)) (leaf 822024830477183337389646970892)) (.fork (leaf 4243811) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53331750363153)) (leaf 52822711)) (.fork (.fork (leaf 4440475) (leaf 4407779)) (leaf 681))) (.fork (.fork (.fork (leaf 43756789853) (leaf 457335431929)) (leaf 871577492225609516479488393296)) (.fork (leaf 935920755438411884356153589818) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4292929)) (leaf 29140078370853)) (.fork (.fork (leaf 141304224751841) (leaf 89619258433539)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 55450203) (leaf 625)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 119311441764563)) (leaf 439079592649)) (.fork (leaf 69823216672815) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 57056031) (leaf 4473303)) (leaf 125909315919971)) (.fork (leaf 52883652708) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 693292364427837482149534138376)) (leaf 70926621122649)) (.fork (.fork (leaf 4276503) (leaf 135805726941411)) (leaf 4522391))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4538849)) (leaf 931005867666333555936184696888)) (.fork (leaf 110511187435657) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 762606125262424593148619816980)) (leaf 58006419)) (.fork (leaf 117111747322053) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 58384741) (leaf 55040553)) (leaf 31339772813337)) (.fork (leaf 37934560485379) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 92919001391241)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4276505) (leaf 458677773053)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456857) (leaf 461630923525)) (leaf 4596271)) (.fork (leaf 4211023) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 66526963769429)) (leaf 58384685)) (.fork (leaf 25840603750407) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 135804250415303)) (leaf 4522389)) (.fork (leaf 4309265) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4342021)) (leaf 24740152582149)) (.fork (.fork (leaf 4227361) (leaf 4465183)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 54139323) (leaf 57990033)) (leaf 4210999)) (.fork (leaf 120406926319643) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 140200686117023)) (leaf 53332690001951)) (.fork (.fork (leaf 99509896388629) (leaf 56924943)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 4342041)) (leaf 85218258313243)) (.fork (leaf 48856629288) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4407683)) (leaf 457066963705)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4309255)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 43435608825863)) (leaf 111610833232003)) (.fork (leaf 4538777) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 1049828770395719859609753681960)) (leaf 53332690018385)) (.fork (leaf 128107132035271) (leaf 4276579))) (.fork (.fork (.fork (leaf 4538769) (leaf 5021876)) (leaf 139104127393965)) (.fork (leaf 4440461) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4571565)) (leaf 5014110)) (.fork (.fork (leaf 130303739125805) (leaf 65427317907527)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4506097) (leaf 107212249784323)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 118208171548823) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 441898509007)) (leaf 87420906365063)) (.fork (leaf 140204578660475) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 56875785)) (leaf 118209782210711)) (.fork (leaf 4506001) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 100615985504407)) (leaf 46732801122309)) (.fork (.fork (leaf 44535388905489) (leaf 53332287348761)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4292891)) (leaf 841863303177095435342177665044)) (.fork (leaf 136901614297269) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 35736342749209)) (leaf 4588001)) (.fork (leaf 66527500738601) (leaf 53401953))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 58039191)) (leaf 4268551)) (.fork (leaf 1129071441495703231432567619656) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4292961)) (leaf 66526426767385)) (.fork (.fork (leaf 4374801) (leaf 4374849)) (leaf 5218911))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 118209782145159)) (leaf 141304224555201)) (.fork (leaf 58384693) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 48934106603545)) (leaf 105015105675311)) (.fork (.fork (leaf 48051224604) (leaf 4555257)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 30239724216359)) (leaf 1143928535577245169356555534414)) (.fork (leaf 130) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 132506252353741)) (leaf 68725718556749)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 1105924)) (leaf 4276563))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53221707)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58399683) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 50064736314)) (leaf 136904298930377)) (.fork (leaf 124805644050563) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 106115557138605)) (leaf 54680061)) (.fork (leaf 35737953558581) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 455858856691)) (leaf 58186665)) (.fork (.fork (leaf 4473317) (leaf 4538845)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 141303956299993)) (leaf 4399639)) (.fork (leaf 4227405) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 466060649233)) (leaf 4587989)) (.fork (leaf 53332689936415) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 72018481422339)) (leaf 52232238784583)) (.fork (leaf 85214231748619) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1025081454921766890906921844766)) (leaf 95111849811981)) (.fork (.fork (leaf 4522423) (leaf 980510172086854270676569718796)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 54352341) (leaf 53331750395921)) (leaf 123709890928845)) (.fork (leaf 101716972740661) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 57730333745221)) (leaf 4358525)) (.fork (leaf 128106594902153) (leaf 56498907))) (.fork (.fork (.fork (leaf 53017886822) (leaf 643)) (leaf 1178595087991454503742496538716)) (.fork (leaf 58384647) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 69825498701903)) (leaf 134705007239381)) (.fork (.fork (leaf 55614063) (leaf 4456841)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4309295) (leaf 45099130993)) (leaf 131407277777123)) (.fork (leaf 4588017) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 141303956250849)) (leaf 124808194449539)) (.fork (.fork (leaf 53795217) (leaf 473711993635)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 53332287348821)) (leaf 4227333)) (.fork (leaf 4210975) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 42951385169)) (leaf 127008023044231)) (.fork (.fork (leaf 4571573) (leaf 713101823203226734181224775704)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 54696447) (leaf 4440571)) (leaf 48933703852103)) (.fork (leaf 4506031) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 881482221023039860632889884708)) (leaf 127008023060679)) (.fork (leaf 57105189) (leaf 4440451))) (.fork (.fork (.fork (leaf 4571585) (leaf 125908377215173)) (leaf 67626341195803)) (.fork (leaf 458812007165) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 96216999387271)) (leaf 4538839)) (.fork (.fork (leaf 7194383321030331514884) (leaf 132506252353737)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 455724622579) (leaf 66524279136309)) (leaf 66527500640329)) (.fork (leaf 1158785629363652716749034520660) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 891386950410734484999266664520)) (leaf 70926620958785)) (.fork (leaf 1247920940039705221736103870584) (leaf 4235779))) (.fork (.fork (.fork (leaf 4538779) (leaf 577)) (leaf 473980461859)) (.fork (leaf 140204713140347) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4555259)) (leaf 52229017165851)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 732911281978543932467369508872)) (leaf 172))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 469148033815)) (leaf 1148876064014398190837610709072)) (.fork (leaf 140204578824383) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 53332690001999)) (leaf 120407194820635)) (.fork (leaf 4489725) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 69823216607263)) (leaf 4301323)) (.fork (leaf 68727329169461) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 141304358969585)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 123709622493337) (leaf 140203907735783)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4506029) (leaf 1257824460501553204927940493436)) (leaf 53330676293649)) (.fork (leaf 4522431) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 931005867666333557035696324664)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 140203907735727) (leaf 55531042086981)) (leaf 4342113))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 136904835915945)) (leaf 136901614280857)) (.fork (leaf 141303419248849) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4211043)) (leaf 53778831)) (.fork (.fork (leaf 21441483431939) (leaf 99517815234611)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4588005) (leaf 42334217674757)) (leaf 99513654485013)) (.fork (leaf 132505178595533) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 139105067032699)) (leaf 140202833862815)) (.fork (leaf 45636067449) (leaf 4374825))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 141304358904033)) (leaf 14844816416771)) (.fork (leaf 61026049810471) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 945862961526514563876414799934)) (leaf 4407759)) (.fork (.fork (leaf 4243837) (leaf 70927023824991)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 46574649350)) (leaf 114912858317001)) (.fork (leaf 4489693) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 39058595863)) (leaf 136905775440087)) (.fork (leaf 70926889607261) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 46734412161093)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4342047) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440541)) (leaf 132505178546321)) (.fork (.fork (leaf 58203051) (leaf 136904835899561)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4424089)) (leaf 4325755)) (.fork (leaf 53959077) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 131403384938543)) (leaf 4391289)) (.fork (leaf 1005271995260933923337441165334) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 4555261)) (leaf 4506085)) (.fork (leaf 56531679) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 467671458581)) (leaf 55401045)) (.fork (.fork (leaf 53565813) (leaf 99509896421429)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 140204444672215)) (leaf 629)) (.fork (leaf 4432411) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 673482904471784551806394269704)) (leaf 134702322458677)) (.fork (.fork (leaf 575) (leaf 109410601984131)) (leaf 114912455614601))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023808609)) (leaf 70926889394241)) (.fork (leaf 4424129) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 123709622395033)) (leaf 4407703)) (.fork (.fork (leaf 53205321) (leaf 4489631)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 58384681) (leaf 114912724066501)) (leaf 653)) (.fork (leaf 4260169) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4473337)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4407767) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4506083) (leaf 69825364418639)) (leaf 44535523156043)) (.fork (leaf 35738356211759) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 475188568873)) (leaf 139100905971885)) (.fork (.fork (leaf 58384665) (leaf 130304812884013)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 53598585) (leaf 119311307448473)) (leaf 140200686117039)) (.fork (leaf 128108608643271) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 43891023967)) (leaf 45501833335)) (.fork (leaf 4276565) (leaf 4506087))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4522395)) (leaf 4473301)) (.fork (leaf 4473315) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 135805324288227)) (leaf 464718308107)) (.fork (.fork (leaf 444985893593) (leaf 7129)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4407727) (leaf 136903762043093)) (leaf 250)) (.fork (leaf 458543538941) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 52642485)) (leaf 4260161)) (.fork (leaf 127007083520135) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4489613) (leaf 124806046703747)) (leaf 119311307415701)) (.fork (leaf 80823433846787) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 460154348287)) (leaf 132507192074449)) (.fork (.fork (leaf 56548065) (leaf 47380054034)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008828350631)) (leaf 39035280089091)) (.fork (leaf 123709085556881) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 478275953455)) (leaf 4309253)) (.fork (.fork (leaf 64328477483107) (leaf 841863304062557166928214392852)) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 85221748859011)) (leaf 54122937)) (.fork (leaf 58384761) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4309289)) (leaf 57645927)) (.fork (.fork (leaf 4227437) (leaf 4260113)) (leaf 55024167))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 92919001325703)) (leaf 30238650343447)) (.fork (leaf 100617059360903) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 124807791796355)) (leaf 53332555767885)) (.fork (leaf 136905775308983) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1010224360840251973481320742936)) (leaf 4522465)) (.fork (leaf 635) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 48934106505287)) (leaf 99517413531813)) (.fork (.fork (leaf 47834058006599) (leaf 4358455)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4325753)) (leaf 58383297)) (.fork (leaf 68727597867061) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4506059)) (leaf 61026049810447)) (.fork (leaf 1079557465668652625655670014100) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58384737)) (leaf 53582199)) (.fork (leaf 4432411) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 141303419314385)) (leaf 4227413)) (.fork (.fork (leaf 457201197817) (leaf 657)) (leaf 53002939))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 445120127705)) (leaf 599)) (.fork (leaf 583) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 114912455614661)) (leaf 1158785629363639204299945443412)) (.fork (leaf 122609976598687) (leaf 4571545))) (.fork (.fork (.fork (leaf 4587973) (leaf 43433863536647)) (leaf 767577834835439091427274276886)) (.fork (leaf 54532587) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 432904823479)) (leaf 4210967)) (.fork (.fork (leaf 31339772813353) (leaf 69827109511223)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4227425) (leaf 123710025179345)) (leaf 454248047345)) (.fork (leaf 99509359501333) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4374811)) (leaf 134705812644067)) (.fork (.fork (leaf 136905641205941) (leaf 4227381)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 96211495673871)) (leaf 53332287332425)) (.fork (leaf 56908557) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 119310501748873)) (leaf 54494462076)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 66528305913909)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4292989)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 990405230067978467210733617168)) (leaf 4407783)) (.fork (leaf 141304358969569) (leaf 4473289))) (.fork (.fork (.fork (leaf 49796268086) (leaf 134705544192197)) (leaf 136903762026697)) (.fork (leaf 871577492225609516479488393248) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 70926621139033)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 54663675) (leaf 836910939368709853920291733522)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4489713)) (leaf 461765157637)) (.fork (leaf 4424133) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 55974555)) (leaf 56171187)) (.fork (leaf 58384725) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4563499)) (leaf 4440493)) (.fork (leaf 4555201) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1158785629216065251710269030484)) (leaf 132507192058031)) (.fork (.fork (leaf 70927023349823) (leaf 931005867666333557036501762104)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 141304224686305)) (leaf 4456953)) (.fork (leaf 16079734143533146123) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 139103322218709)) (leaf 4407743)) (.fork (leaf 4211071) (leaf 4325687))) (.fork (.fork (.fork (leaf 44964896879) (leaf 53331750412305)) (leaf 4407803)) (.fork (leaf 4538783) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 136905775325399)) (leaf 434515632827)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 464584073995)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4538837) (leaf 69827243663455)) (leaf 141303419347153)) (.fork (leaf 4325697) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4456951)) (leaf 35736342749201)) (.fork (.fork (leaf 464852542219) (leaf 4506065)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4407775) (leaf 4571575)) (leaf 671)) (.fork (leaf 4497955) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 127008962797667)) (leaf 4506061)) (.fork (.fork (leaf 62125695672361) (leaf 132507057823917)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 42145980485) (leaf 767577834835439091427274276902)) (leaf 52231030431771)) (.fork (leaf 62127843385361) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4358523)) (leaf 4342049)) (.fork (leaf 443643552467) (leaf 58384695))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 68726792429613)) (leaf 46440415236)) (.fork (leaf 100615985488007) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 118210990497927)) (leaf 53331750395977)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 118207768879239)) (leaf 55827081))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4227369)) (leaf 4407799)) (.fork (leaf 437334549187) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4473305)) (leaf 846815667870933741150711365654)) (.fork (leaf 50601672770) (leaf 4424073))) (.fork (.fork (.fork (leaf 122) (leaf 1247920940039705221737177874552)) (leaf 123710025162911)) (.fork (leaf 105015105871919) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53385567)) (leaf 58384717)) (.fork (.fork (leaf 132506789404841) (leaf 106115288703129)) (leaf 5021748))) (.fork (.fork (.fork (leaf 56367819) (leaf 673482905652448238364382052364)) (leaf 4555235)) (.fork (leaf 473577759523) (leaf 121510599237781)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4522495)) (leaf 4522491)) (.fork (leaf 641) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4440533) (leaf 693292363247137775041065943048)) (leaf 55433817)) (.fork (leaf 80814775779332) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 131404458745903)) (leaf 4522421)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 18144022454287)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 76424849481731)) (leaf 110512261111943)) (.fork (leaf 464449839883) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 2698708711537573147103288501221146424141955106)) (leaf 40669405231)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 47832447000599)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1124114240803434059977488121926)) (leaf 132506789159081)) (.fork (leaf 46734143692805) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4424137)) (leaf 645)) (.fork (.fork (leaf 105014032031895) (leaf 4571567)) (leaf 51132458688525))) (.fork (.fork (.fork (leaf 4325757) (leaf 4555237)) (leaf 53942691)) (.fork (leaf 53331750035473) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 26)) (leaf 639)) (.fork (leaf 56187573) (leaf 47245819920))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53025075)) (leaf 87421577486363)) (.fork (leaf 473846227747) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4465183)) (leaf 96217938911367)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 34637770743847)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 470893077275) (leaf 87421577420827)) (leaf 985462536780692576485103419406)) (.fork (leaf 95117218521101) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 1238016210762704572061983604852)) (leaf 443509318355)) (.fork (leaf 95115071037453) (leaf 55777923))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1109271653573455062323789299776)) (leaf 455590388467)) (.fork (leaf 101716973494325) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4211039)) (leaf 4391267)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 1262776220732490710621275799678)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4292973)) (leaf 95115071070253)) (.fork (leaf 655) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 57072417)) (leaf 4276521)) (.fork (leaf 53823291506) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4588021) (leaf 4268551)) (leaf 4325655)) (.fork (leaf 4391241) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 679)) (leaf 141304358772929)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 125909316690019)) (leaf 54335955))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55630449)) (leaf 4358529)) (.fork (leaf 130303739076653) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 140204578824415)) (leaf 66526426865737)) (.fork (.fork (leaf 127008828317795) (leaf 4473257)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4571523) (leaf 139104664461493)) (leaf 53331750412365)) (.fork (leaf 4555177) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 137997233135739)) (leaf 99509627953173)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4407695)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53328528744465)) (leaf 42336097181701)) (.fork (leaf 96218744217647) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4588003)) (leaf 955748349207967563039883952259)) (.fork (leaf 58022805) (leaf 4440517))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4366867)) (leaf 732911280207620468745741565960)) (.fork (leaf 437603017411) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 43433863553039)) (leaf 141304358985975)) (.fork (.fork (leaf 453979579121) (leaf 110512261243017)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4227393) (leaf 58384671)) (leaf 105015105904687)) (.fork (leaf 4407711) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 47830836387863)) (leaf 69827243532351)) (.fork (leaf 53008689) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4342101)) (leaf 4456945)) (.fork (leaf 48933703852101) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 648721082183211673325238550535)) (leaf 4440531)) (.fork (.fork (leaf 647) (leaf 53975463)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 127005338443943)) (leaf 91819355463811)) (.fork (leaf 4522457) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 136904835670185)) (leaf 51944013910)) (.fork (leaf 439213826761) (leaf 4227345))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 66524279119897)) (leaf 110510650499207)) (.fork (leaf 72019286728707) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3052651cc1306f23052650cc131162305264fcc130f6e198a64ecc130876198a64dc703010132663378c12992f1c0c53e4c958e0616e2649c70309be0e72648c74f1829323e1f18c14991b013c60a4c8b948e3052644c6ef1829321e19d8c14990b305401882a89907305439282a8990327fc60a4c7f8d66305263ec2f9182931ee4228c1498f3134460a4c778252305263ac923182931ce2da8c1498e3081c60a4c6f87ba3052636cc130e5e3052635cc1306fa3052634c8b51829319e60a85531825319660a86471825318e60a828d1825318660a87d91825317e609845f1829317660a80c11825316e60a8a0b1825316660a86bf1825315e60a83071825315660a8a531825314e60a82850551314660a87cd05512bbe5778c14989f305414c8c12989b11b460a4c4b8d963052624c3111829311e38181d6988b27f435880da9887304c60a869508be154c16987cf0e15306e60d812a988320f415b4c3f802a30f61cb8524981b30342d182ee987330842a780bd053930ee48c86c90ab230cc2e0845b187630345df8c2d065211ac17783870b461264144812f187130ee16f83cf05dd30e628c81fc986723bc5df8c32986f2f0461ac8ef1867258c0fe4c2d981229ac5998b3104e606143888c0e9863308456b8ad518622b54616829c9863286c5be829d0cae1c9c05e4c2f8b762902616cc2106e602f43e587270b76195c5208b7f049630ae4e78c2b15462a9449984e901161252615cc0711d603dc403808b12662aa42744c299842153c05e829c984f1ae4610c20b184b21dc12589cf184630945528aa91841309661282bf0f2621dc19b824b1436022c5aa84e8984b03dc24a88eb180e2a8c4998b4d169e13a450d867b066e1e4a611caa71556308652e8c071266307e40388ea983b0b7c1e7845a9837114c1b9810d0f6629842ee80d5136a03bc46e4c1791de18244b1880b182d306620b84e8982f0f545dc81fc982727346094c158cee304e3d8842c9823111c59787c0981f111c5f587c0981b27b4605c981181329ac1ae4c078e06175a602c3630ad5300e44f856a980306242b54bff930a15aa5fec62b0ad52fee3dd856a97f310fc2b54bf783e615aa5fac0370ad52fce36d856a97e308bc2b54bef8ad60ab40db4bed8ad6234c0db4beb8ad60e8c0db4be98b9a198a5f3c2190cc52f963af866297c70fc43314be180be198a5efca570cc52f7648d87ee97b707fc3f74bd9807e1fba5ebca350fdd2f5637087ee97a70cac3f74bd190d61fba5e7c5030fdd2f364e387ee979719b43f74bc98ff61fba5e3c4870fdd2f1607587ee97871cf43f74bc18fde196423c4bbf8fde0a7c23c4bbd8fde034423c4bbb8fde287c23c4bb98fde215c23c4bb78ad6074c0704bb58ad60ec40704bb38ad600640704bb18ad62a240704baf8fde1fdc1ce4bad8fde120c1ce4bab8fde039c1ce4ba98fde236c1ce4ba793ba198a5d2c3d10cc52e8e331803505512e863318a2b05512e7e33186d905512e76331831f05512e6e331822d05512e66331877305512e5e1ce80a30fdd2e561ce89eb0fdd2e4e1ce869d0fdd2e461ce82dd0fdd2e3e0b380e0971b181c0704b8b849e03825c4c79b01c12e1e23480e0970b038450a88ce9707038418688ce9703038427188ce96ff038449788ce96fb03842e788ce96f703843fe839c96f30384244839c96ef0384076839c96eb0384470839c96e70dc43314b71873a15340704b6f873a06640704b6d873a266c0704b6b873a18f40704b6991d20e725b3c57f07392d96545839c96c71cc41ce4b6187020e725afc39d026e00025aec39d125a00025adc39d0b9200025acc39d042a00025abc39d0eb600025aac39d07d600025a9c39d00b600025a8c39d14aa00025a7c39d0df200025a6c39d068e00025a5c4bf036d2d2648b81b6968f07e40db4b45807206da5a1ca33036d2d0619281b6967f0acc0db4b3d8fea06da59dc481036d2ce60db8a990ad52cde0db87450ad52cd61ca81b6966706dc150856a966306dc512856a965f06dc42f856a965b10941544b2b812e0aa2594c9d705512c9e34682a8964b06a423c4b23936211e2590c65508f12c7e14d8478963b1f8423c4b1b88f217543f74b19844211e258bc1b70262233a58ac1b71252233a589c1b70b86233a588c1b70422233a587c96905512c3630782a89617095c1544b098f420aa2583c42105512c1634282a896070b241544b01902a0aa257fc2a900ee198a57ec66705512bee15482af0cc52be6154847d0cc52bde154856f0cc52bd615481bd0cc52bce15487430cc52bc615480d70cc52bbe22a82a895db155c4674aeb9352233a574c64b119d2b9e23188ce95cb031c4674ae3941e233a570c6c5119d2b7e46787a701c12b76467809501c12b6e34488ce95b3233c40c80e095af233c08280e095ab233c2c680e095a7233c1de80e095a3233c01280e0959f233c2728000959b233c09d80009597233c49880009593233c2e98000958f0aa41978662958b254c1544ac384820aa2560c40d05512afe0008083119d2af60008673119d2aee00082b9119d2ae628d8000956f094c0004ab5876a0002559c01d00012ac6000890f07392abe00085a507392ab6000886107392aae000894107392aa600085e507392a9e00083ff07392a96000807307392a8e00089bd0739) (ReplayFast.packedGroup 6 0x30d2723c79507e939162d7823e9c872c6c6728c5114c605144f788f10e72311c63388c29c831ffc16b85611af735ec30f4e3f86e61f2c14e4d1d974e33ac4604c2d985a34741774d15840617da617cd4f035535065c28b8306e635044ae829d18461f2c6178a1a982301b4630889298132fbc5f68273181234546084e3d99ba0494404888a9ae303bc6b84e3b9ace237271cc4d9075934b669688cc9c6f21d460c4e3588ea32a44db4aed99d6320c5738aed0bb12ae65778ab90bbd38c66758c831c6138ce41a8669023138c64768c790bb138be66e8b050b6205e2716c9510ff138ae139869e9c53063c44c89b89c4f2e9c329813d118138961858a951785388e0be89e49c4333ac5d388c09b1b0e5c4654c418652365410d8177059e00a431b891f18821f1461d8d8c983b2fac2238c1d05dd387e1fa8795062d35766ae88ca9c3b0eec19f4e1b82f637ca70ccd5b0019309e2578c270cad385e61e8a909c2b2df45bf817b1be60e2c548830b08c2213454f8c930c4a3062709c5e3055535de48c85c11aee116a6cdc4711b360e326facce71be938463e281229c1f25cc706c3bb016d35de5f78d769c173264495868e9aef35dc59787c105de3454704c3cf04e60b7a703cc8f1535381625a843d0c4e226c6084e0399e6085a700c84b13b537fe5ff860a9bfb1d541284c17982e15626fdc2930c1537e61708009166937de47785589be72e9c6f94df590da21026f9cceb118137c667d83a09bdf2f0424c8d6b03f937b667d8a9a9bd715540e14de98a0e1fe26f3cc330ab1379668687b49bc7185c40d82389b4b369448c4de191ba1ffc2b04ddf815a111c604869e9bbb30dc2ac4ddb896a1f046ecc89b0879375e29d827305be0f3c1774dc38932370c3044d678af2359a6b2c1af1ac9364e6c9801a987309ac61c4d959b2a0a5a606cc0d0cfd35ae6b585189b7b36f44864dd594122a0c1774dd3800613643a34dd1856e373e2d787869b9b0e5c2d54dcb99821a3c4668dc99112371e26c80029b8b34143908b4303c9370e1778919079e36926e0c8a7089936fe293881a9b7b1f0444d87b89b7703246dcc141073d36de67c8d749b6b123c30e82049b670e5c3634c0f896a10f4313889b181d36c6679875c9b5f0e5c4ea4c9796d6325a68ccd1905dd36b616b87269b57054403e852704f6129c38e4d779aee0bba6d4c527094d361e38e8d869b4f1d543ce4da588b617026a2cd451369368e66389129833327460c4da19a621d226cfc3bb0595367616b814300d2187a6cdc14300d225ea60acce71829366650b8a5898272d1c5a58c1588261e3460a81331825365e67e81f09b2b2a346c9c2c3181b05a46b5cd6b181a0a226c2c0b3114e36144804d919a0e18ba6c7c71d0f8935f66be861e9b1b1c741f98d8b8c2e129a6c4cc35117a00f26c3c27b00f9302e1e78c0b0159361630b8975094e054438e8d8104f60ad403e4d838aaa1bea6c0ca31195e1b726bfc7e510b135f603488dd02861ffc2b084709af711c40a180689af30eec0b54d7797da111c60ec919181230742e04d7596f62ebc5da81be9ae703ec4d64d71936a35be3d980d50bba29826b6c80b0ab135ae09789189ad305ac1dd838a9acf196c6b2ca21044e1c242188c389ac729744994d6182a201f44ba844d1202229a6afc555037134d66758ba703d624445488c971a6935761cb89269ab713640964d59993a06ca6abc2651aab23740e387ff1191354e59b84049aa3327c5de8bbb07161cdc1858a0d109a169c6498b6b16de2e925b1c56916c60a92571c17915c6098a6a7cc29095e1ecc53085dd01aa26d407788dc9a9b348c50d4d4b8f66237453080ef0bba26d406a4d49969a13a26a3c5bb0f960a726a2c0ef11b934b66968a9e9a8734ec4934c1999822332611caad1832308a6a0c3730dda16ec3e5829c9a7333ac69c4d3f8c4a233269ecb5316b230aa69dc397153d34e60bd88c09a6f0eec2194d35918214fc5d24d33934e0e9a698c82f03ed34be0fb882f0acd34b61cb80149a572a7c694c3971521349e50285ba9a4b04341b98c210f96153c39385bb095e195c0d58ad116a2286c6158d239482092a61cc59b187134865a88b571855347e22382ef1812347616f83ce9a3734543e04d1984e60b7c1e7845b0b82246268bc4b50c4e111a68aca6b0e21302660481849817302c0524c27915a309a610c0bd184130964928c249a271c0c4bc4d1181422782687c69505a5343640f84aa9a1704244814d098b2e079a683c3c9005d341653d87229a070dbc4554d018a96065267fc9990c7533f613f87c899f7113c05c4cf993fa1ac267bc2f7108533d6267812699e70f6c0234cf194721b92677c33110e133b6285815699d725542fc4ce9848a1e2a673c411010d339607a88e499c715ec0e84ce1950a1cb266fc37b116533764d1864499b70a2c3eb4cd98aa2304a66bc19d182533564cf8c1299a7190c6094cd1850e304a667c7d31825333638185f099971c0c11b4cc98e061df2663cc130856198a5d3cba7182533162c98c129987078c6094cc1878a304a65fc02b182532f653b8c1299771c7c6094cb986da304a65bc8a9182532d62a48c129967064c6094cb18576304a657cc1310023052656cc1309163052655cc1301e23052654cc13039e3052653cc13075e3052652cc130e56)) (q (ReplayFast.packedGroup 6 0x1f8c22984d49f371f8c5028c249a93286c36783df02b9399650d86cf1cca35227ccc82f12862fc27cbc82f00262f0a7cac82f139232c27c9c82f0b4e2e927c8c82f052a2e1a7c7c82f0d86324a7c6c82f10e53e2e417847e9f1320bc36f4f8795423af27c2c8691aa53e0e4a38d529f03053c6a94f7f8ef2354a7bec74b1aa53dee0718b349ef315cc59a4f7788de2c627baca8718d13dce18e8c689ee308c457e4f6f89ea2bf27b6c3b31d893dae49f8ec49ed325b456d4f6782e22b6a7b2c52115b53d8e1fe8ec69ec320346234f5f8b06311a7aec071188d3d6e2c48eb49eb3128475a4f5791ee3ad27aac32117e13d4e27b8bf09ea302bc08f4f4f91be2f0a7a6c40f19613d2e4888ba49e930f9c7914f4794963c8a7a2c0531e453d0e0d18b869e8326ac5c34f3f81122aba79ec64919253cee0ea89ac9e73229c0594f37821a0dca79ac453025530e65308c38980f14446034e4392ba301e20b8c069cc7398c7214ea599ca3a92700cce11c013a7e6458e9e9c6733847194ae399ba2b8a705cce11c15381e67d8e0699fb33f425b4f3399fa16a2798ccfb00093cbe67f80c29e5b342c1f24f2b99c227da794ccff051d3c9e66e88c69e4b33fc4b24f2395ba21f2790ccdd11153c7e67389209e3b339c2d94f1b99c220d278ccd0f0a693c5e67d84fa9e2b343c3f54f1399f6219a788ccfb02993c3e67d83229e1b34143834f0b99c210a2784cce101353c1e67e88f89e0b33c41f64f0399c21a3a557caaf09253c066878a669dff2e5c05f4efd99ce056277dcd110d0d3be668388a29def343c32f4ef59a1e0372779cd0514f13bc667081189ddf33841744eed9a0a0792775cd050b293ba668283c69dcf33ec0dd4ee59a1e0d52771cd0f0e153b8667880989dbf33c42134edd99e2276276dccf104b93b6663688ae99eb33d422c4ed79a0a1c8276acd0500593b4e66e82629da333dc2b14ecf99e21852766ccf10f553b2e58d88c29d9333744bb4ec7955e21fa762cadd11713b0e66e85289d83337430c4ebf99ba05e275ecb3910653aee67a86409d7333d43e84eb7993e01fa75acb3914dd30de6418c369c3b2ec468089589c372b742828cbd085e05ec70d887d1c3a0e2a73fcba71cfd393e6758e4e9573339455c4e5599ca39526f9ccbd1be5389e6758e269827339c6094c1999ca30626c0ccfb1b0138d66878e349d6733847334c9b96ea326a623cc51188d354e6428d529823343c6084e5199c23942758ccfb11a2319c2b64d39974e34e2757ccbd1c353a1e74383f69d5b33c421b81ad13b13aae67d8b11162a0e3c626856c9d532e9c65e8e7e9d4f33d44fd894d03da1902752caef18fa298a751c15112ea2402750c4d90c413a7e67d89b3093e2a6a61bcceb00ce099c2ec4e79993239e271fcc230b762d7c71f82d70355367667388409a83339c2654dcf95222e9c1a28e7e9d1335c43c388dd040616bc2fb8e891b9e1ffc12585611a8211c46ce81aa9a7f327467282491a7d34a669488ca9bdf37bc1c386c908d615641948d77186d3a765488e9b872e1f1a74cc3c304f539364828b031c61358e27f89010ec21eba554cc93077621326a4c67b057e12546a48aa9154a358a6a4cd491c99388e3f2885907f6388a74bc0291d230b3c604c1771b87086c6cacd9501960e1c6e182df1812126474886089acf359c46e4e95870e11aa6b8c8dd1ae23492749c6fd013a31062c885471c771abc691cd23081638ea619c1551d1f3a3c6198e7318813a4673983289d1f35dc6194d2380861e1c1ec8d229a9f353c3c385af16ba0ada614cc291d1d353e6a78e8f96b606aa691cc2f056d373e69e82b695632ac46e78d2295632d6415b4c1f983e30a62578c289a47353c60fcb570355301e60f8c069d1b3a346918ab1154a3a2a746caad1d0e286a745ca5d18553a265af82b6985f2d7c6174e879d0e3a24070897107393a2674488cf114a0382744c00113220e72743ce871d120004318839c9d13233c1b380e09d0f03840b9839c9d0b2c046728aef133a31c42ef4e839a1e0a8a611cd3d04962d745ac86ed148225746118a1a9d0330a45af84af035539fe67586529cfb2eb45d58e7b99ea167273cccfb175e2ea409a8cd310cd39de41186251a5b339464e8cdd1a5a231a73ac671072139ce5998b311a3139c667389569cdf34443d24c2198420a72736cb6d16de182a735cce104bd398e58d8c5118c2398a727cc8302162c0c1124d25970a2e0c5c08d25053930d65af82b7186a048c5988b330f8a393c68c8c369c9f393c38e4e6997262e440ef8cc30ad135960778d649aeb33e446a8d749ccf1eb465389da9ccb29043004e639186317c0e28c470a7a0b12730c9ef0eea2bf272fc5e309dd397627785e310a9396e67385fa9cb3214452c4c31986223746b8810c9caf1ebc4804e5595de08a2605cc0b05dd394e38182089c831b241f98617094e1c743e28bef155e0adc09181ab0bee353c3c385af0166229c48087af14b2285c1948c311c822372728c4c118be1a9271bcce51c6d30ce3048499070e032c10d8177059e00a431b891f107a1f1415b871d1866393e25385590c2e1b241f94e4d81ee125447589331546301a725cd0f110612cc71a4d199a32392660e8d1a986b2d7c5e08def056e0e1c09187c50e3a129c30b83f30d9211ac2ac83291aee) (ReplayFast.packedGroup 6 0x2b5c56a903d1a8e308c86c8d8f1b5a17dc6be50e39af6363c86850e196ea2ddc73550df96662cc486ece2b1bbe436e5f58d1aa1b32d6c8664b559d1e37846bd90cb1ade35147168c35217d39967328b550d9e1bb40ae4b55969e2d5461550d7a07a309286ace75104a388c6bd90d3986a43462fb8de0a19f2b5c61a8d210bee35246f090411af6209453f4c3f895a14147938c3f1cd543366a68d20a1973cdc6a350c9997641aa863c9f9213943160b18afb12c1430e65d827104ca43068358d2b1a3942fe8238d469a272b6456b8e870eca088c68950bd96662cc429d8c0ea177308456b8ad5208e36b45bf8b7d1d16351c6a650b99a9a3a2a6e5cce5193a372a689ca5d00ca344a718c60319ba2c347188e1f111538566728cbb1c29390e03284e91266286c1ef8e42980f019427489330d9e012c60350b7990633ac1e585d89d97314c3ca800f1d9542d662a85e30eae1bd26d1cb37028227cc6d150b398aa277c2e286f49dff15d44d08efea163314c2f687391d9542be59b882f0972368a76cc82f0e523b62856c82f0faa3bfa855cc53038a3b2a854cc53036a3b2a853cb3705c6368a852cb37014e368a851cb370d42368a850c1ef1db1399e67087910a0a399a725c449110a392a714cc9d19ca143c714509f96ee337c179509d96ee337c090509b96ee337c35650999a1a188a84bcd0d04dd42566868180a1272eac677898ea1232bbc672876aa11f2bbc6728a62a11b33bc08e508b99da03a26d8cb171b61380e58b8e02a113340c5898508a10f34045d885fc9597337c56588d8a10b337c56580e4a107320c6758066a103320c67583f8a0ff2bbc6728a62a0fb2bbc67285dea0f7320c6758224a0f3320c67585d8a0ef2ddc66f84c899f333e45da8570a0eb33ac5d3855ca0e733ac5d389aea0e333a410f506f99d62e9c0d3506d9a062ecc1404cdb99b62db4297506b993a33944664d5999ca3562834cc9d19ca26e25b1cce5193a2d8a833cce5193a0a92832cce5193a15a2831cd011762091a830cbb11a021e3a679cbad19e62edc3ee505f99f22b3c5134c97958e13642cc8c96a0bb019427489330dda390a64dcc4f105e1e1464d505b958e20bc1e68c96a0b3313c2fa8c9aa0af2b1c4848c969cd333947344c45959e3112664cced17523322666cced17523332665cced1752332a82acaff12de1ea2829caff04b61ea275bcb1b0282253c75b5051963613642f98eb6a09f2c6c1cb823d1d6d413658d882f0f063ada825cb1b08123ada824cb1b02a63ada619c8dd038e30cc33887409acb23746b281c69ceb23746198e749aff0e346bf83fb0a6130e61c68c3901aa17726d6c1ab1b5a195a613cc270355388e71181aaa08f06ac16b8372a08b06ac257854ea0870a743f1863f09a9309614e87e30f963092820c29d0c7e04aa704ce0905dd40fe177837706093a561ea803d101622f2606c3d50652303474a4e4587aa00f460687349adb35b41ea4d739ae60f526c9c329007a364c2354e118652126474a4d999b320ca2749ce93061e0ca26dfc1510472370c6df4c41988209840a84da982a2370c6d44c0998121a4411c4e91856e1dfc74883c31c213a5e15b807d1d2e26540914d67856e1fe47228d669b1f0adc6c78122a07b00cc32b503b888e02b4313882a9b7b36f42234dd9815a1f046ec882a9c5738ac0564d959b2a174427f50398ec213fa74cc77f00fa3a4474c50378efe01f46918a75089940d63bf8a75016538ee71d836b0efd370603e8dc11a4537f648c8dfd03f9369e6d38918a067246402a808ca063258c0fe4d6b9ad607f2817c03d09321cd26f4c03d11de22f2747ce8f1bd12c663ca8a1916312bf63ca85e915f93b1e3ca8a4d1d8d311e3ca849b188d40b63ca8050a0571e5442d50298bc61b3458c50278bc603f462350258bc61972811c5e304e940862f182349d6b05040808eb497e305044318bf0978705042bb8bc2a03f050454e501d828218e280dc4d90d56047a80cc4d903962f0a5d2c4d902262e92649c4d90fb6324a80bc4d9152d405626c88baa027136401d501189b20d0a807c4d90ed1403626c8450a017136422b5009872e0bc408f5007872e0eac5e14cb1872e02146585005872e03146495003872e0d62800c397116d3ffe1cb87f29ffb0e5c13c4ffb872e02ea56dc0cf110e2b6a7fcc0cf058a311a7fbc0cf14393fd606786d29fe7033c10e4b3593be235c59a4ff193be033458c4fef93be251457e4d5393be13f46a94fed93be147a7f5c9df14753fa64ef86d09fcf277c18c4fe58aea090c6584fe38aea20b45d24f238aea1d4c7914aaf8aea10545574fe18aea067c6494fdf8aea06427eec575132d3f6e2ba8a4e9fb30eec0108eb49faf0eec2f38bf09fab0eec263811e9fa70eec19f8f22970f0eec3ef8b869fa30eec4028aae9f9f0eec29b4fcd8776065a7e5c3bb0e2d3f261dd84e69f8f0eec2254fc58776297a75ec6a305ce3af27e1c6a310a62c62762c6a307063b127e0c6a304b22b6a7dfc6a306823b1a7dec6a310dd3eee35189f09f731a8c1ba4fb78d461aa27dac6a3080d3ece35187e89f631a8c2864faf8bda0e9459a4fad8bda0c5458c4c698bda005c6344fab8bda184c56d4fa98bda08cc6a94fa78bda23c46234fa58bda1fc27d1c5ed0de13e862f689c49f3f1f8c14182fe9f3b))) (q (q (ReplayFast.packedGroup 6 0x3532673cc4b1e3545f6739860896cb29740328e871fc130a635e858b1ef9434677b8ca919a61cdc6d490d11d01307e6cd8c1f185241147458d271a9932a677b8fe519a638b46d48d8ea127001c2b38deb1d02366c8b18cbf1fc945b652e8cf11cea37bc3b687e71f9635fc8988e8d223a3994561916c9f97330c4bf91710732357c7e58fd5000e424a7abccc320c945ae5628aa71c2218248b78c0d15fe36946eb81ad22e632348548e09165e346c6b58a131072302c2d086a71a0e32146298cf122d61af46c982c71eba31247ab8cf722d93d5e3f3876d1cea37bc7118a7f1cca3d5c661897f195245c41cc8d5f1f963f540038b6521253d5e6bf9130a2d72b14708916f181a06b43048da51bae11dc57f8be319ee1062849ce4b212545b63b88b051ede20c475f50d19b1e43446cd4ca99986419c6af80071c6a1f9c18490431cc945ce6d28be11a3d45de70886091b4a375c15389b317c2347c22e8c8f22f6444c70886091b4a26cc5f08d1f08ba375c153917722e632a470886091b4a38244d98be11a3e2cbc68d8aff08ba375c6478f7d22da45bc6b585a1181a44545f186a71a2245ac23b8e751bde33fc2c384a51c6a364c20c87471586371c8b887e71afe44c473251779c0e312c52e9173195238443048da51c1226cc5f08d1f165e346c57f845d1bae323c7be916d22de35ac2d08c0d222a284c3538d1122d633c473a8def22ee00343a38fe51c6a3d5c747858b1b260c247258c25208e35fc4bf917107323f2c7ea876d21253d5e4d98aff1c2218246d28be11a3e11746eb8c8f1efa45b48b58e09165e346c6b585a11a2245dc3a38e3518be315c52e8be308ee1b5c6f78de11af6411c61283091eae364c67480630e0210dc20c8abb184244c48228dad20ba35bc6aa800b22f13d5e70886091b4a38244d98be11a3e2cbc68d8aff08ba375c6478f7d22da45bc6b585a1181a44545098d111eae35ec8b587471c6a09f4444863522e632bc6548be30d4e343c23b8def061201646c9843708322b0c6109131208a39946cd887512fe39ac8be8ce71052197c65284caa2fb2e3484e517b959e2b24798517995023bf28bbca5d22e632a470886091b4a26cc5f08d1f15fe11746eb916f1ad6303488a8be30d4e45ac23b80df1cea30ec6f78dc722e235fc67b841915762b0c610913120ba39942f090451b3637842fb8d8f1812253476d51758d323c9a7f2c52b20e945ce70886091b4a38244d98be11a3e2cbc68d8aff08ba375c6478f7d22da45bc6b585a1181a445450986a71a2245ac1538e75187637bc8b98cff1c0e31346258a5d1fca330c6628d7f208e30927f2cef70e8e001c0d890111fc945ce70886091b4a38244d98be11a3e2cbc68d8aff08ba375c6478f7d22da45bc6b585a1181a44545f186a71a2245ac23b8e751bde45cc6618cbf1afe38d482385671e6a33dc20c8abb15862b1452e8e811b36458c2c58d930fce301c55591311cc945ce708860915fe36946eb89b322de303488a8be30d4e2f8468f845d191e3df48b68d111c122cbc68d916b054e11dc73a8c3b1bde3bd43a380070362371c8088e25142633dc20c8ac3158a29747f28e071e62161c5678d930fce39948b88d7f226145c64bf90649fcb2e845ce8c4f18ae3f945bc8eff15521c043878e6ca2df2ee46b5516d97be2bfc7088c0d0c1232446d28dd7181620e4854516b9c2218246d28dd715fe341c5e29115181945a656a8dad1841459e6358cbd196e458c6198b0322cb0f2c83d51639d1e37828b0cb811fad457e5f68f409d033a0460f8c291f1d457679b915d1a8e43628aed0451841456e6e08e570d9236641f98e891b16361a6b0cdad184136ae8228c209b87370c0e4873b1b55348e69180110abe35828accbd10292455e4fa9094a2a71b8c0c1895b1982453c1a89152a2ab0d446ce51539832328c1cc91519c1a36728a7c6251982256c8358dc91cd545368238c24a29731dc83e513fa27e30628a4cdd51b4d451e7239145a0fa1ef479051439c8e3c828a0c6751dd144fe7e88398a27b3c843de913b98ee41f289ccdc91e0544de0cd907ca26b2e4c5a88a030e9244ce835906505fa3252898d0471a8d2c9e5938f6ea25f125c893512d9b163ce481a912922263a8a895ca29029631dc83d80a920f944a66c58f39206a00447515127a07a351a892d0471849448e6618b62a243330c69f511f94fe410288ecaa71556446e52e905c9d2739647498e571e723a2288cca29165a1af42898f7d18c2420a88bcd451871445664890a8a2272b14888cc4d1eb937be3648def1ce63772887cb97172604446a04e058a763812886d0311ae5442e87b90fd221239cc6cc51099782441e6b5902ea207432c85e91031b3544166d28d451bae30e4881c14b1d09440679b90ff9a8a35ba86ccb511d1a43645538aab20b943f66f48bc1206143ee60e8da50046302a87ccf3b178237f287bcb511cb23a4c72b8c3121eb3ce471f50f3945214ec7fb8d171c56008c6438f84a1e32f0479d90bd1bf943be41b8f06a1db369c85ed0bd1ba943ae86a8a7f15ae43ac82190d8a1d7411c61250e999b201ec2be8f10a19b2c5c58890c52069439e5888b131dda1d3477550cb95ae2b5486590e718422df456b904521964332873d0d9184d38fe1018dd10bee35f471f50dba1b6347a872cc2121aa) (ReplayFast.packedGroup 6 0x3b4a920c9d312ce46a26e2c6c907e6362c6e28f38a47f308c5af8d7b226146368e78a7f208147766118b5f226136ee6608dbaa45f1b241f98d8b185e40d471f522b965a30a26e4cdc918314846641877114523b244c388312421483636483f31b1630bc6c38e3ea1e72cb48794dc59cae36645898ad715b22c5c8668ea70abe088a6ddca3f1b75436e70483650b16436a8e1cb0718ee30da91acde71b4a48d48e192179c1205b404891baa41f099468e4d199c121a0c30691baa387379c6bb8c3b07e6362c8e18d19241e080c36a90349a3334646118b5f22c635ec89851c3a386485c6e28203246a379c6d28dd7145238249068d7b22c62c0c915922f1816042c4098d1aa41b379c6bb8c3b07e6362c81a8f39241a2d7c8238f352342279c1a98de2a42f48d4688920d1bce36946eb8a291c12473c53f92171af6458c82091a1161a477488c8c0b0f3e347a90bcc2316be44c26d1d041234148d667b92349b8b308c5af85f71bc235ec8985235a46a379c6bb8c3b07e6362c6e286d5206a080c9074e4994e2262c724520f96be17dc6f08d7b2262308a6e2cde71aee30ec1f98d8b246a37142fb8203206a3ce48e78a7f208246846d28dd70ee235dc61d83f31d8220fc1a98de29b8b308c5af8de11af644c28e1cde71b4a375c3b891cf14fe308c5af9131208235ec8d09163160a48bc4c38ec09b9f2f8491ecccf215d48d667b8de718462d7c8988d7b1bc217dc1018f391a32458c90692351aee30ec1f98da51c12375c91e8de71a32308c5af91311af6458c9068da5197e39fc6f58db51b9e340435e8d1f17c2333c8524dcf9bce35dc5ac8b5d246a34646118b5f226235ec8b18cbf1cfe1cdc7c88add1b9e37341c5817b1bce308c5af91311af637842fb82031e72395c9068d7718760fcc6c58da51bae26ec15384771c1239cc8e78a7f0bc211cc6f18d8723863a8c73c904313a237147768d1b1a06238c149920ea47b302c9168c1d1a3e346c5f0923d1a02136c7518cd71b46429408b8deb242e463291ed20d1316379c6118b5f226235ec6f085f704063ce472b8d471b4a375c4dd8d771876473c53f8dc51daa023c38a8d030cea410c81c903d1d520cb40bd869924773f4c1c55239a0be409681284e0a41f483c7ec52379cf23a8a8e1c58713663bb48628eb111c62afc567905f204a3da2919cc89215134669068de71b4a38246eb8b031a3248bc919810b18c2346c60e86bd238548d66f3920d1b4a375c3b891cf14fe41048d08ac3160a25f47695233a41a379c6d28dd714522c0c68c9082a46320fc764522fa41a379c6d28dd714523464840522d8d7a2cb4538922ca45348a4704522d990e3df2915cb0323b948a616382552375487e90f8e08a44f042c68d522599ae4292911cf391a2b34546f05209a4123552910c32d212d483688387e72419487e4b389d32375487663b8b45a27602a483c52199072465a906d107239e29fc9069219220e48348e78a7f20822d148d05219a08246846f38d7718760fcc6c58de10bee080c81a8da51bae1dc490c5215a42a382290dc17b20e5486679c8cf71122378c41f8ec0a42f329c73f5215883e14748dd5213a0f2261c7904b459586379c6f085f704063ce46bb8c3b07e636946eb87711689484683c8c5d1edd2d165828cf70eda3b2441f8de296872d0c5a28f6aa41f242c81c520d98462d7c6bd9130a41732ec73f52099d0a366a903cb05240b04947904dbb8b1e212c6dd52039b92419a900cde10bee080c79c8e571b322fb45f791a8a3ff200c6f151f99bc217dc1018f391cae36645f691f8a3fb02440b68345236947ee5698ad1045647848f28222a3f32fbc8d550f58d920fcc6178de321e947de09f8fe90d263bcc76b86750d7a37e28facb0318f2420a8f9ccd323e3045c80f8ef4a3df136c6f651b79d1e46da8f6d1d123b237828f5d1cf14fe41028f4c34503be479e83a8d2b230d3a7674e8f1ca3cb31248f1cac5231547860d28e50a3bf077c8c34da19b4241aa8eecc7b186e420c68d80231839476e5c08d991bc2476672b91d78bee3ce410151a396be3cd46f091a2a3ab317c7ae51d39e1232bc77a51d19ce635dc6cc51cf96be39d47114ec39e72366472b4dbb97562ea46dd8f049d833b0457a8ec2a39b463c8c48dd7217a36946f08de70bee080c79c8e571b32472e5f68bef1c09472642e9034a38f11748e2cc8f1ef9470e5968f7ca383420c5838de11b3546fe5f78bed237b38248ddd1b31a3d46e66118b5f226146de6118b5f1bc235ec89851b59bbe38ac8d9cb2f1a3546c653f9042a35f2c0475251ad9606241484051ab8b160d948d4cd1b1a2d36ce79c8d8b19fe2ebc5d48db31b9a3604751858711ea361c6058bab17521bac47f8f04a34f052c72f8c0f10aa420a8d2c1251d8136ee6dd9066981f14ec2c58365181d34666f3858b06ca34628d1cd7b208d46865ae8d3d16a6467e6a48aa715562ab4603519d8022444a8cdcc49231546668238de11af5465e6b58d6ca20f2efc883519598760fcc6178ea321e9464e58281251d9146468c78bbf206237a28c7cc2f1cb2395c87a518d975e2ea466b8f16a317157c7ae51899e762efc6fe518784e241928c2d0cb1ade30cc6aa8d7b0bee30d485d518396fe2df47c75181977235b28bfd0d514fe2b5c56a8c25207a2dfc5be8e8b2086)) (q (ReplayFast.packedGroup 6 0x4bfe5c98b511b8e403497ecc9521914bb665d92ec968b2c040a284eb16894a76534929ca5f7375c6d252f790064bda97cca7316c6357c82452f782723ae297acb0118fa44da8bccc73071245e2979cc0b1a32443c08892f19d363d6a976d2ed219145565cb8b9322a94bbe83592ed85fa4192975cd4320c94ba65cb8b9316a20994659920f15223ff474d909f9a823674058909e9f5b41fc58f8faca5cf3bc479589c115954b9663e907f163a3f0a8a1cb051d0a41f456587bd228617ba971cc7d20fe23f471952e198e6156c79552df824a241471852dd98fa3a142ad8fe7131a3caa96dc14b20fd4b666e890fea5ab4b5479352d798ee2c047428e5d216d4b5671c8cbd001a3472880cd17004638aa603cd49154e2aac60352c19ba24b0486c91011f394b069608f9aa5a722548d252d18dc64a9a967cc4d255d4b3665e82650dc63474965ce171cd542b662a90aca593046c1348fd0a58f41fc58e8e94a1ff43fc94b52c59a964a5a961cd27258343fc82252bf92b6189460c52bd92b6306295dcc4d25730e3c7ae52b799223fc295aca3f21914ace52e8e42a56332641098f02a55f0e3c7d35287907e4a1a956cb05227a261c0548f212296397c0304df586a237d2955c18b1bb54aa663790b6a54f0d6c6ce4df5972e2e4c6fa52a59fea13ca951d07f254311143538fc320a538565a8895b1c2944f65608c77160a41e418b902b1c8e44f26e4c95b0a0a18946e48eb2a537313494d529f86023c3274acde90c1240c45dc8e94a53b0bac7e850fb9b4a382460590fb0316346a94dc38f188e3d7c3328ded19223f0a94cd04321b2453294bcc211e6e41146a390d8a49b33049265295a0f24a4e3a6907aa5231e446608e76a51f41fc946c6a71f8548566358c771a7e366a945d11d1a99399688e8e64a513352c8654e3b8d920fcc6c58e3b206a395c7448d99219635bc6e88d44a39f37446a250d5a1aa29fc8215279809232bc64c8e1d21494a169429279239e308c94491cf18462d745ac8de71aee46e48d88f431af634cc9458de71b4a49748e78a7f2082468424b880924294a2e81e8d46a51347ac8d091b9251235ec92e91ed1012464442e922ea51340f46a3528785b23afa6d1c7bd1d7d48568b19107242a3aa2942d1cf18464a1492e91cf14fe16046d15285a07a351a889c01122254a0e5828cf70eda3afc41f90f4a5032c1467b876d24ff378c93ec83f1d7d49ee6eb814b1a0e0f0483f8c7f1815463e3539196a4f347ac8d091cf184649e45828ac319ee463c8c48ae30ee237548e68d7b237149e681e8d46a4ef2e8c79652759366161c76e4dc5907249ce59590a8a46f48dc6054c2f965a117420c526595de052c7b781f520f949c66518d9ca4df32f47578e171c152d0e4e88b42a46b21d4833525da4ba48d4937925d246a49c467b9265170249748c791891baa48d46179273239a11dc3f686d50bc243d46e28e3ea4e7308c5af8d7b226149c636a922ea4df11cc9064ddf9656445292dd18f177e2eec886c6a7221947ee6d287e72321499691a9265245e1b5492e526599ee463c8c48dd524ca47346bd91b8a49f1af46438a711f512d0e8c78bbf17763ab48188d72a3bb278c76250979b3a425a932d23523721b241f98d8b21ca308c8e7926524ba178423990f5241a47740068737152238e46e38c3d24da2d0c81e8d46a3bb49948e78c2323ba26ec927925d231e46246ea9235239e29fc61185e108e643d490682bd23f6410c7548d1124b647f28eed03d1a8d2d0e91a8d7b23da39d44dd87ed249e49748c791891baa473c53f8c23177e2eec5688ad3057a02d48fd9043197a3bcc7768d111a021af4900925924c62d0c09c894d19be3ae481882230c9e0a445088d7324d635fc8ee8875174639ac8338caf03be42bc6ef526b9602398e3538e62a4db34c436483f3175e2ea467f858724da2ec47448d8124d549b65ae8b591f2149ae7518f38a41f32cc9075269958a3dba8fdc9d123f5499691a91b91af647b49329190a4cf31f483e52658fce4972931c0b50f1204e467a51dd90ea38dc2c28f26a31b31fc3df907ea4bb33dc92e877118462d7c8c791891baa47346bd9130a4bb49748c691a1160a477476992351af649249298ac1044616c47605261811e3bc292fce7f1c4e05b4702525da31e46246ea91cf184647ac8d08b05237235ec8e68d470ee2469481e525b8d023bca92cc68113163bca92bc6bd165a093292ac51d1f31380677e8d5497172e2c700525395b2476a928cb11162e0932921cc5d18b63dba8e2cdd7238a347a927d18f231237548e78a7f18462d7c8989041249e490c91a86d5245d493e8d08cf71af647343b89235248648bc1a990f5107e3b02926c8751a59492e4368fd2a3f3134c7e95243a31e46246118b5f1baa490c8e68d7b2261477e6b78c6b18f631bc63b8e2b1aaa477c6cd4f85965a3e12921ccf7239e29fc8208771246a46dc581918f231237549218a2923f22e0492591a10fda11dc61786d50bc211cc87a920d1b8a38fa925cac31da5492656b91daa3f3308c5af91311af6351c91a91b70d920fcc6c591cf21ca40f48fc91aca48733dc921524798f241e2922c4c52219490e8c791891baa308c5af9243239a35ec898523f93a6259c7025243a46a490c91f91ed0fce4642921d1b7160646343b891a11586) (q (ReplayFast.packedGroup 6 0x39945b98791104613c479392911b0e1cfc00a8d9b1c1a30f469d8b01266233fc5a28b731e4e07346998d8b1d5e43925a2ce2d242a4a345a2804d1cba355465b86e31cd6328c968835122d12d168658d6f168a4b5c7d28d551d5632dc3719332a5270f2c94990b6a6673a8c64c8e6a9cbb4b5c3a68b0107963a1472e907aa6630fcc6c58e6721c937666ec903ea65f46343df89371fce017476e873b1f854cb66269318a657371c4448f08a6534ca46418ac1160a0fcc6c5928f25463a8c8768c9921d23acc28290e4a653366c6e490e49b0b36dc78750e982ea34c45828e571cb20fcc6f490e91ae61a9c83f8fe70ec64c52951cb3102964a8c93251479b9245a2989ccff1cae0fcc1b0858720723a8c51b914399323c2294dcde11af6432c5888b152536256c5b08d9b228632f464c8f0b069a34cc7579168a2873a8c1c78c4d251e311c63086651e614a3e1c792cf189a3d7c0a2928e99fb432c6f08c771b363724872529b9b16439470bc5051d5e385c759530f960a363c2fb8de121961dc40a593251e4238b43de907d1b364c4670a90e495fb1b241f98d8b20aa36645c18b851d164a2c9908d8f0bed40a66c785f6a5174a2c5568d4ca0ab42ec6bd8de11b1e17da980cb0120fd4896580918ca64738ec36a93229bb314ec5998b311bb22fac81d528d841a4a3426b53219bc235ec85f531f9afa44c26d7cc49160231f47788441131a4a367f3928d20fd4c368b48b7f16fa4a2c61552af8c4a4bb2971c91d088610e47838f1d203a108a991c6c907e6362c6c785f7189231445528aa325b23ce472b930b26461b241f98d8b1b1e17dc6248aa525b23ce472b8e591e7638ec9718cbb255e37846bd90bf1cca2b04986895f1b5e2a946c5931f21c936be6c3916916fe2df40bd928b1a3a30ac006838b1bd610bc3128dc721922d848198fd31b5e1dc47ae873b264239cc72b8e951cb136be5998b311892395c72c83f321da37a46d7903f09a64c646de8ea317d214742489224a61b2b0458283f31b16363c2fb8de11af62cc46248c51154a3ce48b48b7f16fa4a2c615931d1b0e4c343b893011eba3b4c7908c5b0e760d5c4188f6f20524152986c625085e05ec5608b3316622c445898cbb1892395c72c8f3b07e643b46d7931926363a8c6f48e210afa00341c58deb1b8e43245b090331fa640fc2698dbd17d2147491252e38d920fcc6c58d8f0bee2a9496c8f391cae396471d92e31b32432c6f08d6f1af6366c580930d19663554742814b1fce43b43b190bf1cca2b0457e895f262a37a257ecaa5226239945608cf71da54c361f98d8b1b1e17dc6f090cb1b364b8c986817b21c94c361f98d8b1b1e17dc6f08d7b261a31f45808c49154a3ce468e873715fa4c448c191311cca2b044af930f0ee2052c7ae907d20fe1ef40ee8ebea61f10bc68e838b18fa432c6b78b11162a2c4c6248e571cb20fcc8768de9261e40e41dc929b1d4615f467e8d1d15223a6c6f5838b0e6e337c5478d55254e450c6528be9262533f678d8441131a18b47dd8fe7188e33f40c6907e95fb0fcc6c58d8f0bee37846bd930d1a3a1cdc63e8b011ce631245528f391cae39646c38afd230644c47328ac112be451c6c28441131a18b47f38c4720fe2c847e14afd87e6362c87253239c5a320c63c8b0326462a945c08c211bc235ec8988dad1cca2b0496f53239b322b546f08d7b217e39943018ac126463bc479589c1264e3c844c38831248e04fc18b8c4715fa2c947e1532796061bfc3b18fb51fd242dc56553259606484e3b88a2924254c8e581898d0c5a3fa47239212a6432c1498a531f99762dfc5be817b25163474615800d0c4a371c9764daf9cb20ee44e890391bd208046d7531d8c4a05ec65d92ed1a762a4468e531b912a3b4c7768ff3013d4c661c78eab262f3fe403a52af997631245528e570d920fcc6cc8b8117062e145d88bb51a4a30846b78de11af644c46d68e6525164c1456085811856296c0308fa70c4a408c67692e11aaa355c9838d3b1d36373486492ed16c2456c95392af194a328c78b8ea2a62b33dc448927ea627147485253119b1643928a3cac11602052c7ae914720fe2c848458ff10f0136162178d1d15223a6c1c58737219635bc79c8e571cb243b46f4930f2072361478d8cdf151e35548a192a717d214742488ca5215d4c3e10085b71fa5361667f8d311f163ce472b83f3207236dc44e8ea30afa36128a1c42f07ae3f4c2698f98a28f2b047ae81c912723a52986cf3907e6362c986817b21c94c3663e8b0115aa2a949868b7f16fa44c49458e6518562b042179147158231f45808c491546395c1f98f2b1de2337c4e0903922863f9c3b18f21107e378c17d923aa61b0fcc6c590e49b5f16dc91d4c6998fa2c046248c51154e2a8c115814b1e563bc483f8e8513822b2c4a4877b1fe242cc7d68b2118d22be47ae523ba47638828a3c98d0c5a3f9c8a352e398922a9479c8e5707e6362c5c08b83170a2ecc5da8d25184235bc6f08d7b1b3636b48988b0118fa4a2c7328c2b260a2b042c0876314b6018496e8fe71f4e408c6aa8d5725c638cc7958cb31b0e33fc4e08cdf260e40e46d790eea6174a246cc8d4b1a494c264e8831b21f94c1e5488d1ca60b2c1456081250b023c82902cb0515824812981cc7307123caa980c77104563d7476983bf1de1) (ReplayFast.packedGroup 6 0x2a9456f8f391cae1b241f98d8b26324a6c9588ea3259e24e46c3513594b644d293fcb8517064a2c6158ac1160a2b7c0a3915b24fe395c4ad86251832371c4448ac1154e2a9456f86c907e61bfc52d92cf1d46372c94d8fab262a34ec5488d251ade355c710527f99ee3b4a84fd3311a4a4b6479c8e570d920fcc6c58afd154a363c2fb93211bc239946cd933125b21b241f98d8b1b1e17dc6ff8e3b15be2e145c19321251630ac5608b051bc235ec84f8f3915822c1436483f302b64554638914724fd427e8ad909f22692b1e7169133154a39945608b05170a2e0c9458c2b1bc234946b78adf0d920fcc9568d9b12b6189460c8dc71112051c8ad8ac70ec6296c7f492cf25523a8c6aa8c990dc639aa563ccf71da54c6e1608d60a267125c6b053099c163a8a98cc8091f554c5664c8125104243a4784816f207207042468ec4a1d3337c51b8ec5091a40e26e5cc9919c2084c6e55287960a4a1a89acb05170233dc5718d60a4ff2c1467b853324fd45566928d6f1aaa355c90792cd1522328c74d92d0a13f1d8c52d914718be3e9c39d8ff0a28f1d8c7f38a5b18a241f483f81f51fe22c745908fef18c63e9a991c8091ac14cc696c8f391cae1b241f98d8b1b324cc482a4dffa5b238ec6ff92d91e72395c57e86c907e6362c9918d8f228d3f1e6aa8d571f8e383484f4dff9e72395c72c90f923a2375461a85f721b22f045de930b0d920fcc6c58dff17022fb45f78d251c0a37845148d7b104a46c48aa8d9b226a30d42fb8dff1bc2349436483f31b163ce472b930b177a2f0486c8e5921f247446ea8b811af620948d891551b362fb45f78e05145235bc56f90e9262a4c645c090d9186a17dc6f08d7b104a46c45f68e571cb247445f78d251ade2b7c278915b2612301c18d90fca613436461a85f71bc235ec41291b121f23754702822b25d24c246aa8e510ab644ca98cce2d1c9a40f46a35315a1b246c4514822b0ee230d498a8b5116ae30ac5ad911f233e30d42fb92ff263243648d8931b0b02449a98dcb0518e63ce472b91d11726396498d8b05174e2e445ca8d3b17c63d2c5638cf71da54c6e976915b10ba43f44e888951de239447698ac907122aec3b25319801a355c68e53159c5a393481e8d46a26b32ec89a8e2c980f03e48935133a07a351a8aacbed17de38140a58f391cae39645808c7d20fe40c46b986a7028e361a89ace4d230b40f46a34dffa1d23ce472b930b0d920fcc6cc8dff186a17dc72b8de1219645fc6898e5921e2052c97a8d9b14521dc45c88b93172a2d446c58cdd160a16c492a8f21158e461466e8b91172a2e9c65d92ff226a00347c98be91ea614ac71051859c5a491c9548ce9230a32d489a8be31f26331c8728f9922aa0e6435b91329bff1b548674ce79022339a8aacb9717262e546bc8e0d22aa35045c48dfea1d343a45c08c350bee37846bd8825223e43648d88bed1e72395c72c90f91baa2fbc7028a291a4a35bc56f8aa516a22d5c6158b5b2616301c86c8d7b104a46c43b89305207a351a603cc07262a436461a85f71bc235ec41291b11892395c72c90f923a23754702822b09e24ba48ad8d5518e64c24719903d1a8d4c567168e4d207a351a874cf391cae47449858d9921d2436486a8c491e72395c72c90f102961dc48658c350bee37845e08bbd160a2b047ae8cfd1b36495467b8ed2a1d31b5486752a3960631e46418c49145208ac8658d6f15aa31445538aa31de23cac994924723ea4aa467f8cdf20722b2c6748d111aaa252465a8d9d216638347b981b118da10d486f82db1d05433e5ad90cea51f3204994525599ba30d4301895f1c5a442c65d913525fe003473f8e2724a94bfe5c98dc725da4bfa994cef113823caa67ecc7d20fe40c45908d72a28f17dc6be9124a5372fbc5f68e051cbb39646f48dd51b4d4516582814514b645125a2c749073234c47068f0f194a4b42998d2d91e72395c36483f31b16363c2fb932126464c2c71d8d99154a0fcc6c58d8f0bee37846bd930d21d6432c6b78ad51e724cc455283f31b16363c2fb8de11af64c3487590cb16622c445898f391cae396479d8b0515822d1472e8ac1160a0fcc6c58d8f0bee37846bd90eb219633fc94d8e2d228e144c67e932907e6362c6f08d7b21d633fc67e8c8315822c148658d6f1cae39644ad8b611b364a3c7518c99254643b46f490e91e1632dc6aa8e851fce1d8c98a514787e6362c6c785f7160a2b0467f929b1c5a37846bd90cb255a451c6cd4e5d9cba4cb475181352632225498d85131c5a4c446cd9033265e37643b8814b1d7e1ef4418907d21224a8492153199b16363c2fb8de11af643ac560932d1d46084c7398e571cb237a4876931918be3d7439d8e94a633362c6c785f71bc235ec8758c9921964c645608b051b16363c2fb8de11af643ac56a8e571cb24a349478ea3042637a4876930f2546320c52153199b36453c28290e49cbb2b045828b1116260fcc6c58d8f0bee4a6c7168e5d19062b045828de1219635bc72b8e5907e6256c5b08d9b18ee4ab494792a30a263a8c8768c991bd243a47858cb71aaa3a147f387632629397672e90cb1ade37846358c5f18ee31bc98c8d9b1aaa3a8c312906b0dc632649954e5d9cba144c98d4e5d87e6362c6c785f7160a2b0494d8e2d1bc24ca48654b4587e6362c0a38d86a663))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec6d68e591e7640cc81f8bed261e4c848779349261638ec94d8dcb203a3ce472b8d9918421b241f98d8b1b1e17dc6f08d7b1b5a3494987932121de4d24647930f203a3ce472b86c907e6362c6c785f7264243bc9a48e3b160232f479c8e571b321e448aa847322b63a147318fc3126d323e6cd8c9d197a2e9c79c8e571b324a6c72c8f3b206640fc5f68791169e1b241f98d8b1b1e17dc71d8ac51b6a189486191551a7e20843a483991abe34ec6e390ad1f9e2a444448ea91a3a33dc688880f08e6456c2af9313068a178443d8de3057a323c7518c99229e3d3451b8b6919b242647a88f4e9b9738b498d8dcb235a04fc4828b031cae366469286c907e633dc23985e123ee456c6f18587262a02d47518d9b21d232648a74c8f8a76136c6478eeb1b7a40ec0838139140e3af29a5cccd2099323e5968c2f191e40b47c05349a03a3ce472b86c907e6362c6c785f7264243bc9858e3b261e4d2436483f31b1643929a4cc211bc235ec6d6912526923ce472b8d9926961b241f98d8b1c76363c2fb80f90d920fcc6c58f391cae36646928de1268e35bc5da8bb3267203e46d753399b36189465d90c91a762a4499c534b8fce4a6a9a4ce2d1c9a0c5c94684731b0d4ade00892b6a68f09242ff8d9b1b0e4d162af8c49158a2c0499a8f5ea68743347fc8750955f2cb47f750ef8d920fcc6c590e51b322e0c5c292dda51630aa623cf7b0d7a3e12946cc49158a4a3299ccc49158a33dc239915b0abe274499c8c471a2218b483a92e11aad36be62488231e72395c1f98d8b18fa36bc96e8d871aaa17fc1ad933d1e564ca47788cdf207243bc41b8aaea67b312456284410c5a4cf462350ef99fe29b481c891d21dd4ce66248c470c5a0b447288ae91de52abe55787a29b5f27446d74fa5a29237a2700cc4f19b23e526e5c3650b1636f298acc7720f24cd409f50079976401a99bc183196a4bba80ecdd121fd45a60ad884b1d654d0665d92ed1a764c1a7b8cf71267f3e9c0a2530fa61e3ce472b8afd267e1b241f98d8b21c94cfe98786c907e6362c6c785f71c7630846f08d7b1b5a4cfc79c8e571b322fb47028aa50d920fcc6c58d8f0bee4c847328e3b158a2c149a08aa51e72395c36483f31b16363c2fb93211cca2c146cc8e591baa369c6f08d7b170a2e0c9458c2b1a4a35bc5da8bb11c762b1498586ff0ec6296c0308fe9216e3a8c8b48a5b216e1d8c7f386ff160a17dc9028e851c5a355499a901ca2d3366c8b48e571b322e1436483f31b16363c2fb932117064a2c615895b1f6234946b78aa51cca38ec562933722b6157c8138c5718be4c544048ae515c24a6c6e58ce30306380298ac95b1982326472b8d251ade2ed45d886c91b6a189495e8dcb0e920e646e3929b1f1234c47068889262a35546ab86e31b3a3fc46528b1b1f4945a6716913322d24aa462f8d551f4e060c676855f07524af46c38d731abe163c66c9338a68333dc571533f984217dc6f08d7b1b5a449455285f7264239946248ac5260a1bfc52d8fa707523f0a996d32d1d453d8656290271ec229243cb8b2b1fe14ade5628c4d1ec2311c33292b71e614cf61d48fc2a5cf3a14973533b86ca162c6fc533997be412299bc95b198238a44448e0aa03b1b8c65e8f391d4632646c58d8702b624ac7848175069a34c480e8f0f194a355c9684e299b8e38a45b1802720314cd67318fc2a00f34740068a911b8e38a45b18027200d398e2af8ac51656398a85bcac5002231347d3533382b64b244b98e6aa4fb2c14087927c9f4b332c78b5169960a241470fc49720f1481663b8b05120a125c83c8e1f24094cae6e892c2a61f4a5c6b78dd11a894a362af8c469ee32c147698f21070a1ef47b88e5f20f9300e6e892c29fa71414031842f19824a443128d3f17320e646bc8fd31806182a950ce731aee366472b8f391ba243fa997cac304da2b8a988cb2d1edd4cc665b9330a27b32f47134aeb9e422bac83c4ac7831639be01191a8a6631b8c7354dff892e464a6bacf171aea3c4296cccbb16c538ee71d92d91bfe2d445ab8b5b186a30ac2fb8de11af6209488f9331186a17dc79c8e571cde37846bd882517da396487c91d11baa2fbc7028b81160a1dc479c8e571cb2436467b8d4710ba40f487e880923494cc636a919e9bff4b6479c8e571bfe4c2c71d86c907e6362c9988b811a4a35bc57e8aa51b1e17dc9908de11af62b1c6608cbd196e366c7168d55079644f436a8e64a633225489a91a5224d44d64049126a13f31c484f4e6f9e72395c3648d991cde44d41f98ac1160a3ce472b8e5921e21dc467b8ebf107e0d4c6f151359a263ce472b8e5921e22c5c58991349cdf1b548675245960231dc89d907f206202a46b9907920f60bb43a69245009a39bc7f684d6a26b16c43f68f3907e6362c67b81471b0e44d41a98de2a26b253475d510d83364434848524196662cc4920527f99062b04582814b18ee499483f9031163a35ca89ed1332279427e4ce8e54958f38ec36a933125b23ce472b8b810d920fcc6c58d8f0bee4c846f08d7b15fa2a946ff930b1c76399456392d91e72395c36483f31b164cc457e8b811b1e17dc9908aa51cca37846bd8dff1c76427c93f877115822c1467b8ae31b5a308293fcb8517063ce4990928b1856256c3128c191b8e22245608de11af649fc89a8ac1154e) (ReplayFast.packedGroup 6 0x30ac8658e751c4629fc9a48e3b1b6a36bc36483f31b16452c79c8e571702366458b8b11158a31247fc86c907e6362c6c785f726422a9494d84731cc93fe66c3855f1ff21d443cb8b2b1eed4d2694c850508e6361c2af9349189e453c6cd933519ee43329a4c55f158a362c7fc875119ee4332965c17b1be632f4965529b960a36bc8a586c907e6362c6c785f7254239d47118a7f26424a6a98bccd52099385e4be85131da549be7578a91187a32f42828ac502b649bc70b8e6b1d4633fc6278011262d4d4e5629353217a4d247ae529b96fe2df49458c2b0d920fcc6c58d8f0bee2e0479c8e571b3237846bd90cb26162b7471d929b1c7636d436483f31b16363c2fb8b811e72395c6cc8de11af62dfc5be928b1856432c56293431b6a362c98e8db51bc235ec5888b151e722b148948db51e72395c72c8add21da2b1464750eda1da4c3c6f48fa314ca378a894d29902b6385c9379128a63b361c136855f1cc643347e1833ca687366c70a929918924d0c5bf8b7d25164c74615529b9c5a4a6c6da8add1b164b9494c8f710a0a3ce458a8b11256e3a8c63b8c831b6a10bc72b8e59158a362c0ad8f61156a3fcc9639169111225cc94e8dfd0296499493f907f15fe33644e18b9e9bfb3cec85e8dfca537366c94d8ac515463124301932719ee3b4a94dd2991f7310bc282862512b64af41cc8fd119de36d458b8b131e722b146c58ebb1bc6046c6c3826d0abe43345249027189e453a75dc10f107e49f475d8fb90dfd4c9e63c806120464ca49938f2a9ee3361c136855f219a4cd699a833c973f341c8284ff392fa144c8668ed31fe61d42963cc7719064d4c85e814b258e49927b0cb11190636d458b8e571cb22b147b083a9173e49f47b88de30a26299494d4b9f9f861bfa94dd353253642f2972cc831892180c7b8902100c14d0e6c3826d0abe4d0a894ccff1d4644a46269317a62e3ac27d1cac5021e49f437f876314b63f9c7d192e524a14c3e6248ac512be25f481080611da53a5638d8ef4a18305ec86053539b4e37a298acd4b20894cae6248f5ca297374494b8d451add3dc65628b051e4220c43de8c5118ee3dc48a54daf9b5e2bf472b8f391562353c745932b251543be11d8cf49b972cac7b7521d96064aa26d7cdaf0fce36bc90e8dcb0d920fcc6c58d8f0bee4c84877931519824c2c9a98d3f1b8e22241cc8fcf1c1a1d247c49291174636e431288231d2a37846bd8d251ade1e449878a29173e38b458191551f924c6c9548d552662456464c8ccc9f9338ec36483f31b16372c9858dd1261e4c546d7921d1b1e17dc99090ef1d2a4d4c5cf8e2d22aa361c2af8ac51606330469f8dc711120e647e78fc91c1a35e49488ba3173236e43a486251a4a35bc5f687911e7211dc5148e5d158e1e4467b8f89104633ec6178ccd1a2e346c8ac8d5520e231bc3058e4f031646d420d846726aa3e5a563cea319324cc47818d55026a0f2c63791b5158e41ea9aaccd12099456637193311d663cfc6578ca31e3e45645ed904d1f2d455636483f31b16363c2fb932121de1e446608d3f1b8e22249858dd11c1644b25cfc791198234fc69d8cf71b8e222454883991f9e4a445cf87490c4a2fb464e8b4f2616374479c8e591e761b241f98d8b1b1e17dc71d8ac522aa430c8608ea9215a33a44078d1108e6361c2af85e110f60d146f19355262642642af8ac513760a9c23b8c4d185e136c74f8eeb206640fc401903aa1333a8c64c8e6b1f2a28dc5b48cd9213238929aacd1117da39641cd84770d920fcc72e91fd18ea4d5464c8ea3185e127c6458fa51a2e2d1c771535598ea39ac7818f95146e33fc6369355207138967ea8e24a077346c81d4b47968e346a9aac7cf1dc54d4e6da8e3a9d2b1b241f98d8b21ca3662737d1b518f6420c61b8e6ea59b29cc4c98f96a43b4c546e586c907e6362c6c785f7264243bc6d787912616374472c8e3b158a4c3c06f814b254248742398daea43b361c2af90e51b322ec45d98d251ade37846cd8b012316313c62f8e8520fa398c9a78d5519c61b8c99889731b0613b436a8823243a4b347e88e2d19ee33bc89582c11db6344474a8cff1e194d465808c77120a41e290ecb010bee28a40a5912d1d0a32646aa92cd243a38b29a7cc211afa36b29a6c4bd268f360c7844daf8d920fcc6c58d8f0bee372c9908aa51cca2c149858dd11c764c3c3b88daf1c7636d436483f31b16363c2fb8dcb26422a94732931521de4c2c6e8930f02b64d1c66086251832371c4448e0b22594d1e6da8f39158a052c3b886c907e6362c8728d991a4a35bc6f08d9b1d0a49f48968d551bc632649a34daf9b0e4cbc6108de11af636b27d2cd111f4a345c68d813923fa4ce65038f86a68f32dc371835b266536f66aa8d6ea62b372c36483f31b16363c2fb8de1261e38ec9858dd1262a35ec89291e508e6361a874c5c719a63c3a98ac6c907e6362c6c785f726422a943b88e65184237846bd9125260a36b2647cb0502961dc493387bd19ee3afa6e5ce571e72374487f529b958a3d749a4c3a91d2948c6582810f2461407666f8eeea61f4c3c57e8e571e722ac46a7932b25cf4a2c74551c199ca31dc8e050219cbe408c8108aa318fa4b9a860c2490c4a32ec860530f8d920fcc6c590e5261e1f9c80e8f391cae366461086c907e6362c6c785f71bc2)) (q (ReplayFast.packedGroup 6 0x43e48e88dd517de2fb47dc934f1af620946d78c350bee2e4c71d86c907e632f488b8e5723a23a4c5e08bbd160211cc990915aa22f445c71b8875218634ec6aa8a911d5234746888ce914a247f42f090fd245a378c68b8d1b267304e44019338a6174c2c72b8f39219d4a8e1609126a38f2cb48e352ab9ede07d472a5321a21a4c848188e631ae5440629d91011c562fac95553039c56322c68b910108ba3e127dccfb91702366472b8f391ba235146b79296a5d332ec9768d2b1a713ee69a78d7b104a452c86c91b11b5e4d3c6bd882522963a4c86c8c351c76472c7dc8dd11e72395c8e8847322b637cc71692e9180e1f9c87e52e9a3ca4c8494b8d6f21b21b5c1158c350bee4ba46aa930318ae45e46a3882120793ee694b8d451add37ce5148e4d207a351a7afca0705aa3e1a761cba502ca419267ec14b17822ef458092f519fa1d9288bd34f1b36445c6928ec31ba1433e6e892c499fb2b146248cfd1eb9459663791649b5f452c71d86c907e636bc8678f5f1be630d42fb8de11af643ac8678ac315be43dc878877121f237545a88c311c7e3ce472b90cb1ce62b6456b90d9172e2e4c5828fb91b364a8c8658c350bee378456b8ad91ce62b7c87b90f11af6433c56190eb1f72366c582877121f237545a88c311c7e3ce472b8cbb25fe49540068ed312fa43f49208e7e9be743646f98b5516a230c471f8f3915862b7c87b90f10ee249f46f18e73160a385c3b690fc9be72d446188e3f1e722b0c56f90f721e21dc493e8de321f239cc61a85f7172e2e4c6c58df317162b7c87b90f108ee2d446188e3f1e722c5c5888b931b16444c75192b51b0e157c136835321892e2e6898e2f12fa09b487e8b8b1b0d37ce65e8de1219635bc8818d5510da186c6ce8e0d071637ca7afc3f31b164392951cb550c063c8495185b11a253ee6582814b17822ef497a876519fa4caa720c8131c0940ce63d8c372106008c6fc4b8b997a4bbc51f8d3b1b8e2a444448b8b1be536be6d78b811b32395c79c9297239e35ba6d7d34f1af620946d7914b16ae2d446158b5b1c76472c88f8771233e4c845618cf71c5d4c8686c9321207a351a990cad115a61d928eec67523b94d3e8a58c350bee3782903c581240d472e8a58e9321f237548e58d991cae3ce46e892c49b5f452c61a85f716ae2d446158b5b1c7636bc6f08d7b104a447c8cf8f391cae30d42fb8d991bc235ec4128e9321f237545f68bef1c0a1dc45c090d9269e2c145628cf715c54d3e81e8d469c1f383c7854daf9ba24b12575cb0d092e2baa6b4cd690c154ad665e92b5147e371c4448e0aa2971b241f98d8b22962fbc6d78d9920aa363c2fb8de11af64d3c9908ad9261a40cc73290cb1c82366c7e990eb18924c2c6e88e3b158a2c5c5888fb91ebe452c5f78daf1b321b241f98d8b1b1e17dc56c9321206611cc7324f5f9b0e157c8138f5f14921e5c5958fc29f7336d471d4e419c76452c7208bef1b5e366436483f31b1641546c785f71bc235ec9a7932115b240cc7328fb916064c349858dd11e7239645888b1517d64a8495b8ea3266a2b5c56a8c49267a4d140af8d8701b24d4a99ad0eb1cce361c2af93351b6a33dc8664e6799321e4428284ad1256399c0ba834d12e634c47c684f1253a03645e19063138633647884fb99b5e452c36483f31b162fbc6cc8d8f0bee4c8456c90331cca4d3c6f08d7b261a432c9858e2d1f7236bc8a586c907e6362c5f78d9920aa363c2fb932115b240cc732930b1c5a4d3c4468de11af64c346e88f391c762b145888b1524de36bc8a586c907e6362c5f78d9920aa363c2fb932115b240cc732930b1ba238ec9a284731b0d49be87585050f2232f46f98a91187a399c735926f19fe32649968d869f7343046cd5033960a4d3c8a58bef1b5e366456c86c907e6362c82a8d8f0bee4c846f08d7b261a4c2c6e88e3b158a432c56a8e591c824a848198fb90d920fcc71d92a1229636bc72c930b17de36646c590551b1e37442fb8de115b24c846bd930d269e40cc79c8ac521962c5c5888b1516263cec6cd8ebb160a3ce456a8d8b18924c3c9a28fa326a6361c5328de29d7743ac70d926f0d6a28046c390391bc608ec75d4fb99c5a3ee45828ad51b164b948758f710a0a3ce45888b15256e3a8c031842f160a2b146c5815b1ec224ac55a8eb31fe625cc8fc92c69f73366c7dc90eb1892180c9938cf71da540ce6da8e3a9e774d3c8a58bef1b5e366456c86c907e6362c82a8d8f0bee4c846f08d7b261a4c2c6e88f391c762b1472c8f3b206622348038cbb1b0e389c136800d0e6e2a446e38c3d16c6341c966919b21d614144ad8e6b1d66326467f932ca337157c5628c4923363e9c6ec834b083a3b7296bcc6f25254d3e6d786c907e6362c8a58bef1b32363c2fb8ad5269d4cf663c8b0319063124628933d25ae3cac9948acb12921dec7da8fe721663eb47ba4afd9a8a30e298ad3151f3536be72b8f391ba243fa74ed20f19663a728a5d14b1b5e3ce457e8e569b5f36bc5be8b7f22963a2c9458dd12585452e6d786c907e6362c6c785f722963ce472b9321154a4a6c7328b811b3237845bf8b7d251630ac865930b26922c0c5808e2d268743046cd4ff99c2629229a4ce3b1b6a36bc36483f31b16363c2fb914b1e72395c9908aa5253639945c08d991bc235ec5bf8b7d2516) (ReplayFast.packedGroup 6 0x46246bb8ddd170a2e0c87b8b1b08e62ec45da8d81199607ec7f08a5d19da3fec3a48dd51f7e3a245f78bed1d2e3a642fb8ac51bc247c48da8cd31e1e313c7ae51f19f7e349464492731a0e0bb46098d9a9ff72ed45d88f891a62332c6c052e3a31232246bb8e3b1bee40c46ea8fbf073634946b78e8917de2fb45da8bb3170a2e0c41c8681168a3a4481a85f71b1637846bd8ec5155635346158e8b14d21cec8548b291a2e346c4c58f19182231ac63a86bb1aaa355c9718d94968b06b49395215a31243dc2398dd51f7e2fbc5f692151d2e3a440d68b45231235dc71d8dd5242a3a442398e971bee40c47df8ddd17de2fb45da8bb1170a2e0c6698ffb1a2246ac8b18d7b08923b145558d4d1d1647948928c99198a47c47874ffb99a635dc7df8a291bba2ed45d88b8517063fec8b192d321ae32648b38f0f122a12f46498d830f223c0a7fdd18919a635dc2398e3b1baa485474b8e9121ee2cac0d68df7206234945da8bb1170a2e0c6bd8ec5155635346158e8b14d23fec56290d724d6326466287911b3636847874b45a36a32246e252159f7e28a46bb8ddd1a4a35bc6b88bef17da2ed45d88b8517062e042fb8e2d15e637848d58b0325a635ec762931b224a2aac6a6908321024aa464c8cc5185648546748b451aa943de6bb8c171c752d266c78e9709623022579cd771bba35c45c085f71c5a39be7378de11af64c6a763ce751aee37746bf8ec72249481e83a83b720c93b1e73a8fbf1a4a2e145c18d7f1b363b146f08aab1a9a17dc7638e8a9edb41d44078f2ca11b15146628ef4a1af434c7df8a291aee37745c091251af6458c84491ad21ad42268698b8121113fee7df8a291ae24b4c7168ec79d2e479474852d382be47d2844c2c121ad39be7df8a2917de2fb47374c13849218946ac4e6f960639ba762cd771bba44c27dfd18917de2fb47028dd49f7b2f5c3054aad96020bb484f505d997e1bcc73f52f19a22377487d8cb902220a4c978910e9ccb3a3473252899a4e30c46b79044a347468c8d04e3f9c2236943044d69997635a483a4da796e640d487fcdd121fd35ce72c8df71c762eec6b951899cb2462471d8da71bed3a4e869911e9c4729fc869c8251af6434c73a8e229cb3396472b8f391d2638fc94451eba3d638ea555caab154e2974556905c9fd736946eecb5f1bba38ea9a0cd8b1fd64d02728cab11a9e4b9a983cd8f0bee37846bd8dad18413fae7f58e8d1cca2c1487c8d8b0b0204949838feb1d1a399462493051582296c7d38d8b0ee24bec71d90ff1ba2361c39d8c16a60f297488d81a521fe4a5c6c78e2d1ba235bc2fb8d871bc2366c983882115023944220862d1f623ef47df8ec51c8e25342808c1325a64222728d2e11ca2315c8bc86e71c8e3b1c2a191a4a60f32ec6aa8d5704e24c1c7fd8d3b25f93fae6c58feb2683363c2fb8c211b5a37846bd4fb7a09a159a7f5ccf11d1a399458290f91b1616040928feb21f2362c6c78fb71d1a39946248581260a018481192e11b16363c2fb8de1252e35bc9a08d9a9f6f38b487f4feba236069487f92971b1e38b46b785f71bc2366c9a08c7310422a047f584410c5a3ec47db8fbf1d8a391c60a8a2d234a16f48464feb9ca24b8462b8efd0dce3fac7b6879502053db67238ec7008a3db490391a508022bcc2de84cd03b22d2484453419aaa355c1389340a1f3362c87c90f7269e447287bcd8b1b1e17dc87b50f9a1f2362c8e88d8b1b1e17dc6f08d7b226143e66c785f723323092865c6a7182d47467468e6523a230846c785f721952b5e5908c16a3a331f48e88ac11f424c128e8c1250b023a34580911b25ea066c0d290ff126e3f9c6e88fbf0ec626346c391a50a863942878cc9f17ce2e9287bcde11af6411c612508b96022bbc5908b25212207d47304fa19602451a871d0e3217d30c66a28d8f1c594d3e6c58d8f0bee37846bd9130a05340a48654f0592963c12865cdad1bc235ea88ece8d1cca44748658e8d1cca362c88e8e3b1b1e17dc9a78e8d1cca31f4580907f186231245608cf1260a160452d80611f423e9c8118b211de2422c07f89391b5d30c66f08d7b1b5a3082865d11b25ea24dc7f38fc10ec616c42c08cf71d813bf64108efca69f24dc7f38763260a3f026d7ce45205e452e5dc8d6a9c771b241f98e3b22962d445c98c3521b217dc6d7934f15be432c6188e3f21ee35bc79c90f11cae28a46f091d115ae435487c8b5516064a4c86c90d521f22d5456f90f721e228a40a58e7316662cc456a8cdd17822ef492252939b36330471b83991c1a37d46aa8c6f25261f9c88550f9986a17dc6f08adf21ee43e48658d6f172632f4757800d1522371c74d8e371bea440c6aa4ad7a3a230d42fb8de115be43dc87889bb16a230c471f8f391cae43646c58ad716aa11cc6c390e70fce442a873c43713a2439a56bcadf21ee43c43f68b51186238fc79c90cb1ce62c5c56c8ad716262e4c5ca8d8b19fa366c65d92e91b0e1a640bd8d3923ca003468990111d4e182c3288de2a3a3362c872530b80c637ea9a7d34f1702366472b8f391ba235146b79296a69f4d3c6bd882522963a4c6d78c352616374479c8e5723a236648e58fb91c5a28a487c8dd517de2fb486c87e721fa46ac893d2a3235a449a88bc0a920f53ee68a5930b1ba23ce472b8d992396052c6928d6f1d26))) (q (q (ReplayFast.packedGroup 6 0x38cc6b051d19c76380c7638d2523a22aa46f88e3b1d8e380c6bb91d115522bd457b8df7206211245c28d7b1d8a2aac5c18d4d1d1630ac7448249198622642398d591b8e00343a38c59170a3b145558b831a9a3a2c7df873b2152319c7ae4c599d2e31641d486d51d3131662fb8af708923efc36b8d251ade35c48548c5918c231b4581886509f238b41a290751dee355c6868e709be32c046cd4dbf98923d728e8cb1d164235dc71d8d0f1a162e147018d7b1d8a2aac5c18d4d1d163a347638fbf08ee37743048e8915be33dc3f384730bc21b5481791d123122c745908b851af63b145558b831a9a3a2c67f8dd51f7e037c6bb8ddd1d1236fc5c28d7b1d8a2aac5c18d4d1d163efc1538e89247237c26dfcdbf026a25ac89291e5206a3b6c6c58c09047636526dfcb851d8a2aac5c18d4d1d163efc3f684771aee37747448f3917de2fb45c08da91d4636fc81a8ac523ca106489286bd00b2308468b8d951b5a346c11d9262a3a3361c74c8d8b18124744562917b19ca106409a896b1b221af488e91251b2a1c644718fc11bf2278c45f80b51ed52aa66bb8df720622e146bd8ec515562e0c6a68e8b18563efc3048e891a4a2aa45c28ec515562e0c6a68e8b1f7e052c83f925918be2bec5928f5c9553366c1248cc3113241ac1cc847315522e147628aab170635346bb85e11d16314467f8fbf01be37743048e890eb204d44b5902f224a1b546248cf719ea1cec76e4cf59b0e3a646c58ac516560ea49398d9518c231947b78cf511c6302267acb851d8a2aac5c18d4d1d162b146158cff1f7e1fb423b822b104620c417285e11812167c67a841919de447480e8fd09553370c5548c910fce1b54939902f1d3237c66f8903495532e147628aab170635347458cff1f7e037c7448dc31b52361c67b8edca4b331440a5907f2122318462d81f521522acc7b7511d9aee37747448b8109b630846d680f9224a04d4360911c9c071b548c48e2321a635dc6f085f71d222e0c5c28e0318564a2c6c78d8b1d8e33fc71d8dd51f7e26ec3f6860917de2fb45c08cf70fce11cc2f0902f1d2e302492c90d31aee37842fb8d8f0bc230242398e971c7618243f3902f19ee3a445c18b851c0630ac9458ddd1f1e159c5548d8b1d8e33fc6fb8fbf137619845c08b55222a04d44b58cd3236236546038df311c608ec77991631a2232fc77b8d471a1a40f445f8f32a4b346d486b922d1a2e346c09c88031dd6496426d8c071b52351c821903d02de02d48778d94a22b38ec6fb8b55064e35dc3048da9199a44546b68bdf19a2412a701d1891aee37842fb8d8f1d8e38ec6ea860914ba33dc3f384730bc21b548178e9718123a4460b9233958a3efc8f2855f1b1633fc153847717de2fb45959239083236a435e8d171a3604e4401923321a63efc3f68b81026a25ac6128d95207a02d48775233a36a20e491952398752313426d8c911bd947465628fbf08ee2cac1d4841909b636a42e3813523a12d566bb8b54a6232c0c6418fbf14522fbc5f68e4f20f6346c08a93111a2d3ae635d8ee296ab11248184ec79aee38ec3048ec70fce40ba763cd771c763b1c60b51c18bee37846bd8fbf145235dc6ee8d711a4a2e0468891fd1c5a4c6c8e04ec78daa3b1c5aa8e891d2240d42fb8da91bc237c42398e989be346245c28d7b1d8a2aac5c18d4d1d1631340e48e8d192237547df82a70fda35dc6ee8adf17de2fb45c085871bda37c44248c211a2e36b468d86750bc2302425880b502723ae487792391c053b1e8c48b551aee38ec6ea8fbf0fda11dc6ee86091d123ce46928bef17da2ed45d98b8517062e0467b87e708e6178436a902f1d8e42e45dc8d6d165645ec0d691151d4636a46df8d8f0bee37846bd8ec5155635346158e8b158a47949a78419224a366c35e8c131842345c1cc8dad1a36367c33a80b524c604e48778cef1b2a28dc78350b99c7635dc8188df6a22b46248698e75035a2cac6bb8dd51f7e0a9c23b8ddd17de2fb45c28b831922136c2c39115083237b441c86a7158a312c8da8a5d1d163e3c94587491d8a46c46bf8cc5246945ee5958fbf054e11dc6bb8ddd1d122e145c18d871d2e36a42fb8c9109b62a4c8bd8419158a4c7c85c534b9f124d2a763cd771c7637dc81891891a0e35dc6ea8fbf0c123a245f78bed177211246b691b5165632248548b45152644766d48d86a5c7330483351ef989a00448f751f1a36a435e7df8bef17da262c91691a8a42b47946c351ef991623d48f74ffb8dd6419a844c15f211143de7418bd11de92c2e58584c520fd2d5636a8e3b1aee18245aa918908e643dc58d8ffb0e9205d46bb8dd51f7e37747448bef17da2e145c1921521ae24546498a5d23e246245c18d771bba2e1486b89151926297490a847321ee2c6c7fd874902ea37547df8bef17da4b8c8da8cbf22424d3c88e8ec6a3e33a5c74c85f7158a0ea46f08d7b23e246d465f911d224a31247ae4b558fce40ba8e8cfbf1aee37747448ec7269e3a5c74c85f7158a0ea46f08f5d1af63124892511d99321e44781534f8e76052c58086a720fe318462f8da1a1522bec7ae50d7a312485423990f716363fec3a48d771baa3efc0a58ddd17de2fb45da8bb1170a2e0c6c08ced199607ec7f08a5d21ae4b8c8da8cd322423c3c6278c991d8e2c04353907f1eba318457d90a8a1af) (ReplayFast.packedGroup 6 0x35bc7448bb5176244748488c5f18e231dc6718f5d19da4aec6978cc51c7637dc6928d6f02b63cbc6bb8ddd176a2ec45e14f2f9b52363c61885f71aaa1b8c79780071fba360c7848ca304ca3672797cd77265240c2697ce971b0e17dc6d48d551b02326437184bd1b063c2a575cbb51762313c6268f0f1b512b5e7df8d770c12334c6688da91ada31340e48f5ca623380c9888ec71cca2b0471d8fbf1aee31f49958ad722394c465aa8ec71cca2b0471d8fbf1aee37745da8bb1224a35ec6f085f71b1e3a5c9888ac11aee3efc3048d0715d631ac62f8f5d19da2c846978d6c95d7434c6838d771bba2e048928d7b15823efc5148771176a2ec460b8b211eba313c6268c251b5240f466990e915d6045c8b1901f197e3bd2988d11d18d6317c7ae8ced257636a45e1ccd31b02045c80f8ef521ee1c6c5e14d2f99a22f7c7db8ef496ab3b1c7328ac11c763efc6bb90cb223a317c7ae873b182d380e71d8ec51af637842fb8e0321a63b146bd8b551bc217dc5808dc296ab2d548d84e039c063a5a5aad1891aee37842fb8d8f198a2bbc71d8dd51bee18245f78bed16aa051c7488ac519ee288c8178d2f19a22f7c8468747000e356c6f58f2d101e41d48b18c7723564c42697cac5198a37dc7df84771aee18245da8bb11ada0ea459590310832136c6d48cd3193243dc69790e89b8731f46bb8e3b1f7e052c83f8c17164236fc56281471d212aa68698ec51af62c246bb8fbf145218245c08d11068a220c8b1902f2546420a888cb83170a3a2c9458ec51af631c463b8c3322c635dc5c18b851bba29747c785671e7a38ec6fb8b5522213a565c28b831aee37747c785671e7a4ca45e18cd11d294ca641486331c6944461a28ef51c6a33444148bc2a4c746246ea8bef17da498c8da91112652434c62f8ec71c763efc3b88d770c122e0463e8aa91af637842fb8dc323620c24360902f1d2e380c8bd8b092631370e6bb8d8f1d8e38ec7df8b8517062aac6a68e651d162b047ae92bb1b52171c74b873b182d2aa67638e3b1f7e35dc6ee8e89170a2e0c7628aa9224a2aac6a68e65026a3a2c5608f5d1b86305a994d1891cea444462f8bef17da375493191b51a4a366c6bf8de10bee2e147628aab170635347458ec71cca2b046bb8d8f1c763efc3048f5d26522e147628aab170635347458e3b1aee18241c78f2f1d2e137481753299b521d64797902e9c073efc6bb934f182d4aee6bb81c9182d444688892bb1f7e052c580907ea57739d46928b851706366c6bf8de11d8a17dc5558d4d25763a2a88ecfbf02963994584907ea22339d4763911123122fbc5f68d771c76375493191b50c12447481784dd1d8e432c74b85f71bc235ec7628e031cc944466bf8ec51c06399288ed1891cea434c5f78bed1aee38ec6ea9263236a3b1c7df822b1702447470191891cea2fbc5f68d771c76375493191b51f7e2e145c18d7b1afe37842fb8d8f1b16305c59086a71d2e171c36086f71b52365488890d31f7e08ac5c091352362312c9945111955635347458ac1222144767328ec51af635fc6f085f71b1e362c8bd90cb1d2e171c36086f71b5246c46ca8c4d180e4ca28bdce93170a2e0c52e8d91a33e3a2a701cb851d8a2aac5c18d4d1d1638ec6928e03170a3b145558b831a9a3a2c5608fbf1aee2c2460b8b21163a3d7463192649c07366c6f092bb0bed498e73a8ec71c763a4c5c28b8324c639d467f8e031bc217dc6c891891aee33fc71d8dd522f6305a6c8cd7f2575498e52e8e8b2516467c7628d7f161239ba919cbef17da262c53891a89cdf31fc7df814b1aee41fc1768c16a5773b1c7628e651c7635dc6ee86091e5e40bc95d8e6f22494aee5608d8f1f7e212c1098e97257636a2737cfbf0ee235dc6ee8b81260a3582797cec51d8e47447324eb9960a2b047df87711da547465828ac11f7e1dc46bb8ddd170238f46b0519d9b1e3efc8ce8fbf1aee37748f29113224a084c6d4519d9d2e0fa48ce8da89c0746246bb8e3b1baa34946cd917b182d3b1e8c48d771c7637546928bef17da2e145c18ec719fe380c6bd8ec51556353474591d1236a3ae42398f2e9d73366c60b917b98fe3efc1cd8bef17da32241768f191dca2d0468d8d17167a2bce58092589e5f35dc71d8df71e5e2ee48184f2f8daa46245c28e031af63b145558b831a9a30ac6bb8e3b18b2092479792e3073237743a48f970bc222645f78bed1baa47448da86091ada32246e3800d19823a2c7638cff1f7e0e6c6928d6f1d12119c67b87e7205e2bcc7548d1d1a2237c474b8d871d3217dc6c5917b245a355c0b78d1718ea365475c8d1a95e746248e88b851c0635ec7628aab170635347458ec71baa2bcc7378e971d2248cc6044e6fa31235dc6ea8ddd1a4a35bc5c08d8f186217dc7374df18736037c41c873b1d9e30446778df098b337dc13b90309e5f2e147018d7b1d8a2aac5c18d4d185609247978ba31046304c69d80151e4d3cbe8c48bef17da35dc71d8dd523a246d46ee8e031af644946408b851d8a2aac5c18d4d185609247638cff1bee3efc1cd86091e5e35dc71d8df7177240c2797cd6d191240c444c8d590732371c6af837f0606119c79687e71a223cbc77184431be334347ea51d19aee38ec8e88c1695532e147628aab170635347458cff1f7e08ac6bb8ddd17021b048928c4918fa)) (q (ReplayFast.packedGroup 6 0x2b5c8da8d8f1f7e31645628e651d8a35ec6c586d71702396c6bb8e3b18b23b1c945917b0752305a72dcf5d189e315c62f8c492362351c660903d1cb639bc6bb8ddd1c51396e4448f0919be1b8c51b8c331b2a1f3c72d4c679d2e157c8f2918b2362319c6278c5f1982256c9198dc51ada33648c28aeaa46746246bb8dd51f7e0e6c3048cff042640bc9198c5d182d396e4108e5a95af434c6bb8d8f1f7e3164763928b22f6444c6d48ac5170a3a4c5c18aa71a9230ac7328e6f1c7637745da8bb119862b5c70190d319862b147df8bb5176247948c591b1189e256c09a91851e1d380e74b85c71c0623fc2e3850f19862ed45d88c99269a43a45b390691229380e8d88c491eba33b46c08e29122941a66e39068a30b245425e8dc71b063c245b392bc98b3434c6bb8b851d262e0c763928b22f62a9c6a48c2b1cde18947328ec51af638ec7df8a29170231648c28d771d2238ec3048e03231235dc71d8e6f18b2475474b8b851d262e0c763928b22f62a9c6a48c2b0c4a37545f78bed1be246246af83031aee3a445f18e3b1cde3164763928b1cca37546fb8d0f224e119c8185127a1a63b146bd8fbf14522e048938f2c9be346d4919868119ee37dc6bb8df108ce40c26f8c3991bee3efc6bb8c171be240c2701c85d205d46165b192bd197646c48b18e4d2309449e68891fd224e458a97cccc319a24be28eac1471d214a2e8c490d3160a38ec6bb8609251640bc8ea8d7b1b1e362c7378dd51f7e0e6c1538b8517062e0462c8e031a22498c95491350a26257c4048aab1a9a458c81e8c2b1d1647f46128b6312b62b046e3888923a247bc6d48e0b19323a5c73593310d0228dc619918b188636528e8d0d3170a38ec6bb8609251640bc5c092a9226a2aac5c18d4d1d162b046c78fbf0ee23a440a38e9706a64742954d1891aee38ec8ea8d7b0c124a2c8178e031a2237547df839b2552458c8fe912f1aee38ec304928b205e2c147df8771158625f4769512f9d2244bc8ea8d7b2552458c6bb8e3b1cde1824945902f160a380c6889263200a2a44907512f986631d40a38e970d02305c6448c5d90723c62954cd771c7639bc8ea8d7b0c124a2c8178b051c0634449318c591f7e28a43b88c83210642049548c5d186644bc4c38afb19ee3b22931cfbf145231ac65d91631693144c841511998f23092701d1891f7e28a471d8d770c124a2c81791d51af6380c8b18513160a2fb46ea8bef2356420c6358c6f186631748408c831cde31643b8810b1a36345c88c8e91225e261c0a3835315f62d247644e039cde32ec8028a91241530665f18f2ca5172c149458a231d2e306442e8e90983309b47df877115863b4a802cd771c7639bc62c8ddd170a2e0c69d8b63200944be7378fbf1aee37745c28b83022a461c7b78749158229747c7528ba1a647546bd8e6f1aee37745c28b8317024a2c5608d8f1f7e1dc4511876d23a23a5a945ca5d1d163e3c9458737225e458c528920aa3a34a1c60451d59aee38ec30491d523a24c8c42e902ea3a32e147628aab170635347458cf71d714c8e6bb8ddd17024c8a8eacb851d8a2aac5c18d4d1d1647545c28ec515562e0c6a68c2b1cde18946bb8e911c763a2c6ee860917024744892895b1832371c4448e03233a498a701ce6f1aee37748e8912519822e147628aab17063534615895b1d16363c7df8f031932444c6d451d599ee3ae2931d323205d47466bb8ddd170216046b04d25a22636a2930cc8112be4982737ce75170a39bc6bf8ec515562e0c6a68e8b1d8e39945608d771a4a366c6f085f71b1e38ec7df87710c12474473a8e3b1cde35fc7628ec71cca2e147628aab170635347458d771bba18245c08cf714463ae481788091ac1474674b928723a230243b6902e9cdf46246ea8bef17da39bc9318d771c763efc8ea8e03164a305a8ead0d324c63b1c6bb8e3b1bee3efc0a58ddd170a2e0c52e8e8b22f63e3c9458b090ace3b146bd91d521a62e0c5c28e8b25163b146bd8de10bee35dc6ee8a5d1f1e1d9c763917b161238ec7df814b0ee218245d98bb11702432c5c18b851d164a2c7628d7b14ba331471d8ec722f644445548e9518663efc0a58e84a1973a5c865931920fe40bc63b91630de63c328ead1b118fa2aa483f90311a0e38d44148e85186539be8da8b011cde38ea88ec26520e92bce64482ed075242a2592cb21164a2bca701ce03223a35dc71d91d5182d4d366628bb5176232649a690e8a23b46248698d111a1e3b1c6bb8e3b1baa3efc5148ddd0c1244748658345110640bc8e08e972112388c7638af51582370c8218e64a11336fc8d891251cca35ec584916318ee4224841511da1a63efc0a5911d236231f46318dbea3ab3b1c7df814b23aa46247018d0f1aee38ec6ea86092196220c81791c11b1e3a5c9888ac5198a38ec7df8d771bba2e145c18f5d15ae31345758da9122a12f46498d8302b6382a8ead34f223a3b146bd8de10bee3a5c8ea8c6118c6052c7ae8c6718be42a457b907e98c72bd483f4b559602427a8eacfbf24e64c4288ecfbf1cca447456091d4a623051c7484e039d8e35dc71d8fbf0c12380c7328b0915824c445aa8c631a0e33b45908d6d19a242345ef8fb698c73d746318c5f182e2c749324b55a62233147018b551d8e39945608b09170a2a9c5c18d4d185638ec7df814b1a4a) (q (ReplayFast.packedGroup 6 0x37846bd916aa21b2c049178d7f1bce4bec0a5909f23e6308c9428b53221a35ec61983511d1241fc848916318d631f46718d1d001a2a448068e9b1ca6410c4369271259544366118b5f226135fe8f99285241a35fc6118b5f1ce6476c6bd91309aff35fc6ea91eb16022d745df8b53177647349299249029644348188e43269e35ca6bfcd7b22d547ce0a391f2a37b3a6c61e91bca2d7308c5af9130a37b21b48de4c85a086308a8b9cda51c124bec1cd8bbf177631fc72491779e3235ac6448d6ca37b46f478551f398462d7c56f83f31b1640d410185f71bc235ec89851bd994646f46ce522f88e648bc58091f2a45f48bc5df8bbb22ee1b5456f83f31b1645cc6118b5f15be0fcc6c58c85245e45ac8c791f2a2d706b49178de725f649cc630922f1bce4bec8f9814b20fd32166c382030bee37846bd9130a2e740d410185f71bc235ec5f651779ad635b2917cd770daa11cc917920d160245dc5df8c6117da35ec8f68dd524b647345a291aaa2ef4b6c6bd8bec981b41ec0548e54a5b748348f68dd524b64b6c8e6516fa07a351a8ddce0910261e7c8dd4af396562bca5f8c16d01222fc261dcb5d16b205b40489161170d47ce73a91f29c4710dc93a51f398462d7c85f5219977e2eec90c4e79998a47cc73c4e59977e2eec1769196a31f2efc5dd918ea37b338c8484e3f970246f471f52a3970238fa869d0d3254544368868e58980f434c603511fa1a6447a94cce23253136266c48e589c232e046788e110c1230ec6f78aff1b4a375c704916f181a314c6b59177035a45cc6428b2f191a346c8548d0710721a9c60585a11426204c8b58a5d19ee35fc564916d1026284c2d08c3b1bde330c8b887491abe34ec7408007152235bc6a28ca91852364c3b68fcaa2db45b46c98c29212632fc8b18c1ea12737bc61c8d45212643426bfccf722d6297470886091b4a45bc6068aff1bae06b48b98c8d215220e46058e09165e346c4098d6b142616843538d07190a45dc6298c3b1bde45b46c986bd1efa162c6bf8cc322e21d246af8d3b1d02001c5488d6f195235126bfca5d1bde30e46a2909321a231ac65f8f7322c62b3460f5195970246528d8d0d3236145f65c086c91b2645f481750bd970230328c4d0bd23113e7e7118f9e9e832e047a04b8797022e1a81ed0d3207939d673a8d7e97e32e045f84f5397023d4a7aacb811ea93f5e5c08fd6a2f72e047cc4f4397023d0a820ce2320813e465c08f90a1af2e0470850439c46410a6eacdd5231136665c08d9895bf2e0461d51fb970214b25f6cc2316be42fa5f7cc2316be42fa8c5cac523153a2663b8b0720fd3efe5c08c3b07e6362c36a9034a37f05b470251fda31247f46ea4bb798462d7c85f4ec7a15a3e52945cd6b05da35b26bbce751afe46e25c0cb811aee4a2c9428de71d8e1b549174ec799ee39d494591b91d8e35fc5db8b011cea396486991891aee4a2c6f38c2324ba2e045df91bf1b124a8c8db8c07236246e47638d7f0d920fcc6ea8fbf1d123ce45f78bed23f61cdc56f8d3121ae46d48bd8ea31bbe40c46b94adf9cea396486991891aee4a2c5c08c2324ba2efc8df8d89180e46c48dc8ec71afe379c36483f31af637549428fbf13763a2479c8adf0e6e34c45da8ea309b6471c90084730bc2456c87a926d17612ede5c0928b250a35dc6f38adf24b611cc8ad4ddf9526377a8fdd1891baa3efc0a58ea923fa31fc83f4bb190063baa5dad189251637545d48fbf07362fbc5f68bb5176239e464c8d811e2e46d467f8c6d18fe3c628dfcd05251646fc5c091fb25093b1e76391891cb2434c5c0928b250a46e46bd8d771baa49746f38c2317562efc7df8adf176e2ecc69b8b8125161f9c9424d379b12301c95191b1236e38dc66088750732371c8618d37001a30cc68e8ea919d2203c24e8d1123fa39ec91690f5267248028d5d0311ae53b1e8698b8125164a148dc8d7b237e49746118271076e30cc8fd8c072362330443a8ec72312434c5c0928b1846497460391b119824a146ea8bef17da46ac7629189251637548df8b81250a2fbc5f681df23e247ea762d1b71a3a34ac91a4ec7a54646dc68e800d0e6e371c83391891a0e2e0494591b91af635dc6ea91bf1bce4a147df839b15be2fbc5f691fb08e6077c8ad91b524da48b46088a0724014c965608c7926494a2e6bb8b81251617dc6f08d7b1d8e3b147328ddd1ae230ac7169133170a2aac5c18d4d1d1633dc75c4c2b9d8e4a2c2fb8de11af63b147328b8515562e0c6a68e8b158230ac7378c9d1aee377465d8e93251617dc6f08d7b1d8a3b1c7328d771c7618246a4932310ba40ba749ce930c4a449495e8dc71a76003469a8517241535265c2928b0bee37846bd8ec515562e0c6a68e8b1d8e399467b8eb89d273b1c94585f71bc235ec7628e65170a2aac5c18d4d1d163efc3b88d771bba2e049828dad18413166335904ca2f72ed45d88c9919a604d4787528ba312434c763928b22f631645628b851d262e0c5538d49185639946bb8d8f1cde38ec6ea8fbf0c122fbc5f691131b522b5c8da8c672312434c5f78bed1aee38ec6ea8ad7236a363c7df8c591d8e4a2c8bd91131b5239946c5822b0c122e0472d83e91256184481791b11b2a301c624928e9cb746248698e6f170a3a4c5c18ec7251645ec5538d491856143c5f78bed1baa) (ReplayFast.packedGroup 6 0x2fc47a14cdd9baa47345148d89245e2edc43a8cc1249249746118cdd16061d348698abb22ca2f84619827110da38dc6e38d5f111249e47354abb976e48bc92e8c2316061d3486991650d3230cc1a882711c6e49343a48399173245ec6bc8dfa99bb49749178bb71baa47342398d1510ea338466e8c0716ba2d648b1920b001a1cdc6e38f9125c62aec56e8d0703be47641f091ab1f860832910cbbf180248847a44bb7976e35ec3f38d891c86458c91784731a2a2acc905800d1b8e178491191b71bce369465d8dd5239a037c8d8817b1b6647a48c38c0b1a0e1a048cb4db38fce2edc6bd8d891c86458c92491b102f61a6491784731a2a2acc905800d1b8e178491191b71576379c6f085f704063ce472b8da5152236347fe87371f1a301c21b8deb1a660e2c65d8ba71baa47341cd80df193a2b7c1f98b53186636cc6f38da51c12392490c91769b67302c0ef906501a623cc3148ba517c2418c7eb8db31eb240e483b823b1e923b6c60089b31dee334c8834f5992161ad47ac5197980e2efc5dd8ead232d2aee6f38da51c1248bc65d8dd5239a0e6c8619067157630ca8dbcbed245e390c8db8cbb23da43546ea91cd180e479406f922f17de2d0c1118d0713f625348c890651866338c7b14ab3956636247218c3b23612ace6bd8bb69877458c61d838b2079390e92e8c23250f057c82150d5a1aa308a7b1c3891ec54646917920d996a461a911cadf07e6378c9114c07a4922b7c1f98d8b206a080c2fb8de11af646e255dcd0703be302c72491769a2b2b7c1f98d8b1b0e3452883cadf07e63a8c91152498daa49226c4cbbf1b11492642e9248a1eb497461190412086180c8d05249a49235ec5df90f5190a36266c4910723d943d69178cc1249235ec6ea91cd07364a1456f83f31b16051c87a8de7220e36946f091d71c1217dc74782031d5e05ec90b8d87001a2a4455d8e9b180d43d60a3835319ee48bc66092491af637548e680df0ee24a145f7925d16ba2d4c8f58bed23da43d490691a12322144c8b18eaf001a0e2c61d8abb1a0e077c8ec86811dc23b744a692871566390a603cd0703be302c3408e49182234348bb8c07186545de3408bbf177645da55dcd5b1b8e2f8c79688f320c949266118b5f226140f69178cbb02f634725f6cc2315a22fb46a3903d249235ea603c27110da3c7269ecc7b1e31321669e8c84a36349746118c07236145d65b99174957b31ec83d5253947e4b8a6e5cc531b952fbe5f78d7b1baa494c67b9041234247343b88abd15762c1475f517798ea45da929cbef1af6308c9298de71bc217dc1018f391b4a38246ea91cd0fda11dc55f8abd15762b7c1f98cf71f7e1f9c88386d50bc2495a7dfcbef1af637842fb8fbf0405495e6f19257183a4bdc68d51ab99122d1296dc9cb1a35494e569925322dd48be917928525b6379c8b58d7b24a648bc8b58d7b25b6379c8f591a1235637548e687711bbe483492d925d177e288c6c4834f1c5d476686f8de11b3247628d5d1ab25b6379c91791eb2342377c9068dd524b647cc942925d18462d745df8b53249247347218477222646546bf8d07206235cc58e8b212656410c49591db16222c5c86f85151cf20d3c92091909aff4b6c6f3922f250a35fc8d58d7723d646845848ddf241a308c744907f1d4a46dc638904323fa30cc4958ea90c3646f454851ab9baa46ac0a591cd1af62fb26bfcdd5029647346bd916aa3572efc96d8de71aee46ac63f922f23d64684584907ea3570bb48d552dba45e4a1473992db22d639d4580922f1afe441c8eb928522d635ec8b192371cea463c69e8c851d522a4456f83f31b16377c6f085f70406427c6c352dba3b635ec93a4d3da4ba2d7469e8b5325b5427e97d814b1b4a427c619861b237a33fc36091731815463e90b8da49aff288c6bf51bd996e46f26bfcddf15be0fcc6c58d87040617dc6f08d7b24e948de6ef8adf07e6362c91b8c2316be35fc79c82030bee37846bd9130a46f361c10185f71bc235ec93a4d7f9ce648bc72b8d991afe48dc6f0918f220e45ac8eb8e751d1e39648fe4d7f9ce6395c6cc8d7f235e39cc72b8d99245e44347398e571b32341c97d814b1b4a48bc9428cbd22d635ec73a8e5918161b0473f8a91187a363477a8caf1d0a3c2c4368c32a21b3a3c8eb8a23220d46be6f08d7b17d935fe917925d16ba34f45a98a23220e4b6c642518fa43e369291bcd7b22d54b6e4af92daa3af49745ae8d3d16a6144c96d525ba3e648bc5ae8d3d16a62b0c96dd041233d377e6118b5f1bbe35ec8984ddf9bbe35dc91791eb23422c248f9826d158633c494292db24a649246ea91ed18be473492d918b0ee2052c8488223156e3afa6efcddf1bc2475c6f392fb029648bc611923724ea39d48c78d7f1bce4bec91b92751cea463c0a591af1f3d35fe8d08b0920fe31f48214ddf98462d7c6bd9130a4eb308c5af9130a46f308c5af923724ea441c6f392fb029633c48f9922f250a2b7c1f98bbf16a62eec580918f213e3a24619916306a232dc68e800d1522403461e8e5325623a8c6b58ddf1ad948de73a9130a31b308c5af9130a4eb379c97d80df029636948f9922f250a2b7c1f9916b086e39d48c78e8922c605ec65e8d1d0e6e34c482091a1161249d48c69236a3e735dc9178adf07e6362c8f98d7f221a463c6c382030bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378c7d9903695c32a9c5528c77160e052c8c4902b234e0b047b34aed97d6376c6ea4fb3a4fa39927ddcaa7154a052c8c4902b1ece31dc583902b00ae397c42a89371f763ecc0a591891fea05147268aed120a4d4483d82c115c2369487d8f770d4e3e649678afb216232446468c451b2e3c92967d02b00ae24dc7dd8fb3029646240a292cf24d631147928b291b2f20ec6cb92f3968237e287dcff50e763dda7cccff507de33dc76e4da5a312008c0c58df89c7b38f47324b31966248b46eb92a299f32c4458b8514a35338fc599cb31166646a28a4cb0905da31fc83f4df79bee452460590df254542f671d8bb91ada42f46168c40a16b38d477a84b3194e36128b7cad522dd4c36233917b17c205b47964e879d0a355280dca6905d6406a8fbcad523ed30fe3c88c3e9cef092473b4e17961a2b0c70b52ad95824ab26e2cc89035a371296bcb0325ad48d66609234a5673a1c9594ad995b243649864eff98aa3bfa566cacd21692dee5bd922f19f142b65bc90ac99e72dc4679505f962a417a622cb15188940c66fb8da5206131066d28608a07340e462051df9bc2477a909cb03242549965809264a4232c349084b8197023e62810cc4920414b4665b92d0a4d71cec9354e3d960a38f2992c603264949f6561927ca4632b0c9184df5996e37d2895cb072255443e65c910ea2cb2c0c8b2532b95824caa6eed0fb1bb9373e3cf8dcea2772c1c89d511b9d1a446a97dc5a11c692d163538b4497ff3fac6ee8bff1712302c97d814b186a17dc9458e85197235546b7915c971338ec6ee92fb02962f045de8c7f1ad635b4176908ea5172e545c9860b0d322ffc5c78ddd25f628a40a58c350bee3fac9458d0f17123a1494b8d6f1a8a35549798e2d18ee44ec9789116a51738ec7f58c0b1bba4bec0a58bc1177a2e2463f928b20fd2ffe61a85f71bc234845ad8b5116022c146cd919f1e6e3cd25c4cc350bee37846cd9296a20b37748828d64a0c348bc1638309198a018c2698b7d16fe2fac44482b1122a1ba42ed8747253e3c348308c992562334c7858b611dea3a0c5c4832d06922ffc6db8f131792332c0fd8fdb1fc22e545c9860a9faf3f3c7eb8ccf212949c69388f08a50b2ddc5bc8d9ca297435c8a590bc96b3435c3048d1f1b492d4e94b8de11b3537de6fb8e3b9c7648be9178b5316b24a146dd9275190a43d46bd91631b122e9c65d903d001a1cdc6e3900d25fa18a48dc8a2302ca325297ecb59250a36ec93a8d7b21ea458c81e800d201a371c9178cbb16a64bbc97e4c95992a419a6ddcb59250a36ec6118d7b1b12475c61d8c231af62d7c68a8b59250a49246dd8d8923ae458c81e8a912006003480b8ea11bd61cdc0bd8ba7239a037c9178cc1180e32745ae8bbf1756341c0ef924b17d62f8493c91b908363b44314835f1cfa2e3417d8e23212a441c74e8cd71d8d492e9178bab03be341c6118d7b16be34545ac9285249236ec6c491d722c640f454890031d361cdc7c68d31071605ec8e680df20c645ec149924b24922d7c5ac9285184635ec6dd8d8923ae458c81e800d202e2804768524b9fb2492c9178cc1180e2efc5d78ba91712161471191071932360478b816f194a425a5d5cb5f16b24a149248c231af636ec6c491d722c640f400690171d42356c6e38737245e33045d58bad20ca3b4447985851e5a39ec5f08a0122f52d7e5ac9285184635ec6dd8d8923ae458c81e800d1b8e45ac9174c2398462d7c898516b8b1e494a8e6cdd5239a35ec8b54dbb980e2d646dd8de723d6468456192831b76379c5ac928517da2b745f787710dfe46247e04dbba45e36ec5ac928525f636943b8839b1c12487c5db8d1b0526134c0318c1d24ba302c8c88c8716b24a1403184d305260e646e38fd9001a343481e91a3231a31ec0118d7b1e023b8c2918d14a323464468381652442321c6038b2d250a018c1cd8baf1752463463d80231af6471c7be8f011e32441c6808d0d19fe36046e68f5aa443468c5d3903d0e6e0e2c8dc835f249546466d2925d181638245db8d1b183a2d6494284d30526487c97d8a290ee248bc660919120ca1614910903d2346463458180231af64594619524ba49648860318a91071634cc80192211fb149766038da51c122edc68d8c1d165a2d64942924900c6134c1498beb243e4bec36b8771245e330492e81df061239e47398b59250a018c2698293245e176c27689351b8e37ac75a919120ca40f46868ce30b0a468c791918d19be35ec61983cb182939ce7868d0120c21ba40248333147a371c6f58d8d1d6a4644832903d1dea34346718585234631b4791918d1efa337c6bd8705182a30ca5dbcda5243e48bc6608b59165e347c6638be1176e36945978d1f17c2331c97d8a290ee239cc9178dbb19822d649428c2316be33748d1903d001a1cdc6e391b90c52419468390d3180e2b7c1f98d8b177e2eec79c8d871cae46ac6cc8d6b1ad9434e10185f71bc235ec8984bb79816077c1848ccf1dea1d1c2b38dc723722fc63149064a347308c5af8b592586301c56f83f31d1e38b48d1820315864a0479c4cdd98f6062c72751b9a45e492464e905b1f252d663f38b591af646e25accdd516ba2d646c491cd145233745f88d11245e2edc92e8c231606434c8b2869918660d441388e37249a0e645cc8d790f32182a5f8cc3b22c6) (ReplayFast.packedGroup 6 0xfcc6c58ab1206a363c2fb8de117ee2ac479283f31b1632b45ba8a91187a32f45bb8e6b1e16211c006900d206a339436a8e5297ef477c64e8f9517ee100c84383091db243c45e38bf099573c941f98dd50a7632246488e2b026a3a8a656d22f001a1cdc6eb8feb174e3c941f98d8b156240d46498b6f195a32ac5f18f92995b48bc71d8dd718823c941f98d8b156240d45d3800d1fd6324c5b790f11ada40c45b690111ab64a5c6b78d8f0bee37846ea853b195a2fac29581a11a2e182c6468b2912fe2f5438791df1aaa3ef46808e85028a3ea46888c189f7b38ec9178dd71e4a0fcc6c58d8f0bee3fac94b8d6f1aaa31045589035174e00346498b6f21e235b47de922f165232346eb8feb001a324c5b8900b1e4a0fcc6c58ab1206a1a9c7428145216233b45f1820e9f7b051c6c34cada45e375c79283f31b162ac481a8ba7001a3fac6498b6f21e240c45b687371d5e32f46c785f71bc237547028ddb17d23e4c64e8cad1942477c7de91b9245e38ec6eb8f2507e6362c6c785f7252e35bc6aa8c71156240d46208d6d20622a446c68c3d1e72375429d867909222fd4751902f192232545488ffd187a33fc7fa90c721353fd673588471d0a361c7fa86a7118a0fbc67b8edc992b3c0c87b8c951c76375c6208d6d192240c46ea853b066a211c78990f71c56452447a8c7f05da4bf264ace2b1d0a361c41c88f525f946e68df90ae9f7b2a4474d800d202209943878fbd1a814bf64c5902b12763c62757d22f23061cdc757503d97ce33648244d89a45e375c7f58f2507e6362c6c785f71bc235ec89252dd9e4a0fcc6c58ab1206a4b740a38d86a34b48bc6eb8f2507e6362c6c785f71bc235ec7f58497267549d66eb818f20614b769178b031e4a0fcc6c58ab1206a3ce46eb8feb1b1e17dc6f08d7b25ba3c4c99d849724ea0c5c72391a505b20d4c6f150f584ee40c2642cb03206644da93ac497199646b26ddd0311fb716847024ccb9c76375c6208dd5181e21748174f13a45e3c941f98d8b1b1e17dc6f08d7b223d4bc616091aca5bb3c941f98d8b15621b5481a4d4f9e3232246cb4ab1a45e375c7f58ab11a9e300c96e5117a45e2dfc5be8fe09c831e7c720526b9baa02448df50ab9bae3fac6d54df9a0663a22965c5052595452e616914aa303460471d4c2d9c7630b48c04d979c76375c6d28c411ad93c966eb91892545477e6cd9296988b411c6124c3795a24cea7ccd22f1861348664b8b9517222e9288fce652262447c8cfcb5116b6467c6904e519ad630b486b4d7d9afa44c2961d22f1ba24b0c7284fbb967238146ea533ba17e30846d68d6196fe2df496e52e7a17e4b9c6b05033a45e38ec0a58dd71fd6462495183f31b16363c2fb8de11af6411c620893720664cec81792cf1f76125c6a387e71cc93eee71d922f0296375c7f58fbb0a7637547cc8e5f10aa3374715918925460fcc6c58d8f0bee37849678e4d234e40cc8e18c41126e4cec8178d11167238146678b03186e3114917814b1bae37548c4853b25460fcc6c58d8f0bee1d1c6e391df252d311677a8309188940ce967922f1c762c0c7cc810b1cbe21548408e4f18f231ac0a58dd71baa2ce4702853b19ba38ac667918925460fcc6c58d8f0bee37846208feb058240bc12a91c3188a0c2477a92970e8e371c8ef4f99a45e38ec967814b1bae462495183f31b16363c2fb8de11fd63eec7cc9033234e37546ed8c411026470c79282c1092e40bc62283092062168471a87471b8e45c46cd87e71b2d3c96917814b1bae46249678feb1f324a8c1f98d8b1b1e17dc6f08d7b208e3c949178e3b0296375c620893723124b3c72f8855235a4cec8178b03120a41e48198dd51bb63fac7cc92a307e6362c6c785f71bc237e41849031245e470c4098dd723124a8c1f98d8b1b1e17dc6ea8feb0a76168471a87470ace371c3f391df208a3a0469390ab14b93c96612922f1c76052c6eb8c41126e462472f8855235a4cec8178b03120a41e481991c31baa376c4098feb25460fcc6c58d8f0bee018429d83092062168471a87471b8e477c8228cf70fce349c8c98e649b2f41146938e64988b35ec8238c24a1572b047324df99af6411c61251c39bae11248184dbd9b7a4112819cb030296462449b8dd51cbe215429d91011c5631ec819907b15ca4b3e917814b1bae462495183f31b16363c2fb8de11af63ecc49b8ae11f81469e6628cc31eef3e6c6cd90449f3348bc0a58fb31bae462495183f31b163fac72f8855205639347cc4ae19bae3fac5704f999ece438c5554fbb9c763eec7cc814b1bae46247fa8f771ca231048d3902f1cbe215496791c3126e37e45948c8d0296375c8c492a307e6362c7fa8a231b0e1a9c85581ad23914b3e71d922f1f32052c6eb8feb1f764b9c8c492a307e6362c6c785f71bc235ec8998e651882469c3f3902ea34f48bc7dd8f9925ce052c6eb918925460fcc6c58d8f0bee37846bd8c77160e37547f5931b234d3e66917814b1bae462495183f31b16363c2fb8de11af63fac85f50fb84aa333c662830921ed36966eb8bb920613ece9178dd723124a8c1f98d8b1fd6438c74652e796fe2df49734ae1a17e2aaa7ddce3b245e052c6eb8feb1cbe01848c48dd51f764a8c62083f31b162b848178a231b0e300c7d95181988246048184fb39b1637043b6885d0fce)) (q (ReplayFast.packedGroup 6 0x404c6e38deb25ba10bc79283f31b16375c6ea903525d618945b1906b255e2d8491d84d31c0a2fa4248851d214a335466b903119922f3c80a8b991ad132ae6e88d451ade36aa975d22f1e4a375c1f98d8b1b1e17dc6f08feb1b3636aa805d22f19e6353c96e8dd71e4a0fcc6c58d8f0bee37847f58e151b3636aa6a7d22f1e4a0fcc6c58d8f0bee2d4c9178f2507e6362c6a78dd1206a33cc96e8dd71fd6363c2fb8de11af632ec312900b1b8e34fc95e9125245e375c6798ceb1e4a0fcc6c58d8f0bee37846bd8feb231244c49a0500b99e649ac006920b19e5353e6a28d6f252d47d68568f949bb749d496f4c0d8f22399262dcdd70f8640c2771c8f51dc5422e9178f2507e6362c6c785f71bc2366c96892de9fcf4b7452e8ac116021d8c52d91471fce3e9c62d908a99e748bc6eb8feb1e4a0fcc6c58cf3186235bc6d5513f92b644fa61fccb7187d4c1e5b992909997143c6ac4dbd9b7a3e6a98bcbe90cd64c5a679ccf315ba332c9838c0d1baa376c6798add0a7637549838e2b25ba29745538fb3231233747e0813e9bb7376c03191f4981b32d4606922f1baa440479283f31b16363c2fb91651aaa35bc8ae4c0da5ba29745538fb323123f0409f51f5999647d41cc8e0d1bae332c96e862515ba29745538fb3231240c46068fc1027d3036917853b1baa38ac88092dd1e4a0fcc6c58d8f0bee459466e8ddb22ba35bc6aa83d7181947d696e8dd716c609dc8184c0d93d23c72983ccf319964b747298cc316c60e646bc8625085e37549838b9b17c24c2c70253079c824b747298cc316c6357c1818dd71e5a119c8184e419c8237528a8c8391b2d332e6eb8feb199645449688daaa2a348bc5818dd71e4a0fcc6c58d8f0bee37847f592df1b3636aa968d22f1e4a0fcc6c58d8f0bee37846b78d9b1a8a49d46c38dd0987f0d6c1a8850516e61e4461f9174a6630d449988ca325a14b7e81992de987f30fc39f8ca322a14b7e63b907e9827095491e4ccba45e375c79283f31b163fac0a390351ba235146b78daa99e748bc79283f31b16363c2fb90ff252e40d46b78c31160633cc9178ccb25ba2d345a78dd71e82371c52e8f2507e6362c6c785f71bc235ec7f5862518264af488f912515824b7c9834cf396a633cc93a81471b0d49d63538d96999748bc58192dd169a2d3c6eb8f411b8e3c941f98d8b1fd643fc6c785f71bc235ec52e8aa71baa3ecc8c4853b1a0e332c42a902319e62d4c3128e5324ea4af47158d87224a31ec20e8c491c6647ea665d22f160640cc79283f31b1643fc81a8ccb1b1e17dc606922f25ba375c79283f31b16363c2fb92971ade3fac87f9035169a2d3c7a08ccb22ca35541ad8dc71bc235ec65a92bd1a7e449488f860323e930365a98c77181933ce8198c7720fd4b769178f2507e6362c96e8cf3245e38ec6a78dd71882402c817853b1baa4bac68b8cab237e362479283f31b16363c2fb8de1170e353c6eb90f4970f477c63e9087205624ec8e18e2b190e2e1a679cc311ade4a5a6a7d22f1baa4bac7028f2507e6362c55890351b1e17dc6f08d4f23be32ec6794d4f9c76375c620900b205e14ec6ea92eb1a2e381465591bf1b123c941f98d8b156240d463e9087205624ec6d28d6d191a33cc65f8e2b170f29c40478f18a0173c941f98d8b1562217481a52eba45e38ec65591bf1b123c941f98d8b156240d46eb8d8f0bee37846208aed25d6477c63e900b210e40ac49d8b87245e38ec6eb8f2507e6362c6c785f71bc246fc6c48cab25d6477c843902b127631f45768c411baa14ec65f8e2b1a9e48bc79283f31b162ac481a91bf1b1e17dc6f092eb23be0c6c8054d4fa05e023c4c58d4e970f2e1c878831b205d2e1e79283f31b162ac481a8b8724be3752878cdd50a76365c76c91c31c553b66047898b19123c62843cc7d160241fa6a8cc9f1aa1402e9178f2507e6362c55890351bae3fac6c785f71bc235ec8c490f915ba4cea975cab11bae40c479283f31b1640d413b92ea99573c941f98d8b156240d46ea8cab245e341c79283f31b16363c2fb8de12016477c65d8cf29957381471d922f1e4a0fcc6c58ab1206a375c6c785f71bc231046d28d6d1956477c35381471b0d33ce5f1926b1c31402e6838dd50a762f8c9358e19197e38ac979c2ed1b2d32ae6838f2507e6362c558903525d732ec5f4926b170e4bac83a4b87970e0032975c80f076e4bac7964bf79baa1a0c3068e0498b32f9c6688c589ca7375c4c99030970f49ac5f18dd71ab63cb423390309c330a4c7f28e191e59354639b8d51195b2dd45bc8f949a8745c46a18f2ca01b357c7a851bf9baa46fc9178dd71fd63abc65e8f2507e6362c0068a910716371c8068c3d195a2dac6d38b8716ea2ddc7358f0b108e394c818827722e132b69178a91187a003439b8cbd174e3c941f98d8b156240d46c785f71bc232b45ba8b7716f239ac7858bf7195632f40068dc71bae40c413b91709957477c6558c9f17ce3e545e69014995738ec79283f31b16211c6c38cff001a404c81a8f391bae31046ea91890a7635b43538cab25e63c941f98d8b17c640d2979d01519da332409a8e2b244a31fc49b8145205642c449d8b291e324bcc77251bfa27a46fc7545015a02a402c107864d19e52fde9178cbd152230f46568b7516ee3c2c5bc87371f1a00346e38ba71e4a) (ReplayFast.packedGroup 6 0x38ac8808abca34b375c79283f31b16363c2fb8de11af62b846208feb18063ecc8c48ac3234a125c2898a5d1b563da48a6902f1ade366c6aa8cc116c6256c3718dc711124ac473591691a46313c8134bf789d640cc6eb8f2507e6362c6c785f71bc235ec6208dd51fd6459496b921d220240bc8188e8517ee45148d28dab229a29a46cd8fdb1ba64af28a2cdd71e4a0fcc6c58d8f0bee3784620902f1af61f9c88f4bf789d648746eb8c4125ae40bc79283f31b16363c2fb8de11af63fac30190bf0fce39927edc3091baa43ec7ed8e34a67f375c79283f31b16363c2fb8de11af637547f58c4523be40c499f8dd71fd63c941f98d8b1b1e17dc6f08d7b188a0c248ef91c30b4238d45fb8746a67f38145f090fb0e8e356c99f4bf79b8e4b027d0cd83000d4b0666191709dff32fc7f24d859f1634c46c24ecb9806157c29d8dd51e1a2bb468b8c87165a45447658d969e1b3eec5f08f0d1b2d32c671693149e1b300c0d68c8922a22cac85884eb19ba1dbc6eb90311f763c941f98d8b1b1e17dc6f08d7b18823fac93a90ff16823c3467f8681083a127c00f8b01205e311465891dea1ff49ac6eb8f2507e6362c6c785f71bc235ec7f58c6b18fe320463a91df188a09dc71d8d6f1aaa14e4814d0652073357c181933f84ee119c7964fe796563f9a845ccbb17c20da45b18dc71abe0034181907525ab203c79652759e4a0fcc6c58c3124e92d0678c8b411dc93c367868dd71baa3104340902f247e007c24f841d19fe2f8496a908b267e40e494b4f0d9bae37546208681205e48fc00f849f083a33fc5f08aed1fd63c941f98d8b1b1e17dc6f08d7b208e32c47cd8f9d262a374479c8ea31ac6239c96787370ece375c7f590451ade37546208681205e48fc67f8c031e4a0fcc6c5920b1e1a30c42db87e719ba40a473283171c8e4cba658cc9d1baa48fc5f08cc119623ce487f4cb1998e3c941f98ea31ac6335c47392cf19324294853817519622de477f80411e154cfe792933f1e7237446b392df15f94cfe65b83f31d46358c9678c99008205d478550399e4a0fcc6c58d8f0bee37846b78d9b186235548198b54a11733c46eb8f2507e6362c6c78feb1f364c54822908b1c594b566eb8dd518821a04817923f003e127c20e8cff17c24b546018dd71e4a0fcc7f58e7f0e6e2a4461e92cf1d4640e479c8dd125862ac457e9315158a157c51b8f0b20fe313c99f52cf99ae239c85752d59bae3c941f98d8b1b1e17dc6f08d7b1fd632f46224dbd9e4a0fcc6c58d8f0bee375c7f58cbd196636f27f3cc89035a42c2815cc89075242c296ecfb3231203e47e050379e4a0fcc6c58cbf198630c461c4e3b9bae3fac754800d0e6e371c5b18e80a68348bc9a050e3a45e438a87fd22f21fd433e91790ce9b5f36bc71d5289a45e4a22618d22f186140a69179028a1f348bc87c52cda45e4b32803d22f200d415691790549c2b48bc70a51cfa45e473a8c1d22f23052d969178b649c8b391471d4fe1a45e3f82748d22f1d2140be8178e3aa213442471d4d8fa45e363a7a7d22f1e9d3e5e9178f96a03348bc80c4f3da45e3cf26b6cd6d1c75324e9178c929d2f48bc74b4f8fa45e3e3a862d22f162e2c448628e909ba348bc6e84d67a45e359a71ecc031e4a0fcc36081351a4549d66b792969a9f421c6c44c039c76375c6208c03205e21746a74da797d242ba6a7d22f1e4a0fcc6c590351ba235146b7929698073c941f98d8b1806353c6d392751c7a11cc81b4da79a9e369c96e8a5d154e3ecc8c48937205618b47f38f2507e6362c60186d520693f9e7f38fc099e71b5481a4da7a10e2d549178dd71e4a0fcc6c58feb1806369c96e882319e6363c2fb8de11af64a5c8928d6f0f22355c96a4fe7a45e33cc6018f2507e6362c6d392dd1046353c9358e3d1fce48bc52e92cf001a38e479387912582312463e8fa0a59f48bc7548e7f258231ac6248fa09fcf11cc81b4fa193a238ca71ec6d5180748bc6eb8f2507e6362c6c785f71bc235ec7f591311806353c58092dd14ba2a9c7d991891cca2b048558d6f1c7a38ec96e8a5d1582353c6eb8c411f42317c7f34e3d9c7a4b3c9178cf31a9e4b7479283f31b16363c2fb8dd50a7631fc6388e2b1aae35543718bf6a59f3eac967914520fa0d3c6d14fe79b4a3f9c6b64c03a45e353c58092dd14ba3c941f98d8b1bae3fac8c48c03245e375c7f58f2507e6362c6c785f71bc235ec8238c25245e2b746a792dd14ba2a9c6eb8f2507e6362c6c785f71bc235ec7f58fb3231244c47b48e6512be4082601d0f9206a374460192c11a8a399463e8d6f1582451c71e8c2697ef4b741ad8cf31966375c5fb907515223a6c78e88292061353e9178cf31bae3c941f98d8b1b1e17dc6f08feb1a9e32ec6cd8daa9a9f48bc71d8d4f19e64b746eb8f2507e6362c6c785f71bc235ec6208feb195640bc710900b12be4a5c8989342a01748bc6eb900b1fd63c941f98d8b1b1e17dc6f08d7b208e30929a1d3431cc9388671d922f1c4200346e38dd7188232ac817900b1a9e4b747f58f2507e6362c6c785f71bc235ec8238dd50a76404c5b18e531c56309456e92dd14ba2a9c7d991891892023c6408ef11f821102809d22f1bae3c941f98d8b1b1e17dc6f08feb1b3636aa710ccf31a9e05ec68e4caba45e375c7f58cab19e6353c0bd8e21001a))) (q (q (ReplayFast.packedGroup 6 0x36946b68a9321613ade6078c032056365a827cd5b2145413666a8c9f24d62f846638c5b028e270c826904f1d6e16fc79684730e26415c7a54f6da0a2413400685bf1ed940a68fb9274981f375c57691f71e4a0fcc6c58d8f18823fac0a2876f181e40bc76c90291b7a30c47169315196e33046b28b55187140a66eb8aed0ede3104607902f1db205147869029160231fc83f4dbd9bae3c941f98d8b1b1e17dc6f08feb1b7a32ec65e8b551eed40a68fb8f2507e6362c8148d87215649ac6188d6f252d42ae8fb8f2507e6362c85592d51b1142ae6188d6f2155421e8fb9274a5ab316c5f08f2507e6362c6c785f71bc24b546cd90aaa5ab494c6e38d5f001a0c0c96a90749c77375c7f58d4515fa4c546b78e3a9db3320476c8d96a053375c5f091f71ba22ac46b3926b2051303e0a28dd717c2375491f8c0f1ba22ac48439029028a2c0463f907ea0532bf4818889904ee40a2843cdd71ba235148fb8d671fd632ec65e8c39210e4c52607caed1e1a3c941f98d8b1446361a6edd25f1ba94ac66e88ab115fa2d8c6e3800d24153fde0068e7e955f361c61c8dd11a892b9e76b8ae71dd53c5677a8bf91e2947de8fb8aaf15c23ecc8c48fab1fee4ac46ea8ddb181e2abc60191891f5e376c160809f25623754607867519ee3b527d7cfaf1f0a32346cb51f79baa376c6078aaf15c23ecc8c492f11f554ac69588e41238637546ed8c0f155e2b846018fb3231214ec68086bd10f2345c7d78fab17c2373c085867525e20b048fb85bf0ace04fc67f8e351a1a3af46848f2ca56337546ed8c0f155e2c0c6418ae118063ecc8c4853b1c564ac463d813f1f623ed47d58905058247745518c51158a408c77786bd10f23ebc8fb86750e2a3982777cddb1baa303c29d8e2b15c24ac463d82c12046300c5628c51154624147fb809f027e3ed47d88aaf1606320c77791410cea1c5473051dd9bb63ecc5708aaf23123eac1608dd71baa303c958813f0a7638ac7f58f2507e6362c6c785f71bc235ec8238f3518064acc17a91dd1bae3fac9618f391e4a0fcc6ed8dd5181e2b849588ff71f662abc8c48fab26063a8c6c58d8f0bee37846bd90471e6a4acc17a82c1027e14ec7158c031932337c35e88791f5e47dc786903299bf375457092b1155e300c8c48cdf1bae3fac9618f391e4a0fcc6ed8dd5181e2b849588ff71f662abc8c48fab26063a8c64c8d8b1b1e17dc6f08d7b208e3cd495982f50582027c09f853b1c563c348199140a3bb31140d2808f23ba47dc5768faf10f243ca730cd97165632241d490b11cc23e9c34d8c571d7a0f4c25d8e71210a4772777cdd51806462466f50239fee027c42a9023180631240478eef23ee2ba443c8ee899bf2bb48798faea06740cc8ee8d8719fe477c66f8c5b147e33049018f08a6070b0404f853b1baa38ac6078c0309b64c0c47a914115d9376e6eb8c41205e37546ed8d1122022fdc7d98ae1155e46247d589051bae3fac79283f31b16363c2fb8de11af6411c79a8c031586049499f8fb315c22abc8c48fab092e04946018ac3238624146eb8f2507e6362c6c785f71bc23fac9028e31234e391c8b48fdb0ec61d1c7f48dc7243a4a5c5a98d6f20ca355429c90309c8f375c7f58fb315c22abc8c48fab1e4a0fcc6c58d8f0bee37844828c03158604947188d7b208e309299fd2b31c624cfc63b8c849bb73ecc5708aaf23123eac4828dd7188240bc5818ddb092e420418b8e4722d1376e79283f31b16363c2fb8de11af61f9c88f4bf79e4a0fcc6c58d8f0bee37846bd87e7223d2b8679283f31b16363c2fb8de11af62b82819cc7b160640cc6cb82ed20fd4ac65578b031f66462495889051f553f6e6eb8fdb20612abe5578e412386375c79283f31b16363c2fb8de11af62b845819033190637547f58c031f66462429d8bf715de31dc6ed810b120a2bb49738f651a2e2b145968fef145e41f26edcbf718ee13ac581907b1bae3c941f98d8b1fd636ac6ed8d6f1a8a37448d28d86955f375c79283f31b16363c2fb8de11af62b842758b031fd6300c7d99189256224149738adb1eca31445628aaea34b375c6208dd5181e288c8174bf797ee375c79283f31b16363c2fb8de11af62b842758b03190631047f58c031f6646248d28c791c9a4b9c6d5933b15b63da47b28f671f8231445628c491ade366c566928d1a8a355465a8b631eea37446e38c6d1b0e1d1c55792472562057c7bd51a59bae3c941f98d8b1b1e17dc6f08d7b15c22c0c6418dd51fd6300c7d991890a76469456191450216241457692e71eca345c6288b2d022a3fba8a2d145234a375c6208e6b188e40bc52d84eb16063c941f98d8b1b1e17dc6f08d7b1fd641e49588c6b22d236ac99d8d9b16c6371c69190309ef73bd426e902e955f2c0c6418c032312042c08a8aaf1ef5348e3a38fdaa2d3300c5618cf7232545166eb8feb1e4a0fcc6c58d8f0bee37846bd9047184946966eb8c411cd6311c8178dd71e4a0fcc6c58d8f0bee37846bd8feb217e1f9c7324c479e4a0fcc6c58d8f0bee37846bd8ae109d62c0c6ea8c031f66462460792f12106420456d8c610216311a735cbf709d6375c79283f31b16363c2fb8de11af631046ea8feb1cd62fdc8d28d05228939ae8178c0f25e236ac99d914d1ade366c5a68b4f1aaa33045b18dc722a63d02958cdd50a76) (ReplayFast.packedGroup 6 0x35bc8fb814b241141166c790450bee35bc904cde12411300e8fb814b160231fc83e4b7d9972044477b4b7f96fe2df46494b6f96de2dac7c951c38a5641ca720ccbb25da0edc83a4eb7969a2d3c7a04d0b8daa399281bce5120613c36792914b1b8a37da6c8ca5d16fe2df46c8504997ca07ec852904909223c328efce910bed49d63198e512061387e6f091f7029635bc6cd8b551aa948768fb8a29243931be63781e91c3d34968fb8e2d1862349474851f7a3ee49d48ef8d5b206e2c046858dd71d6e39048e18f2507e631046ea8feb180614ec65f8cf725863adc65f8dd524d6001c6f5925ea4d737549358e051b76342c6eb8eb71c82470c79283f31b16363c2fb8de11af63fac7ed8c449b77375c620902f1d6e32fc6dd8e4123863754601853b17d6421c68b8ef7165a375c6208eb719a235b46018f391e4a0fcc6698ea3152631b467f903719ca342c6c58d8f0bee37846bd8feb252e44943608d8725a23ab4858834aa58737449619315158a497c5488d8d1b7649ac7ed8cff1c7a1b0409a8e051a2e40bc8438b2d0d7a3bdc66890311ada284c7318f2d1b822f8c75184191ff248e2935d26b23bf3adc6ea800d23be32fc92f51dfa3ee49d281bceb723ee40dc8ef8bd71baa49ac006925ea3bf375470291df17ad49ae6eb8eb717c239048e18d5b1e5a119c8184bd7a3ee49d28efcdd71d6e39048e18f2507e6362c6c785f71bc240c457691de9a1747dc93a8eb71baa32fc92f8eb7197e375c72091c3001a2a446ad8d8d1a162f846678f2d1dee2f5c8184d0b9d6e32fc5488d8d1b7633fc1c58dd71a1649ac79c8e412386343c8fb8ae11e4a0fcc6208dd5180614ec7028fbb1a2e2cb48438ef718da334c6688ea3206235b422e8c4b14262a4c6f68cf708f626fc7098fed1aa620742958efb1fb24b746818eeca10f375c75b85a1206136ee6eb8eb71c82470c6dd8dd4a4d7375c6e88d451ade3fac6d54dbb9dea38d46678dba9d6f47dc75b926b0a76375471590871a2e369452e924f069612a46438f80a4d737446b3926b15fa48fc65d92b0990f3c941f98d8b1bae31046018cf7190e40bc5118d8722a2157c20e8edc990f321c6018b2d15c21af4538808f1efe4b7476b4f819e72493c52d8c031b4a2974562853b1bae375471590871a2e321c59691f71fd63c941f98d8b1b1e17dc6f08d7b208e31047c08eb71bae3c941f98d8b1b1e17dc6f08feb1962366c8228d27216d3e0681786bd14e23e047c1902d1c2647bc7518cf71d96361c62d814708e601ac20c8de319da0ea493e8d6d1cca2f7c66c92891f3a49ac65e8f6c9d6f493c0a2853b1baa3adc71550b79e72493c52d8c031b4a29745628f2507e642da658d1f71962375c91f8f39249e296c6018da514ba2b148fb8f2507e6362c7f58b631b8e00346ed9289216d32c679283f31b16363c6eb8feb198232ec65850b78fce4a04732523f9bae43d2927cc030a76375c6ea8e2b210e345c70291f71e4a0fcc6c58d8f0bee37846208feb249e40bc91f90b725e63e6c9798c030a76375c6ea8e2b210e345c6d28a5d1882493c8178f2507e6362c7d38d97180614ec6eb8dd51c56421c68b8c41249e40bc79283f31b1640ac5118d86a0574bcc6eb8dd51882300c29d8e2b210e345c927902f247e47dc6b38cbb21ea4ac26cbcc391a8a37445118d869f373e6c98a90451c5a366c6eb903104ee2bb27d3cc49158a157c7d3503d80f640f2979c53b1baa38ac60190871a2e2cb46d28a5d25e640ac6cb50b79b4a2974601853b1baa38ac8438d17165a42dc979902b1b2d42de79283f31b16363c2fb8b531bae3104601853b1baa38ac6d28a5d216e31347d98ae123123eac56e8b4f169a256c55891511fce35b41b492e31f221d2285bcc031b4a29745628f2507e6362c85b8fa70abe2ac40ad895b155d2ac66eb8dd51882300c29d8e2b210e345c927902f1b4a297459691f71e4a0fcc6c58ab11e4a0fcc6708dd5247e47dc8148dd11ace32f457e83691c752ac66b6902b1a0e2ac46ea923f1e4a0fcc6c58cbd1bb64ac45488f391b0e30f49844ab19ace288c6c350299b16288c6c3524f965a493a72fccf70831369629d8dd51c56421c8fb8f2507e6362c6c785f71bc249d46d28dd51c0a49ac6eb903104ee2bb26d2d1df1e4a0fcc6eb8c411b4a35b4601853b1baa421c68b92f3165a3adc0a28fb315c23fac6c58d8f0bee37846bd90471e6a40ac9598e5f00c22c048148ab1158633dc7174ab195623c941f98d8b1b0e11cc7894eb7a5e631fc580907ea0534bcc63f8c031fce05148474aed99763f946959170a0732f8481c5087a3ee49d46eb903124d6421c5768d0717c237542338f2d060637ac92f4d4388ce350a843caed25e63c941f98d8b1b1e17dc6f090871976477a576cc0315da2cac6cb4f0d91ce3332576cdd715da3c345f08f2507e6362c6208feb205249ac75b92c31e72361c62d8c0f1d4640c42338f4b1bae2bb48148eb7209a375c79283f31b16363c2fb8de11af63fac65d8cbd23be31146a792a51db141364c58c411e1a3c941f98d8b1fd64b0c6c38f39181e3a8c8268d6d19122f8452e903121fe316c93584671e5a0c0c2df8d5f1bd63a046b7926b1e4a0fcc6c58d8f0bee378483a91711aae477c5038b55254a3c027a5cf2d205e4b3c2df4c0f981e375c6208c031916)) (q (ReplayFast.packedGroup 6 0x2d5c7a18df51bf62e5c6e8903520de443c94b4df59bba3fac68c8cbf1cfe2a4474d87371bea37ec91492969bf7377486c8dc71cd12e5e6a28d6f252d3d066ee8feb1a3232fc5ad8b571cfe1cdc7c88ddd1fd6346465f8f411cfe1cdc86c901117262e545cb87e71e812e5e5cb8be122f605ec34c8dfa972f37747f58d19197e39fc5488d8d0e6e3e345d390d920222e5c5c88b93172a2e945b9817b0d32182c149841b22f6333c91e8f951dea1ddc70e4f419bba3fac68c8cbf1cfe43647a092ff174e40446da8d9d02f634847eb829325153f5e39b8be122f536766ee8feb1a3232fc73f873716b62d5c7c8510f986a17dc904506f9bba3fac68c8cbf174e2e5c5c88bc11726186c837873715220e2c74d910f1b3a35048bd85ad1fae3e546d3867919353d0694b8ddd1fd6346465f8e7f0e6e2a4474d8df521b2371c7349229986a17dc9044df596b62d5c6fa8f90a1b337747f5800d21b233149148d191cfd48a69148d6f252d48a69149109186a17dc7f58dd7145237bc1f98d8b18624b5c6aa90d904fa2d6c5ab8df51e814366914910904fa37bc1f98d8b21b241845c78c31250e400a830cd6f252d2e3e7f5800d1bba32fc68c8e7ea45300346ee8feb24522e3c65f8e7e971f37747f592290e8e1c3404982b104fa375c06f8def07e6362c5cb8b9117822e3c8308cc717d6333c839915d198a37d41848f4d1dea3a0c64c8d071bca2dec19685b71e0e33dc67782cd220a374479c90351b0e3a8c4d98ecca20b37740ef9104a2bb3fac8308ddd199e331c9148c350bee2e5c5c8915d17c2428c47390591e9a32e46619208a0c32e3c6ee827d0c6a436461a8b511ea6134c830905b110a3cdc03190771e8a1a646a58e2d208630d42fb9297208235bc8cf92d11aa9416e6f783f31b16416c2ed8ddd1fd648a45c78f5309a64a7c8e190611bae37bc1f98d8b186a17dc6a58dd1206a4a5c6b78d55243a1f9c5118d871f3e180c8f290411b213e7e7cf9280a0b730c46b79296a5a3180c90e4d4b9a8a35bc8ae5073999e2fa424890a2971f2d6c5ab8f40a38709f479b50039bba3fac6eb8a291c1230d42fb921d1606436c6aa908119d2042c8878d1a9ebf183483a4f379bba1c0488750cf996644726eecddd1bde0fcc6c58feb219e44246a28dd11816375c5e08bbd10ba288c81a8d871b8a35ac6b650cf9fd637746a28dd1219e302c6eb8a291bde0fcc6c58f37206a3d7c7f58ddd1a8a37446f783f31b163cdc81a8c0b186a17dc6f0921720063cdc7f58ddd1a8a37446f783f31b1640d45f19217219e302c6eb839b16b62d5c5c98b950a560a4c8e1800d0e6e0e2c6ad90111f223cb430581471a0e2e3c6c38fd90d0234346085003a006482c8398d57252e352c6cd4f5f986231ec58190412106144c36a919ea0073fac7048d1b1bba35146e88f39219e302c6eb8def07e630d42fb8a9106a6378c401813920063d7c6aa5003a0063a6c65992d09e6f37746f783f31b163fac79b8c31181630d42fb8de120b632ec6598d551a96366c94b505b9fd6375c605922d1a3e2f846ee8def07e6362c79b8c31242e416c8af8e0917d6346c6a28dd11e72433c61a85f716b62d5c5c98b951cfe003439b8a9120223e4474d90030d3205ec968860b1aaa34243288a0705aa47fc7c3515f998e2d6c5ab8d21001a486c8af505b9fd637746f783f31b163cdc61892171c12375c605922d1a3e2fac68d8be11a8a374479c90cf073630d42fb905b1cfe329c8528c6b19663a8c6aa8a071dc542966638b91172a335c33c90a5214e3f8c7ff8dcd148a35d2771cc8b1dc5416e5ca8feb1bae302c9168d1f17c22e44663800d02c22e9279bcfeb1bae302c9168d1f1fd6302c63d90cf1bae28a47048beb1c9e346a779cc7b161a420a8a0c675228221e47794ddd9ade4a5a867cfeb181638248678beb1a36262c8848dd71bde0fcc6c58bc1177a37746a28dd1144621746c390351b8a35ac6b652819e723fac6eb87711bde0fcc3f3919f15864a026eecfeb181638248678beb1a36262c884885d1bba35bc79b8f351fd6302c70490cf17d6346c4c5910917c2331c6888dd702961f9c8cf8b0520b630e463f8c6d20fd416e9058b91172a003439b905b1749352e7f58dd7029631b45aa4ddd9bba352c86c50cf9fd6347c8678c0b14e244246888b891fd6347c8678c0b14e244246ee8def07e630d46b38e2d1e72306c3b68de323921f9c8cf4b899b6a3fac6058d1f171238245978d1b186a17dc6f087e71d5a2e9c5c88b93172a32ec7f2800d1b8e325c7614ead9b364a5a8e4cfeb1bae1dc493e50cf9fd6302c53891091bde0fcc6c591c9219d2e265808b88a5a32e5c5e08b9304ca35046ce80b12129413e8278f2c98db2f045de82ed1a2d3c5677f8cbf1522363478a4bff97fe336a68bcd6b1ad930368b18d7b217e30d47168d449a97458c6bd91311a8e30d479b8e2d1a953c9652e8f251bde3d746248c0d1cea09244ad90431cc9303685f8c0d22992cd6011818b1669421e8fb8ac51b7e444c5928ea322960fca89bcb05226d3f6e95f8dc71d6d2b9657290829b77331409a8ef495cb2b9483d4e058f3e204c8bd525f8b8e3bd2935c6791b4d479e13291e697a72f545e98fd0978b2f146a84e2f958609b471752c38b420b1c71a4e4da3ee28a4726507da3ee052c580907ca413) (q (ReplayFast.packedGroup 6 0x444e88991f6a15342a48fb4ea39d463ce2895d12b23ed393e5a88e4ea1772ccc85d5035a06a374274cce991ba13d3e5998f4e9f2f2ccc7cb50199666406279ecb331e79378e6f18f389ab3361c6e84f8f96663e3a6d6cb331b59411e59990469e4b2ccc898514d96664532719cdd71c6543166f790c49ee73dcc8fb4f7d9efa47da7b7cf6f23ed44b66e8912d23ed2b8e5bb8ae295732e4c55c4e5597263952703cbc11c0d30565ca8c14a1232e4c848508f9726423a841cb51210542065a890809e432ddc7904d3d972641fa78dcdd71e353c665de8f18a0f72d4483d4e5f9bde0932770cdef0a2930465de8c109bdb2f046f64eeb96923baa773cbc11dcd3ac65e08eb09dcb2ef47724bff97fe3b8276fcbff1dbd3b765ff8edc9db72ffc76d4ed396ee3b4a82acdef08313b065bb8ec09d7f2ddc75f5025966648bc4474eab9782363c74b8da91d5631341c78b59167e381a806c5a1201a3d5a7e9cfd31fb52b667a98ad89a2f37bc58b8b111a2d3f865998747000e40447ee8e6d250a3f82934cb51166631ec5818abd022a2b946878c831b1e17dc6f08d7b24d240948fb8b0319062b146e5914aa04b41548125269966647dc59692e718a249a2812cb5925462fac7344db1a3ee29740ad8f5d18924a6261acb3317be3e5a79fc50512b63cfa632cbe122c136868fb8c8918921cec41c8da0964731846328b229e632f046f78c4d158a2a946488a931656136c91c87971e6230d44c18db1204a417a6fdcbc118c2317c6f64b0f8e36316257ece2d15f93ce679c8dd0964f47dc6418b0f164d2db665a8d3e9e533ca462052ab9f861c6477c4b23a3ee2e4c5918b1f25554a565a89294a1bb27a4986507996a241e48408c7b1ea240bc1b2858b21b937466e88d451ade2db27a8cc0b18813b3e5ff855f1d9d3d4e59990be966b37bc9518a5d217a09dc59a8f53166a343c7a88b351bf639946f78b3504ee42f49518a5d1cbe2ccc5a890bf1af62cd413b92a31b5635bc69e8b331a1e09dc44c90bd254633946d58d6f14ba2b1459883a91e4a2d6486c8d592072485c7348c0c9a7b3a4469e83031abe4b649068c0d1866436c8b24d3d96662ef45f18467217a32246d58d6f1e5a051c68892171d2e303434088391a79397e6fb91bb22461d246e38d5f1cbd3d468be8f511e1a288c74b4f5190ba3a427a9cdf72376448c7a987491b8e357c72f917c9ea74a8c90f82772246371c6af874706062fec81c8f5308ce4b0c79684dd1c223a5a72fc30317f62b1459583a920723d4c5ac8a130d7a381472f4bfb96ae3a426fdcdfb1e1a11cc74b4dfb8daa3a4259acb3316a209dc44c92a31b5635bc6a285f71bc235ec85f8e65049235641cc8d5f1c1a2cd468891bb242e37ec7168bfb17fa2fe48b28f511aaa2da465a8f1c966b2ccc44c82770bee37846bd90bf1cca09246ac8d5f0606371c0068b35197639fa59acb351986119c93b8e76966b2ccc5a88df7113209dc2fb8de11af642fc73282491ab2357c1818a5d154a2a9c7b292a31b5635bc6a28dfb1c5a284c59a91651e5a35545d18cb51ced37ee5998dab1ade35147348e2c9beb47dc6e2914aa4c3375c62492609de72d442898ef2a42b47dc90a90349e533d7c704504997962f345e4923d209201e47944f5fa1b2346a702cbe31c0a3cb268cc00d1a3205ec7af8f5296af119c5f18b571e5935f65998d7c99f337bc67c4b578f3e204c7a94d41905235025adcccf04aa3bd27a0d2971bc2366a68bcac507521e5a838cb33172642ec8bf8d1325ea39d27e5cccf1ded3f165998cc322e21d248c18d5f06060e646bc8fc512fe2694006831308ce3cb45cd87e70eda417466d8fcb0c16168441490709f97264c7e54c1b9b1636a460d83f3189645fc86b4c1b9782362c6d483f31922435c5888dec977b0e6c8fb4b49937647da5e0c2a723ed3a263f691f69bdf11dc8fb4bff81be47da5a8ca2923ed2e5636b91f69727052c8fb4dd7845647da5bbc77123ed2dd65ba8b771e113c2e1848f0a9fd737ac7544ccb8c4a332a68cc6831fc943068608d60a5db371c9764b6d966636aa637cb0d18dd4ae66268ac125713c9e65e8e7e99272ccc63d8b0d15ca4cea781ce3916ea3c0a71ccb331c72324c5b5cb6b16da3c9a884d209252d467e6c785f72411369e6688cc325f229cc5b187491b8e3e348578da70e8e3bd403c934b09ba38726d3c3391b4d30d661a84189cd347dc5148e091816337468d4c358b961e5a609d17d1bee304c5ac4ddd9b1e17da86ccbeb1a3d2cce59990d91b8e377461a85f71bc239a46cd929696672ccc8cf91090eda1f9c68c8b0119ca4364808900f1fd6375c5148e0917262e545a88c771c9e41ec68d8ce905262ffc305519f9a322c047f58dd7145241048cf8473166634645808feb1bae28a40a58def07e6362c63b907b252e02a46b78e551a8a2f04744519fa33e2ccc63b8b489d13361c6e84d199a323fac6eb87711bde0fcc6c58c351d122f045de8f391b0e051c511847300d640d48848de321b649f47168c1b233d2ef66e88d451ade4a5a5e0cbc1177a1a9c68b4e899fd6375c0a58e89166734646f783f31b1630c46b792969bab2ccc6ea51a9a3523752920d2411ba946d68da8dd4a1bb43746ea4e2b9c56375286fd0df1ba934666ee8feb1a3232fc7a08e7f1a6637bc1f98d8b16b6) (ReplayFast.packedGroup 6 0x159c77a8ef7102e379269fcd3f1bc217dc8458e1b18c231ac63f8c711bee30cc8a4911d001a1cdc6ad914b206e2d142338e051d21386e8a586a7260134fe6bd8d3f188a386c8a54d3f9af634fc8a58a5d186e411c79a86a71d5e2c04848819b22364acc6938ad31b5934fe9a7914a9e2b42ec8478e749d8316c4760505da59a4b6264fccd1193e41740068dc70e6e32fc5d38a7310ea483478a91f50eb2326a860cb4f169a32ec8608d3f1b723d0a6eac6830c1a37526a8ccd11aa1381e6268e06a59337846bd4c8598ee3212703c45d1c0d4526224903696b7371c3a38d5f16b63d549619036a5974b2c8a492c91a4a346465c8cbf1d1e36aa68cd14917c64b2c81b846708923f94796892706063f7496590370892119c5349149259234945f18d19194a333c8d48e190b423a3c8048b691e3e36aa68cc9271b1a356c2df92cb206e11248a492c91a4a2d3c5a68ef710524a5c7c88d191d1e48227f2c79f102646a26d5d2091b554b269288cc316c6371c6af830316ae40da692d17d0a26297495692d722924c949658ac1160a39d46928de1186617dc1ad914d0dc63b4c6c7889513ce3a5c604927502361b040ad92c91fc934966cd8daa9fcb213c7824ad595aa4a8c86d9238a29333dc93b8e910bee37846bd9035259645f452e8ac1160a45e46d5914d1ade45246a28fe514ba2b0458285131da53f96716908b1fca3fac6cd800725c6452c6d48b25189a3d7293bd17d1c2e2c1452e917d12fa45e45608db5259649dc692908b1fca3a148458a5d1fd60c0c8a5903716560ea468b84670892415479686bd17c22d62742d14d1af639d46f08e850bee3afc93e8c331b1e1ef44188c09223a41f48488651001a490c6838d5b15fe3cb2692ca5d22fa2c144be917924ee2b046d58d6f1a8a36d49658e2d22c63a3c6188d7b229a349452e925116c61d246e38f8b1a621d1c8a58b2b07523cc468b903720aa36a49518d0119a604d48dd90b49a4b366c75f927d1a4a48243de8c0919320d6c371907d2666317c8f18e96a5c7334c09a90f7206d47be2248be31e5a18145098dcf22f53c563418f14a2f32b044af8ed2a59733dc52e8df722fa4b2c2518881131629c48bc8f2921ae3b7474b81471d2243141d4914aa59729748be8df71de645e481b90bd25962974560917d1b5637dc6028ef323de458c6cd917924c249dc6bd914d206e226492892e31b8e22241cc874912b60bac0a38df4a5973a5c41c86812595322e6268c8b1dcd3b7676e8a5d0e76452a76ecedd1072452a965c73b1db937d685e8d311b1e3a447988467245a2cac1d48d171b523f5482a8b59193224ac6808cd71b0a3c242a08f0ea3df29749308ef324ee2b048c99179180a3f9473a91ef1b1e29745608b0506a6302441f8ebea3df2974930914d1b1e3a448f78df51b523a5c64c815b259636b46104dd78f8640da845d21702da02446ea92a2a4e70ea49394c0598fe4c04176914a9fcb40dc44c827720ca1d246e38d5f168200341818fe526192f7e1b48bdf25b21d246e38d5f1682003418190751e5a3014845917aa4ef49dc65d8cb3197a375c8a68c331d0a39d293bcdab22c63a3c6bd914d2293330465b9208a2f317dc6f08d7b14ba49846d5914d1ade3514716917925c645246cd4dd79af632f48a65149a292452a971c95b25c6494613b9036a2f31d246e3800d1d522d060b6809122f5464e4049192a58b320c71692c49bff143c94e4f399c9a4b8270dcc7d0d4e4c025e5c6a71ce941266fb8e6900464362832c27720c94cae9958e64a00342fc7324bc9a2c64594619521599121cec6d0883921d642a45948b589ba348546e84bcd979a2f2464f8ba7197e39fc39b8a911bd640046c68ef71dea205c8248cbf17922f3473f8a911b1a3bd477b8ba7179635445a78c9f0e6e2dbc09a934b1f22386c600917b0cfa48f2824d04922f62df48fa85eb193531be5a88c6e96934ae48fb4c9396a2324a8a0cb4922812b9e5a48ae6a10f421c79c4ae596a22b9289bcb93226d2dde5bb8dfe957b2d4455e4b7f96662dfa717cb771c5d41fe5c9907ea6032e4c9804bbd977a2d028b2cb5122c93bf659991309d5f2ccc7574e8797263a1a6b1cd631e71445e5999116968b2d148fb4c37966630da99dcb33267536ae5998daaa5c32ccc97351a79666469a585cb93161533765a88cdca4732d449785149972645226e5cdcb23ed33ce6798dd0988b2ccc62251c7a38e47da6dfcdbf23ed2f065e09238a3df2f048f7534fa69e47da939d27323ed2bce57991f69b8b37148fb4aad97262ab2969cb5125a54d065999340964b2c948fb4c73a3ee156c639822b0dae4b8462b8efca3332ccc8cc5325a64a47da5aacb9316a94b3659992cca5af2d4496b531b96664c6a933cb9324cd3a165c98e84a44b2e4c91250079666401a8c5d18b23ed385e5bb8e16a2672ccc899530596ee4c12997cb77265d49f65bb927c98d331a48fb512596664492995d32b23ed42fe59990bea4632ddc918535196a24d42909d21323ed4bd65c992f4972b2e548bc5243a48647da932d26523ed478e8f191f69bdf37bc9285211a42247da8f2d1e523ed339e6eb8ce6a2cf2d448b351839666460a5b2cb3316c946b65a891aca45748ac8fb519396ee464a916d22d23ed47866eb91e0a2772e4c89d4c0d97263a127aecf5d23ed))))) (q (q (q (ReplayFast.packedGroup 6 0x3f746f085f722c646a45ac85a11c6a33fc7728c3317924b5c59f8bcb22f93aae6f085f722c640dc8d485a11dca38d46198bc919fe4b5c755875922f92f2e3ac83091b1e3a5c6d488c51bda42a46258bcb22493b963878b7d19721c046528d4097f74a5c8a58c111bee3f948a4903708ce33c46bd8bfb14ba3b945a892971abe4b0470e8d9a96a30c0c0038f2d17c246a42d08e1d1c6a366c9608b5112fe2f848d48ad925462d6486d802322fa37dc7ab8dc70e8e4b0c5118fc496a3371c7e2917d16a22ccc97892e69dcb48548a58c111bee3f948a48cbd206e119c6a28e2d1d1e3a445f18f2d0606357c5b292c116a61a9c5808afd83364242608d215229640dc6a28c891072304457f8be317c242a474891a90e7617dc57e8de124a235ec98b8e2d21162bb2608d14b1072343c81b8c1104ee34fc7729163160631ec5ea8e75269e395478a91e297ab452c81b8c1104ee34fc772916319ba2bf47488d8f17aa2f4441c8c89262e368439d90a916523ca486b8b1516222b648758f1f1b5232648b384a310ba45f28b3d16318f62c0c78c8abd1792459c67f8ce90dc6383c78e531798f62c0c68790bb2546412457292e09dcb4a5c9128d9a98234a5c6088ee5252e304457e8e911a7e452c98b8d9b22c6128c42e917c9dcb3b9457e8e911a7e452c41c8c8922c631ec78c868110ba45f2772d2251b354c5e41c8b0118fe423a57ed215252e34fc8a588391a1e35142fb8e2d15fa37845818d7b1b364d3c72a90bb23c702a495190491579304690a914b107232246088d3b241a478c98b8ee516ae3b948a59037182234ec8b88cc11a1e412495191df1dca128c8be885d1d21477e2fb8de11af642ec6d090ea96af3c648b28b5723be3552772d215229640dc4bf8c111a7648348f19317107232242338d451c5a3a445ab8ee51a1a40246778cf717fd2d5e340885d22f930468a5903712fe20e46448467124e3cb46888cf7072645f43408f19182231ac686906507323f546778bfea62f485463d8c751d1e355278fc49f19152d6e6f68c4b1889490e4508e4ea01b4a540858f2897f74a5c8a59037269e366c4c992c11b8e357c1818bfb201a340481b89932582330c8a5924316b63c7c67f9316a48734048a5917d1d0a48548be903713264b046e38747198632f46a28cd3248640dc4c992c11abe0c0c6e38b56a4873a442fb8e2d25ae35544148fe51ded40365ab903497f74a5c81b914b269e366c4c992c11abe0c0c6e38cc317f617dc6f0900c9d0b36a42c38bcc9e3f1d645ad500da52e452c9a790370892366c8b88fe522961cec81b87491b8e373c3a391a90b42284c71a8cff19ee25fc8068cef1db52da668b8e109c3b1a9c6fc53179b522f3662681c9192237b2828c60d197e05ec83a8a911b1a1cdc91e8f8d199e3bd48288079179a137498b8e1c979b18345e64dab87e62dfc6e38cbb16c6341c35a8a011ac6378c00f823b19ee2ffa7a1cb4d169e3d0a5e3c52b196634625e2cbc7178934665488e9b001a404469981a10e1e39b49428f429a4b37748234ea9a42e3aa276eccbb12fe4bba6eecddd1af548566b792969bbb37746f04e078022381a8a0c0f9228131c628e841f22f5386e67b8d010c0a415297cccc325f22e8c73b4f939f261c4c7964dad9c3a373a7becb2b191a1af47be51419662023c794898b22812f066c583f319fe13742e38bc09c0b4b2c7324bbd81524a5257ecc7f18f62bf265ecd3f24a2422c81b8e519ca24b028f1cd3f19764944845903722e2394657687491a4f357c181930c9a7f452c69f8e751a4e42ec9518e5123c638447869149197e422c2338f2d060637ac73f51e39a7e39d469390bb21ae4a5c6cd8de10bee3a448f18c6b197e32f46fb8c451072322420e8f19177a3ca4538885d22f9478e94b8d3f1b3637842fb8e9117c6478c67f8e051bee1a0442e917ca3c74a5c69f8d9b1bc217dc7488be31cea349c85d92a31ca2119c84591e3252e34fc6cd8de10bee3a4473a8d2721764a8c728846721ae422c41c8c891b5a297463a8c8118663114387911d04ca3abc00687371522404474d8e6d250a3e426d6cf19177a3ca4538885d22f9478e6fb91491e5a0c0c6f58e7e9a4f4a5c69f8d9b1bc217dc6c78d2718c2317c8f1914b0e7636b48a592971a7e366c69391e318d6386c6384dad9d2236b45f1903708ce31ac84591491c323cb48d485bf247a340433c8dfb1b5136b66fb883921522bec7ae51e399fe317c6358de10bee478c7488be31b5a1a0442e917c9b5b38146fb4d27a52e34fc6cd8de10bee349c65f8df71b5a3a4490a868110ba45f290acd3f1a4e32fc6fb8cbd1cea452c90a8c8910722cdc76e4dad9a4e32fc6fb8dc52295349e8a58d271e1a31c45f18e1b19fe3812693d14b206e1cec94b8d3f1b3637842fb8d8f21163a442338be31a4e4a5c69f8d9b1bc217dc748914b0e76322441c90a916523b74340885d22f9349e6fb91491c323cb48d485bf124e333c91e8d8d1a0219e477a8da919fe32446268dec9c0b452481b908b08ce386479691a9124e333c6c690f698e33c348a48b2b206e422c68b84671c223cb41818deb1cfd386e78692971a7e366c6f085f71b1e2f8c8a490372116119c70c8f2d235216fc6ad923d20e619e45e0d17d178236a276ecd3f1cea2ef479490d715b233dc76e4de5912e) (ReplayFast.packedGroup 6 0x119c72892750bee363c74b8e9125f633fc2e38bc11b5232448278a931bf637b46259043188a446c73a913708e6399293ad297242a422c8a490371ca232fc6f092751b3544761818deb223949d660692091aae1c3c88e8d291522329474d8d409a5332fc414911d1a523bda8a6d0db25a645325e6cbcd209f45248458d01162221245ac8be1199e413a97dcbfb1d2e4bec7484d5da11640dc8d4846717c2333c7968d5d1de94bee94b921525f649d48459037028e119c7ef9297206e119c97d927521162f846678f2d124e363477a932918d632fc511917d197a366c580920920fa2ef47474fdfa352168471a8747000e159c0d88d5b201e404480d8d831bd63f7c7c58d311f1a3cb488b8eff173601ac511847320c6336c8be8db711f63f543878cbd1af6366c88f8e871c2e3a3a6dbd29715a62f74261868b0c1636dc3808d81197a42746bd8d9b1d663b7c77e908725ea446a569d2971faa338c3878cbd2412366c89d8e8ea5f749d484590371986350c8b88be11b8e46a43a392fa997b32f48b14da797ca369a871cd4524292a9e5688d8f0bed2b465688de11af52b465688aa725c12a965528de11af53a367468b3321c52a965528ad2a1173444845924123763f946fb8b3121164b2c8b18c7b1a222c0c920917d252a4b4c5e48bfb1bc217dc74b8dd7237602a489c92cb17f637842fb81471d2d44e6748914b1656395468b90bb22fe39d46608c99147e24ac89c920c9663452c90a917d16622c4458a8c8b191237848b185f718f6363c6d488f51d622c8478c4c8b9af642ec6458da91862051c9349034991723d46454b3196222c545fd8d591d2e36a42fb88f5191637846bd90ba9cab0bb472a52cba37635ec7a98ad924824b2c73291bb2176452c36a8bfb19ee11cc74c8ac5165637ba8ddd215248245f48458d1117f6351495191bb166247ec8e292391c5a3a5c0a38e90a4734a5c6fb92a317f631ec7798e69160648e49698beb252a420c85f914d267602a47328fd31806366c6f085f71d2e4c6c599922f1ccd47165988bfb1af637842fb8e97028e3a428fdd2a3237649048be908b1a2247ec6bd8de122c617dc7348d8f17d643646d48849238a2ca48a551fb9a22422c920917d254646ec5988d3f1bee2fec55581471d2d2aae90a8d450bee38b4779923925a64b5c85f914d1aaa4cec5558e8d1cca2d345a78c3f23f534fe90a8df71a8a40d47488da90bee38b447a8de11cd248e46bd90d925c2452c4248bcc9663485495191bb1bee435c920917d211634445fd8d4516622d647948bf319ee34fc6da8cdd22c630c47168d7b1d2e3bac5fd8e9724a232746fb917d16622d645f08cc721ae3d345fd8e9724a237dc8be8a5d1996143c3128ac50e920e646e38889206e2cd476f82eb198237d27a6d1411dbe494c6608c990e92371c7a68b6f16f23e3a775cda909b623d4775880300d630228a0d141267534fe95191bb1bee49048be8b3121ae3ca484592769e1b202499d5277a52e337490f91631b352cd686b917d22824cec93b8b34a43f31fc580914b05da423a920d241243e4a8a5fdccf717f63c3469f91631bc217dc6c78c111c3a435c59f8f7d1e52304c5738e1d191a3df45ac8ccf1826435c7948b3f229233e46088e1117f63c3469f916319e2471c68291630e8e001c2b38d5b202e3f746c190af0cf22f24581923925a6393c0858f2d18ee42043288e751da24c6c99d914d0f224cc28e3cdbb238d2b9e6d489b30b0e136c6fd8eb11dd62b9c5678b4b01e641ec82f8af715ea15947708abf15b5471e9698e4f18ee39d48a64f7d967e30447be8bfb1bc217dc6c78b3f1822471c6d48e1d166e38fc646914919f238443ac903714264b0c6ae8f2c9efb45f47be914a967f387460892a317f63c3469f916321b6304c59b8b2d167e2cec71f92a317f63c3469f916321b645f4646914919f2304470890d71bc217dc678914b1ad6284c79689271b1a4b0c67f8bca982745f470e8c8d2292343c67c8c111c22435c7868bfb1bc217dc6c78d8b16b2452c6b581ad08ce3cb42df892718264b3c6c68d011b5243ec7258c911b2a2d140c38e751bda312c76f4c8d982237dc6e2914a99f34a8c60891bb1bee37148a54e1d98223874562855f19f22cac8a54e1d97f63c3469f9163217639d470e914a9e1b30447868cc3206e452c0d68bfb1bc217dc7f28c8d18223c3481b89931abe4b02646c303191a1d248f78d431c2233dc8624c8d93264b0261bd16f1cc92fee94b8bfb186e366c6618d7b191a304485d8e111a8530de6468d7b208e3cd452e8c3715a64acc580819b21221a9c8a551e1a08e3cd452e8c3715a64acc97080f923c1323694b8bfb1822479464691a71b363aac81b8c11217a350c5958b689d574a5c5f18bfb191a366c60891e5234e350e92890371fca350a646d34f22952fee6088df71b8a452a76fd04718492b4e56992e097ff2ffc2428ede997b4b5c6194c11a29640dc6788467182237dc65e91491fca2fec6f085f71b1e3a445f18f2d060616fc4938d5b1fba36346468eab20e648f48be8d010cf23a12646cc111bee45248a590371fca119c5fd8de10bee3a445f18f2d0606357c96089271b1a356c65e916319e2297488b8e1d1cea42ec9518e09191a2c0c5f590731a3645f4085836526364202646cb591652323481b8d5f2582)) (q (ReplayFast.packedGroup 6 0x433c77f8de4a2f345e442e90bca2f345e48be90391cea31dc5839295015244ea8bcd0bd0daa45f48bc90db1ea64a8a8bcd17d217a45e48418513217e342a841cb03210545e694b9039217a2fec63b8d9b1bc217dc0a38e96a1d7393499d4aab892e4cea7a0d1531a8736e47a15039a072217485e4ad58b024cea81ccbfb20722b5474b4c73950231cc99d4ad5828e42f281cd21522fa40e485e8d450bee38b496b8d55196a2b546fb8be31a852b5690a85f71bc235ec8be90391a8a38b456a90bd09463d04555933b21d64c1c7a95193a23e3b7c5828ac312fa464c8bc92e09ea72b647a98e04a4a3460c39b8e7e995b2dbc6568f90a07340dc9289038a5f7447c0bf8ac315c64cea720cdeb1abe3902604d2531dbd3d0625192d2a17b42f46fb90371e82302497d8c53188a35ec81c9163179231146bd8de10bee3a445fd8e9718a6297485e8df7229648b45ca514ba2962cac7a0903708ce422c3a48d5f23060c0c7968be119ee11cc5ac8def22de2b0c7324bc9a41a2f2482492a31a2630cc8bf4b95944645f2619d16318f648346198bc915020e241e58b95182a315c4138f1a988b4854629903725f630247a090bd1bee35145fd8c4521764c5c59a90391e7238b45118e96a62f485462990bb25464bec7a09037217a37dc8458d451d224c5c5f58e2d15da46a281cd08b15da32ec8d4903922e1314e5fd8c5322fa3a6469f8d7b1812452c56283a91a2d3a665118e989a2f3d746248ede9a7f314c8be8bfb1bc217dc5118e9698a74bec8a58c53206e42f46fb908b17f634fc6bd8de10bee3a5c7488b2b158a48b468b8b59254640e47b74d3f981242f46fb8bfb1a7e341497d8c09229640dc85e8df71656345c59a8ede9a7f3a6469f90eb1ea649842398e649a7f485474892fb1e8240dc85e8df7211635149518beb23522d645768a711c5a48e469f4f6f9ede3b748b14beba42a3a445fd8e9925f63d0481b8467217a422c6a28beb17c239a47968e2d0606357c76e52fba52e4bec6048f41206e119c8a590bd1bee422c6cd8e751bc217dc6c78e91165641c494b92fb1b3637842fb8bfb14463a5a838d17d245a41c47988ac50752345c6d48b5919ae2f8479685bf1c3642ba838ca5d188a41c48a090d69edf37dc6418b0320923dbc08a8abca5f742f46028df698134a5c7a0903708ce452c85e8df7211630248be92fb1d2217dc5528ad11bc235ec8238f3525c6485497d8e910bee37846bd921f1e8230248be903708ce42f46fb908b1a8a45ac6af83031e5a2f8423991a915da38b42518ef320014b8e6cd92e3256648542fb8c891a8a2c0463f8e55155a0bb459280a91aaa42a494a8cb715fe38b488e8f2ca5f73d04604917d206e119c8a590bd1bee422c9168b2b25f6452c5958c0922fa42f46fb922d243e40dc845916b0e9240e45ac8b11162e345c67b84731cbe29745619183186d4bee97d8d1721ae2d647948be124ee3cb47f58302a5f74a5c6fb922d21164bec9518b5921b22f847348f2d060637ac5b292e31b363aa48b152fb9a2642ec73a92e3960231fc0cd8e54a43f4a5c7a08c0922fa452c81b90bd1bee422c5fd8e971d3217dc9168b2b1bc235ec90f8d9b25c640e45ac8d1721753d0681b90bd1bee2fec13b87c31d2e17dc90f8f409813288c5fd8d591d2e3a642fb8de11af61db43f38c0924fa447a971ccc122e142f65fd90bd25c60c2497d8a230bee356474c8de11af61db43f38c091e4a49f473252e3a06e119c85e8cc52292422c9718747000e159c6ad8fdd1f1a3cb45ce8ba117c246a483185a1201e334c64c813523ea3614387870100823c72807d21525c6001c6f5908b206e119c8a487471ab63cb45f091a91dfe16845cd8dc72582404480781b122fa452c85e8e510d822b4c035847320364bec5ee8b7f19b617dc5a9860b0e023a1a728d2151a8a2fec6ac8e971d3236a42fb8e2d1e62378456a8e50a5c748548be903708ce452c85e8cc52292422c6a28bfb25c6415490a90bd21163314971917d206e45246a28bfb060616fc7ee8deb1b5a46a42d08eff1dca38d43608e970bee38b496b8d54a0ab3cb457f8be119ee46a42d08e350d8201646ac8e971d3236a42fb8f3109b62a4c6f08a5d20aa35ec99d8ac315ba2b5488f8e2d0bc244f4295838b1fb23f348364e519af64b8285ecbfb217a3a5c2fb8de11af6411c6ac8d8b1d3239448be9149211640dc8a59211060616fc4938fdd1abe36349608e4b1b2a373c94b8ee52411373e8d48be11b9e4b3c6808da915262d6c44e8c24a42348545fd90bd1d32452c595903708ce3a5c2fb8de11af6411c728917d2292422c6a28f2d19ee1f9c5f091a90b42484477f852b15220e2c7ec8d8d120e38d2908ce2d1e4a30947328ac30c0648425adcc9116b542f67288a2322f9394672890369b5b3e346d64e51a42a39448a4908b1a8a2fec85e84671d1e37846bd8cb9242a3a3c6f08d7b08ce42f47288d4517f645347168c311d2e413c97d4cb99d3240d47488e2d25ae2b546aa8cb910521c3c6ae8cff0b8e36a45e692e09abb357499487010e8e406c7f0514d96562b549708d17229a4a8a827c5c719fe36a46228c91209e2a4c6258dec9d1f119c85e8e5117f617dc7478d8f1d2e3a4497d8b0319fe171c5e08da91922413c549922b1bf6403460d4e51a292422c5fd90372296) (q (ReplayFast.packedGroup 6 0x406468c930ca4cf2a9c2fb8b09158637846bd9267187a3a3455b8ad51e412bf655385f7181a424468390749df3303483a52fb96122a9c2fb8de11af64bec77c8fc30e314246820909115fa3afc7938d251dbd2bf66ac934f1d1a2c0457e4c3d875236fa848cebf2082424461e8d5918bf2c0462f8afd1d1930f675f8f271a4a3b7a793ccbf1e4e0cd4360800d152230f47815091954e17dc65f8ba7206a2c045aa8d251dbe3c9c0068a911aa23a6c6c68d6d1aae35548488d6b19c620a46a092851e3a329471c81e121ed349663e93009d7f410455385f71afa3994584909103361ef47468ac119ee3afa83accbf1aae41d400687371522363471a4d2ba46a34ac79351e1a3ca27448f04d8b9b1634926eecd8b1bba3c9294bd2971b16467a599cd8b166647dc6c785f71bc235ec94b91311ade39948e792b91b0d37466c58dd09c3f387c94b5209a4124a5a5c9cd8b17262ccc82252159d0e48526b1cbfb1ac53e6690a8d8b1f3133ce6c58cf29863362c6189214a17b42f459990f89f8f3f1c90a4ea3a17a3a8a81acd8b20692a9e6c58d8e9b37366c94b50e59b1643926f1d0bd1bc535666c58d589d1b3a3455392b29aab355490a512da17a44b27b3ce8d154e3d9a6abcd5724294cbe997933aa2e3362c94b8d8f0bee37846cd4bffa52e362c6c785f717fe45c45ff903923fa362c6838d8f0bee2d4c64d8cbf1dee4b046e38ff6a2e337846cd91fd1976302c683903122e2371c006920a9def32fc77b8e7e9937362c6838d8f0bee326c7a18e412592362c6ac8eff2366362c64e8cbf24a22e9c6678de5195a2f945f48f9723ea4b047938dc71dbe1d1c6dd8deaa367460470491b31a3d3d0e6838f43169137ae6e891e09bcb1d249608de49dff362c65f8ba71dfe2bb40068737152240646e38d8d1aa248d471a90351dbe33fc8f291e09c8313c47204c9b993636bc64e8cbf24a2341c5d38e7f001a1cdc6f58dc72582419c80c8c9f1ea9326e6838f4316912ffe8fe92971b1640e46c785f717fe362c6c785f716a6326c7ab89931dee482a7abcc9b163647d49054bff981637846cd90f517fd38be620902e97ff32ec605903122e2371c006920a9da72b047694ef796363ada8fac00d1b8e4b0480c4c9b99363d0c4c98a731ad635b264dcc9b132629cc8fa4c9ba08232fc5a48e412416362c5538e8d1ab240d400687371522371c6c692c1246a3b7c6e892b319362fec6688e351dee33fc40b8bff0a02358a64dcd6b1ad947d66b58d6c9c832d2465f86eb20ce371c006920a9b7742f467f80ff1b753d566688f5517ca32b25a4cd8b154e3a3465f91e7206a32748208d8f0bee46646be8ba71cca2d2465f91e7174e3904003920b193a003439b8dc72582494c80c8e3519a2171c64d91f4969335645a48e2f25653ade80c800c9dbf362c6c785f71d6e3b7a6ddcef519a63a8a5a4d0bd169247947518dbb18493d0e7a18cbf174e371c7ab92c1076e41d46a890189e8700349054d5197ce35426ddccd3193236ec8fa85669d6f37846bd5039a07241fc75b4f658d8230927f8ce8d154e3fc47b2507fa0fe3d0c6998d8b242a363c2fb91fd25b1325e6698dbaa0ff362c52e907f158a33946c785f723fa37846bd8c971b16363c2fb8a5d158a37846bd817b19ca32fc83a800d0716409458d934f164a35646d8929d221140966c5929702f632fc83a8a911d3633948124c9799d62c6c9a78b251ab236c464b929719ca00341c5929d2411325e8679108a04b40948cf4e359dea38d46678cd122f6168480c4f93801a1cdc6ad8c971f2541fe6c592151b1e17dc8fe907f1b1633946c785f71bee32cc8844df79b164a5c0bd8ce51b1e17dc83a8a911d3637dc6c58147206937de6ac86a719d64094904507f9e8634cc96cd0cf1d0d40961ad83d7204a3c7275bd0391a0e3adc94b8d8b2072341c6c785f702f637846cd8cbb16c6371c0068d1c9d6f362c6c785f71d6e2d4c6e392d898bf462c62f907e964720a40378f1ca07331ac81c4c5196022b146288b2324e531ae8fe8d8b1b1e17dc6358de11af531ae6358df71e8634cc73f4df79602339452e817b20ea37dc8288afb24b247da635cc6b260137de6c5929702f6339452e8d8f0bee41d4006838b20a22c6c9a78b251ab236c470f929d885e0f5c94e9018a0a3362c94b8a911d3605ec6c785f71c3e0d6c1eb8f1d19d640966f5838b001a20a408890251eaa31942a2905099d7302c8c05039a0724a5c6c58d8f0bee33ac8608de11b3533ae6da91fd1b1633ac6c785f71bee45e465d817b20ea003474b8dc7181643d496c51799d6e371c95f93411bc235ea81ccd8b206a40e48fe9178980b003490550399b164a5c6c785f71bc2366a8bcd1791e8634cc9054df79b164a5c6c785f71bc2366a8bccd8b0c4a32ec52e8d8f0bee05ec70a9075001a371c6f092ef1af6356482391e5184943066c58d8f0bee35f48604bdf99762f7a892ceb716a6371c95f53419b1642f46c785f71afa4d048924e97801a1cdc6e3905c954f362c5534e8d9d1a362e6c590bd87e62fee94b8bfb217a3a5c2fb8de122f237dc81c8c051b3542f60a390bc99af335c9355179a42a2fec8bc8d45211638b474b81472179422e94b90bd17c6422c65f91491c3240e45fd917d1d2e17dc81b91a9199e34a4904517d828e42f26f2c737197e) (ReplayFast.packedGroup 6 0x222400a8ee51dbe330443a8b6a9e7b45c491a8ee51dbd4386476933a96d72dac8708f3c9dcb393499d4cd1a2e2334460590f5154e17dc6688de123fa3d448b88ee5154e17dc6f08d7b1c5647f48718e2d19ee2c3481a8c6f241a1d246af9183060644cc5f18f2d10ba0a4c913907899a33d44668917099ef2a9c2fb8d7d1cc933468fe8cd1154e438c71685f71bc235ec88f8cf7158533468fe81df154e17dc6f08cd11af631ba772caa721c638b46bd911f18de3b946ac920d0e92460c899923100d6378a561cac316ee4cea772d11f04da2b0c5bb933a99a340d46618c9d241a1d241cc8dc71c1a1d1c6688f9710523b947e54cd1a30633445f38b7d195a331c8bd4c6f954e438c71685f7223e3554637933a9933325c09a8c99268e001a7a8ca5d154e47f496285f71ea2450c5788f5114ba2d3c5a691fd23323f6c89087491f2237448908d3b002a09248ba4dd188e637446e591211abe1d246e48fd325221414184914f174649e48bd4dcb9b1630927edcaa70bee37846cd4af1981637846cd8c311b162bc47ed86d5206a2c0c5628dcb022a4a543f38e2e95e318948fe8c31181640c47158a5d169e2d3455392c515e2302c8188f990c4a341c5a78b4d257e1d246af8db91f220c0c2178f3f17b23062578d03516062b1462c8dcb257e2bc417288310e920e646dc8f911af210bc2828f3f1bfe110c0558bd91ab2358c6f1860b03da43bc03192daa1df3a248774f99a3fa2a9c2fb8de11af63e648238e64a52b446494a5199a332341c8e991231b8e1d1c52e8f25192e2ccc7514f25954e17dc6f08d7b1b1630c49928f251cc93f2e7e5917aa3a7448c6e3874711122d345a787491f22474c55385f71bc235ec8238f251cc9466655385f71bc2366a8a1d14323323d4468391fd17a63e245a68b4f23322f4c89087491f224c2c3608dc8a61746645e9912101b24c2c81a8dc70e8e3d4455391fd0bee37846188d7b1c8a330c6838a5d19a23bd492f8cff1d46381c8c08da71a3d3916722918121b64b4c94c4f8994ba4c2c6e88b4d169e44843a48f911b8e22241cc8e0d04922a9c2fb8de1186235ec7c492d725324cc46aa4f899b8e1d1c3a48f8925f23c143f38e44a287302c8c04f05977235aa985d1211a7600545a68b4f0e923e441249174a33346648fe8f5126163c1481a8b4d169e341c89187491f22297455385f7228637728cccc0b230131666c591fd18623e6463c8e649e9f362c8fe8c311f324c947324f05969a2d3c68391230e923e446e387471abe297455385f71e0a2c3c6188c591e9d3c167828c9716663a8a782cc31154e17dc6f08d8b1af64c947928e649ea33d4455385f71e0a2a9c2fb9199224a2a9c2fb9142a33329748fe8aa70bee4662782cde11e0a366a8e9c95b0a0a474a7a8ca5d154e47f49628f5117a649cc8908b4d169e1d247c88db90c4a208c52e93071b923cfc81a8cff0d8233bc67b8ecf1ab149ce8908d3b002a2d345a787491f22092452e917508e637446c58c249ea33d446188b0319d61b5481a8ac524e6372c6308115252a1f9c8174fdb9fb64c1c6e492bf0a0a3f4c94887491abe453c8da8ba3195e49e434b90aea4bf330c47f925ea5f3330c6b6902f19a23bd497c875919992f4e55385f71bc2366a782c625169a2d3c78292bf0e923e446dc842f1e7e14146af8303073235e44ad8c0b20622f4c5ec8b9a9e0b47f455385f71bc235ec7cc90471cc9484e8f28c24a08f30c4823932514b93e6655385f71bc235ec792530b954e17dc6f08d9a97373cb45cd930b18c9450e2828cc51bc2366c4ad92bf1b8e22243a391d322862ccc52e51439d4604d48a151d3998a1b0447f91d2a33335f48cc8f99264a39926eed1fd1862362c63c8ddd1cc931e65628c2518f2180c9095325a64a309281ed03d16663a8a62cc62519864bbc6af846511fe1d2462c83990a1e10bc1758dff1e0a0f5c26e8d5525ae39128fecaa70bee47f46f090e521be37546ee8d6120ba366c83f8c6aa0bb30149058dc720ba1cda8fed1fd197e302c5ff9039212240c45aa8d07163e2c8455385f718fa3abc5e3921498fb339455385f718fa32cc9044b55997e302c8189039154e17dc5ff8ce516aa387c6ab90cf19661c3c00687371522404474d92851f1e119c7364bc7a19e2f1c00687371ab64c32848ccbf19d538ce3538d58987b30f47194cbfa3fa32fc5ff90392122354497a8b1f16421a9c6ac8f2718f94bd66a8903917fe42446839041197e339497a8d5120722ffc8488d0720823c9c77c8edea5eb356497a86d516024a5c867800d0e6e2a446c68e3519fe4bec76f8309026a36bc751912d086e26cc26d8e8d1db637ec55c52f58daa40d261ecac5187931f68208aa70bee494476f8c7d15de339460692f520fa3a346718c491b7e2be47b98c2118aa2e4c7e3838b219d4bee8f28e33a5ea3a3277ccc7d154e17dc97a8ef91d1a33fc6248de11c6635ec99d4d51a0722ffc55385f71afa39945848d5117fe410455385f7207235f4732919925f642f49338f6515f942f665f9251206a42f43608afca5f733c45ff8aa70bee40e46be8e6521224bec5ff8aa70bee40e465f92512122341c81a90bd181a1b0483a4d519ab237846bd8d51158609b4571933a9aa32a9c2fb8cbf24a242446838ba7206a303490a8d57219e003439b8d511ab6)))) (q (q (ReplayFast.packedGroup 6 0x309273fcb1b197639fc5768eb69c133d7c7044b05960a3b0444a8e8d1e1a3b4a871caa721c630c46028aa70bee37846c58d9b19762d3c5a692ef0e92371c7c8800d02f63472871d0e322e238b45f391831ada35ac90b8c4097cf2a9c8718e2d17ce485c8c04b6f91122dba8c1caa70bee37846bd8d6b197632748c187490e6e29445dc902f18e23fec6ac91e11dbe38dc1db8d1c98e32a9c2fb8de11af633dc6388aa70bee37846bd8d6b004e29445dc902f2326494c5a0874898e34cbc6ac4ffb804e3fea8c1cba723fa460c6388be522f62ce46d7922d1ef135ae6b58f97154e17dc6f08d7b1ab24cbc67b8ba71976479c6aa8d2b178a39fa695d1fd18ea479c5d38cbb193a410469592071dbe42b48f2841d1d1a0e246738f1b1c023a8a6b5cd6d15da35aa997cb05265d3e5e2398cf71f2e410455385f71bc235ec9768d5518124c1456a8e8c9f2f163c9038aed1f2d2b5656a8c7297cb2f9466a8cac9813009c6048dc7001a482a5b7cb6f195a3e3c5f98b751256428256ccad9206a2b749a04ec1912a3c347604add95ba4cea982d30526752ee65dc8d6a97cf2a9c8718e2d17ce2bb46b58d6c95db32ec13b8aed20ca349c903506592fe41925f3c369206a2f9c65d9251174e32749038cad19aa38645c0520799761d2439b9206a3cf2e9c65d90cf178a479a976d0cf04e24bb400652ef99764bba602cc05154e17dc6f08c311b362f7c6b6921718814abe5a78b4d255e1d247c8817b200d301652e8b4f169a47f455385f71bc230c46c58d7b1b36482c60290c10c4a1cdc1c58d331b8e3e4495792bf219205ec2178d5916c23d249959035071e335c5fd8daa99af3a8c66b9160a657351c9959298a3fb47f45958d11198231dc583907b015244ea8fed1fd18612cae55385f71bc235ec66091fd1656438c7168b0718ee447c675908f08e638ca675caab19d5447e6608aa723fa438c88f8e2c95572aac8208aa70bee37846bd91fd1656438c7168cc11c9a44dc88f4e4da0822a9c66091fd21c638b47268aab20822a9c2fb8de11af633048fe8b2b21c638b463b8ce5258a2b148708edf198a4a5c5838aef158a31dc678930125562c9c92181151ef2076c83d530198ee4c0294bcd59252e317c8c58ff12302341c6278c4d26a20b047518daf026a334c64b80070ace360c78580411b0a239c9328b2d1a3d39366428e8ca26f44dc7268c3d1dbe0cd46fc4e4d990a3a3289bcd590d4e317a88fcc77208233dc88f91371d19447e88f933aa1c343847268c689557410455385f71bc235ec66091fd1656438c7168aab19ee1b5481a4aab98ee44dc55592ad1d192cae5958cc114ba382c9a784731ab1382e6758b2b1c161e446798cc11ea22c1c52e8ce5198a4b7c94b8d0722261b8c64c8ea29c17362c6608cf31c16410497d8c249c1733047a88cf31c1631dc95593009c1729745628b0718ee2bbc59392431ef2076c08a907a9bf333146fc91131a0e3a8c64b8fa11c152cae7a88a5d19e62b145958a5d198233cc562912b198a31449a78b251ab21b040ad901f242a3c246278f5c98a32a9c2fb8de11af6330452e8f51223e3fc2595cceb1656330463b8aa723fa4b149325215954e17dc3719214a03f4d3c6ac86c1198a22240ba834d203e31446838e34a23f481488f512ba256410452e8d8b19823d445838cf318ee484c5858ac1187a3092585cc772486076c5858f79963230b47bc512b9ea244ac6604ac1a55634f27f8cc2d1fe133ce6798aa70bee29747a88cc123fa4b145608d7d1cc92b066608b0718ee41ec054913a9ccb31dc7328ac11bf2499459e8b1d0e663f0c8294f51a3fa30c2660caa723fa33048718e2d22e23d4468885f722ca37846bd8d55196a4b3467b8aab235a4cea6dcce3710ea371c69d8db9111200545b552cd9a22459455385f71bc235546bd827121d63b7c71b88751b8e34ec6dc8889002a2daa660cf5119824b3462c88230c4a09248fe8cc31862302c5a78b4d1a222a9c2fb8db522ca355465a8b6d0e920e646988f911c1a3f3c1a883d717fa3c749538fd1236a31945ed9095194a328c87a8bf51f2e20dc4fa89891e1e4d2a660cf511a2247f455385f7206a33048918b73186245946aa8cb51ced448e8918c0b21ea2a9c2fb8d1123fa30c48b28d55196a29745a78b4d16c61d247c891531e9d330655385f71bc2366a62cc62523fa330c6188a5d169e2d346888aa70bee459462c8d551982256c95f86e30e920e646e38f911c1a3f3c444842f06a244fc9388f1d17f22f6c8ab4bfd97f22ff478e4cc3998644849928748998730c45a68b4f1986362c97787491f22371c44483991c1a18946888aa70bee42fc4ad850518f245946aa50bfa17e297263cc3511e3a24f493850bf954e17dc6f08d7b1b1631e485f53258f3e204c8bd52ef8c4a297495f92ef24263562966caa70bee37846cd512394ba2a9c8fe85f71862448c6f08d8b259a35ec3a492bf2649448e68891fd154e30c48b29035169e2d342fb91230e923e4489183991c1a357c3a48cc314ba35541a883d716463e5c587903c9e834c947a092bea64b4c9485fd0bf1cc93d468fe8aa71ea2438c8b88e2d19a23cf40ef8aa70bee37846bd8cc323fa438c7168ee51dbe21d491a8dc71a7636e4444801516d53cf660590f5154e17dc6f08d7b22e23cf46e38d3b1b72) (ReplayFast.packedGroup 4 0x38247a084a30fce38ba581cb0322e23d048b290e296072c0c8fe90e31aaa128c7048dc51c5d35568b88b0321c647f46aa8f4122e2438c5b98d2c9aab40d46878d549e83438c8fe8b031e8238242518e2f1b8b217481a8dc5144635626aacdc51ab13d068718f41192633da7a0d1711e82438a581cb0321c53826011818b1c11459655385f722ca35546f08cb504e235ec8758db91dbd34b61248aa70bee45946aa8cb5030634b483584ad1a852c0e8fe8b0318f63d9c8fe8cdd004638248c04f6795ca30b27a0ca5d154e17dc8b28de11aaa362c6bd8f40992747f455385f7192637846bd4c2d985a2c647b34d0f8c4a143c5a78b4d160647f46878aa70bee2af48b28ce91aaa32d499b8749073234ec7c88e0d1f9e10bc1eb8f1d1bfe3f447a38c01106e4252871d0e322e230c473f920b23fa37146ac90311dba2d043a44e7fa06a39fc9578d1123fa322455385f71b4213c46ac88390d023c6463a8c811aaa3b7c43a90c2a55f39fc9578cf720822a9c2fb8de11af62c1455385f71bc235ec73f92af206a32ec5d38c9d163647f46878ad91d5e28fc5f1916b0e92371c6af8b6e960b35645828da0a063485c818520ba3fa37146ac8b1b241600346e38edd1d6d368652892171c5d4abe8fe8a5d255e35646d08c25257e38546a14c259b16)) (q (ReplayFast.packedGroup 3 0x33de8718d5923fa33dc52e90e31ab22c1c8fe8c7f19062bcc6164c8394ba438c6ac8b07190647f463f913b015241ec6c58d471cc933de67b8c93161238241769180985b46046168e0915c935668fe90e31ab211cc5534d59a44a3562553caa718622c0a584d0e3161247f463f8d3c954f2a9c2fb8cf7160237846bd932f1ab249f40358de29603438c8fe9035244a051c6ac4c3198622a9c2fb90e323fa2c045d38a5d244a35645798b4f169a33946da9181242e300c606927b2412338c6ab8cb3219e003439b8a911ab63e4474d83d71e3a4a9c86e8ca1186a3e4a581d03521c647f491281471ab1438e8fe90e31606) (q (ReplayFast.packedGroup 1 0x35648208b07190a3a32583d0e31ab22c1c8fe8c7f19ee2bcc6164cf7a3fa356467b9035157a128c704831b1c5d2af68718d59160e47f455e80a91805) (ReplayFast.packedGroup 0 0x21c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000020000040180011000000000040440000000040400800410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000020000040180011000000000040440000000040400800410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  have b104 : plus l z d 104 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,28,34,47,58,66,102,106,114,156,160,175,176,186,209,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
