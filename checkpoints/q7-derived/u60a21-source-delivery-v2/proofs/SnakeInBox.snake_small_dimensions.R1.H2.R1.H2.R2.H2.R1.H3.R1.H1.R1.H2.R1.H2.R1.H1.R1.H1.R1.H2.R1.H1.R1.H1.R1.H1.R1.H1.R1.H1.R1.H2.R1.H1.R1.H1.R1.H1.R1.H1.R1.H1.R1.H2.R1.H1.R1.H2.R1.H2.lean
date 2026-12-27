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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 901291679798411096616602468428)) (leaf 458812007165)) (.fork (.fork (leaf 70926889525313) (leaf 136904835915945)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 70927023743041)) (leaf 4587989)) (.fork (.fork (leaf 56187573) (leaf 138003542139035)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 679)) (leaf 4407759)) (.fork (.fork (leaf 469013799703) (leaf 4465183)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4407727) (leaf 53286355050)) (leaf 105015105904687)) (.fork (leaf 18143888236565) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 132506252353681)) (leaf 80814775779332)) (.fork (.fork (leaf 107211712913411) (leaf 53025075)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4358523)) (leaf 121510330736837)) (.fork (leaf 120406926319643) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 72019286777859)) (leaf 48934106603603)) (.fork (.fork (leaf 575) (leaf 99517815234611)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4538779) (leaf 454113813233)) (leaf 599)) (.fork (leaf 59928820162629) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4473271)) (leaf 635)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 64328745918563)) (leaf 54680061))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4506059)) (leaf 955748349207967563039883952259)) (.fork (leaf 53823291506) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 42951385169)) (leaf 53778831)) (.fork (.fork (leaf 100617059377319) (leaf 34637770743847)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 476933612333) (leaf 14844950634499)) (leaf 1109271653573455062324326301760)) (.fork (leaf 16079734143533146123) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 432904823479)) (leaf 434515632827)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 58039191)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 51809779796) (leaf 66526963769429)) (leaf 141304224555201)) (.fork (leaf 128108608643271) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 70926620958809)) (leaf 52822711)) (.fork (.fork (leaf 140204578660475) (leaf 7129)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4391269) (leaf 4424089)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4555201) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 476665144109)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 44535523156041) (leaf 4571571)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4571533) (leaf 441898509007)) (leaf 639)) (.fork (.fork (leaf 58022805) (leaf 4506065)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 122610110881991)) (leaf 62129453998121)) (.fork (.fork (leaf 461496689413) (leaf 4374849)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 56367819) (leaf 4489713)) (leaf 111610833232003)) (.fork (leaf 4473335) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 124808731320451)) (leaf 4210967)) (.fork (.fork (leaf 7194383321030331514884) (leaf 1010224360840251973481320742936)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 54696447) (leaf 4374837)) (leaf 110512261111943)) (.fork (leaf 123709085556881) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 42280214599)) (leaf 44535388905541)) (.fork (.fork (leaf 127008828317795) (leaf 1105924)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 130306155323469)) (leaf 70926889394241)) (.fork (leaf 935920755438411884356153589818) (leaf 121510599237781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 38521659407)) (leaf 123709622493385)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 68727732084829)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 451026428647)) (leaf 114908697059469)) (.fork (leaf 123709890896077) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 29139004497941)) (leaf 4587977)) (.fork (.fork (leaf 4522423) (leaf 437468783299)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4440571)) (leaf 841863303177095435342177665044)) (.fork (leaf 4211023) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 136905775325399)) (leaf 4538839)) (.fork (.fork (leaf 453979579121) (leaf 66524279119897)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4538765)) (leaf 985462536780692576485103419406)) (.fork (leaf 121509793800269) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 931005867666333557035696324664)) (leaf 4260193)) (.fork (.fork (leaf 132507192107241) (leaf 871577492225609516479219892256)) (leaf 4211015))) (.fork (.fork (.fork (leaf 4325685) (leaf 53332287348821)) (leaf 69827243728959)) (.fork (leaf 105015105871919) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 5014111)) (leaf 35738356211759)) (.fork (.fork (leaf 136901614280873) (leaf 649)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 460020114175) (leaf 132506789388489)) (leaf 62129454227497)) (.fork (.fork (leaf 443643552467) (leaf 4489665)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 475188568873)) (leaf 58186665)) (.fork (.fork (leaf 62125695672361) (leaf 464584073995)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1084509830141125496230477217846)) (leaf 136905372803301)) (.fork (leaf 105015642808479) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 226)) (leaf 58384647)) (.fork (.fork (leaf 56548065) (leaf 4473303)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4588003)) (leaf 87421443301511)) (.fork (leaf 4243811) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4391293)) (leaf 95111849811981)) (.fork (.fork (leaf 4440475) (leaf 132507057823917)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1178586625400023222798062420060)) (leaf 4227333)) (.fork (leaf 48856629288) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 827006209981051255601953849358)) (leaf 68727329169461)) (.fork (.fork (leaf 53332690051161) (leaf 1049843277800703140339202981928)) (leaf 58384669))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1109252612881106658073752371264)) (leaf 45631544647683)) (.fork (leaf 31339638497305) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 123709622395033)) (leaf 57645927)) (.fork (.fork (leaf 4276505) (leaf 118207768879239)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 123709085556937)) (leaf 1148876064014398190837610709072)) (.fork (leaf 136901614297269) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 131404458745903)) (leaf 132507192074449)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 66528037642313)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 56154801)) (leaf 4473241)) (.fork (leaf 4489693) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482904471784551806394269704)) (leaf 66526426865737)) (.fork (.fork (leaf 50601672770) (leaf 85218258296859)) (leaf 4522493))) (.fork (.fork (.fork (leaf 4538769) (leaf 445120127705)) (leaf 74225826193411)) (.fork (leaf 101716973494325) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 66527500509225)) (leaf 52883652708)) (.fork (.fork (leaf 4440533) (leaf 4563499)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4506029) (leaf 39058595863)) (leaf 439079592649)) (.fork (.fork (leaf 96214716899371) (leaf 4473257)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 66527500738633)) (leaf 4456887)) (.fork (.fork (leaf 113811198697607) (leaf 137997098901595)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4587983) (leaf 107212249784323)) (leaf 4596271)) (.fork (leaf 53332287348809) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 452637237995)) (leaf 24740152582149)) (.fork (.fork (leaf 123709085573265) (leaf 443777786579)) (leaf 4243821))) (.fork (.fork (.fork (leaf 58384681) (leaf 35736342749209)) (leaf 141303419347153)) (.fork (leaf 1158785629363652716749034520660) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332555735117)) (leaf 134702322458677)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 732911281978543932467369508872)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 62126769446957)) (leaf 871577492225609516479488393296)) (.fork (leaf 130) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4407707)) (leaf 4391241)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 134705544192197)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4506097) (leaf 26)) (leaf 58384685)) (.fork (leaf 99509359501333) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 54712833)) (leaf 46732801122309)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4489631)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4342039)) (leaf 4596271)) (.fork (leaf 583) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 62129722662957)) (leaf 139100905971885)) (.fork (.fork (leaf 92918464454791) (leaf 69827109511223)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 76424849481731)) (leaf 4407799)) (.fork (leaf 4227417) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 478275953455)) (leaf 53331750412361)) (.fork (.fork (leaf 141304358969569) (leaf 53975463)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 57056031) (leaf 70927023808609)) (leaf 1084509830362490931463398277174)) (.fork (leaf 85214231748619) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1010224359954776731096469012504)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 136905372803241) (leaf 44535522664463)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 891386950410734484999266664520)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 45636067449) (leaf 112705378295877)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 54155709)) (leaf 135805189939383)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 140203907735783)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 118209782145159)) (leaf 135804116164759)) (.fork (leaf 4260169) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1247918824308831417896466317432)) (leaf 54532587)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 53332287234073)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4292893) (leaf 124807791796355)) (leaf 47833655336967)) (.fork (leaf 29138736029701) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 4555259)) (leaf 58384717)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 51129505521691)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 625)) (leaf 123709890928845)) (.fork (leaf 30238247673863) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4538761)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 118208171532423) (leaf 55040553)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 140203773255855)) (leaf 4292939)) (.fork (leaf 1005271995260933923337441165334) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 119310501748873)) (leaf 4506061)) (.fork (.fork (leaf 141304358985951) (leaf 70927023824991)) (leaf 55024167))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4538849)) (leaf 42336097181701)) (.fork (leaf 119307280507029) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 467671458581)) (leaf 114912724033613)) (.fork (.fork (leaf 4243837) (leaf 135804250415303)) (leaf 5218911))) (.fork (.fork (.fork (leaf 55450203) (leaf 114912455614661)) (leaf 4358509)) (.fork (leaf 95117218521101) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 136904298930391)) (leaf 4309253)) (.fork (.fork (leaf 4522451) (leaf 1262776220732490710621275799678)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 673482905652448238364382052364)) (leaf 140204444672231)) (.fork (leaf 4473315) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96210421866511)) (leaf 4424149)) (.fork (.fork (leaf 139105067245789) (leaf 99509359386645)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1238016210762704572061983604852)) (leaf 140202833862815)) (.fork (.fork (leaf 53332690018391) (leaf 841863304062557166928214392852)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 693292364427837482149534138376)) (leaf 136905372803303)) (.fork (.fork (leaf 106115691372719) (leaf 54843921)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4374835)) (leaf 134705544077493)) (.fork (leaf 58399683) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 128108474425541)) (leaf 4424165)) (.fork (.fork (leaf 54663675) (leaf 4366867)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 109411541508227)) (leaf 53330676293649)) (.fork (leaf 130303739076653) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 92919001391241)) (leaf 98416693764227)) (.fork (.fork (leaf 4243795) (leaf 4407695)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 122) (leaf 469148033815)) (leaf 56138415)) (.fork (leaf 4424105) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 4505987)) (leaf 51129237069845)) (.fork (.fork (leaf 4227361) (leaf 125908377215173)) (leaf 4325655))) (.fork (.fork (.fork (leaf 53598585) (leaf 4473337)) (leaf 114912724066449)) (.fork (leaf 57613155) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4292929)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 53795217) (leaf 66528305913909)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 121510330671253)) (leaf 1153833264669796396540917596242)) (.fork (leaf 99517816021045) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 85218258280459)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 623) (leaf 4456841)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 140204444672215)) (leaf 114912858317001)) (.fork (leaf 4407711) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4456951)) (leaf 87420906365063)) (.fork (.fork (leaf 4374789) (leaf 33538661785629)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 96211495673871)) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1242968575345848894931856703606)) (leaf 4440461)) (.fork (.fork (leaf 44964896879) (leaf 30239724216359)) (leaf 4227357))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 101717107974297)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 136905775308983) (leaf 4407779)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4465183)) (leaf 4227353)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4309347)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 66524279136309)) (leaf 101717107974313)) (.fork (leaf 931005867408065628105368862776) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4473299)) (leaf 134705007239381)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 68726792429613)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4227393) (leaf 53332690001999)) (leaf 629)) (.fork (leaf 114908697059465) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 100615985504407)) (leaf 70926889607285)) (.fork (.fork (leaf 99515801968661) (leaf 4260113)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4342099) (leaf 53221707)) (leaf 53332287332425)) (.fork (leaf 55073325) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4440499)) (leaf 4538783)) (.fork (.fork (leaf 31339772813353) (leaf 72018481422339)) (leaf 4407803))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 55531042054213)) (leaf 4260161)) (.fork (leaf 128106594902153) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4342045)) (leaf 99509627953173)) (.fork (.fork (leaf 4473239) (leaf 4538845)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4571543) (leaf 141303956299993)) (leaf 1049843277800734667185996464168)) (.fork (leaf 112711552868493) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 141304358969585)) (leaf 141304358772929)) (.fork (.fork (leaf 47834058006599) (leaf 43433863536647)) (leaf 4506063))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35738356146207)) (leaf 673482905652376172523805573128)) (.fork (leaf 437334549187) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 2698708711537573147103288501221146424141955106)) (leaf 70926620958785)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 458677773053)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4342109) (leaf 127005338443943)) (leaf 139105067180253)) (.fork (leaf 4276533) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 132506789404873)) (leaf 100615985488007)) (.fork (.fork (leaf 4587973) (leaf 56875785)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4473305)) (leaf 53332555767885)) (.fork (leaf 127007083520135) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 43433863553039)) (leaf 645)) (.fork (.fork (leaf 44535388905489) (leaf 58384705)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4211019)) (leaf 4571547)) (.fork (leaf 70927023611969) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 69825498701903)) (leaf 615)) (.fork (.fork (leaf 58384665) (leaf 140204310323383)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4243717)) (leaf 39035280089091)) (.fork (leaf 4424133) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1025081454921766890906921844766)) (leaf 139103322218701)) (.fork (.fork (leaf 44) (leaf 931005867666333557036501762104)) (leaf 681))) (.fork (.fork (.fork (leaf 4292987) (leaf 4292973)) (leaf 4505997)) (.fork (leaf 140204713140347) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 47782756376)) (leaf 56531679)) (.fork (.fork (leaf 4325683) (leaf 5021876)) (leaf 55433817))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 95110776004621)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4432411) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 132506252353741)) (leaf 54876693)) (.fork (.fork (leaf 57662313) (leaf 4276569)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4571523) (leaf 43435608825863)) (leaf 452368769771)) (.fork (leaf 4522457) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 460154348287)) (leaf 96217938911367)) (.fork (.fork (leaf 53330676293661) (leaf 53332555702301)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57285435) (leaf 1257824460501553204927940493436)) (leaf 58383297)) (.fork (leaf 123709622509721) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 140204578824415)) (leaf 58006419)) (.fork (.fork (leaf 4407767) (leaf 4243805)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 1124114240803434059977488121926)) (leaf 123710025162911)) (.fork (leaf 48933703852101) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 812149115899473287231209766920)) (leaf 101716973658265)) (.fork (.fork (leaf 57729796874309) (leaf 457335431929)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4555263) (leaf 85214097530899)) (leaf 69827243532351)) (.fork (.fork (leaf 4325729) (leaf 109410601984131)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 96216999387271)) (leaf 53331750395977)) (.fork (.fork (leaf 21441483431939) (leaf 18144022454287)) (leaf 4555191))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 127008828350631)) (leaf 140204578889919)) (.fork (leaf 128107132035209) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4211027)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 35736342732825)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 688339999733990172990103502854)) (leaf 51944013910)) (.fork (leaf 464449839883) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 95118829920301)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 99509896388629) (leaf 89619258433539)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 42334217674757)) (leaf 4358453)) (.fork (leaf 56908557) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 43354087511)) (leaf 35737953558581)) (.fork (.fork (leaf 135805190037703) (leaf 46734412161093)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 51132727140421)) (leaf 4325661)) (.fork (leaf 4473319) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 66524816023605)) (leaf 29140078370853)) (.fork (.fork (leaf 58203051) (leaf 1158785629363652716749034913876)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 46574649350)) (leaf 64328209031237)) (.fork (leaf 132506789388457) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 112706183602245)) (leaf 35736342732817)) (.fork (.fork (leaf 4292909) (leaf 4268551)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4588005) (leaf 1163730740281207899548793618518)) (leaf 4358529)) (.fork (leaf 118208171548823) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 141303956250849)) (leaf 57088803)) (.fork (.fork (leaf 95115071037453) (leaf 53332287348761)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 49796268086) (leaf 461630923525)) (leaf 53331750412365)) (.fork (leaf 55530505150469) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141304358985967)) (leaf 139105067245805)) (.fork (.fork (leaf 4588021) (leaf 577)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 54139323) (leaf 30239321546759)) (leaf 35737953542169)) (.fork (.fork (leaf 4235779) (leaf 140204577906811)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 945862961526514563876414799934)) (leaf 54494462076)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 125909316690019)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 67626072694811)) (leaf 53942691)) (.fork (leaf 100617059360903) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 50467438656)) (leaf 4309317)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 106115557138605)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4260137) (leaf 139103322218709)) (leaf 436126442177)) (.fork (leaf 58384693) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4440541)) (leaf 134705812644067)) (.fork (.fork (leaf 137997233119323) (leaf 70922862534689)) (leaf 114912455614601))) (.fork (.fork (.fork (leaf 58384741) (leaf 822053844696854088489839919116)) (leaf 132506789159081)) (.fork (leaf 4497955) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 99513654517813)) (leaf 80823433846787)) (.fork (.fork (leaf 53565813) (leaf 48934106112023)) (leaf 4268551))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 51133264076869)) (leaf 4276521)) (.fork (leaf 4588017) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4211043)) (leaf 132507192058031)) (.fork (.fork (leaf 647) (leaf 112713163448397)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4407775) (leaf 4358445)) (leaf 95115071070253)) (.fork (leaf 473577759523) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 70926084087873)) (leaf 68726792233005)) (.fork (.fork (leaf 42334217707533) (leaf 140202699514015)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 443375084243)) (leaf 445254361817)) (.fork (leaf 68727597867061) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 53331750363153)) (leaf 45501833335)) (.fork (.fork (leaf 57105189) (leaf 657)) (leaf 4506087))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 140204578889967)) (leaf 118209782210711)) (.fork (leaf 48934106505241) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54319569)) (leaf 123710025212113)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 85221748859011)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 673) (leaf 55974555)) (leaf 4407783)) (.fork (.fork (leaf 44535523123217) (leaf 55531042086981)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4571565)) (leaf 141304358985975)) (.fork (.fork (leaf 4227437) (leaf 29139004465157)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4309357) (leaf 70925010329693)) (leaf 55958169)) (.fork (leaf 132505178595533) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4243797)) (leaf 72019286728707)) (.fork (.fork (leaf 4374801) (leaf 128107668906183)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 85222151577731)) (leaf 454248047345)) (.fork (leaf 4325697) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 135805324288227)) (leaf 4440531)) (.fork (.fork (leaf 464852542219) (leaf 56515293)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 450892194535) (leaf 92919001325703)) (leaf 96218475782191)) (.fork (leaf 46734143692805) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 139104933028021)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 42682916941) (leaf 58384737)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 455724622579) (leaf 881482221023039860632889884708)) (leaf 46843117578)) (.fork (leaf 122609976598687) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4407683)) (leaf 68725718556749)) (.fork (.fork (leaf 132506789404841) (leaf 633)) (leaf 172))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4325753)) (leaf 4456953)) (.fork (leaf 655) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 48933972287513)) (leaf 66526426767385)) (.fork (.fork (leaf 51407077454) (leaf 119311441272983)) (leaf 54335955))) (.fork (.fork (.fork (leaf 42145980485) (leaf 45099130993)) (leaf 461765157637)) (.fork (leaf 110511187435657) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 140200686117023)) (leaf 4588031)) (.fork (.fork (leaf 14844279480323) (leaf 136904835899561)) (leaf 4235779))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53331750395921)) (leaf 4440493)) (.fork (leaf 4325725) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 54628696190)) (leaf 131407143526567)) (.fork (.fork (leaf 69827243728991) (leaf 4522395)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4424189) (leaf 762606125262424593148619816980)) (leaf 4530727)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 58384767)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 455858856691)) (leaf 70925010313305)) (.fork (.fork (leaf 444985893593) (leaf 836910939368709853920291733522)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4243741)) (leaf 131407143362735)) (.fork (leaf 140204578824383) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 134702322327605)) (leaf 4522421)) (.fork (.fork (leaf 4276601) (leaf 53331750412305)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4489723) (leaf 57072417)) (leaf 469282267927)) (.fork (leaf 70927023825015) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 141303419314385)) (leaf 40669405231)) (.fork (.fork (leaf 58384725) (leaf 123709085573321)) (leaf 4342113))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 136903762043093)) (leaf 671)) (.fork (leaf 4555177) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 59930430972003)) (leaf 132507057627309)) (.fork (.fork (leaf 67626206978075) (leaf 4440501)) (leaf 4522389))) (.fork (.fork (.fork (leaf 470893077275) (leaf 139105067032699)) (leaf 4522491)) (.fork (leaf 136904298930329) (leaf 4456863)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4309289)) (leaf 4391267)) (.fork (.fork (leaf 136905641205941) (leaf 4571567)) (leaf 5021748))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 114912724066501)) (leaf 4555235)) (.fork (leaf 101716972740661) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1208304440340565946931072008296)) (leaf 5014110)) (.fork (.fork (leaf 53205321) (leaf 57629541)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4489645)) (leaf 127005875314855)) (.fork (leaf 141303956250817) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 48934106603545)) (leaf 136905775440087)) (.fork (.fork (leaf 35737416622125) (leaf 473711993635)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4342041)) (leaf 31339772813337)) (.fork (leaf 4506055) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 56335047)) (leaf 665)) (.fork (.fork (leaf 119307280507017) (leaf 4571575)) (leaf 4358451))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 16084238292916330507)) (leaf 127008023060679)) (.fork (.fork (leaf 69823216672815) (leaf 56924943)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 136905775440055)) (leaf 99517413531813)) (.fork (.fork (leaf 141304224751841) (leaf 120406926254107)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 55630449)) (leaf 85214231765019)) (.fork (leaf 4538777) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 58384719)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 130307497500845) (leaf 141304358904033)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 50064736314)) (leaf 131407277777123)) (.fork (leaf 4522431) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1158785629216065251710269030484)) (leaf 98)) (.fork (.fork (leaf 140203907735727) (leaf 4309321)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 48453926946) (leaf 767577834835439091427274276902)) (leaf 18144022437905)) (.fork (leaf 4424129) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 29140078338053)) (leaf 437603017411)) (.fork (.fork (leaf 55614063) (leaf 1247920940039705221737177874552)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 466060649233)) (leaf 120407194820635)) (.fork (leaf 641) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 68725987057749)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4391295) (leaf 135805726941411)) (leaf 4276563))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4227369)) (leaf 55056939)) (.fork (leaf 458543538941) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4342021)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4276503) (leaf 693292363247137775041065943048)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 136904835670185)) (leaf 66527500640329)) (.fork (leaf 631) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4522393)) (leaf 105015105675311)) (.fork (.fork (leaf 70926889607261) (leaf 70926889590881)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4506083) (leaf 140200686117047)) (leaf 473980461859)) (.fork (leaf 4506001) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4260121)) (leaf 4538821)) (.fork (.fork (leaf 96210421899303) (leaf 141303956119769)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 99517816152117)) (leaf 114912455172233)) (.fork (.fork (leaf 4489725) (leaf 4555257)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 118210990497927)) (leaf 457066963705)) (.fork (.fork (leaf 70927023349823) (leaf 132506252353737)) (leaf 4538755))) (.fork (.fork (.fork (leaf 54352341) (leaf 119311307448473)) (leaf 99513654485013)) (.fork (leaf 96218744217647) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 116008879808643)) (leaf 55401045)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 46173003905)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4358521) (leaf 52642485)) (leaf 822024830477183337389646970892)) (.fork (leaf 4588027) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53385567)) (leaf 55253571)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 54499815)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4571561) (leaf 141304224686305)) (leaf 136901614280857)) (.fork (leaf 58384761) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 4 2 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1134023806189564056888371396682)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4243781)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4276597) (leaf 1049828770395719859609753681960)) (leaf 4391289)) (.fork (leaf 53332555767837) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127008962797667)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 4292941)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 53926305) (leaf 4292989)) (leaf 4325755)) (.fork (leaf 861672762837928402911926845516) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 119311039013063)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 53762445)) (leaf 4325657))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 57990033)) (leaf 931005867666333555936184696888)) (.fork (leaf 4506031) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 127004935774343)) (leaf 443509318355)) (.fork (.fork (leaf 66526426865689) (leaf 980510172086854270676569718796)) (leaf 55777923))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 135804116164807)) (leaf 25839664226311)) (.fork (leaf 1163737994057491022556762914902) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 125906229502117)) (leaf 473846227747)) (.fork (.fork (leaf 4489613) (leaf 139104664461493)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 43891023967)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 124805644050563) (leaf 4456849)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 96210421899279)) (leaf 127008023044231)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 47380054034)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4456857) (leaf 438945358537)) (leaf 653)) (.fork (leaf 62127843385361) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 70926889607277)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 812149115899509319876720754696)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4563499) (leaf 40266702889)) (leaf 4210999)) (.fork (leaf 4358441) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 100617327796375)) (leaf 124808194449539)) (.fork (.fork (leaf 64328477483107) (leaf 140200551833759)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4424185) (leaf 53328528744465)) (leaf 4489727)) (.fork (leaf 141303419248849) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 51132995575837)) (leaf 4243763)) (.fork (.fork (leaf 140202833862871) (leaf 4342101)) (leaf 4309293))) (.fork (.fork (.fork (leaf 42817151055) (leaf 990405230067978467210733617168)) (leaf 4588001)) (.fork (leaf 439213826761) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56695539)) (leaf 4497955)) (.fork (.fork (leaf 457201197817) (leaf 110512261243017)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 72019286745091)) (leaf 250)) (.fork (leaf 53959077) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 26941189365801)) (leaf 35737416605737)) (.fork (.fork (leaf 4473317) (leaf 643)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 123710025179345)) (leaf 140200686117039)) (.fork (leaf 713101823203226734181224742928) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 123709085573325)) (leaf 56171187)) (.fork (.fork (leaf 53008689) (leaf 106115288703129)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 40132468775) (leaf 58219437)) (leaf 4473301)) (.fork (leaf 138003407855771) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 55810695)) (leaf 455456154355)) (.fork (.fork (leaf 53017886822) (leaf 1109271653573455062323789299776)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4538837) (leaf 78624276406403)) (leaf 136904298930377)) (.fork (leaf 66527500738601) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1084492905179650891422031331382)) (leaf 4505993)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 130304812884013)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 87421577420827)) (leaf 56892171)) (.fork (leaf 85214097530891) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4407687)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 130303739125805) (leaf 124806046703747)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4325757) (leaf 131403384938543)) (leaf 851768033450251791294591041608)) (.fork (leaf 52212482138) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 648721082183211673325238550535)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4276565) (leaf 127005338427527)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4571585) (leaf 16084304263614980227)) (leaf 54122937)) (.fork (leaf 4243835) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 54893079)) (leaf 4309265)) (.fork (.fork (leaf 123709622493337) (leaf 4505991)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 119311441764563)) (leaf 4358525)) (.fork (leaf 4374813) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 137997233135739)) (leaf 132505178546321)) (.fork (.fork (leaf 4473267) (leaf 141303419248833)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4555237)) (leaf 103915996749877)) (.fork (leaf 83022322917507) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4292961)) (leaf 54303183)) (.fork (.fork (leaf 105014032031895) (leaf 99509896421429)) (leaf 4522391))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4522453)) (leaf 4399639)) (.fork (leaf 76425118900227) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 135804653068487)) (leaf 4440573)) (.fork (.fork (leaf 128107132035271) (leaf 585)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4456959) (leaf 15971647750865510403)) (leaf 970605442699177659059233914888)) (.fork (leaf 136905372803273) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32d268fc98d196934762fd8cb49a3708b465a4d19884632d268bccb30f0a32d268accb3077632d2689c91b1969344665a85971965343e65a8a151965343665a82c31965342e65a88331965342665984ad1969341e65a80c31965341665a8a7f1965340e65a83391965340665a8ac1196533fe65a82b705b933f665a882705b92dbe5b78cb499f732d41668cb299f312e465a4cf7819a32d267aca8b196933ce3888cb499e30d1465a4cef916232d2676c75303f533ae37b858b0baa201c148896902c2242c4cb849700f933a6660813499cf226c1744ce58026338e1e98568995732ac2f3832099c321cc65a8b95172232da66ecccd0b26244453b8601156232c266fc9810e1e167c66a86050952337c6558c5119a60d7c25b83210786179c27182bd0276337266fc311081e0c8266ec55b043d33564ad8c5119a9336e1598823187a31044b14cd998a6335e4ad8cd593aa087a669cca715c22eec5dc82a303421d8c6564cd194ee18045584ccf84f632e65208cb9163a2c7c4d1852b0116138265ccca512ae03e4430808b13462c8c2954cc7998e2d4c5a786ff0b2629dc30089111971333637f8cc78466332e46b827b148233246658b1f1646331a665cccb05de1fa446b836d04f62a3c0458be30a55332e07c84e112ae329458e89a317b62f742958a8f0d820db43f44cc996422c94663cad1194a268c662c86112ad330e188840f0951330625083af0226202c56b862101ae289407889469977256c32789d510ca32ea65fcb4f0d4132f6230852a99771064625821e99731a846588c0f156214ac13d808a996f09f40324cb3947a32ca65ac6bb1967202423d4cb1969e1a846068b51151d32be2498bb7103532b62498c7f103532ae5308ca993de329e5708394994b1d4c30d4ca38ed216ba650c39b0b5d327e47e85ae993b160c2d74c9b834a16ba64cc9f30b5d325e33a85ae992b0a942d74c93902616ba648c48b0b5d323e2f685ae991b08542d74c8b882616ba644c0390b5d321e39085ae990b09842d74c838b5e0b840ea4c818b5e24ec0ea4c7f8b5e0f740ea4c7d8c221aaa63dc2470d5531e63db86aa98ef10ec3554c7580b61aaa639cac90d5531c64c1884898df088c4244c6d88362122635c03f109131a6553884898cf1ca44244c6586c22122631c8cb109131862a3884898bf28e44244c5d8d6a212262dc85510913166269884898af03b44244c558f2a2122629c8490d46131a628c84905a2131a627c84901a6131a626c8491526131a625c849116e131a624c5af03e60382623c5af07de0382622c5af002e0382621c5af16020382620c84910a20f6261fc849099e0f6261ec84901d20f6261dc849128a0f6261cca530d5530de20886aa986b1aac01b82dc98671aac54f82dc98631aac38f82dc985f1aac1aa82dc985b1aac46182dc98571aac12f82dc98531aac3e682dc984f0f640528848984b0f6452f884898470f64371884898430f641878848983f05ec0704c1d8c9a038260dc27f01c130663f880e0982f12d40704c1581c22a1c49c4c1381c20d0449c4c1181c2149c49c4c0f81c2267c49c4c0d81c2184c49c4c0b81c2215c1ec4c0981c213541ec4c0781c203bc1ec4c0581c2252c1ec4c03875a1aaa600c3d90b2203825ffc3d9036a03825fec3d9141603825fdc3d90d1203825fcc95507b12fde0fa83d897eb2c0c1ec4bf38f120f625f8c3bf07b12fbe48f83d897db0f640a1800097d70f644cc800097d30f64305800097cf0f64120800097cb0f643d8800097c70f64219800097c30f6402b800097bf0f64561800097bb0f643a2800097b70f641bf800097b3140c0ea4bd78be207525eac21b03a92f4e55281d497a31c940ea4bcf86b607525e6c07903a92f2e51881d497931ac40ea4bc785ce07525e2c84f03a92f0e26681d49783075458985ae977f07543cd85ae977b0f440ea4bbb83aa0b4c2d74bb983aa2a642d74bb783aa22fc2d74bb588e60b725d9c09905b92ec652682dc975f1b5416e4bad90f20b725d5c5a3098d2ea60e284c6974f28842634ba58d3e131a5d1c2cf098d2e8641d84c6973f131c30c8848973b093c2634b9b83aa04f449c4b9983aa264c49c4b9783aa08ec49c4b9595ea0b725c9c18705b92e464ec82dc971f195416e4b8d85120b725c5c7f905b92e2623782dc970f1b3416e4b8585f60b725c1c86f05b92e0616e80750d552dfe35782dc96fb0b7417186aa96f70b7426486aa96f30b7407286aa96ef0b7449e86aa96eb0b742d986aa96e70b740ec86aa96e30b7406c86aa96df128c16e4b6d950624e25b5c70912712da63d9893896cf10d449c4b65958a24e25b1c74712712d861c0893896bf24e43ff80e096bb24e404b80e096b724e443a80e096b324e408280e096af24e41fc80e096ab24e457480e096a724e41cf80e096a324e448180e0969f24e42c380e0969b24e42948000969724e40a48000969324e44d08000968f24e430b8000968b0b741b286aa9687059c16e4b4193860b7259fc63f05b92cf613982dc96771f7c16e4b3988b20b7259bc00105d624e259ac55d00012cce0bf800096630a0c0004b2f8fea0002596c01d00012cae000897907b12ca600085e907b12c9e00088c107b12c9600089af07b12c8e000862b07b12c86000844b07b12c7e000807307b12c760008a2d07b1) (ReplayFast.packedGroup 6 0x124c66183209da72c7c7334ed1887e1fb41a54e139c2624d2767c3f506e93b360ca8e9e9d9738440054ec989ee37043504ec7851e3b166718b089d87303460781951d3e0f1c584833d095e22ac58c8d3d0cde3322760c62705bd38c64c086051c6212a2729c4bd1ca60f22750cd951d413afe40f812a9d7b278475dc3f5016d38c66418e309d7335144cb86d69c6338c45db881b0642370c75bc40f05460c4275acd3916293ace27e84890ce223e46574eb19b420912757c8a914a13ab664c86509d571eac1404ea9900e042265dccbb0b3d3a9e16386509d4b0c4c0048bbc9d47256c2cf4e9f98723a7a750c8cd113d3a7e6cc89289d3b32c4254860513013a6e62984e31c4a087a74ccda916293a5e2cc81de9d2b152c4294e9399aa167a726ce4d05d13a466dd880c9d1f197c43e826a9cbb39744c04e8d928e21642d34e8b815e124c65386e49d1333642cf4e8789fa206c742c8f9091132c62be82a30622103c1904e7789c639dc3274e218b7a388270fc1cb1c3d393e727801a99bb0a6c66e4e519ca20b2a655ccab0d8d3896712855a9ce739cc4bb4e3994f62bec1904df3844e18f426b83cd107e22e422285731be638e418487dd0c0217d41748de7199a32c2741c0dd0006146c3ce4e8185d239fe2fa87dc9cfb0f4c2f74e7b91ce39e628d800297a736cc3ba8bd3041539de1908981081e3972726c43d1c9939d648584969ce7206c47c88109ce30324737c14f07b539b66d38e2e9be737cc66e4e6b89b619941154e6987a61c2a656c4fd091219c447c8cac9ccf36843da4e6587a629226a1cbfb1a85371e6e383209cc70c243bd4e6182c201f42b582af09de1dc2718ce31064137d62b584ee9c831dc47204dfb99ba37ec6658df51079397e3d587f29cbb12a43024df199ba0a6c56b86211be2035a6f7cdef1449396e6ba897c9beb33246fa83c8999335246644e599bb61e7a72bc3f505f93956184815100ce19aa729c15100ce27a265acd95196932ce5448aca996b117c3f18cb5027e32ca728cb071c9f0bcc655c17d1c4b389465582bc9c9b197c09584ef1c971dc440f4e379c6e19aa724c7711c8f10f4722c65f09dd390e66b892700793906157807c9953103c65480ae9c7f16643a54e3d954635743914e3b907e22e271cca770b2613dc4f48e3780ce251c0a888590b4e12f271ac4bd02a2019a719c3f5030138c66408493198726046538cc30c0937ce6f9829a9c5f302c6208c4703b538b607e8a1c9c572894714c80b01ae188456b4e2790ca167a712c13b1301388e0c083f5078d38863528e1f952a09543ac847f19b9387656889a29c37058403e89e3092e38664b4890a9c2f16640eb4ddf9b3230e4107897b1612350c6ef4e159bb61e3a709c3d31321384628d81389c1f35240e84e0d829e047a705c2951c13251c0f18859126137fe6ff8b1d1346138466384f710162b5c31080d7144a03c44a34e07977e113a702cd4b189e31341e3878f067a2a0445585eb1a7a2fec5ff8c369c0716b45f982d89c03064c5b682929bff32944ab80f9198e13dc4058ad70c42035c51280f1128d37f66668a8e9bf729dc2c984f71bf3202c4a38ad701e2188451280d69bef2f6c2954df5853637ce56b862101ae37c65128def81e2251a6ebcdd7163137b66f289909bd72e3c6c58463052533266b78936997b2c9c65e8cc89bc736646f14de98cde24da6f3cbe117ce32e26f2c3d31631378e0ca89289bc30fd42404ddf9252160461b4ddd94320f826edc88d0431376610c888d0b55375e1e980129bab2c646e9c3d3161132c65f58be7151e2c9c664852b08c232c44e6877b1ba21cd2668cb4f16a21a84547877b19a1374653b8600999b2ac413d4cdd8bbe33744b981b71999337666e81c704f6373e5ef8be5197137362498321194e372e188840e9b93370c40d4dc785460c4420784a90c0a26026e2c4fd0ce2124a6e1cae10ec5329e65381a0995332a40534dc192223332665c98f199536fe0518a569b7b1b741824dbb910213ca6dcc10b12d536de2ed820c9b6b101c0164db395e61dda6d8c3ab121d36be2c781b09b5b28243424dab8566208a6d4c49d0175369e53786f89b4b0c9c4504da38a2204ba6d0c4210089367e555872c9b3b0d9c4684d9b8a9a05aa6ccc9c50c81365e13a87e09b2b11740434d9381ee253a6c8c5c103dd363e57f87829b1b0ee448c4d8b94261a4a6c4c2c11061361e2ca8cb29b0b06ec6594d83941e32ca6c0c68d196535fe15d8cb29afb20ac6594d7b8ea618da6bcc75304d135de3a987d49aeb32cc23c86aa987330e46594d738bae32ca6b8c209196535be2018cb29adb00a46594d6b95de32ca6b4c7731965359e1d48cb29acb24346594d638b1a32ca6b0c1af1965357e1768cb29abb32cc42d8cb49ab732cc26c8cb49ab332cc0798cb49aaf32cc2df8cb49aab32cc0f58cb49aa732cc1f48cb49aa332cc3c08cb49a9f32cc1da8cb49a9b32cc48b8cb49a9732cc40786aa9a9332cc24386aa9a8f1d4c0414d458d6e32ca6a1c75315ed35063a985fe9a7f1d4c2124d3d8ea614841ec4d3b8f4a32d269cc429196934de0258cb49a6b2ad465a4d338e6e32d2698c373196934be65a802f05b92e565ca8cb49a5b32d43bc82dc9a5729c465a4d298df632d2693c329196934964518cb49a47144c65a4d218262)) (q (ReplayFast.packedGroup 6 0x35547638ecc9deb362c77a4e019b16380275ccd8f1d713ad66d48eb49feb36a40024ff39b5a03127f8cdb908553fbe6c78a669fdb36b41624feb9b1624ba7f4cdad0abd3f9e6d682849fcb36b40c14fe396ba23727f0cd8b11d13f7e6ca89889fbb36542fc4fdb9b1e22527eccdbd0aed3f5e6d4853c9fab36f44224fd39b52231a7e8cda902b93f3e6d483589f9b36cc3ab4fcb9b1e11da7e4cd8f01393f1e6d589629f8b36ac1fb4fc39b3e10da7e0cd8f0dad2ca659484de9f7f36f456e4fbd984e02fa7ddcd9502d93ee66df86d09f6f36d44824fb59b7a1aa27d9cdbd01b93ec66d686949f5f36cc5784fad9b1e04827d5cd8f06353ea66d9820a9f4f36cc2ec4fa59b6610127d1cdbd07193e866de875a9f3f367c04d4f9d9b3e11d27cdcd9f149d3e666cf828c9f2f345c48a4da39b46129a7cacdb30ee93e4e6d9802a9f23362c1494f8f9b4a16a27c6cd9f0cb53e2e6cf88029f132e7c4954f879b1627927c2cb2911bd3e0e6c5856c9f03362c3304f7f9b16064a7becbc111253dee6d1868a9ef3368c15c4f779b4620a27bacd4b01013dce5e08ae499b334b466c4f71988636bc4e44ecf96ba15246b5847d032a3b3446e8ecf078d3cce61c8f329bf736646fd4eed9b263bb27b7cb9504853c4e6c98f129d3f35ac74f4edf9b323b7a664cd93199133866cc8ce09c7b36a471e4eef9b7a3bba7b6cd8f1e45351e6028d4699db33f46764e079a5e381a6e1cdbd1b853c366c78f0c9bc730e46f14f6b9ad63b3279fcf3f08813da66cf84830392293a7b3cda9172e2e641e58cf90b613d9661c8d6b1e653d8e5b78d2715b13d860b089e312d13d7e28d866c9ebb288c2334f5b9b52288c2748b1499b3366403282970c393cb66a28f2c9c1b310461d8d6b1d3e35141f08e0d0a7939566ca889e99a336542874e7f961230e41bd8f329e8338ac3ee8947044e17d431e8f411cfe216413d85a719a212f472a81c69bd335246c982791bd1374e6e989349d373a6c1e1870f096e167c1af8e3119b13d665848f5787a620827aac401055d37de4b68b851dd538762a189690f72201a591cd3d07ea22aa784c6c105de13847848b23163e3872784cdf71e113b5e41f88b9088a3b5a7a9c0271e930c04653c1911cef0924728ce5101960f0c73b8311194e138c7a4864e9c4338844a34f51878612da715c9471c56333a7a7c74d1e9b027c7a5c5d519cf162c77cc6f7199b333422b8ef899ab0594663ccc719aa3ca46734f499e520d7a663ce3119a9333602187dd083e33326ffcdff0fba17d45f582e89e8f3d1c5ee8cc69bff3d1c5ee8dfe9e8f2fa40e34ccd9df60ba273fcde705d12cae5958e7f19992cae5f382e8994b32945ed8cc79e1213dc6634ccd994a2f6c6ff4ca597ca071a662ccc519493d167a28ccd16562c7c7a14f45964e3cfc5474f4395a232e27a0cbed05d13bee5f68efa9e7f3cfc7a080e113be0f627a0cf411272241c0704f41800227fc1ec4f3f9e7e3d04000867b07b13d0649c83a101c13cfe070818d07b13cf66ca8307138d3cee5c18d9316de283468d86229e7336d419d88a910f53cde6de82d6997b379c13d8beb17ce1cd455889cd197a2a3a79acbe11e12331c5f684f7038d3cce6cc869c9e6330fc61e8f2f9b461782796cda9188230ec0a08d81118d37c6441866f1baf364c6a48d8b1bae24ba660cbdf17ca32e413d8be9151e2ac46118cc11be214641e48cc910793cae35c83cc9e532eec5dc8dc69e4f36544e34f0b9b7e1ff26e0cbfd17fe194265fcd8f051d3c7e5cf8cfd1a163c7a6fdcd2d021a2e141294df397c20ba42fa87dd1b1e2f7c0e38df31bf6272c1e44ccf822630546678bdf038e304427b8dc1197d333e6688cce99af2fb41748cd702562ee45dd881f1e16371c66c4f0b9e161dc2792cc23184208146b885ac9c3f03c470f4e2f9b4e24fc7174f23900a354c5284f219562191a78fc92b1a120784676857f05e93c7653187cf16fd3c6e31385329e33233423b4f17915e2b2a78ac80712d13c4e5b78256995332a41904f118ea608c270cc0b5100e3862787cc8316520ba40e38dff0fba17d405a890b12d2201c5658a8916aa0d7a786c5051a121bb2779cd931de5335632784e30786032c12481910602009c34089871136207c174877119aa3c2e277859f0cbe1c3c21e4f0981f213844ab89a3163a3292783cdbd11c613ec7774dc79b8e3c166618dc899af2fb46298e9b05d20f0c095881f0ee213bc32f843d0e1e12dc2cf835f1c62335a781c7ed087d3c062fa82709dff2e7c6c98cfd15b2054c531895d0f2233b4688892a9c6b38d43354dcb987236644944cd399a6372c1904efd844e18f277dcbe11bfe071a657cc391b32287a668cc13182233426e1c06b1a1623c2653cc8319020a8c6538dc3195d38ae0788e2a9df338844a34ef78a360f9a77acb3b0d8623a26ebcdd7126d3bce46a8cc89de301844928650996f2e546cc8b851a4a13b465b4eef898635545134eed96de2cd43114eeb9b3234b44ac8d230c393ba66c781209dcf362c5c385f703253b964e088529dc70a8c3724ee1835623dc5144edf98721a740a589289dbb0cf45868c549db704cc7474ed9987211b447581c29daf065c52c4ed59b3230e44944e4987a624d2673c35f1ca209240c88301004e1a044c38ce7103e337c7244cc398fe) (q (ReplayFast.packedGroup 6 0x301c6c68324a2f3301c6c68128a2ef301c6c686f4a2eb36ec14f51739b7606728b8cd9d187a06a28b7cc3d1b3a27f28b6cb6f1b26111a8b5cb6f1b261f128b4cb6f1b262b628b3cd9b01d5399e5cd8e669d632e6c7585165972e36bc1db51639b3a08828b0cdaf1886190a5a4cd8d1692250a8afcd2d1b321efa8aecd2d1b3201928adcd2d1b32110a8accb6f1b262b628abcb6f1b26188a8aacd2d1b32094a8a9cd2d1b3218728a8cc071b1a14326d3cda7188e16d28a7cc3d1b3a19e28a6cd99187216828a5cd991872287a8a4cd970499451e6cc8c39038545166d88c450d0d450e6c48bfd0ae145066a48d93126d383e6c98e0e9c07364c6a48e02a27f364c6a482d8a27b364c6a485aca27736bc6218276a273310c6d787e49b4330fc6d08c49106d2d366d38b4d1535350e5a2851b0bba350a89bcb450b7204446a1513580c614ac4d187351c19351e67d888d0fb6351a899cb45111a10346a1513199f618ec6a3512f968a25c46a1512d968a083c6a1512b9b263c926bbcd9b187635da6bdcd9b187635ea6bccd9b187635e2769cb9b1da544a65c087ed03162002893cb8114aa15944005125970218cc32c8800a2472e044ee8800a2432e041458800a23f345c313813704713dd65cf814f137e3dd288ecb9f0a3618e47ba511b973e0f4c1378f74a2332e7c44687d91ee9445e5cf84551ee944565cf81631ee933564a381e319aa1ae43cc4e1f928e387c0f14f2b928e33547954e3b879238ec222857299bb0f2466e80d70c41398e0e38e630d413b2676481c69daf3b5c0e35113838e0c241d75111838e13dc2c94eb79d6e0c82780c32107660cd2655c419007a21944934f5188320d7c6558f509d7f106401e8cab0f15389e71384189c5b38b420c4f4d86be150c7a68a8900b9393e1af803d1c9e12da754c35f09c63d42659ccb306bd3d3e7a7834306bd3d2e7a5829102c137d60b08e771be9329e65386d904d5339e1358ea919cd3d2617487d71e92100475f4f5385d201f47a98a030255388617488531e023882725c2e91c9604aa887c6a102261dea886c0330d4139ce73984929d0b02bc40d8e8511113b8e77180ae9ca3394430a8542a2171ee42a14f558fae01f47a48f54a2131f5c03e8ccd15da125a883c7d715da02d277ccef9074e1f5a73ac07d1cea3332755c9811d56087a72fce5f130144164c08051011d440e4ea821e9c4b389410f5101807a138c3c54cc7807a256c4934e95998e3a525cec7ed151a2e725bfc7ed0c5e2dfa676c7ed09ca33b287fc7ed08a543f63f6804ca1f71fb456350f98fda22ea87bc6270e262e72689c62707da344a87ac62701fe33b2879c62704b543c63138abca1df189c35350ed8c4e1d22875c62700fd43a631382a8a1cf189c1334f73829e040c7b94c85829e23146424c55829e16ec62a50e5829e2c5a871c14f0d0543860a7873ca1bf146c3798126a1bb146c0f38c54986f146c08c8c369653146c51f8b289a7b146c41a8d3ca1b7146c32e50d98a362c4286bc51b1241435628d83faa1a7146c01d50d18a360dda867c51b0f85433628d849ea197146c25250c987a60c8c09350c787a60f9462a4d5f87a602146af50c587a6031c69e50c387a60e42860c3d3123942fe1e9884ca17b0f4c15650bb87a602f285cc0d112a2344a7b7c0d1067e3dba85bc0d105ea33b285ac0d1152142ce0688718a16303441254bbd94aa25045de50af94aa033c5ce50ad94aa170c68950ab94aa26cc5bf4e0794aa14fc70350a994aa158a853ca5502ad429652a8716a14729541a750a18b72222c61b509f8b721ea47f14c178b72167460b509d8b7206f469e509b8b7206b284cc5b9140d425e2dc8abaa12b0fd40108f72a1270fd43168c84a1230fd42858126a11f0fd41ba8fe2a11b0fd441c8c16a1170fd442f8b28a1130fd42bc508787ea06ca842c3f50ed5420e1fa8ad4a1031bac4598b9ca0ff1bac1d8507d8dd6267283dc6eb0de141e63758450a0ef1bac42150758dd6153a839c63307be2ef2838c63306922e72837c633002a344a836c63304ca381a835c63313363dba834c63312ba33b2833c63315f94196319884aa0c718cc16a50618c661ce282fc633146d417641e82b5065d416e41e84a10a31332e41e8a7719953c865478715084e05c2784ca8f0e2a3c847845059911a26c46425057911a004462a5055911a28ec6af5053911a17ac61b5051911a0b2460b504f911a1c1c69e504d911a234a825c88d0995412644687269efb0a9c7be504796363df2822c8c91c0d410e4db8e06a083057c703503f8f42381a81ec0e7177940ee0ee8bbca07316dc5de503789762e7281ac1f11a2540ce1a98d12a063098c5bf502f8a722dfa816c1451edd40ae2918f6ea05322b47b750278c1a3dba812c6291edd3e162248f84a047219c67650218b9233b280fc07119d940762e78f72a03707fc7b9501989d63dca80bc15b190940561ab8c84a02714ec64250118162049a807c94918a9403622d8d5ea01725ec61b5009885a3f8a803cab91fc540160278fe2a007070460b50019436305a7ffc08916513ff634b8d3c9ff707e450e4ff9921602d27fbc113075d3b1e250813499bb2b5c66e4cc58aa63312706c9cd198b11846624da99b52383277fcf1f1dfd3d8e6c98f629d5f363c7574f5b9a6a3d6a766cd8f1aba) (ReplayFast.packedGroup 6 0x8c66152cb98224b266598e8d258f3c54962c63d1ff2089a937cbed1d8e3a349375299953a2e3c59d929922b94b0e6d785c5204a33dc7b052c19a12407a7c1d0a516aa33bc691906b22ba33645e38bbca57f397492e8eab1c7238d49588a9d257e45745c48e3b1ade2abc7c152bf9a2a34946908ca91c76259c5578e70a57b3f2495dcd5d1f654ae67948e3119654ade5f68f2b1dad4ad67fc92b399663c527c1c5d31ce330f461d8e711f853e067c08b731f054ac692e8eab19623c9472e8e8d1d2618f41138ff91e2a32cc957cc8119063aca953cff91e2a35bc21e8e451b5a140420a8e3f1cae3f2466d8aaf254d4ab659d8f90a5572e14954c10d22b54a9e720839922154a96348929ea54722f488352a1895634e481f529f99de2d0c812529d976a40fa94dccf104a14a666849024a52f45745c48e8d1ca54a0654e8c83190249ec940529599063204949ceb725234a246e6528f997a37445f6928aa51b4a346088b5519654a3665e8dd117da3a3471a928b969e398a745ce8b1dc64a265db8dc8a50f416c942cb4f22193d8e5c18f62a5072d0c53e9024a5034a045c2915aa50349ec54e8b85021a45746e48d0b1a12371493fc0c1204a49f65be903ea4f717441ce92779b923712734cff91c8a36b46208c3b1cd239f471e8f610b9a25847209277195149e661e8c3b0a2e3f0a93bcc3d18761ccc4b38fc2a4eb056478d9273116a4572738ce71227d49ce2be85d1073a32b2938cdcd19521fdc6be82051cb616ac7d94dc79d2617441ce8dc69c3318f46598e19044d49be71a9112a4db2fac6f38be124d73c845908b25164e3312934c00f23b9499e7128e26a4cb31448e652639e9649865aa8cb2a4bf49746289103198d49765aa8f4ea4b7310461d8d851fad49662d2901e9d573fec6288eaaa4af3fbc92ad0e91169494e150913ca4a3303c606904ea49f312c713524d99e63f6a925cf290c9d492656880631e7e42728ebcb6723ad491e38185d1207d45be6b889ed24760f5470b90852122001c8b752459ae244f28b7cf0722dd490e3e58b87205e223c7bf52419cba31d46e6523f8dc23faa91ec56f229948ee4f6913ca473312c71252379a2a35ac6b2923319aa2e1491ac40922a948ce74a8e8ca45f30448495231a11248c46a283a5245e3ec2918ccbf14d630748ba9018a45f1bf48474fbd9a020f4c15f8fbc9e8f32048004ca59e6a32947a3904ea45b3fdc91691ab1486416a916d1111486332a70dc2791396416c7844e619cea3c543878cb3087a3d047228e409fcf3a647fa8fe709820de483b8b4c9fcf3a647fa84c11fcd39de73b81e50f263982666cccd001e169470d4ceb99d63332915ca6522e5489e395819f139635bc9118389244d48369068e20a4530e2472a52279992353c1ea92259d763952911c66f1ade272c8a08e7b197d48866909156a43f483c664521d9c72397a90dcf1519ce048c73a5219a2ae20547f051cb9a72472a90bc8a9047e48567b08e74a427348c7d652119be61524907d08b07a94836906834b1e0636946f5520da41a118c8ae8d071a12118c5aa8b3b1a5a047408689f51fc21eec56690ab20d62f34839520d88c6456a905c5f71c1948267f08815240f34848ab52058372455a5d7cbaf205d480e19d8acf022e0be48e98ebb13c2073c78c8d5d1e6d48067f089f522b547fe7228ff9220e47ec8ee8f60a3fb2a740ac8d2122aa02ac8ab51fb9c8a3fe4883800f1ec147e60dc8f84a3ef35c470151f5969e3b228f9d1e9199547c66b88de8a3df3b1c5a7910ca3db2c8459291eb95a244d28f4cb4f1cc53d3e78b8f4f1e2a479e7fc8f40a3cb2a745da87030aaa40fc685915ca3c71a4470351e19bde33728efcd3b231547765a091db99f2407a8ecc82f23af2d0c2334e9b8e1e3a6c7948e88a3ab3c546738ef9042239d28e9cc271846045c6684eb38afa3aca8e8d1031c59473e62991cd9c4a44028e5cff51d6a13045a651c99cba37bc6588cdd02b23cea8e3cff7238b37bc71451ab97be3d148d58b21164a44d28e1ccc718a6440a8e0ccc31cba008c65451bf9ff6314c75551bd953a15f485a8dc51dc6008c6989044a377225c7e34f259e4a38e28dcccbd2356415a5f1cbe31b9946de6028c07197d46d65dd8bb923673b8c7458be398fe37228d5cbe923553c267848be30e2a1cd40b84be397ba2f8c65c51b199ae46be31e8e8ca35b13d42a48feb19ca32fa8d5cdfd1b9d46a66b49140a34f29ac8bc51a582ee2df44e951a39ad20a8414a91a1a28237546e54f2597762ee42be8cac9dd719246c58b8f1dd63b444744e839b7a35c46be89d7040a3a0c7924ec39b2635a47614e0d80c614ac4d18a8f084e3832662c0630a56268c38a804919893c666c78d651e31467e6968d99081218726f5cb3b1bd53e2667f87ed001a3e228cecd010c4e1eb43a0519b9a0203444ca8740a333340452a86070e81465e2dc8a111f79465668086eb00a61d028c9ccff0c661e447c451919a0218cc21787409cb72efc44684ff1cb53e5e446877d1f2d463e446882d1f79463667f81e11f11462e67f81d31f114626680823d0e81461e5df811b1cb546165df83171cb5460e5df80a91cb546065df86e91cb545fe1098f96a2fb1a3c7de4f239b1e1f9c2a48f229e0f12544728f069dc335246c985511dc13b666cc8ed8a2f7)))) (q (q (ReplayFast.packedGroup 6 0x2a7475b8efb1dca371c9558e931cba32c477d863d1dca49bc94c926ca68724947985335a66a4c5c7498e3119be10f47228e5d196228ac75b8cbd17da4d0c38d91071df2089c31e8e8d1c6a444c9998c17251e066428086e1032a452c3c78b09078e338c99c8bed1d2638c466f843d1c8a441c113863d1d1a38d48898ef91e2a4c5c72e8cb114563adc9a5933b1df239149a484bf22114cee5e98fa91b9236c41638f312676425299ccca9267249e4060931f18ea373299ccef91c8a0244364896120b644247b08d6b06d63ae29a4ccbd148a173499e905a9e0b2b9c4fc8f04a6672fb4749863d1d1a38d488993171cba32c454e8eb71e6a38a477d8cbd1dca2e146e3932f25e24ccc2048d151a1234849478e091ca6416c95586e1054223548128b451bad4d0e99a93171d2638c466f843d1c8a39746588a2b0f963adc95b8af924fa305c28087fb268618f41138ff9220e3c5463b8b4f26323b1c8869349256e2d3c763910d032a452c1e3878f1ff24c5c7498e3119be10f47228e5d196228ac75b934b26724d3495b8af9148a17348eb534d82aa39029a4cca9263e49e46d688e101221d9c7c9905d221636c41b18cdaa63f36bc19b80c11ec24c7c6e6534b9b5e03049a38dcca6733c5421e8bd31f5237246d882c7212a0e2c99dc97526763a3a8ebd33d20b94d0e7498e5d19621f2c9379318a4f32f4c7ca8dc915ce330a93ed3171d2639746588a9d0f963adc98c926f1d2a2e146e3932f25564ccc0868d0b1a123724812927d19854cd66d293171d26397465892831a12344453e8e15266a0f5c5158e3119be10f475b9279262e3a4c72e8cb1250633bc6848cfb25da29f470a93351b6638c49a18d6d1e6639fc3c783c71cfa413473591d7262e36cc7498e5d196228ac75b8c41187636047eb8fd3227636b463f9338a3af3dc49a390931d2638c466f843d1ec212fc73a8e931cba32c42628c51189a330c5da91d703923894713527999524cac6618dc913f22f4c7c98dad0d9221745ea8fbf1b6a49e460b934aa4f312c493c93491ce94d2e7498e3119be10f47228efb1dca089c25f8e40a6931894747534798ea4d166be8e5aa6873a4c72e8cb102b238c466f843d1df632f479a8bed1dca48cc1138e351ff2444c7b0905b1b023cb46b981410a02047c71f90e51f823ecc46a8db51ca62e0c8b45341a11e0f1a99fcf2d1ee143be8778524a67b3cb47b0533b929a442a99ccbd31b91385698b8e931cba3adc6588b851b8e4cbc999810d1a163724661870325394cd674993171c62337c21e8e5d19624adc57c928314fa4bb467d8d0919de4ccc99a926f20ba18f474a8d6b044e3fe47b08e15266d4cd698b8e931cba32c43e593352631385670a8f32a66f4c5c7498e3119be10f47228e5d196228ac75b8c4118763cb4654932b198637346e48d851fa636b44cb8bd30906390299ac9eb24d94cce98b8e931cba32c454e8b851b8e4572998c89d1f0d4cbe98b8e931cba32c454e8dc722b54cb68868ec6a6571c0c5da8ae726554c969928eb6a65734c481f5329997a416c677930aa64f2e149665317a62e22f49325317a4ca3a4c72e9315262d4c9617c828725214c5698a8eb6a62f4c5c4209264a6473cb46545321821a372298fcd8523054c767fc8efd9dfa3a3297ed2fd1c114c5e7498e3119be10f47228e5d19621f2c6d2931924de18f411391071d26397465887cb1b4a4c64937863d044e3fe47188cdf087a4bb47b093171d2a499412e92b715f24c746d6823f0f5e41746548cef1a563eb298ed26f0c7a089c7fc8e931c62337c21e8e5d19624bb47b092b7169e3b1c886819522962c246718c170a02499457c8c41187638f46d78953253e405482e8d6b168601b429780470a0249947498e5d1962314463f8cc3058e145434890191f9a409489c8cfb1e5a4c72976cb4325d94c7678c8fcb26370d8c8ba5319a4da2e1c95653179d2638c466f843d1c8a397465887cb170a4ab4937863d044e441c5f68ec722263a4c72e8cb1153a3adc5c292cd1952499479592b715f22d0c98b8cc31b92336468a8d091a42348c8128e3b20ba36bc19d92719b9a31d4938531796862e145ca8a9d0d222ed48128d0f1a1240bc08e9152a55b4ab4936531593ae291c948531394463ad2988c89924cd4c369868eb6982f3a4c7188beb17ce3a5c60b930f832a452a986c46d0ac24a42985cd2b1f594c268a9930793ea3f82982cb3d053a3e42981d2bb1f814c066b48f32a5ff3ccc8a58d691c164bf679d8e52a5f72e1c0968fe09ce3174c4548e7097b33a3431e82271ff23c546598c81190649da8f3c85d1d1d49869308e8f23cd4bde5aa8e8d0c7a089c7fc8f151966320497b515f953a4a0c6888d0922ba457c5ba8bd9248e3c1297cc093030a0dec74552f7990649ea97ad29525914bce889905aa4c3498467352f1970a348c8ae52ef8f1e4532976ccf7105e4092975c5f71de94ba67968ee2a5cf3604972c11f21ca3eca971c51d1d314a3677d8e951dca089c7fc928d1e294b8695c92c71d194b7e74784f91c814b766938faca5b733bc94152d986f6081496bd14d1baa494a96acf591fb94b4e67892d19682496295fcff91b8e3a4c7188cdf087a39147958e5d19624a0c2418cf71c823d844cb92bea557030466192ab1b914b3e72c9140a59b349466c915d1b92) (q (ReplayFast.packedGroup 6 0x4bdc6088e1924da4d8492e8eab1c72371c9598195167a4c7c65892b11cba38d495f87bb159a017c96690e924c6497c5f692b11c6a444c2be8dc7188230ec9948d0f1b5e254c8358dc51a222ed48f14d0f9c7a140474b914b255711b42b08eb2a63f4cd46088e1924da4acc5c387cb263d4bde92e8eab1c724bdc3e59318a5ef4ac471a928ea6c336949b08cb11cba497c45e92f718224cd492e8eab26c23c946598f151ff2089c31e8e1924da32f45f68e39256238d459d8b95222632c472e925f0afa36fc6e38f351c52310461d92b325562e1c0ca874f159a017c8a5907521d21e3c5848ddb19c64b3493193291c7a36bc4a9906b1b8a343c67d8d031a1233bc5da8fd320b63c746aa8fcb1e32085c08e8d8d1f75461e26e9186a6c72d549654fbb9f763822994cdad0f5e08fc9948ee2a6c34cd497b8c111c3249b43e58b87257e38d45ac8b5b26bf3e4459c82510bee3e029a9cc1b1d5d2d6e5ad92caa55b1f2c9368b8725594aae99a92f71822386493692b3170e2cf47c8535b837245aa97bcda524ba3aac71c92f7256238d49475285a56e4a1476352f78f964c62996cd071a0a40ba98cd2b7169e4cb498c4dc7a66a371c959871b1b4a4bda9aece7d1e594bde5f692f71c6a444c763926d16764d749ad8b55266a4a345c292ab26a61d3c3dd80c1214a4aa4752535da5ee38d45f691131d8e4d6c92e8eab1c724cd46e392b3251a49cc38d87cb1b4a4aaa97bd35b16aa49747558e39266a4a345c292b125ee2a748ae915b1a163424086927f17b14d66683810d023a3c745e68ea4a6b74d6c6d29358a6b74cd46e3871b25654d6699a9359182238646e392b3251a4aac3e58cb11cba22f492f5359a66a4a3c71a92e124be4cd4946925d1d5638e49478e3525621f2c95b8b4f221a3b1c9ac8da525554d6699a8dc706a24aca9abcd2122b9336e46a8dd6a5671c3c21e8e45220e3d04959534d919a423a6e3d335251a49747558e391b8e4d349588e35251e369453e8bed24ba3aac71c92b11c6a444c9398f250afa4d446088a7d16864cd465e8c41187614b485290b520d61b6c6888cfb19ee33bc7c98f9524c6416c6d883151b5a3d341b1934f19b637143678d851bb63f4a7b7cf6f01414d562788f94a6a74aac9368b8f26754d465a18b8522ba456c6858d09021a3dbc8138ea5269f2ed4822533b8f762b34852933b20d5475e6d68e3ca69b2a746e3925d1d5638e499a928d1e6a38a465e8bed170a2d5494192ed196e33ec6848cef22ba33648cf92f70ba246cc71a9113251e416c6088d731966498c78a8f2d02823fe428082271c7e18f47e588cd1c114c7e59e8f9096b32d649654dc79b4a371a9a4d0a520514cee684915ca54f1a445a18d0b1a12457e8f190289cb3348c8a952c998224b226e3d25d1d5638e499a928d1b8e32c49588e5d1c6a497c947925d1d5638e45f692b11c6a444c7638e5910824aaa966c82f19ee41aa997ca4713ae3aca72ccc1124ba3aac71c92b11e4a15f465e8bed1c6a444c5a187bb170a2b347c1905b214a1d3c99a8cb31e2a3fe4113863d24ba3aac71c8d2d1cb2454c66c811d1d4a1a445da906b1a1e42aa72ccb43266a3cd47148c41187634546848d251a3234848358ee31c12394c6d7882f067608149318e3d1cb2494a964cb552591371e6e39335265e4b34970884124bd4cbe99a928d170a371c6088e190f9649b459e8f90a64f239c7b6527d948e275c93b527199a64bd2966d335251a2e146088a9d02b232f45f68e3516aa444c5a192ed24c6210492f8e5d1d6e4b3465492710d224a94812905b19f60504796927d1ae64c9a938ce5d153a3adc9668ca917da38d48898cbd1e6a330c6e48efb19b2394c68a8d091a46409482d8daf028249c2993cfc11c7e140270cd26f16aa386295fcbed22263b1c98c4dc7a66a4a3c71a92e11b8e497a955d26d171e4ab2738cd6f1ce1371e95b87cb169e44347638841263132b62be8201120232b2959cef916aa4aca923cbb5248d39ee73d8cc8a66f2d547304e71955e39c25f1ceb7073a17445f14efb9712348466c527da4ba3cd46288c4d06d623547308e53171234848ac8e250dde32aa99ace931cba4cd493e93179d6e06140499290a6670a546e54e159d6e1b2c3299290a4fb3a4c7188cdf087a391493e8e152666089c38d91069c2b369470a93351b7e4c5c7498e5d196228ac7188cdf087a3bec65e8bed1dca48cc1138e351ff2444c9478f15250629f49768cfb19de3e547c98f6120b636b46d88315266e442c20a83631cae336a93ed27d1b8e4aac11393351d2639746588a9d1d6e4afc71a9233170a4c9c9978ca9021a21b46e452bf9d2638c466f843d1c8a441c7fc931717da444c763926d14b60e2c7474dc7a556089c98b8e931cba32c495b8af917da371c4f588d924da3b1c95f926e9b8f4cd46df93171d2639746588eb71b8e38d48af92329b8f4aac1138ff91e2a4cd46df93171d2639746588a2b0f9638c466f843d197a3cd45f69113251e3b1c6e3928314fa4bb494f92ad24da48cc67d8f951f263d8482d8b8b1b620c5499b8e5322160d8c95352bfa2264a7c74a92bf20b94d2e6c28f60a6731afc92d515f945629f48af8f929b8f4c5c6e38e931cba32c4763926d14fa4a6260bccef20494b7e72292df1ff14cd66d29334a5574c5c7498e5d1962) (ReplayFast.packedGroup 6 0x4a3c71a92e10fd6497c45e92b2a70f0c2c7bf5385a46649949868f64a7074c6495b8b4f221a3b1c9c0c6c324d9477600791dca6874d0c98c86c3256e49b47638b4f22194dfe5c38da50f8e3dfc44e9260a6fb2e1c6d287c726f73a3c9bcc89d1efd48c665881591b6a0ffc8ac8d2919513ef67dd8dcca6c31bbc933525d8d363a3a9a1d343250a49b45c38b3d1b4a4c6492e8eab197a37445f69361170e2cf46d2925d1d5638043e58e39256238d494753619cc638d49708e3925621f2c7bf889d24c21f1c3f5925ea53f2a5c72053439d26397465887cb1b4a4adc57c8cbd26863a4c72e8e3117d62f9c94f93171eca41443c7529fa56e4a7c5a7910ca53f3b1c9368da518a2313494f8e251c4d4d0e82e905b24da443459e8b871c014bfe51185cd1f35496e6d7851d24b63d8294dc89925bb2ecc8c5533da67a32a28fcc9bd23f13eee5118dc7976a12ac233529f970e2cf47498e5d19621f2c65e8dd117da33fc5d98e011cc638d49198d2d24854c8e19b9024a57f2dbc0ac902f042e455a97acd4f1ca930b66b58f6b1d8a3ae299ac8d5227d4c6698c9335185a4c6499a92f5257e4cd49918b5525954c8e9918cbd17da38d4889905b253e4afc60893351c6a2d546598f151ff2089c31e8cbd17da4c8c889905b19de2d445a98b431b4a49747558e391b8e3cd47148a7d148a4a0c83590270afa13c440b8fbb1dc62f4c96e929b1ada3a1c7298e0911d64b6294fd2bf18224c6499a937519624a9494f92ed1b9a36bc9318d8525fd4bd638d92b2985b12fc99b52ff9962056495f8c11266a2d546598f151ff2089c31e8dc7262e31d497f8e9723054c8e95f933526462d549655323a6324c8c06a8531168a30b497a8da5257e3cd45aa8a7d268615f49b0857d1b8e4afc7b58b092182338c0058e791d2e0f1c3c781951b6635ac6cf8da5263249747558e3918722fac62891a31de644fc7de895f11b6081477186c9246233ec835902709e23eea918ccbf1f8241541b192311f62361475953619ca62e0c9b086c91c32269c85186db1f754d965d991dea6c329f46e392bf2632300c7b5878f209a376c5a28db3182249747558e39266a4be47718f2d24c63dc451185cd19ee4d1c8168dc51d823ad29a1ca7d16aa371c7b58b0919c6002c7af8e970f1e35ac6088c39266a2fac51592ed2506498c67d8cbf1f82307446683631b5a3ef47a68fa920aa25346c2926126864052991d2bf266a4c8c5aa92caa6474c8c97a8da51cd64afc5a18a7d16a62d445aa8c111b8e4c6499a8f351ed6002c77b8e7926c2394c5c1932904a206e49b28159250634248ab53658afa4ddc8b589a702a6428c83592cd0db633ec9b29262a6ef49746288c4d24f31bbc8e85323a5ea371c6b58da5257e304498c93351cba4b846588eb7262e4c8c5158f6501aa29f497692830f1e2c249318cfb1bb6338c7968fc1195236b493c52f59b8e35ac6cf92bf18224c6461c933517d631449ba8cb119a64bd49bb8c2d0a62035497681951ed6498c3c78b09078e3a5c6a28ddb19c643047968cbf1f82233411f8fbd20aa361498b922f058e48c29bbd31926ea4c8e6e393191e6a4c5c7b2800b0f1e3bdc73c8ddb26c2394c5c19322a6eb3974420925ea6474afc6089335196205649768e192646498a95fd335257e4acc38d9318a57f369495f53739c7e3ae295fd25d1d5638e495f92b11c6a4a3a9b8c7031a622b9c836536fa4ba31446268f69220638b29afce5522e94afe98c871b266a4a3c71a92e116aa4afc51584c5263249747558e3918a2313425f933726be1e3c9b68a7d16862f4c5ec8bb508ce07248818e2ca6bf4cd498c84bf266e4afc5158dc724ba3aac71c92b7197a29f494f928726be3d927bccb831dff1bbc77f536d9bb61c3c21e8c41187636b42e6936d18863d0471e8f78a6db2fac5f390509ef33d847fc53399a4e2e342489158a667358499952ff9b8e4bfc79a529b9e1a34741e2929b1f594afe99a928f1c6a4b8495f925ea6d734ac1eb825d14d211ac7ec8d111f594da66939156a57f210498c536191aa3bcc2e58fea9c3334a440c9158a633369498c528597da3b1c942911316aa4b2c71a5319a66a4c646088e1924da4d8495f87cb0e9e1eec566907d16a63ac499a92b326d249747558f25266a4dac5a88b5316762e5483f8b87113a4ce47bc89bd2102094467a879320d14dae1c59260a6d3055499b52bfa66a4c646088e1924da2e1c95f8f91266a38d45ac8b5b167209442fb8f80a55b02447d653398632051c8408ea519fe2ec48555367948a3eb29b0d3352632304470c926d26c249747558e391b8e32f45f68b3d26ce1f2c3a78acd216215f479292b1014238d48898a7d259a41ac9318d1119f633bc82d93652672140474b8f6aa6cf49747558e3926ce4cd498c8c111c324ab29b3d2b11c6a4afa99ccf2d26723b8c6e28ae7269d343e7998edf1a1d4d966d9925d1d5638e46e38c4118763dac3c78ddb209a3cb47718fbb1b5a38f47e98c8d22753eee5e98f9515ce3a92687c1851d654ca667a85a5263f33b48155319a4ba3aac98c8e38a6bf36fc97c86c91f294986387843d24c14c669478e3525621f2c98c52f78d9227e47d752ffa5fe38a29b0cda526c24bdc3e58cb11cba22f492f52f7a5ee4cd46088e1924da4afc71a8b5916b62e1c9af5361a66a))) (q (ReplayFast.packedGroup 6 0x3faa9f1cb4f274e37bc8d58e29221e37429f0cef71ad6002c6e553df9b8a008c77153dd9a422e140a6834b21f24e3c8ac4cc59e422c845928cc4a763419474c8e5d1a76193c65550eb97522f3419b875d22ce43ac891520188c62a743e58b3b16a62e1c9d89200a7b71cac1c992f721c63ffa9eccb3b170e3f847c8888f11e64f5e67a8cfd172a419c83593bf1e3a4f565e69164a7a738cc32853a7969e3a049e750ed82460a6459452f78e564eba768ccf9277d4f066b582950e56372c9e1cec5197d471e7638e81238d463e680918ea7a3048c14c908aa38b37448e29110a757272c3378cc89983272c66453cf9bf23b229d4ccf927430f2c80f53a3a7163a049d18def1c523fdc9d08e8127524f3c6cf93a91ed62c247ab8ce30016434486681951ad62cec5a88b871b163d047408b5519663d3c5a98dff16564adc6608d9327563dac5848ce31ad62cec7a08b5519662b442a48cf527a22b441c98bf31c3e32fc79d8d4502a64efc7a553d1832a3dac6b583c70f1e2c247ab8ecf1d2e4f4464a93c2a7a32b4467a854916762d5465993d10f762b3485190691e760f2c70f8f4b275e3f746a88c9b245e31f49e053d196762e1c6598da51efe22741c58ce6a75734f47888c2518464ee470f91c91e76054c85187bb27562d843f591c3278e3d2c9df8e0d1b4a3b9a660d3a91ed63a5c2978b091eae002c8688e791bba06546b58e811bde2cec5a88f4116aa32cc7a78b531bfe2cac95b8cdd1a923b0c69e8c2319824ee489e8e1f1b6a4f446b58f6b001639e4611913d1b6a3a5c2978ddd1612065461c8b3b16a23d046598dff1b7e3b447b5800b1cf222f467a8c53189e2cec7a78dff25ee1fac8e18e5d1962407c3c98e2519553b467068ed11e9e46fc6138d4921da2cec3e58da51dcd43b62be8cb11cba470c71c87eb25ee33ec67b8d5f1e9636046c28ee315ce37129e8d3d11e9e46fc6138c23184a3dac00590d116121e3c0ca8d6b18722cec5c38cb319ea43b46b58c390f964e9c80f8d5f07963d2c6c29059058e19446d28d891efd43b62be8cb11cba38e48768cf516761fac9d58acd20d241ac1e580c11e9637146a28d851abd43b645e91c2a7a338349e88abf1da14f468df93d1184630941858ce70cd243b29e8cee70f961d3c3dd857d1962429c72e91c31c7244ac77186c91a3e3f646999080a79f2d547308f6b16123d5c00590d11cf206546b58def170e3d046598f4f1bfe2cac95b93cf16aa39847b58b091eae338c0ca8d6b1bde3d0465992b70a9205bc7618cbf19ba353c9d78e1f1e76428c3dd8da516762e1c7bf889d0aea339a9e7cd3d184a308c9dc8e1f279a33748e48f3b21461eec9dd89a923854eee59d87eb1fc23e446c48a0527754f3655791a8a7971fac19b8fa4a7932b4470653c79a8a08fc7e053c59cda3f5a9e1c18520b14f0635f9182a77f0f2c83450ed8d361942768ced119ce0c2c4de8ee70e9e017c83e907f21da3ac47cf8f7b1b5a4e92768c1330cd24e941039008a70f22749c353ab9fc23e446c48a052777194434d8ce6a5ef3d3c8df8b3b170e4ec42be8cb11cba470c71c88f31f221d3c56690b120d602845e3898b22563a9497b8ee2a7532cec5a88b871e822d5465992b71c42483423193a91c42118c59d8b51170e2d4c6ff93bb170e48347108e811bde38a45a98dff275647b46e8911116aa3d3c5ef846316a64ec445e93b6a75737bc66e8463170e2cac7a18cb927664ed49138e1ea75339845c38e8116a637fc9dd8dbf1bde2e1c5aa8f4f19ba35bc55793a919820f5470b8e791d7614bc47393b91c3e4ed454e93b711524eac75753a99bde33745578e29170e2d4c6ff8b2b222237448f68cb90a9211f43379211063a486c9d4889d1c3e3f8476893b4a7774ef45688e0d0bee06e47f093bb240d4ef65c3920913ea02ac7f0922127773c6c02f53b987123a82905c1a71d0d4ec659d8b51170e1f2c9d8920b1fc14ede8df8cb11cba470c9398e38a76b34648cf53b399ea2cec5c3834b0a5a3c0c676906720d63e441e58bc711e645929d8ccf519fa2cec5ca8b870f96409480f8fe11f222f1c1e58793111e23cc1c79165205e44a41f553af87263952750cc2718463a829d6d0b30a6d3b0e5ef89cb1d85482659c8d21170e454c1a590f91e0648229d5cc1d27494ea65578cc91cf2239c1ea8ebb0f3e35bc1c48e551aa2353c7e490571496041c63d91189cf7272c73d53a799f6351480f83cb1e9539ee2a4866f1cf63db29cbccf9272d4e961988fcc9ef732cc6d881330bfa339c7a6889d061609b47bd53a3a7164e1438d92b6a743332c82d91ab22214e7e663864f2206312c655539d99620b6c74c8d3519514e6e18e908aa383397475b8ca92382069c6e45397879633b481086ad272e3a629cccc271846365c2048e1f119a359472a53979a76420266dcd6f19b54e568a993938f4645529c8c7e71ade37c29c7c6ef21014e3668a8d211bd2394a8f6d1ed1bf933963f38f2319ca3faa9c5ce8119d14e166ff8b2b1d022d4c8868dd116a237bc7908e2919722f7c888510da3da3c2295bc70f087a391477c91071e2a3d045aa8cb2a7133a046f75343808e35746a28f7123054e0e9c1934326324e2498c92b7197a2fac5f38e931c6239749479287200638d46ee8b4f221a3b1c93687eb08c64e129c4d28524da) (q (ReplayFast.packedGroup 6 0x374488694031ca6305460991ed197219bc3618e29190632046238c4518862cfc6788b1d256e35a49df8d690cde33c49fa83d51bca395c8928e0b1a3a3f1433b8fad1fde36b46c68a332376442a9dfce61277e35a43378b870d862cfc6788ff91e2a36b41f98a45221639948928e0b1a3a3a747fc8f151e2e3acc71c8e5f117a331a9dfd40d1f5a3c3468e8d8d1c12382c8928de51eae39f48618e03275e3f746a88d4f18c6431c62d8aeb1fae45cc7b08dab277e503aa08cee51a4650047f089f51cb23f141a5540f8fa62d22a06c677102e3c0c9ec4e659bca39948d48bf517e23f1a7e2cb871e0636947c85079970a1d3c3dd9079214a467c5a4514f970a4c263e58a9d2611502e6b48c0f181a06548f68dcb1972002c3378e7927e946464798f911f5242c685880a0977b3694477937a96f708942fe908ea333349c5c18cf119fa2c8458e825d02b23fbc7d691591e7628cc5a489b90fa642bc8cc93ef174a41bc5bd901ea6834d0476a525796aa32cc6fc8ccea1ab29141a891c2a24b2c246e553e9970e2ce409685c71fc14e8e9d193e917be3a046748def27c62d546778b5316a22e547a08dff256e44947108d2314862e1486a91251c422e149d18e8119d22d5495b8b3f24ae38845218b851a462c74a008b3f1b4a3e4292bd3852812495c29a90711cc1495e5aa8bcb0a6a398286ace0d21aa2e145218d2316aa3d3c9fe8f7b02b23c6c9c288b522ba0d449db50d599ba43545c28a430bee2cec77a87bb1f062b3286ad3850dc2300c86a8b85078a102492b50d59c3e358c29a90d513f6205ca0490a516ee33648ae8bbd23222f0c83750d58712348c6108c23184a484c7f78dad146636347a692290562126484c90d121aa1fec328940b18a62f7c64f89251932453c7e2540ba0b235d463e8c36a813502440b4bcb963a290c6918cef169e484c7f78a3310d629145a48bcb0fa550265218f8313f541f65218b3f163a2e145a78a3316923e0c4dc5125a7464fa45ef8e8119d237bc5a98b511bfe4adc89292b70e364adc9d193e917be30946118c2120fa3a049f194091ad2065461193f51bca2c246e554099ad206546c790e10016372a892ce0d224a3a049d18ce9256e3dec38d9384a24b337438d8d691d024f8c0ca8c231b1e44949fa90e10016372a892c1951bca2c246e54f779a3a0f147f74f7ba7fa428c3dd8b8325d53a763e5825d203e3ac67c883fd1f5943866118bdf1cf24334649cd4123514fd66b493f4a0fb3a049f18195187233a46c78f4123c2500c9c286e1180641f47f585351a7e29d441290cd20a64384649507d98721e5c58781e91dee38cc8298c939bba194463e914b1926404a9f4ce811bde38a48888dd116a637fc8f693e9221a1c6c95b507199de2e145218b3f276a0d2c2968ced0f2641c25e5cb3f19fa2d445ca906720d645945e5921ba32241ba7f4c3f31e994e6e56f939aa7d33a049f18b2b197211f47a18b3f19fa37bc7a08b55196633bc5ca92b70d862e1ca018cdd0cde4fa468a8d231a3a34ac7108e1f083a3fa43e59025203e3f847c8889d111e486c81788f3071e0f2c3c994069fd32e1c3618b3f1fd210740ca847d16aa32cc5a9874f20fa41fc7588e9d1daa468c7bd83c69d3b33bc59f8acd20d21b0c8358b87172a33f45a9874f20fa3ac43dd866f16aa3a740608f77113a223c90d90ab0f2636e48924f7780be1d3c7bb879321ed3dde83f866f2436296c7bb4e9da0d2366c658857d1e9e331c74e866f0aa246a41ea908b063a39747214e9d9cc24efc3c98f4b1d3a193c6558c7b1b0e397c71c93d71dc53fa66d28f90a7d33a046f78b2b1e86500c66e8b870d862cfc67e8b1d19724f8c7a08b55196633bc5ca93e90cde11f40ca8d691fd22fc48d053e99c424834a008fe11f2227d44478e59069614b45bf8ced20d62ea45e693e8a80f2f34a02d12907d645929b3ccb11cb93dde752885d1eed4f5e5758e031c2e4452a00c7bb27fe42949da4fe98cde2e1c3618b3f19fa33bc5ca8b551fd22274447921b28022cfc6778acd00be4d9c9eb54019f224f6447988171f5a0ff4435902319da42ac1f593d520553fa67f4866f170e1b0c59f8cef16a62e545aa8fe10e9e1eec566805f20fa41fc835906921d23ac47f78fad1466429c06080b9148a08a47528f7724353fa63378b870d862cfc58e8cef169e2d549ff8fe1113a486c9ec88170fa64fb29b3d0e926cd3dde0a38f76a14f33f449990f120ce417c853916517962f1c68986bd1fd21e4c87b4fe9a2ce3fa45d28fbea8072e1c3618b3f19fa33bc5ca8d2728063cec0a990a320be41ac83487bb13f63f849ec8fad111e24cca008f1ca807349c5c386c3167e2c746778b4f27fe3f8440a9157134e428c83c89fb27d950065d49166a7ff33bc5a7874f00be41e487493eca7fb2e0c6939204a7f732a470a91d3022e4fe67ab901ca7eb4fd48d45229984e308c91453f7a2824fd6196913ca7e737b489e53f1984e308c5ef82951ac24ccc58490bd1eae334472a80b322f54fbe8ac8ba320e14fb67d68fef14662d229f5cd2719e233f485b9023215642b45d39036a41f428c4fd8fac9ef715448478f7b1cc1486e730921b0aa2483c8d453e9803244929f3c8f31f213bae096896d1dd5495e691925722a54f960ac9158a4ab495490953a3a7463a049f153e1a7c2) (ReplayFast.packedGroup 6 0x1dfc72e53a39ad2380a95bd2b7274633145ef8be517d2335c65c863d17de30447468e35110a47bca088ff91e2a2fbc6408f17237e38e46418eb30e1e10f43e58b3b21a9504638d926a998b4e8c7fc8f15198a495c95b870f087a3914a088ccf1c52506458f8e4b0c7a505474694411ade35ac6b28e531dca382420492090e364432a1dc8f30fd62cec7c851d1863e4742a07cd1b281d2fbe7fc8f1516aa32ca93cc1b924f245aa778c6691de149f65dd8bb924f92fd626e9344a1ab2e1c7fc8da51efe22741c58e8ea413118c904540f941a3c4aa20d2b70e3650449d18ff91e2a1c3c21e8e451c9618f4a0a9419163e331492b92b7221a51049d18ff91e2a1c3c21e8e4528225064725863d282a2c7c8868c15182647b465c8b5f1892311466292b7281e272c3378cc907aa379473c8de11612239c86a8dcb09ce21a43e58b39170e1c3c21e8da526f63dfc730889d1d1e33d4797901f17f20f2ca1350d5982a304c7fc8f15282a47b465c89cb0cde332473c88e7167243545fa8b391ff23c54387843d1c8a1faca1793c71ec23b444d48e4097eb2b346fb50d5982a304c8f68cb916722e1c5af81551cc2435478a8f171902320c7598e391cbe272c3378cc90f3e376c59c8c4718861c3c21e8acd1da23d846a28bf51b361e4c7eb8d871c592fd667a9068a1ab36947c8540fa822333c9d18ff91e2a1c3c21e8e4528322c7c725863d282a3a348868e5316722e1ca088c1518264e8c7fc8f150e1e10f47228e4b0c7a50548f68cb91c62333c7148b5f189231146628f17256e503c86a87cb02b23cec7049433266605bc5fa8bef001639847af93871d1e3cbc5de859b21ba2e7c3f5939ea1ab503c7fc8f1516be3054609941523da32e459c8b8721aa3fe459c8b870e1e10f40b794331a3650ac9bd50d59cc242bc6fb54419dca118c58f910d16722e1c60a8c1323da32e47468ccf1c522d7c387843d277a394c4e5866f199239e447381551cc251043dd8acd214a3b449da8f611c1235143958cbea88336947c8507d9d723d82a1fcd9b203d4e1e5c393869bef2e1c78a870f087a2ef43f5942ea6f72e1c6d2857526f550ce6678e291c12382c99993c11612353c7ab92f6a81f1c3c21e8e45281e2ce45c390af1fc23e449ec881502a648648b58d090dde080ca19540f82aa3902a19d081204142be3dd8acd285634248348793215d50ae3dd90a3159a33f48ab9159042e42bc5d08ba5215634348345411a7463fe478a8b55196533169d192b7198a4e8c7fc8f1528321c3c21e8e45282250ac7258c11286533167fc8f151e2e46fc95c8e3919ae18f48d58c53189e495c387843d1c8a33146088c811906333c7598e291d1a2a7471a8885250e503c7298df719ae18f46628e8d199e1c3c21e8e451ff23c5492b8c4f18a646ac78b91bf257238e46088e35110a4a1ca078e531902320c7598a9d1c522d7ca1f907d288230448d58cd70c7a3a3471a8885250e320478a8f172572320c6678e2916be14d473090d5011a0d448e150d5a356335c31e8e8d1c6a221494391bf1c723acc12e8c27184643546778f0d1f5a363468e8e091c1650eaa20cee514864bc493d8351238541f68f791ab250e09743e58bdf17ca32e466b8be924d641f45ef8be519722fa48f7926b19ae18f4870944123564a1c3618b871a3a3fe478a92b918463c5c5a38b87187230846128de518ee402c5a28da51f212d1e9fa8e61117a470c52288f31f5a3c347c88b47078a2cdc3de54418016382c6e5507d9dca348c3248b3b229d37de6b18d691c123b942048b851bed503e6408c831d6605647fc8f151e2e2e0c6939159220638b437781551c8137de5218e58998b3fe478a8b5519654936435924c9d5b309c6118c251c663aec9148cd118323ab2a1fd43f1822335c31e8e8d1c6a22148f791ab250e33c46408ff91e2a3c5c8df8e3919063acc54e825d199e38a45af8b1f163a2f7c5f28cb917d2495c66291ab1c6a221494387cb170e2ce43618da51f2133166628df72356335c31e8e8d1c6a22149438cf11e2a3c5c8df92b91c723acc12e853527e239847048d1d21aa3eb40468351238537de7728d23170a37dc521919f1f5a3fbca1b907d281d50fe7fc8f1516aa32caa1ec30d1e6d50ee9998f591ca950e66959436a1c3308c73c93f521c150de7d68a331fdd50d6693915922062e9471654338c7a38dc8f954319612338c7ab8fcb1a9e4bdaa17cc8319023acc78b8cc71c72397a90ccb8702a62b3490c542d8f3e0f546ed8ebb1f9e354497b542ba7463fe478a8b5519654e4e2049393233d50a66a28f60a84f3d846a28cbea84b39e44738fc8a84739b47e754219b5a3c5421e83990b9a442c7b0941f955250766a28fc8a83719bc8a04ec58a923dac7628f6ca8331c3c21e8e4516aa32cc6098c151e8647b4a0a8e4b0c79505e725863ca3db47b45938dfca82b37445aa8b4f1d1a32cc71a8c111cc5504e5c191589ccb2e0c70c51bba10a3aec8458fdd18de45c2a08d2b70e3650429c7ccf11706349c7d6848d13f6428c9c791589caf19bc9fa53bf930a123c2428fc71fba438c23854118e1e10f47228e4b0c7a2c7c58e93a31ff23c5492b8b55169e2cfc7468cb31c6a30447318dd1221a1b0c5c394110e1e10f47228e4b0c7a3a349d18ff91e2a2d546598ccf163e2d3c71a8c111cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x519c66e93051cc2502c7108d2328aa3f844fa888f1cb20d2c2968b7f19da03ec835530596824c1285bc29d1682169485b87a70e1a43d402f93791da6155c5d99036a89f44443618ccaa20b4414a0c8f151ff22cac6ff8f43289e47b2a19cbb5178e119aa38cdb5223151e65a09478a85f05bc7c8829d1ce92fe68258bf9112e39b4a17546d976640ba742cb85276950565ea8dc8a1ab3a2c692915d19b243527fdcaeb1402415a882d1050e1e10f472292571d024adc5a08ffb282a12fc74254159c8233d492c4e858e1e10f4722910524ae3a0495b8b411ff63a1495b8e6b0e1e10f47228e4b0c7a4414a0a8b1f221a51b4a3892571d023fec0b794331ade19bc6648e7911ce3ae48ff54339cd63fe45a081590f961c3c21e8b551966333c7148e8d1ca63cec9bc91ff1c123a3c6a294329d0b39042d28cf5203d39ce53c9046a8673594395839328a14dce7048e28a8db4414387843d1c8a392c31e8e8d1ff64adc92b8e8128da38d48f992d3097e3902a17cddb0cde220c322908b2736415c51a88771c793c063048d811f9d51b692b8e8128da3fe2882cf151ff24e9a9e7c96d279d51e614e8f90a7a305bc9e883d519814cc65c3811526613fee7fd870f087a3914725863d28f24e9c7fc8f15282a51c27fdd4191e2a3fe45958dff289e51ae8f68f42a52f364c6909296a8f351e4387843d1c8a392c95b946b274e21045aa8ff91e2a32cc7a78ffb220a3c04640863d169e3b247148def19ea2d04a178a7d26e63fe478a8cb3285e39ac7a78ffb220a3c046408e8d0fce2d04387843d1ad650cc7398e4528f612fc7204e739ca637a46f28e791612239c7b28da51b7e12fc73085a5284218941bd8e8f1ce643f42338bb317394dce772827d26e641ac29693509ce70c0c7d3885d1ce63a145da8d3120814d568359354a8f72d042d29474a8f31c3c21e8e451c9618f4a359479274e3a3471a91f316aa32cca3d808d28bd51ee420942ea8f33c547fc93a6a8bf1c3c21e8e45256e33d45a08a7d2056513425f8e40a1cf3c6c87490e7163a349ca2f51a184f219bc6b491a0a8ef35ec88c5475a8ca3ceaa39c5a519e22d045c19457204151c65aa8cb318263054a37d1ed197151366788b412899486e1a590f91e76486aa2dccf11682123433b946319d94e3e522938e998f487466351d799f6361c82a5373873a17447394df798c645ca863cd69218d50060cf8d6327ed486e6788cfd16420d2c29690f927de486aa35d46b274e2d4c7fc8f150e1e10f47228e4b0c7a5054886946d170e2d547fc8f15196633d495b8b4328020a742d2906921ea2b3455b8525270e3e447698b651bee4692a00cb551ff23c546598c1518262d3c387843d1c8a392c31e941523da32e46238c4324ae3b2467a92b7168639040b7940108c61fac772942f1ad64dcc566937915b63a3aa00c70f087a39147208b8716aa3fe478a8cb3188e310c725863d1d1a38a467a92b7168650045c38ff91e2a495c31e8b4323ae1c3c21e8b8716aa3fe478a8cb3188e310c5a18da51f221eec56690a328a63ceca2d8e08a3af3b9469094551b4a3e42a00ce531ade51644bf9401159a36947c8546ba74e3fe4a0c8f14a6e7514ca008f6126e61402a00d45320d23d846cd89971c79515667a8b4316aa2b34a2a869120d551b65a98f150e1e10f47228e4b0c7a50548868b871d1a38d467a92b716862d548f986c328da4adc5a98b4f1e2a1c3c21e8e451c9618f4a0a910d1d1a38d48f98b870d862d546598c15182647b465c8ec928ce394c6248c47188a310c92b8e2919ea2c745a194010cde1c3c21e8e451c9618f47468e3523e64adc6b493ff1cae516470584e710d20f544bf8d1d1bc251ac566805f28a641a48748f611b36475c7d6546ba6f251ac74754019dca348ca008da51f2151b673093058b4a4c1487a805ea8d7048c797546982de22a47b653ff9ad24fd46f29124a63f33d45a1931f1f222b34834886320d54f6e6b293daa8cf2e1c67a8cfd16862e543618d2728ce349c58e87bb27fe428c79d54679fc2205444791572897512ca32d06902a54c7e67a8b4303ee2c1498f546387c64202a30d3b527d9517e79d93eca8bb0e742e88ea4a8b71cac6b58ff91ec235147228e4102de265c7e4818f070e376c8718fcf1aa2382c97b54599cf23b84701802521b9515e77f9080a18f372c0058b091cf23b847018025218d51563a787bb214a33647524eff8b4a2d045d98efea8a72d040078cf920d151460b793d113c232fa9bccb87022a4de2a27ce81238951362d28ceca8972e1c7c88fe1078220548188f1b22ad512674091c4a88f43d48184b379e5238c46598f151ff22cac6ff8b371d022d4c6f78e29222237448f68f4326ce511c88692b716864d9c67a8f2924b212fc7304c9f8a92018423e8d6f272219bc6f48c2907aa38cc8478c9f0ca1511e78a8ff9165637fc6e891ed19723d0c95b9445199633d495b8b431e2a3fe45c391dd203e49647a58e6102de510c2318c2d1c41510e3e58b43288551163e58cf516861b0c5c3901f288740944918f90966f3ca47188cb31e2a3fe49d34b47967a0a747005209976a40ba78bcd651e2d3b7e6b58edea8833a0468d8d211c3e38843318e9ea1ab008c93b4f178e5632fa717cfd71c5e3f42a08ccf116821b0c80f886320492fbe6b48ede998b) (q (ReplayFast.packedGroup 6 0x3d3c8df8e39255e32cc78a8ff91d024f8a83cc91322ad471e9108cd70c7a2f945ef8cb917d24adc8e38ff91e2a32cc6088e8d1c6a22148f7926b1ff23c54659870f087a3d3c8df92b91c7232046418eb30f962d047228b8726f23a3c67a901f24b2510c72087eb15b6470a8e3d2212356471c74090791bf22f945ef8cb917d24e2c9358f41256e2e1c6f58b871e82488474092b728fa32cc5a08c2319ea4c7c0ac91dd24b23d2c7308ceb1a8a3af470f8f3b27994c7e7a78cb3170e4c7c3f58cf516824d9c8e191d126f223bc673547da8fa38826f5cdeb19662d046138c211846309461c8d6b1ed6002c3c790d11a8630dc9dd87cb23ba4de47a58ce71a8a3bc49f49054a7773dac74b852f001643446ee878f1ad6065461c8b8719662d047a78c271842308c612936719ea47449bc93bb19ce470c3348ef10266416480485611916323c7e683a520a937ae7108deb1682118c67a94669bd7118c6f58cf51e9e4d9c5a08acd20d641a453e85a523862a5c7304deb9b4a37aa787cb8f168233d423194669d7b35ac6138c23119a198c72a8ebd1f954fa66c29058a3a335ac61c8b411e9e308c566945320d23d2c2d28d451cc247449e6d3cd23c137e682d8df91fed41e674093e2a8cf510c80f4e239c4619429e6cd6b279a2abc73c88e71d7147468df93671c7215f46138c2118a6313c3dd8acd2146514c6878f4b0f1e41546c08ee31a5247448ac51c7a4423d3c8df8cd70c7a2f945ef8cb917d24adc8e38ff91e2a32cc6088c81190638e47598e8d1c6a22148f7944524d5471e6788d8f256e2d0458e92211e9e2f945ef8cb917d23d047408cb3238e2d749c5926b170e5114a3386c326ce478483c81951ad243840058dcaa0f3388483c921126f2470c3e38ce6a38f48845f28bdf19722fa48e392211d0246ac6788dd1256e518c9f4910f1bde38a28e3d1c724d548869108c831e1e2d5465953939a324e4a787d2211e1e3c547fc8dff220a3a045688b5316a233a470651059e2a3fe45958dff244251248f68cb9220a2c7c982910d1d024adc59b93c11e2a3fe45958dff289247b465c87e70a923a044758d6b1dbe2c246718f57197e468467d8d4f28323b4c97b81531e76387a9e0ce21170a327ca0c84bf28ae39d259bcf151ff22cac6ff9221289247b465c9105163e4c148868e8116aa3d3c95b8b4116ba31fc59b945119e24f047108b851a4637bc7149111245a5184730921b28324e7c8cf857d285e371406d8cc6a85f2e146968b4119fa2ed43489349205604745bf521b970a486a9e0cf151ff2512458f9305221a2cac6ff91ed19723a0495b9105166e4f045c1942ea7834684a0c5305970e3c547fc8b2b1bfe51248f68cb91d022d5495b8b41220a4c142a493c11c4234b467a84631bde5154998944b28f2339ca0c93d11cc14f068828f151ff22cac6ff944923da32e49828e8127814c1678a8ff9260a4412a40cd69283151fe6719006a8fb118c98f54199bde3372a28d4511995441678a8ff9274d4b569998d6125a9472e25591caa44348848828ff928323c52882d105181a303c9108f4323da3a048e2545f9aba32fa910d10524423fe478a8c1116aa32caa38d1a11ca54ec67608ab6a787065474f8d6b2785518e5a0874f159a518c8344bf99b064462908c9eb0aaa3e426f9d07f0e9d41e6691805f21d250dc83c8feea8c32c74665922d1a4651829a4d34922a548868828e811bde48846078c0d289247b465c8df3170a2e0c71091a119b937ce6f9922119ea2d5495b8b4124b212fc730519f84f219bc6c98a9d09ea2d547a7919f1996489c73d92111c3e22a418e8d192726390a8cfc2790cde2a7427a8d2314864094976919f1b5e3d2c70f841d28021e7c1ea8bf9211543ee3b78fb29be7488495b8e6b220a3a046f78e29222233d46078c0d289247b465c84f524ae3c545aa8f4f182232c46f98b55256e515c25f8e609be733743378279234238846f98cf51e2a2c745ae8d23148612fca308e749be7332c2a48cdb2446489c73d92111be630d46ae8d451c3e36b46ce879f07aa385c6f28f4b1a321024824800f105e4e7c6d284bf1cea35ec87d86670dbe460c91750fba09a3dc480b8e5b1b7e45541a5852d21f64ec4a388f8ca8c3513431a8677069651828d0c1952341515e67a8b410b4a515c810539f99ea2d0413e8a7d2052409c852945d22b9486e6908cf5172a2d04521921b21ce3bec8a9902d01561a449b48ea5134d50be92b8f1519ea0654a1784f516aa3d3c5a084bf1cea169477f947b21ea387c85b841d0726358499983c7273e09645bd91baa16f023453e902ca85f1914a398e74a8a337e4888542599e2407a910ce81220a30346079221220a4e2c9c28b871d02495c5aa92b716822e5467a8def260a15249e08e2108c651549bc947919ce3984a2593d119b9488665c91ed1ba237e488853d18cde4f42a25cb41170e3f84447881519fa3484a259220a8ab33d45a08acd28aa514c8348d151a423d2c2d28cdd1a8a398467589cb0cde50949fb53c18a9237bc67a8b8724ae3c5495b8b411ad63b0c7b5819519ba2c246718f571da6054c5668f3b26f2387c673839325ee353c9e09451285e39d45b290b69da72d04a2990691e9616946a28ceb1f954c167408def1c5244446e88cf5172a2e1c5aa92b7168233f458f944f1996) (ReplayFast.packedGroup 6 0x4f7e2be93df1dc631fc9054b2fa4423d3c8df92b7165e37ac6088cb31e2a3fe4740947d1cc2339c6b48d631ae238845c28e3928122a74662922d271238a2a04d1ab1bf215f47718def08d638a49168b4319de50249094ce7a44237ac6088cb31e2a3fe48e38ce726523d34710922d271238a2994cce7165e37ac91091ab182232cc78a8ff91d0237e4a3e93291d062d445a992b71cc24b4c3de80df153a09748e386e11e9e309c6118fe92442304461192b7148a2ccc6da913d0f3e379482c8b0917de4e2c7104fe9a3863d347108b85276a39646cb8e1f1fd2395424c8f571f064162662cb85276a387a7a6c6e11822308c61281951bc6002c3c790d120b20b1c3284ce7a4422cbc6f591ab182232cc78a8ff91d0237e4a3e9329238e339c7a68d751842308c6128de300161e3c73c8cc522813d36710922d271238a2673d2211e9e3a0c95b91c719de4a0c42091c2998b31d406a90529d0748846088cb31e2a3fe495b91c70dc2308c6128e5d1d0648846088cb31e2a3fe472e8b5116a64adc73092d30f7a037c8e386e1184630946628a431c4206546f1800b1cf2434489e86512256339a662cc7f244230446598f151ff23a046778cc516a22d4c95b92d30f7a2a7412e8c2718464bb47bb8f4b1c3e36141c48fe91caa3aec1e381cf1bc638846918b8524264bc4a1b8cd91b5a11ac6df8f4d1b9250f47714e839d06290c71081951bc6002c3c790d120b20b1c3284e83a54a37327c1c515200d339e6da869b19ce4fc42358ca89fd330446c685f31fd23c32994d1c71bd61b84a3e8e61244246ac6088cb31e2a3fe47408df9165e3d3c8df8c23184a38e49949221235637ac6088cb31e2a3fe47408df91bde38a467792b716863d3c8df93671c7215f4a3e8e61165e364c8e38c7f1d0e3e0c6118de3001639e461291a90f1e35d46108c7501aa414a7c1ce21170a48b4a0492131f0636b423591c31d063b8a994ceb300c24ca45218e211bc6002c86882c70ca14ca69108e8123564adc2be8dc50d223acc0308df919de2d0c5a88b53265241ac3de88171eee387c75683d5078e2fbc710912b22bd478e1c28f9a9f0733bc5a18483148a29f47b78bd2a2bf37e42be8dc527be3b8c6f78bb51a6238a49168b4319de1a448af53f1842226f47cf538b99de484a599c483148a3c345998f9ea8fb12fc8e34deb9bd638d4442922123564a1c8e392211e9e46fc66b92b7255e51f47408ff91e2a4ae46598c81190638e425f8e6127163b949f8808d1082470a9f8d2d3263e4f34714825d19ae18f49f88e0919de3ddaa3ed221279a37bc714538b9a462a745c28a43254a336493b53eb94f20c1c8235435986e05e489e4b2fa44246ac95b8b2f182232cc78a8ff91d022d4c5a88df923c250d40ac93eb097e471a9f5ce6125a64ff43de5435a4422cbc6088cb31e2a3fe474091c7256e46ac6fc8cef16862e547a7936723c22d445a994351e3642dc42091c2a86b2e0c6298c4f26d24ff479d82170f7a50d4810919527d54f368d593cd1ba14ad66f58e5323c2333c95a8e80a7c73a049f14b2f9bd638d444292211e9e46ac95b8b2f1ff23c5495c8cb3199e4abc943938b1ca52cbe74093e2a71705646298c4f17064ff498f8b4119e250d480f52359a3248d29e6cb4f221d471e5aa922117ca2f7c65c8be9256e471c9e68c1119663c547fc8e8127162d4c9358b510f7a2cbca3e91c724424f346088cb31e2a3fe45a98b510f7a2f945ef8cb917d24e2c9358f83279a48845f28bdf19722fa46088cb31e2a3fe49c5926b170e4f349108c1119663c547fc8e8116a22d4c59791c70f7a4adc5f28bdf19722fa49c5926b23c648847a787cb26ce30446598f151ff23a043a78acd256e2cf496687eb238620bc67b91bf1c72419483b857d18464d4c3dd90a31d0235ac79d92051c3e51043318f591d414d4e8f093531cc2288c7ad91cb1dc6371419d8e82a3c730446598f4b1a8a3d3c8df87cb26ce38e43dd857d1ad630e46138c21184630948f18f4b1a8a1eec85187cb26ce314c6278f3b24f2387c6758ebca3c747848f18f4f237e38e46b58c391842309463b8d0f001605d461b51e3832a3dac005878f161239e48688d4320aa338c89e912b20a6345c6c282f11dc62e046e2865123c630645738fcb047e470a7c1d2b7167a3694773547d9c422e3c59e8c11196617dca3e84631fc147464368eb2a8fb2e3c59e8f4f237e1f2c3a787bb159a15f485190a528fa38e423191e1259a4ed46b78f4b1c3e351474f8ee3028244ac4668e7911ce3f2a74fcd2519b245740118ea4a0f3346c83c53539ad64fdc5578de51cf22c2447393531d3d2cbe8e39221279a30446598f151ff23a045a98b510f7a4adc5f28bdf19722fa49c5926b167a46ac6fc8b2f256e48847a791c7279a30446598f151ff23a045f28bdf19722fa49c5926b23a246ac6fc8b5316a21ef45c385f71de92cbe7108b8f0c922cbc3dd8f8315992cbe7f08b2f1a4633bca048feea3a346ac6fc8b3d16a646fc3e587bb00be3c0c2be9367214643a46f78e3916a21b0c67787bd1eee40ac70f8a7d0d22358433191c31b8a15848a3800b21c24ff466e53cd9bd638d444291c724422f945ef8cb917d24adc95791ef0f9649ac98f8b3d1b4a3b9a98fcb5116a61ef2a3ecb8f1a4248126f5d22119ae18f474652afa442))) (q (ReplayFast.packedGroup 6 0x310c60a8c1318223604a3e8dbf24f648cc71a849525862c946fe8f4325a647cc6a28d7325ca3f3aa3eceab1b0238c471c93c5153a3a246238c43182a304ca3e923323aa4a046a292371f9e25fc2808d3d1c7e1f9c7e0547d9d56360471884bf238e38e49c68f531e923d345d981c91d46440c6678c47188630546098e3525862c946fe8cb91e862b7ca3e8b4125023de46a28d730fce394c9678fcea85b3a2c699929aa71b4f1454e8e311d12333c7148e2b190632046238c43182a304c608863d1dca4354746927b170a475471a92c304fa47cc5928dfd22ba456c9da8d451ae632e49c68d97285a38227a6ce311976471a994ce4b1ea613e465350d59c563b9413e90d4a6933cac7188e89182238ec9a491f2a71345341f8913ca6933cac9e28ccf182a304c71d8e5325863a345928dfd0c7a4d247a15409a29a21a47f84ce78b1235cc7d95281a78a38c47448c1123e638d4919827d250151f69e28a9d1c56475477293499ea64b4c7a451d582e64bc2a1fd43f223943569e28a9d1906320486a51c384f219bc70750d5970a435283dd11d12fd4b0e6e88e311d12304494553c59d56320c6408eb31c7136ae634865096932e0c18f940ea7ff35b439f8f32a35f335c31e91ab1a32348c704905b1c523fda9fccdbf1d1247046b38117058e4fe48e950bb8f3a3eca886cf45221944966e8907f1c524442937d26f24d944d67548e5d0c9d388e6b48e2322993c267649111181e30346e88b251e1237f48d08cb89cbf300c88393a69c5b3d3c75191c7189a38b2755cf4f1d56471c72f8ea2964f30448d891ee9daf2be48d8c8851c6a46c47958ed69e9f2d547a75285a50a471a592cb2516422b4459391349deb3974744cbed1d12471a7bbd3b71c8a3d148868f77169e3bd45a78f77276e39147648e2920fe39147a2910d1d623914725863d1d9238a459c8cf1238e3a8c6f78e8d1c12382c7408e531ac20a848928ff91c8242ec6f28f57217e39f48d4925317e239547ee8d511a9e318c8d786c3281a2ce458e8b871d46366c3c983cb1ec24ffc9ec8f910fa623cc1fe8f0d1692440c95b8dab26ce4b0c9e251afa03e4d9c8814ef595a247ac77a8ec91c9638a431e907f1d9238a474690bb1ca5429e5958dff28d53ac668e8ec91c522ce46788cfd170e37bc7408e41172a1b0ca068fad148a21ac7589069204633b456683eb20563f848b2888f179a42aa758ccf11a3a1b0ca068fad148a50dc7f78b9516722e1c75887bb159a017c853906aa24f2f3489353ff8f964d9c65d4eb1967233c475850bb9ad2382470582a1224a42ec6f28c929eef3d1488693b71c8a2d3c7bb8b4f276e39147648e2920fe3914725863d1e8a443459c8cf127fe4e9c7fc91af0d862ce45c3937b172a34746788cfd163a367c3a787bb159a017c82f906b21d23fbca1b8fad214e038c114916717523c74447831920f546be8348acd26f53dde8f58ec91c9638a431e8ef527fe41fa77ac5f7170e1b0c6778ef51eee43a402f50ffa2ce43fc1f553ff9d9238a474693ff1ca5515e88c85aaa7ff382470582a127fd4ede72293b728ae39146e88b4f235d4ede6658e4b0c7a2d3c7318e8d1c694ad63778cbaa8af3d14597910ca7bb2e9465d51bf9a9631ec61b525797062dbc5d28ba922d6085c78e5163970650aa83fcdef1c963b92a0bd41720fd3f0e4dd8fc2a0ff398c7468e34a35f398c71a8e4b235d41ee6cf907b20fe458c6d285751b463a3a597d4031ef647aa95bcebf220248866258e24a38f2d548e39221184e30846118c25256e2cbc92b8c1119663c547fc8e81237e056454e93dd0e36471a9eec6e127ba308c6b58f6b00162c2473c8f571de64ee48f08f3b1c3d4f767108b8527ba2e140ac8b5116a612fc73092070372515c3de53dda3c235bc77988d519b61e7c1ea8e171cf230d46188e331d764ee470f8d190812455425f86e118224f746df88e70f0e21049a1900d1f8232fc6c28d7d27314f7682c8061058e19429ccc3631f6137ae0308ea6a55f2d0c67a9258a37f488492b8c1119663c547fc8e81165e471c7a791bf18464adc2be93671c722d0c9578e610dc237ac5c29399170a34849ee884125694e668f08d6f1de6336c1ea8e7918623aec9cc93b91c3e346442093b723864ad48ea8b4326ce309c61091c3256a29f413e852d26924b3467d8f4b1b0a40328eaca7d04fa42d46e293491a224d3a6f5d1c724ae37ac37092af1cc24adc9108c1119663c547fc8e811bde3d3c8df93671c7215f45978c23184a388461c8d6b032a3dac005878f16123a5c73c90d11eae3bcc32893b919ba387c79d90a300b20b1c34d8eb323aa061463a8841237e38e46138c2123864d0c82a8d851afa3d2c771881925fd37ae38d91c69aaf355c65f52039aca480a95ad367276e470c13e915ca55f12fc8e35257a4423d3c8e38cd724ae3a047fc8f15257232cc95792b51dca46fc71c88412386482e13e9280a63f02ac8aa52b5a442495c7408ff91e2a32cc9578159199e38a47a791bf257238e46418c81165e471c66b863d18464adc387843d1ad64ad478a92b91e9e314c6278b83097e4c7c73052b5a56a3bcc46a91a31bca38245848f651b9636fc6cb8abf25f218948e1932b1d1e37146e48e73828e21747395257a4ae3c547fc93e2a5432ed4950531fa4f24c7c8818eff1c59) (q (ReplayFast.packedGroup 6 0x32ea9a4ceab1c62471c71c8ccf1906320460a8c13269236b488b8e3525862c946fe8f4316663a2c9c584bf1fe54e2e7298cbb1d0734a49e283d719063204699831f1fb23e8c5e78dc91b8a2f1486acb8316453fce71891c71d463fcc62591029fe71c6c7558c15222e38d49618b25182637f465c8e31238e510413c8ff3277e0f54744879f20ae23dc6418c811c722ccc745864f1c4e34cc73c800b1ade3d0c9a48dad278a0f5c6678e291e8212cc6d28841220243547b28dcb1b7e4d4c7a98e411eaa18f47228e832656382c0c48dc51a3e39449c58dc8a1ab3aac5998c15222e38d49618b25182637f47a18e3921aa3d4ca1e8f48a6a70f5c06f88990f263e346e18d9d26a5510675182ab22053fce60a91171c6a4b0c5928c131bfa32e413c8ff3186a220c8e18de500263faa7f9ceab1906320471891c71c722ccc7458e89222e38d460891f31a5630549618b25182637f465c8279269236b475193c507ae193c7f98e31238e3a8c62591029fe7389c699910311ee383c1ea8e791c2e0ef419984b31fe221046df8ff31f42123c9a9cdbb21212cce71891c7166632ea83bcc1525862c946098dfd1e8636b49e2825d1c623a243278c110a3e1c1488091f319e2349c0468fac9667471c88b934920ee2cca5f7ccf1203d41de5d08ba51c62471c60a91171c6a4b0c5928c131bfa3d0c9a493c5098a193c7a08da5108212fc312871b220241dc5d08ba5182a38d49618b25182637f47a18dad278a037c7188e891e8230445f793530282276c8f992d3220e3e647228ca704da39429a9cc1525862c946098dfd1e864f142628f411bea441c5a08a7d08cd41de7aa8b4114fa119a599ce31182a38d49618b25182637f47a193c50c9e3d0425f8b33182a4b0c5928c131bfa38c47a18dad278a037c3278f410f5e440438d8da520ee1e4c7cd50779c823d545d983e3182a4b0c5928c131bfa3d0c5a093c5098a189465385e314fa119a599ce77166634ec420871b25ba44045f78f54966730549618b25182637f47a18dad278a037c7a08e771bea39046d28f9a964733f40ac915922d6342c682821723162cb48174bad9a762eb449681252315445e38d9116a2bf21a48a651179d5638c4746863d1e92392c9a48dad238e38e49e28a2b0c9e320c6408da5108218948808ca7222e46c47188e8d0c7a392c3128ca7097e3d4c8e3864f108244046d28f49182630548af8cb923da3a245918e45269236b49e28a2b18222ccc0a089db250e3944046894d14fa3ea288bce8b25024cac6e28dc910ba29f47d34b33a38e3a8c7f4835d1c62193c6fa8d7b1666389c6398d7f222d457e7188e8d0c7a471c3278ad11b4a210425f871b22023d4c7a48cbb287b2d049e285a5098a2ecc53e84669f070f8c67c851d1a763a627f4ce311fd148265c28d2d278a2a746418c811bf645546e4811d241237129c5c7011f413fa624a9102a69338c48e3864f2692210488053499c62471c9a48cbaa52f18f49e28a9d1c56333c6df92f91dca09f494b53498e364d247f48f411e92441c31e8df51d1a2fbc25f8f5497df305471a92c3164a304c6fe8f4319f2079469d93c505b6173419b8e98a6933fa471891c7278a13143278c151826369442084bf0e3644049a48bef1896389c5d98e8303922ccc6fa8e4b0c7a3a3471a92c3164a37f47a18b4114fa119a5f7d1c71c62440c7514b339d5646c479581c9176638c471c93c505b613147448c83190230546098c111a7614742e691df08ce3a6444c86ef168233cc7458ad11e86413c8f6879f25864a1c71d8d7326693a0e5d993c5098a3d047208df516164762a3bd04928ed4d2671891c71d46440c7558db51c6238e49e2864f1e82320c6408c4b092a389c7458bb31a66462ca168b0b1bea39029dfcd6f227d4b8e67c800f25c54b967459281a78a320c64089f9265649da9c6d2d31c814b8e69a896125c53b866b88ee0a8fb3cdc6318fb29e9b4b4c8f94b8d971a14248ac4fe98e36471c718864f1fd23aac25f8f4d173e51f43cf818f1c6238e49e28e891e82320c6408c15182630449c6928112fe34f456892e51d56304c7188e89182a4a044bf8d3d15a24e3425f8f4d173e51f43cf818f1c724f146418c81277e3a2c6b691f1259e3a0c9a452e59ea63d5431e8b4107c63a3471a92e51d1635b474191f319e2407a7f4c84122013a0e6a287e71f814b3e3c9815917061bbc8ac8d0b1a1248de8c58b7d203d4a06755938d097e3d345cf947d0f3e38c471c93c502b23a246418c81188e310c60a8c131c7a366c6bc821d213a2b4494093bf1d1636048f88fcf19f635149a48b830dde456480f8d0b16fa462a940ceab1c623a2460a8c131e9a2e7c25f8c43188e38f46bc821d213a2b446cd947d0f3e38e49e28f41190632047a98f550c7a2d0474692e51d1636047e78cfb203d4b969e28ccf1a664b746da831f2386394aa3ecc47188641246ed8d791c794efe7558d331c62471c75191031c724f141eb8ccf1c523d046418c81188e311460a8c1311321b24a168f49220e18f47228e8d1c6a4b0c5928dfd19723d0c56f879323162ec46e28dc913f23f646e18d151a3e1c047048e0b277e3942a16c1c925b94e367558f4d097e38e49e28c8319024e347a98f49039250b47558e31238e38e49c68f49097e3d4c7519103278a3a246418c81188e) (ReplayFast.packedGroup 6 0x30441bd88e322022cfc5f7928723e6443471a8b8b2466348413e915c9e9b4d249e281591e9a3aac9d48dbd1c62471c71c864f256a238c88092971c963d4c9048b411ae6471c9e28e311d123054609901f27ba33e47808df512fe140469e8e3f02de3ae27a6d2cf1e9a4b0c71a8e8d0c7a3d4c9608d0b1a1a056480f8d111a12462c5ba91589a1b2dcc8ac4fe99706503a960d3c525ba48227a6d3c5221a3d3459c92c0a41305547a453a9a69238c48e393c50c9e4ea48868b8b167248247f48d0d1b6a366c5d28e271afe339c63994569a1b407c6868d0919762e8495f4fe9a41235cc9d48fe92692443459c8b8b182a2c846098dfd1972471c9e28159199e38a47a08c4718863d348b58d091a3634846c8901f1b363a849348d73238e3a8c6678e2902de50f47188e89188e310c6ec543d9bea392c83f863d1c121caca1e8007213238fc7e48d4f052a3952a1ece311666440a934cf531c8218f46fa8e091c7a351439585011c7e3f2a780cc47188633ec67c8fcf1be94f769e28e310c9e36046bf8df51c4e33e40f2901ea4134ea49049349221a2ce48e393c51c62349ca1293dd1e9948267f49349221a2ce48e393c51c623a246238c43182247cc71a8e8d0c7a392c7a992091c622ce49e28cbb174a33d480f52099e9a3454684901f1b363a846fa8dd99b0238f408f90e51f6651f43b78c549d07515c7d94fe9a692443459c91c7278a38c495a8f4d1a12407c3c98cbaa753471c9618e351d1a18f49d491b1258638d46088fe91d1a18f45c18e829fd33fa494353a9a7523d4a7f4ceab1c623a3431e8e4b1ae62dbc8e38e391d46193c6418c811fd205547a48b411b4a2a5c8808dd91afe31cc673879d000e384474b8ff110d245349198d2124f648226eccb411ae63a8c9e284c51c62193c6238c431c4e0f8c5d9910308ce14746fa8d811a8a51f46ec8f009d07349c71891c7278a05648ac8cbb174a2fbc5a081551e9141de9618e35171638c49e28a9d0c9e36fc1bd88e32466440413e915ca3b7304c60a8f4323da4b0c71a8d1b1a4233549198e31182630547448ad1209e16ac7fe91c71d463fa48ed50fb982a304c7188e89209e16ac7fe8b3318aa35fc87d4b33910e19f477751db86f63ecc7778d7f110e31529ddceab1c72320c64093bb1d16476c59991b11a124d248e393c50f9638c43278c111a4e41dc71a8e8d0c7a3a0c943833b0e0a44047a993a927d22e2ca1d4e839c62392c9a491c7278a30546098b251bfa44347a18b39203e3a846fa86091ea61e4c65d5077a692471c9e28e311d123d0460a8c1318224b0c83b91f3164a37f488681411e862ce480f8e7719752cce7558f2b23b634246418c811c724eec7458ccf1ca638ec746863d182a4b0c5928c131bfa3d0c9a4910d167238c472591c7278a3a243278c11203e2ccc8f98e83182a4b0c5928c131bfa3d0c8e393c51c62193c93483cb287a3d4c28f91009d0737d430487af1ea64404969943c966730549618b25182637f47a18e311c96471c9e2864f067605048808df523ba50f29d4d3c51c624b3c65d4ea19c62079465d51dba3b63a849e2815917064562750ceab1e56476c6418c811c62471c71c93bb1d1636b49a493c501be193c6678c151826394c71d8e8d258618f45928dfd221a392c7a18ea1271644044f593a91ea618245994f4da78a05648868b8b22b14ea62d28f9aa3b73cac9a491db1d56320c6408e31238e38e49dd8e8b0c9e4ea4880851f26924ad47a9863d1d1a38d49618f4d2219476e71d92c31e9a44329d4ceab1e5646c46418c811c62471c71c93bb1d164d249e2825d18224ea47a68eab1e56320c6408e31238e38e49dd8e8b278a30546098e351c763a3431e8e4b1c8a32ec5d286ef1ea6182438287431bea39448ed91b1278a097460887eb250e33cca1b51db964a37f47a18b3923b54ea688692c31c6a38ec746863d1c9639149f492b51ea6182438287431bea4a1c7288cf9011a50da9f4cb27182a304c5689117a4d63d0a7a6ceab182a4b0c5928c131bfa3d0c6418c811c62471c71c93bb1d164f147448ccf18223d3460a92c3164a304c6fe8f4316724f147188b8b19762e945d0901f1a1a4afa7a6ce531d1a18f47258ea123ba37d430481411e9a3d4a9ddcf2b2692471c5938c1518264eec7958dad2692471c9e282db1c623a243278c11222e3a3431e8e4b27d234246948d2b1c7647cc961910d16724ea4880943d25c637d44cb92591ea54fa67958e311b5a445c746863d238e4fa47558e311b5a471c71c8e8319754fa671d8ea127d234cc65d53e99d564d24961910d167238c47258e451b5a471c71c93c507ae0b6c744864f19063204608938b22024b8c99592811bea37147ec8fa11b9232ec5d28701284a39440c491f2a7772b447a191ed24d64b0c71d8b8b19d53af66418c8113f22b9c93b4ceb9a524f140ac8e3122b20c7c65d4ea1a6924b0c8868dad238e4f1412e8e311d12193c608943d22024ea48f98cf10d863eb29d4cb391c964f14454823f1ea64ea46fa543d9e924b0c9a4910d1c963fcc7a9943d0fd63d665c38b39278a1f2c7c8543d94b615d465353238fd64c8a7f9cb8716724f143e588f30fd63e429c5ce4b278a4e2c9e28e311d12304496991dd23e608fc6fa538b9ea610c4599d2691be9445e7558e31238e38e46678e531d06)))) (q (q (ReplayFast.packedGroup 6 0x3984930936d188531166089209270638c47498b5f26ee12fc730536596164d92624ceab1c724f140ac8f6525f234a48ac4c4390ba3e9a623ceab241238e461d93c507ae320c6408c4718863cb46a28e3d1fae3a2c6d68d171a523f6294acdb324124a54608937527054b0e9618eab1e9e46c4608920927064a3c71a8e311c724c647498cbd187a31449e28b5f189231146f08c11241221049c14de19c86023413e9287251a3bcc6b788d507aa39e48d18de1001633546e58f651b2e21a42738dbf25f23cbc99592611ce62f6293dd1031c594b0e8d88c1124124e0c9478e351c624a5498c8e93197a0a841f88cd526ea02349438d6f11aa4b0c75591b11822482465e9319011a4a1c6b793831c6238e47498c83190249ec7158eab241238e494a8c112706320c640820525ca4dd2715d28d1b96375499a52c384fa4a346e5800b0f1e39e489f8eab1b6a3044904928f1c6a38c471c92951d264e0c9e283d716be320c6409375097e08147308e8b26da4cac6e18a7917b14d2659c8d23229d4826904863d1d1a38d49a492c3221a38ac6758ee508c630545928c131bfa3d0c6d28f5899d74d24904863d1d1a38d4961910d182a2c946098dfd1e862ce465c8ceb1a9238c47448c111ad232eca2192090c7a3a3471a92c32692443471891c70c9e3fcc3f588bd2201510ea21866f23e6330473c8de50016377c2ac93009fe73054904863d1d1a38d49618b25182637f47a19349221a36947ac5443a692482431e8e8d1c6a4b0c88686c3182a2c946098dfd1e862ce49e2942519e233f43e58f41170e3f844478b95288640948178f5517522f347f9938b0796501265dc1551c623a246758d69182a482431e8e8d1c6a4b0c5928c131bfa32e4a2c800b269244347a18b391a92395c6f293010ab2377a593c6b322314ea66d68fb2a7d3311c6218d451b0205047e75209a69248249f493c527522d045938e31238e4ea49a4920927d20f8c65d4b2799ea407a85dce7921754ea675591b11c624ea47a98c15164e304c9a4920927d22c847908cb919d619bc88692c31c6a471c71c93c504ba320c6408c11288241dc7188f49238e193c9da8eab1c62471c675944127523d4c60a8b2718264d2490493e916423c8465c866f1c72320c6408ebd1d56385c1998e311e9231dc8e38ceb28824d24904910d1c723a8c6de920b0966440a905d2c31c6a4f149058ff09d7b3a2c75e86c91b4a3a8c71893530966440a9a9c3d51d464f147188cbb26a6440a9dac8bd220141de7018cc123ee34546b492871d1648cc678846b14863eb2905d2f9241648ca9ebcd711afe4f5a9d4c1551e9148268e38e310c9e482488087eb1d5638c48e393a91c6a193c904910120ee36fc71c93c507ae4ed491992f91a0e38c48e3864f241244045c393c50f962cf44f58f909a0f3d2468393a91c6a4ed49198e31238e33ac327920922022e1c83b8dbf2652431458493329a0f335468f81551ea61b2465d8d3311323f629dace31238e33ac9d48e350c9e48248808b8720ee36fc9949441278a2a743e58d2d22ba456c9da8d0719aa4ad44fa8b7d1b4a3e1a994d3c5153a34546b4923323cb15548ae50779d564f1454e91c71c62193c9049101275238d483b92330aaa2e1c6408e39190649ec8ae8d151a323354683915b1a5a33aca2087cb021a37246e291e51e924ad44fa815507162df49948f86a0ef33ac6b490c516124c028edcc771fe148265c39208a7172ce41c78f90a413482454b8f53271622f47a4538b853a4f143e58b3d1f21431671891c719d651047448c151826379470190c4a56b33ac9e28e311d123054609811d24a640bc3cf8b3915a2413a904d3a91c6a33ac7188e89182a304c9048b391c964f143e58a970f8e4ad47a9520995a2413c3c7846324662afc98052b5a70e329a9d4ce31238e193c9d492b50fd622f488052b5982a4b0c5928c131bfa3d0c6d28f58a75330549618b25182637f47a193a9182a4b0c5928c131bfa32e4675866f1c623d248e38f431d12193c60886c323e6272c6648e7911ce4ad49c59208a56b33ac7188e8918221b0c8f98d6f182a4b0c5928c131bfa32e44e58f431c964f147e08d4523ba37d29d4cda51eb148263f59100a77722746534ceb9c62471c6758cba999f34ac4e792ac99d73cac60a8ceb1c764b0c5928c131bfa3d0c9a4910d167238c46678e531d1a18f472591c7278a1f2c32793bb1e56471c60a8ceb1c764b0c5928c131bfa3d0c9a4910d199e394c746863d02aa3d245d983e3182a4b0c5928c131bfa3d0c59c93c5098a38c43278da5152e119c53e9100a7773d4c9c38ff3194e1f1c8804ceb9d5638e46418c8119d64eec71891c7278a48249d490d5197548268d893bb269238c48e38ea3278a05647448c15182630445688f4327d2413c8f68b8b0b564b0c71a9209182630547a191ed258638d4746863d1c623a24568904f0f824d249f48b8b238e4f140ac87cb0c9e311462192b5182630547a191ed258638d45688d73238e4d249f491db20ee43ec66a93c502b23cea95acf53256a50ec8ac91011a4248cc39f8fcca4134a1c693907722b2440c6da8eef110e3cec66a4ceb9d162e0c67591c69e9b0a548a652979a660c7c1f1918aa1ab2e945d490d4a7534ea494b8e31238e3d3465d5297a36236fc9a48e31238e4f1454e8e890c9e) (q (ReplayFast.packedGroup 6 0x48e28b6ce9326ce05646218b7327064d6c7959361190648cc0ca8d6b1b961e3c6ed8e2d26c2120c749936701be056472e8cdf087a45b497f933c9c5b4c645b08c811c594dbe749936718862dcc9c18cdf087a31445f08c4d032a35ac6e5800b161243346718f11278e3d849b28e251c4d310e5f68b7319be10f472293191e6a310c5b98cdf087a39149b78f5d24f24d847209109044e18f47468e3526b622f4932527996e649e47ae4c439ca63cac964911326b63a4c7638e8d16c649949b3926d0c7a1f2c5c382271ff22ef48834e2d96a22d4c1285279a6322d845b18e9326ce05645c18c51189a45ac0dc8e252472389c86a901e9ebb4dbc9c19285266e49b47ae928524da4dbc99b93832632314462693770dde3ca49b38e2525961f2c71a935b16c64dfc6554f5d9eba2e0c98c93670f9605648b5881516c636947bf4f5d9eba38e49428b8317d631445f08c4d25622d6c5ac815924f2440c70692cf1c593d7671a92b326b622f492f536f82aa4dba94acb0923df3d5c67191eea6b74c645f691131d8e4d6a8f7c8cd23dd3b5e98c905d26b71fac93653759cba3adc9b383d718a231346948f0516eb3f647128d331c4d47be8f78fcaa6df337c21e8e4526324acc88382270c7a49bc3f58a9724c947be6a791ef1ca92dce25f8b7326de2dd438d93751d264d9c0ac8cdf087a391479a8c51189a442488382271c4a18f47138e8d1742394c967935a96e73144626937526de2ecc7128e26a6df4dd4749884124ca189438d8e5d1d6e4d9c51584c51b4a337c21e8e451e6a32f45f6936f16e62e0c7298f2b1dae3a348899295262e18f482d82271eca3fe48838e410f1e3a3c6ed8f5d1ec23cb46a28ca926561b247828cc31b9a372492d8c42a6df4dd46288c4d26de1c6c9ba8e9326ce056466f843d1c8a3cd49b693751d262104932871b1cba32f45f691c526ce13146238da519be10f47228f3527d24dd442092650e363a4c9b384c51cba369466f843d1e6a32f45f681c924f64d849888e531e563b5c6548e8d22264a546b68e7f0c7a416c73e82271e5a3fe48ec8f60a4f707249ba8e9326ce056472e8f3526ca4b746858d33195249ec9ba884124ca3a4c9b38cdf087a32f45f68f6126ba05648ac535d9e563b5c88992951ada39fc9ae905aa4f73fe4113863d1d1a456472953e99c8239d4113863d1dca3a3471a8e5322264a549f4905b195235ac73f8e7d1e5a3d8458591d8a6db442488382270c7a3a3472992cf26c24d6a9b7ce251c4d3d7628e8f5ca6b74d6c91c5375988e4b249468da5197a2fb438d84bf0c4a4acc99b926117064dd49b78c511a164db471a92e11c724ddc958942d24f54db66938d1b1a52342468a8d0b1e6a38a465e8bed22262d5482d8cb31e2a3fe4113863d1c16372c3c78ddb26da4c6468a8dcb001638441e38d09170632f46e88bed26ce05644238c811c7648e40dc8a6d137a45ac8fc8b6d1b6a363473186e116c6423c6d88da31b6e0c647f88b8126594db69bb8e3926da15f47718f2d24c6288c2e6924b0a3a37829b7d3e51c6a444c94a905b26de4d9c0ac915703724abc91c536f9ad64ddc71c915902b242cc2be8d0f08721e3c97f936f1bb6498c36492e8a6eb1c6c5c184bf266e4acc4208d8b26324dd45ec8cb11a12349c0ac8c81252648e459a82349bc33a648328384a6db2e0c6288c4d02b2320493c9238988f3cd45b58c471ca634845c4936d108212fc5ec9336a6db21049324c4796d6311c42092649cc345540558f129c6332f45f691131c62416a9f2d33725c238e49bb93e525612f666288c4d24be4d9c0ac91590dde38946554c4796aa32cc78a8ff9044e18f474652919d6e21b43fb9290a7d32e0c749936702b234a49209168a52f2ecc94b5281830a024c6424e3b97d62f9c0c28093245e423276bcf351ca62dac919524b89064bfa5b5c27d26314c466288c4d26214b9e6b992e71e592db65b68b6b1f0949066288c4d063e499a7a8d0d5246d4d866288c4d26c148e65a98b5104a147be6c8916aa5272d3c1b7513598224a4c89a4f4f982244d293cd2791e9d46c68d891ee9c87390c7a74ea998223aa43278e5d24723d445c08cb10392490463b84c516861a446d28466a4c730449315287a3624a1a727cc110e1e393c92591009d5730447a84cab99563d3a792cf251d55417676b905ca0033044800508d98224232795cf2b1c7532166088c84a027304480950179822405a80acc112029424e608909296bf304482c50039822400a828cc1120a131266088ea89c7338e47554cb3982232ca66fcc1119bd32065a09258990734845c49158966b06e484086ef22d545b669486c922da2cd47cf4f41830a3aca9e2ceab25f238e2979d2f3252b023498c4c45a31e4152961ce2524130c7c7134e3194864c62964cf2b1e6a394c71d92c9251d30466088e3124124e0c74992c30e364aca961cda51e564824608928f258638ec6228b831e563d3c8d88eab1c6248247498cbd2632304462892951c8609f4946808d250e4a3c9618e3b0e1e10f471c93c51e823fe46418c8118921e3c5af8ddb25023a2c9f48f6126ca440c7164b5f9e563d3c8d88eab1c6248246088cbd2632314494a8e43011a4a1c94792c31c763a4c387843d1c6a38e49c193c514563d047fc8b5f0f1e376c6238f610a3a4a845ec84bf0c4a) (ReplayFast.packedGroup 6 0x38e495883d7234644fc7168cd4a5e7210492092b324f23cd47148cbd17da444c5aa92f320b6499492f8e3119664d9c72e8d69097e4c0478a80df266e002c7fc92d31cf2089c91c863d0c4a498453689bd1f0a4acc93c8db5040a4fc42358ca89f0b2cb489e8e091b223e12920d24125c240849bb9286a48338d4979925f1c624c5c72e5377a46638ee71d83c72571408613e93189c1b2d546598f151ff2089c31e8e8c9f0b0f147c24b2da4f23b5e6b19252a63b337c21e8e8f26394ace8f78cdf087a391488382270c7a3a3471a928f23de4acc7498cdf087a391488382270c7a3a3471a93670f963be493c931916c63b5c8f792b31d26337c21e8e45220e089c31e8e8d1c6a397475b8cbd17da47149b383d724f23cd471484bf108244249328b6b25e63b9446a92b92346002c7048e791c5a4efa76bd26f26b64e049328e7122121f1c9c38e8e9c5b36d41028ca91e0a2dd277eccdf087a39147208efca58f337c21e8f61263938c697092651c614c4e2559312a3df1c6c8f752e198a24b826f3d31917d6379c5f092c6a3df22f48f752c788c6290c82e926aa3df47bc71a8c51258e4dd4970ce4324ca4b82963d2791ade47bc71a8e3925620f5c9c18cdf087a39140aa92c71d26499472e8e8d20f23adc31e8e95044e3dac0ca93171c82002c5848e2d1eae3b5a963c1550716369493c8d6f23de38d471c92b101be1f2c9c18b5326322fac5f0928516a24b84930933724da497c2aa92331ed6002c1e38e3b1c5a36d410292c70d923e7c7cd89bd270e2cb47064ed79b6a081465486c91e0a370c6dd8b751dae33525bac6c918a231345ba4e2d9c2239e463b8ff112be44f28f7d31917da3144889935b1d8e2d8c93688bd1c8649949b387cb02aa4cdc1c5938724c14b2e1638b5e9c6338d471852b9a4f235a40ca8dca9c6338c49464ed7854223347ee5375a6ea3b5a943d319197a0234943523f980648faa07c19518061b849f052f3997a2fb497952719a4a45529b7d2e11c6a2dce9c18f5d27023dac9464c43955e4efa5facb5f18fa2fd2a36ccff28d92dd668f8b74a59334cca165279a4f24b2471a52c7a36a3a3465992c6a4f349e46218e93266e2dcc9ad8a9724bd4b266218e9316e64d8c9c14c43a4f22dcc9c18f351c523ca49b38e5d02b2310c9648b7326de49949ad8f2b17062dcc9b7926520f24e0c9ad8e352466310c795927126ea3b5c7b28b0919be10f472292791d1a18f4113940f1c814b2694292c9266e4ae4965926d1e2a38d45c58ff91eba4e04113928d0c7a45646948d1b1c12198c6b58ca91c2a1c148f78b09228d4dd60469318a81f4d9c0ac8e5d281e335433191ef1b5a1c149ba8ca8a4e34c5c72e536f952e4dba8f7cd6523dd4dbe6219279197a2fb45b991c519be10f47228e411cea089c31e8e8d1c6a3d749c0936f1dc9310e72e936724f2310c5b98cdf087a391479a8db524e238b4938936720422dcc98c8c51189a4ddc7fc82270c7a3a3471a935b24722d8480f8ba5152e38946554e2d9c824cdc73a82270c7a3a3471a8e531c5a4d6c9c09239248249948ee8ca906764aea9bbcf2916e63c5465993771c5a3a349f2926526b641e47958e9524824f129bbcf291e2a32cc9388db51cba4d9c6218b7319be10f479a937722da3ca478a8cb31c323ca478a8cb31b6a4d9c0ac8e5d16e64e0c6b58a9724ca4d6c71a8f2b248232a43828f331612338c7248fb31aba3cec7e588cd19a9386674a9079152e49928b6ce8d1c6a394c9ad92392482499465491dd11524aea9bbcb7326322a5c932808d1dad4f9698a8e5c9c5b39745b98e3526b64c5493252bba5ce3d8283cc27d263149c693c8b7319be10f47228f3524e240845c18da520f149c67298f2b25923a349ad92650c7a089c54b8e40a0432d8c98c5079a6ce056483c8db51cba49e45b9938319be10f47228beb1bce2f848108e3524e23a3466a92410c7a32a41138d672522390495d93670f963b9a95dd26b27fa06e482e9207119a1c1491992bb1ec940869b387cb16e62fb48898ec71dce49b295dcb0919c6392495d8fcaa4f3310c5b99279250a49b459e829d20424d9c3e58ee71c59408698c8b7316c249e4964928524da2e2c6218b3d2042310c93c92c916e64a14936938327ca38d49bb916d0afa4d6c92f8b5519663c547fc82270c7a3d74946938117160a7459e8e191e36017c7734e199c724ddc6b58f351c52386483c8ee31c12382c7b5833b2529408691c8eff0b4a4204810516d97160a7459e87cb02b245b471653e5a4f24b245b9928524da2e2c621829d167a367c9c193e516b62d6471c92e11a124ac49bb8c810f9605648b5825116623dfa93cd2791d1a4b14749936702b21f2c6218b7325fe4e04795936124b62dcc749936725fe4e04795936102b23d8c82e525ba4da2cf414e8b8b1efe45ac5988e2ca4f33a4c9b381590f96310c5b993191e6a2fb471a8e5322264d847638b631c5a49b414e8b8b22db3dfc598916aa7034c6465e8bed22263b1c9c0905aa5ff3a4c9b387cb18862dcc98c8bed25fe45b49328e9326ce05646cf8c4316e64e0c66f843d18a22f846268b8326c2503c6418cd524660e246b28dcb00162c248668ce31e224f1c7b08e2526ca389a97fcf2b25fd3d7698c8bed22263b1c231926ca5ff444c7638b6324da0a7499ecee7255e))) (q (ReplayFast.packedGroup 6 0x2fb471a8e7125c241e491992b9001643645398f8ea69b42549a692791ade4acc6288c41187630642e5924b258e351471e8fd7031235449af4c3da6b62f9c9c191ef17da38d473892e120f248cc95c800b21b23d7c7088e790f1e49e46b78c3d187e44f47c7895f0b963fc47978c7514e62d7a9adcbe727062fb471a8e7125c241e491992b9001639e499e927897db39c49588be724f22fb4889935b1d8e499492f926d26de36940058e7926324cdc99ec5d318854c6698c8b630f964cf495952b19c722f9c62893672562390c71a935a9ce349e46b78e3917ce4acc8f78e711c5a3a4c942933724da0a7459e937f040a238c19d8cc325ce1f2c56692630afa4ac48308fbb1c6a37145b98d7d1e514dfe8f78be71c5a3a4c942926d25662cf493c8e71266e0a7498c937f1782330c3e5874f159a3c947529061176a2d9423381c921014dfe9598be71c5a3a4c942926d167a4dfc93c8e711c5a3a4c99b8be7270638e495993190f961eec566857d1d0e3acc85290651dc63cd45b08b65251a3d6c0ca926312a636146d44f29961239247d94cc3a5662f9c7168e93250a49b459e937e9c5b49e47388be727064d9c72e87cb07ae3adc98a8e2d1b920b1c28a806119863ca46548b2d1a622f9c9c180610a2a0b1c1ea8e79212a002c6dd92b9197a3d7469280231c6a3efc7d085671df92cb65968db502f24c6c69892b3176a4e0c03083d7188230ec7ae8d25004638d4950903f1f7e3f649638daf1b7636b471e8e7d20394c6e65e8c3925721e3c1e392f3072e4d32596ce5d1e5232a475b8e2d1b92330c5f393830a2a0b1c98a9367153a1f2c93c8d6f165a44f42e5931b257232f47ae8b85004638d491a8cd4a69b4d3498dc06116120f1c6ee90c326364252794d2b31cba3adc7168dc919862ed45f3938323de018428a82c718fe4c549b3871d0f9649e46b79319040a0cec9738f2917ce4e0c0308515058e49e430f852f134a39e474b8f73165a44f495c8dbb1b22172c65e909f1eba363471a8cd5081232d2794cfcd1b5e44e4398804706d22ab473c8e971c923dcc596913d25723ecc6dd8d910b9632f468b909f1eba40fc6c68e350eaa32d466a4e2d9cba4c5493c8d6f17ce2edc6e68d7518ea38b472e8bb71b9a31d46ba8da526ce2a743e58f2924f239c46b78be727064acc66f843d26323cd465e92b900161e3c73c92f30ce644f46da926f2566337c21e8e4518a231347fc8e411e2a4b246598e251c4d49be113863d24de2cf4773937d16c248e492c8e749c5b32a4102833b1afa3ecc3ce85ab1cf24bcc947c673227932f665e8bed17ce47149598cdf087a3a54772926f044e2cf49be8ff89e6b34940d38dfaa5e749e48f78d492266414a5f3c84117ce38d45aa92f324f23cd4714928f0dc238b45b58b8524ca497c65993671cba3c5454e8eb71ff2089c31e8f2d1b7e4a4491a8ca91c1234941c482a1119a37ec7798dc907aa32548474f2d97ce38d47168b6b24ca497c9b384c51cba4bcc25f933726322d945b18b6123de4a3c370927911aa35bc9598da51e5a49e49798d6f24be4d9c16d84bf24ca4cdc37088d5256635245f58f5b24c635147de926524be4d9c25f9337256631446268db5259238946554fbda66a1e7c73c8e171bca239c1998013197e3fac4668c351862463c7f8900d058e36145af4f2d9952081499a879f1bca376c82680131e5a3fac7b89263186a4d147de4e2da6322f9c71a8b6516c24a3c93c92f311aa12fc9598e2d26322f9c71a8bed197a2d945b191ef251e1b848e2927925e6235425f8d6f250232f45f691c52566337c21e8e451b7e38ec9468ee51d26089c9b38e5d1c8228ac1eb8eb7252232a424186c926564c446e18fa719865052940d2812602468c0ca800b0f1e2c246ee8e9727c239e467190c3218230d466493bf12be08148ba901916be4d0c9e193991f814a0693c92f323de18946d284bf2566337c21e8e45251a3b94749822726ce39747fc8e41098a28ac75b8e8f250249e466f843d1b5a1b242e68ca91ec208149735281a50249e49798d6f23de36945db885d1b9a3e9c4fc8ca9040a4cd43cf8ddb209a4cfc9a352819b92330c9958fbb19523d84102814125cd38b6932925f251a4cdc9b38e5d257238ec16d800b1cf24efc102917519523d6c9315019a636406460e86fd1f623db28bad2792602002c73c8cc912be2c24861878f17d6468c8c78e97032a30e46b78d4918a235149e18d5f183a0d8c6c2917520322d7a5f3cbeb17ce4b84716928104fa4c62940d37724664a048014e2da5c24c6413e927925e612fc77e88d517d62f9c919930100161e3c73c90511c5a4d8a98dcc5119364c6c80452f3a5e638d442092e1204248cc93c84bf1dfa4904980800b1cf238347498e5d1ad238e495880df250e065498e92d924a632a46da86c924cd4c7642092f31c6a4b84810923323de4a1c0ca86e124f212fc77e92412602002c73c8625263a38347168e931d1a18f41138ff91e2a39745848e49217a1e3c82692b309063a5c6ee83c71ad230e471c92b107ae037c6a48cdf087a2f8466a8e691d26397475b8f0526222dd2734cca9040a44f406a895f0ce630dc63a913b212639a4718910b22a209b48048f991936288c7da8d81258d38c64ba86fd2031499e9598c51189a3da49334e2d9d26397475b92791ad2) (q (ReplayFast.packedGroup 6 0x392c31e8e8d1d3e2f5c71c8e871c6a444c7a5827d08c64404881849510822de4886527599264fe4880927324ea342c684904116fa40b2649ccb1092a440a9fcd27902b232c477a8f251e9e10f47228e4b0c7a3a349fc9279238e05646588ef51e4a3d3c21e8e451c9618f47468f4b170231cc7138cff2206411478d805f02a63694420910d16763c744478f86a7f34fe48815373a6e644429fcd27905f22f5c71a85e5150a3fc419986031322385c7248eef0676332c8f9911124a2380c729504597ae38d48898b799ba2416c94591111932394c73c923a9d3f2e140ac8f25134e3a9471c8f1b116a15f485981531a5a4f7c77192351a4a34c474f919516c22d948378b7920894636a3593cc97af35cc6b8901b9996394c8884b77a38e05646588f25134e3a947a58a4316ee34dc8fa8e2696ef056479289a71d4a33bc6918f1b116a054c4d38d2d1d0a4bc48ca8bc720de2ddc816531f99fa33c48374e5da38e397498f815919623c948599037214e3d2c80d91011e3622d45eb8efb134e3a945d88d3702b232c47928f4f087a39148598a971c821bbc8c681c925452f5e8e3931f02b232c4231910d1e96406c4209100a03734845c48e3904fa49d298fd1c702b232c46908b891e9638e498f92791ba2056465890b3206e440c77a8f251e9e10f47228e4b0c7a3a3471a91131cba2b446908b891c7243e44d58f1b116a15f45a78e6324a216ac80d8bc119b23acc521905b28164f7c77191551a660c7c5eb8fbea03749e40ac8cb11dea39745688dd11e4a3d3c21e8e451c9618f47468e35169e398c9288c0f181a34f48599037222638e487c89a71d0e3a9428a8bb11a6e406c5b28a432082416c64c93dea037056465891031a422e2471c8f1b116a45748a98dbf27be365c54285e520354c7e880827d24e9502e1438d7d1ae60ceca3e51f59962312c881546b981e3034a354e5da38e49e40ac8cb11dea3c6c02f8f251c7239747a78f4b087a39148fa9101152e3904a24940aa49f3d2c9279102a817391473a87c7117a2104747940b221147d66908b8904fa49d25c9cc7f1d0e38e2a05d379221939760a98cf5167e39748345059979e3a9272ed0b30f2640da5a6c08d25052ee65dc932b19623d3a5ddd13524ef2ee45dd9276a36b12cc56f90c8a43b2e2c18f8d2922b13a8e751921d195246d47a74da7905e33dc74c4eaba38e312c7138eab19a63d2a8cec4b316be31d40c28ff0a7933cec70450df95be0c7486f53ef9a164fba74ecb391d3946b63f391aca3972ee48e552d5852a4b52875c8f3124643aa6f8c2791be148465c78b3d24214ef659c93bca53734cc0e4929aa6472cec9915393970a4e4a85bcb4319de42da99acd6f26693cfe79f93c8a32f34048cb517d9a0245f25a5cb4b233946565a591949817302c93c8da6a31f30248c74da1980236825cccb991699440e7518e5d22053d2e72e864ea217442c7a54fc596723f125decb8717794c265c29308a57f2e0c95f4ead87123ab2673cd7f19cd304660890589e8b3d14a0550e799e2439a97bcd6525ed339627a8ce49ef31e4c7bc532399ee4c8a597cb53165d4e2e5c9938aa69319249a45379967a4de2998cb3d26614ee66b293b8a54f2ed4953529988c64a628fecb8923f9474e6b391d2a46b2e1491a5425967250928e0d1c11d114b365a192cca68f1fdc9a352079712481a9e6d3cd23e947ae7a291eaa7f71794777542d8dde50b295ccef51d124b846f38ca926ce2a740ac8cd70c7a4b0c79d8d151ace35b46b98e1f22ae382477280ab1c5248b48a94de7a38e3a249b3815918a6313c6948e251c4e0c7c8b452c3984a308c32886e125c2307c6c48e8926ce2a740ac8cd70c7a3bd49618dbd1bce3cec95c8e291bde38249fd8ee51a42481c9fc931ea5734b8474493670f96373c5f48bdf1fee3b1c9358b3b1b4a3dfa6f3d2e11bcd4b0e8e38ef519523a249b3815918a6313c6f38d2925864562970ccd70c7a3a346e78be917be2e0c5c38e5324d63fdc7634de79d124d9c3e58cd70c7a3a346e78be917be394c7fb8ec724d62cec6d28f7ea3933a248e48e1ea6eb308c64c8bdf219a39e46b99097227a2a5c7885097870608147884c99a4f20be419d8d7300c214546068c0f18fe239c172897f0e62187c3ce93a51f9a44e46a293c71b023f2c5f88fb31e6e30641b18383193239b47e98c5b1af2087484b909d184a308c328538196760304738c7eb2049424e84490931afa45ca97ad2f51f914a2e9458dd0a707301c6048e54a44331249108eaa97cf31243278dcd1cb92f865a78e8d1ca63b22751cea3238f471c93cd27917c22f9c9c18e7127024dd46f38e3524664b8461c8d692572002c3c78e79219a324c33992f3152e05e45f64c9397ce4e0c73893811c6a379c91992b90016433473c92791ad22f849fb8c9297db350489f4e7197ce4e0c7388bed1c6a4b8483c937717da38d49ad8efd17ce4e0c8f78e7125c241e491992b91612430c00590d91ebe3a5c3c7819518724ac406f92791ade4acc6a48beb18a230f46da8205269a31fc63a934325e611a47c78673072e3cc460e832b249645cc96392d51b0a31129a6d279187a08146da8bed1c6a4d6c77e8be7270647bc73892e120f248cc95c8b0921863d5c3c7904d1bb60f1c0ca92b101be44ec5af82c7269a47bc9ad8be72706) (ReplayFast.packedGroup 6 0x302465f8fcb191a41646b5800b1cf232c488182ab2475416683c90591a9631ec82a8c5f21ad41668e38f5f087a39144528e411b5a002c86991071ff232c47a58e391e4a15f471386ef1ab241647af843d1c8a31dc8835059a1ae366c6bb81411dc6399469489a702a643e48c989ab17623f6482c8fa29dbf3b7c7a08f64a1af435c86582370d323682646d2791ad62c246718d5b180a301c7e58c090f1e41340058e7918723d7c21e8e45258e441c6588e4b0c7a3a3477a8c8d258e3d7c21e8e451ab630145848ce31ad6301c65f8fcb114a002c86691071b261c6c7884c8da0f2352482a8c8d089a458419d8f97237e31649474d599ebe10f471c857d1a6634ec77181411ec1356e93c800b0f1e32c477a8c391ebe10f472292c7220e34f45ff8d5b1ab231dc8294d5ba4f2471c6588f4b1ebe10f472292c7220e30e40058ef51a7a2ffc8df8e2722062ff48688e1126de4f347148e4b0c7a3a3471c857d1ab631fc2b781bf1b8a194469b8bb113da319c3b090791c1236ac6d78f3b02a641b46df91da9b57471c93c8cb11ebe10f47228e4b0c7a3bd49b793cd1c5238247a592c7220e30e40058d3d17fe46fc7138dab24f22ec469b8cb11dea002c69e8c0121963d7c21e8e45258e441c3778f3b02a6464c6cd8c77046d36ae0aa8e409ab749e46588f5f087a391496391071872002c77a8d3d17fe46fc8818bfd0f1e4dbc6b58e4b0c7a3a3471c8eb31d0e31f48298d491ab6353483c8dab266e49e48e38cb11ebe10f47228e4b0c7a4f347148e091a364b1c8838f4b1c4e440c5848e4919c63fe471c857d0d7e13746448f61220234ec7218b09217a338c6d69319234e45da98cccbf114a3cec72090b30dde24b421c8da51f35390e7e0947d1c86471c6588f4b1c4e34ec8818e390afa0dac4528fd728fa3b8c90e89611a520c7c98c4e439dc63cec720889912c24c6299bcf411cb536ae5848f570016434414a87611b56334298cc9f921f226ac7ec536fa4f249443c78f6aa4db31ec6c39114a4bf49e46588ef51ebe10f47228e4b0c7a3a3471a911323e6416c8f64c3b9ebe10f472292c7220e30ec0aa8e40a4cb49e46588ef524963d7c21e8e451c9618f47468e351df9459665881ab22054f6615591029da32e145bb920498772d4461d8fd7170a2cec2318c3f1da2419c5668da51f213b4693c8cb11ebe10f47228e4b0c7a30ec7eb84631dea3a3471a8b51170a30fc59d92c7220e444c7638b531e7e17dc7f0935f26b1419e67a8463167638e48338ed127b241ac9ac8bc724e64592797d103267717947595359959a1d3c5c28d2d1e4a45748ad9359267530fe93c834b1e0614b459d8cb11dea3d7c21e8e451c9618f47468e3522263b1c5a993d91fc217dc79f535fa38e32c47a58e3924e622f48804fd7a4f232c477a8f5f087a3914725863d1d1a38d48898ec7221a3bf49bb926b981e49ac65c4c3b9ebe10f472292c70e36441a620ce390afa36d46498ee3188b3f6469992b0a58f49e46588ef5165637fca24946ea49749e46078c0d213947463fb91d09e6338e40498f409f1f2ddc641534d8a924f0a61ec88f21d640ba628ccf504fa4a0a5f5d27916ba3c2471084bf1c8148869599220a49f493c8e352b3a38e334c92752b1a38e32c48fa8f4b1c4d3d7e6588f251e9d47a6475914aa8d7444c82d8ccb28d647a2726d27916aa2f847a78e4d0c79436693c907ea39b47348e351ef9a8630946108c369dfb443494591b11b9f2f7c5f4926b1b9d4d6e7128cd318914dde6068e379c6e4a2a811d2791d024714853527597823acc71c50799ca62f848888c0f181a3744a374e5da4f21e7c1ea90531d762ffc9c1904ea3db303c606946e96ef471c93c81590afa32c471c8b771e3622d479a8ee323da324c5e08eb318ea3d2c4d38f2528ba44046df8d7d021a2e1477a8f4f087a3914725863d1d1a38d48898e5d214641e493c91c702b215f46588e3916ee3c6c45a8f351dc647b46498f4b134e3c94a2e91011b7e2f047598d7d1dea3d3c21e8e451c9618f47468e35222639745218b6308c62f5c85d927520b62104886507999b2396468a8d0920f22cec8148daf268a460430185ab1fe23ed47d98c690676437482d91f3223a51ac6cd9022a0f349e40ac8c9319623c947a7843d1c8a392c31e8e8d1c6a3bd485d8c0f181a4fe419d8fb324ea1e7459f8ad11a794fe671a911320b6210488651ed82b215f471c8b771e3622d479a8ee3021a2e146fd923522b634546918c9324f2471c0ac8cb11c722ddc5e08eb31e9609f4880828708c62d8c5a88d7d1dea3c947a7843d1c8a392c31e8e8d1c6a444c72e90bb181e303493a905b245a44348f68e291ca632e47048e1b1c0613d40cf879f1cf2375c3ce8c351f661b7c72d5275a4f23034607815919623bd47928f4f087a3914725863d1d1a38d48898ec702a60cec7d9879d000e34f471f8ad10a923c8ca348fcb270a39046a28ff91d3f3b447b050bb97c24a2c8f9910d067642ec99a4b7782b23c9472e8e39134e34b47438ea516ee2e1474f9275238e05646498cb11e962d9406093f922012fb67468e291ca6382499a81171cf24bce3ce8eee96f344446e8910ca4eb471c74f8b8516ee05646588f25134e3a9471c8e871cba3d2c78d90f91a5a49d493c91c702b232c477a8e5d16ee3c947a7843d1c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c21e8e45196238e42be8db526be38a46f78e81220e390463b8eb11dc647dc70b833323a23fc42599102a6bf471c7af843d1c8a32c47a58ef522224d7c8838e41238630ec5688b3f1ba22e1471c927304fa4d6438d93e72219470e45e9100a6bf49e48e38c3b15a2476c6588ef519ea2cfc8888db51cc23d7c21e8e451c9618f47468e3522263b1c7a58e3926be470c93c8e8123b632c477a91111cc22e1461d8ad1241a118c9d993071d0a348c70f92271995470e9c291c304f239e447386250e363be47478841220249cc13e84f924aa332c2a48d6f28424d5419b9426a6bf49e46588ef5222237445c28f5f087a3914884935f187611f48e18279180637940098feaa6bf44349af920ca3a3474471c4eb191324ac292aca4524aa4752730d2791cc23ac4a238f7b1ebe10f472291071c82416461d8ad1167e2e145908463187e419c5668da51f21416638d910ca88f3a04a2394189d6349e45c28cb11ebe10f47228e4b0c7a3a3477a8eb11ba244446418e529d6349e47308eb1170a30ec5688b2119623d7c21e8e451c9618f47468ef520b23a047208c831ca633748888b3f244a34546918d19199638248d6910d08c630fc8338acd1fc227d49af915aa44b30ec5688cb11dea44449129307221a300c61d8ce5238e2e1461d8ad1164232c47a58e3920e249e461d8ad119ea2cfc23e8f5f087a3914725863d18061f9c7f5879700263aec6718f1726be382491a834b25ee33b2838d10d08c630fc8ae927327be0cec8805225999648b491288b521d241c45e55059970a2ddca0c8d2122b14fce93c8f5f087a3914725863d1d1a38a47298def22ca39047404f7ba4f232c47af843d1c8a392c31e8e8d1dea3744a2491111c82459472951ad87260e242a48c030fce46b491f4c4598063392912cb8526be4572983cc3b15a22cfc5c28b2108c630fc8339153159a4c1a97bc79325613c5e1c48f171a9e4bda641cb77190546b68d687971a9e4892758d279170a2ddc7af843d1c8a441c7409419190734848ac4e619cc2320a775c287268951a62a49468990749e45bb8f5f087a39146418cdd1bde3a040aa9106a6b330ec5688b3f26b1398693c8f5f087a3914a238cdd1bde3a040aa9106a6b31eec8529358a88f30ec5688cf5167e34845c28b771a5a33f48ab92b1042e2e845d29446a3b749e46588f5f087a3914725863d1dea4e9c9e691071c5241fc5c291db24f2398461d8bdb17ba32c48008e79279a38a45688f5f087a3914725863d1d1a38d477a866f23863b5c7078cc11dfa38242a891f316723bac75851db97c2476c8b281551c81459637792b09cc349e45c28c3b17b62f7465890011cf23d7c21e8e451dea4e9c725863d1d1a38d45688e390afa36d473088b521d2476c5f0866f211a45946608ee31c8247cc2358cf11486484a730d279170a2ddc7af843d1c8a32c477a93a7220e4d7c725863d1cc249e461d8cb11ebe10f47228e4b0c7a4f347148ef5274e441c5ed8bdd20024d7c91a8e09072639e47468e351ac633046f491f31dfa19249784e6197c2348473051db96ee34848ac4c3ba4f23d7c21e8e4519623bd461d91db24f2471c6228cb11e963dec880857d1c724fcc6e290591dbe497c77a8f5f087a3914725863d1d1a36ac6228cb127b136ae83c8d271f2e43e44d58c931dc634c46d551dba0fe4494714928fa3da4f32622d279196238e49f98eb31ebe10f472292c7220e392c31e8e8d1dea311483c8d691b4131168e38cb11e963dec880857d1c724fcc6e28eb320b23b7c92f8f5f087a391496391071a4e3e5c87c89ab23ea389c69b8da11ada3b8c6d5cae701223f627bdcf5f087a391496388bd220d4fce93c91c720b23b7c92f8f5f087a3914963910719623bd4725863d1d1a3d2c5c993f320f2349c7bd8f9721f226ac6d59279238e32c477a8f5f087a3914725863d1d1a3b7c92f905927e641e47cb90f91356349c5c98f4b1c7215f46b68ee3188a49e47af843d1c8a4b1c8838edf19623bd4725863d1d1a4fcc83c83511ef53116880809113f231126d5cdab251e0d448804dab9ebe10f472292c7220e32346878e38a51f38e42be92b1237e324c77151bf812227e46998fd89f2f349c5c19158a41f349c90791589c0b352c7024f7ba4f2497c7af843d1c8a32c477a8e4b0c7a3a3471a8b5122263b1c5a98fd728063dec79f53f3a58e32c48818f5f087a391488382ab27e541667af843d1c8a4b1c8838e3920b249e46da8cb11ebe10f47228e4b0c7a3a3477a90cb20f235a46d050599d66471c93c8f5f087a391496391071962392c31e8e8d1e963bd48fa8e2720b241e437781551c81458691d91029b4331dc7988ecaa19736d471c857d18ee3cc47658d6d1dc63d0618f92b0a0b336d47af843d1c8a4b1c88393f39ad231f47988c8d27e64532646ce5f00154fce43483f127e63fc2788ce390d96194c7594b2798f635fc593508d996228048814e5f9e6231dc6588e111fe212cc8814ecb858e48f47658ff09c0b1e3c7028d5b980a302482a4deda47637b47f850119c2e404276fce391dbe49e46588ef526de35ac7af843d1c8a002c58483c71cf243346718d5b17f6397c8468c05180e32fc7e588a51e22440c155923a9ab749e45848ce300161e3c6588ef51ad630e47af843d1c8a4b1c8838e4b0c7a3a346ad8c05180e) (q (ReplayFast.packedGroup 6 0x471c7af843d1c8a441c7fc91db1ed62c24671800b078e30ec7678db1032a11f46588f4b1c724d647438bd11cbe4404a34835116f604cc720910d1c3a3a3c1369387061622746f952df9ebe10f472291071ff2476c7b58b0919c63b3c6d8854925be30ec5688cb11dea33d459f91111ba2476c7b58b0919c63b3c6d88f5f087a14d40b78eb9221a3b147b087eb1b5a0cdc7b793caa5bf390496f8c3b15a232c477a8b3f222237448ed8ecf1b620e6489687e71b4623cc88652df9c3a0cac96f94211b4636b42e694291f9550868ed8f6b1612338c61d8f5f284244b661d8ad119623bd459f91111ba2476c7678db11ebe10f4a07934d221a35145c387eb1ec20cdc8c84da399623bd48888dd118761f9c8868b870fd63e448588fae9be737cc6d14e5fa3b638e42be89f91dc6324c72f5359a38e476c6588f4b1c7215f463f85151b8a440457393591dc54fb693c8cb11ebe10f47228e4b0c7a3bd45f092791ebe10f472293ed1d02441c8ed8c3b19623bd4725863d1d1a38d46b4866f225a39e46f48cc123e649e465891db1b323d7c21e8e451c9618f47468e351dea4a2c7bb512da3b63cc4005930123b54d666498da0a7db37bc71493cca1d3463c82a520da2ca320a9afc67d22053986658881d22054c1e4b08fa09a0b49e47af843d1c8a392c31e8e8d1ca64fcc641525798762b4459c8b830f762b34a1590a320d2341492b51dba4f2471c61d8ad119fa32c477a8f5f087a39147258f4b1c7215f48ed847d260e49e47308b8519623bd47af843d1c8a392c31e8e8d1c6a444c763935f02aa441c90684bf27094c1e710907f1dca44947fc9107172a33d49838e1f07120e4c20e90e9221a4fb46b2935918762b4420e839319ea2cfc23e91f5238e2e1c61d8ad119623d2c713912d0f2641a40a98acd243e33748b2916b102a3dfc47988bd22014d66720935902de33748fa91031c4e0c749cd8fff27b627848718d011fba4bd44438d591dc6487469490f920694fb68e393071962387c874910d187610741c48ad116ba3bd47148cf5167e3d7c21e8e45220e3fe423e8b1d1e9638e42be9451289e2cbc66e93591c8250349f691c3238e358c61d8ad119ea2cfc7af843d19623d2c3cf83d51d764ebc6a88ea51b3601ec83490f51ec22b348169387066e3a3c3e391009d4b31ec1d19118a3870e8c76b53ed9c4e1e4c83487d327da34ac8e1521f9396487a9accd6318760e4c658855127ee0f549cd9102a1d330ec7af843d1c8a441c6588ef5235a514487491c718762b446588cf5167e3d2c8fa8e270f2641a40a993591876300c6b18df0a6b333748b28f96a1d314d472051ad9aca46b2983cc3b15a233d459f8f5f087a391488381551c824c1c8748c3b0a923d7c21e8e451c82441c7fc847d0cde272c66083d521164ecc88691f5225943a666e94750f264ac2983d1c718762b446588ef51c5233d459f8f4b28a247d4713879320d251d440b8cdd24aa1c6c886512da38e30ec5688f5f087a32c47a591031c4e02b43c98e8f20d22b349c353b398064e4292acd1d18762b446588ef519ea38e42be944f1f5a11ac8e1d1c31dc54e3e61d8ad1011a4e3a837c5511c1d4f9e93c8f5f087a3914725863d19623bd46918d1926e74dcc6654bf998fa1acc5fc535fa38e32c47a58e3924e62a5c8804e61a4f2476c7308d2d18762b4467e8f5f087a391471c857d26be4f9c77193df1a4a41bc92a93b31bca44b48ed8e6126be4f9c8378e39260e4d7c2be8e3927ce3b8c9ef8d251a5a30ec5688cfd1e6a053429688b521e633d47d88d3325614c1e7438061260d44b6883912d1d0237bc7148cf521d22e4c79a814d0a5a22d48798fb11a664ac2874c57d1c723b8c69293df170a30ec75990e9193e48b48ae53b3a3b639849af93e720de38e49ef93b31c724f9c9ef935f23b639849838c3b1a922e1471c80610b024d647598d75201637947018cb10556440a837c57d1c723b8c69293df1a5a30ec5688cfd1ac635bc837814d0a5a22d487490f3172633d47d88d33256141be93c857d1c723b8c69293df170a3d7c21e8e451c9618f491a915d1c1238a491650e98afa38e47718dc51a6234949ef8d2d18762b4467e814d069614b445a90e921e243cc9588cf51fb23efc5d88f8920de1b9c8de879303ca465435e8b6501823fbc7f24fb1a0de3efc53c9194a60f398471c92551cf20ef44738e1707aa30ec337847d260e272c2a48f6d2446422c8478d5d1a8a22447d885150062043c7598c7d23054c1e7198ebb0afa32c471c8ee31a4a4f7c7308c3b0cde2e14696847d15a233f479292b1220634cc983814d069614b445a90f3167e33d47df906f232a29e47438ea5037e2ec43288b7116fd4c1e93c857d1c723b8c69293df170a30ec7af843d1c8a392c31e92351e6a4574743922d1c52382420e9306a4ab30ec6588e030556440a983ca5d1fb94ece93c8b85187632c477a8f5f087a3914725863d1d1a38d48898ec7220e48346f89384a7cf476c8e18e609c6338c477790951f6a14546ae8d81197e3fb29acd279186a30ec6588ef51ebe10f47228e4b0c7a3a3471a91131d8e38e40308eb31be231f4883920d2709470e61d908d1ae2380c1ea8e330cde11f471c91c3185631d46f58eb2a387474461d908d1ae2380c70b833319623fc42599102a6bf49e48ed8e611876) (ReplayFast.packedGroup 6 0x8a424d931f20621af418c8f7ca72f476c0ca8c3b2616220c5688cb11ebe10f472287e70a923daca07934d1d8a4f841e38ef91a8a36b45a28f61066e4e5c884939b22054c2e93c8ed523b630ec6588e390afa4c2c97d8549243234a468d8ee3219649e48ed857d1c723b5490c8d291dc6346c98592fb187615240ca8d6b1ebe10f47228e4b0c7a4b7c714940d1c11432e7408e1f07264b544439102a43349e498591db25f63dac7af843d1c8a32c477a8c3b2432512488390cb00162e4c72f8dd122220f1c2a4847d26b243e44d58f5f087a391488391db1c7215f46468e611926310472086c91dc54d6676a8b831b2630ec658915927e6440ca15c16f2735486676a8b8318762b448868b3928564862865d2790afa32c471c8dc51d664c2c8ed92fb18763b3c6d88d6b1daa2e0c7af843d1c8a3bd4a2491070182432c9ac91591e3621fc6d08e61192636947208ee30d923e9a97dd27919623d7c21e8e451c9618f47468e351dea4a2c9858ed518762b4488692fb1c523c748e38c3b15a22ce476a8cb11e96458c68492569e3b486493c91db1daa30ec7af843d1c8a392c31e8e390afa34a468d8ee31c163824395940ca5f7471c61d8ad116723b546588ef51e963b243f592fb22c6342492b521996722e0c67e8b9519ea1fac7f08f912432223c8348f1d20d5495e8fa92571c4d4c2e93c8ed51ebe10f46588ef5276e49e476a8b8318762b4467e8cb11dea3d7c21e8e451c9618f47468e3522264c2c93c8c3b15a233c48ed819516ba3b546588ef51ebe10f47228e4b0c7a3a3471a91131d8e38e42be8b3f280602349c290e7220e40b46d780c11b8a31f478891c718762b4476a8cf1170632c47a58091241e47d49044f119dc635b4788934525dd4c2e665905b172a2cfc67a9111221a38a43f5930b02a63c6c835906900be3f847c8888f1e3b43ac78e530ba4f2476c0ca8ed518763d7c21e8e451c9618f471c857d1e76382420e940d1dc64874958540d98760e4c8ed8d6119623c448a68b091eae3f7444391029dab49e48e391db18762b446588f5f087a3914725863d1d1a3d2c71c8ef50afa3b5468a8d6b1ad235b47298ee3222237446658cf5281a4434a27930b24f250347af843d1c8a476c76a8d6919ba37bc74091071ff235ac9f681952556452c3c78bd1078d4c2e880809126163eb2955d2ab1c71503693c91db1daa3d7c21e8e451ad233746f78e810e36441a76ad1c719623d2c76a9101281a023493c91c7281a32c47a58ed5220237cc9f691db18763bd47af843d1c8a392c31e8e8d1c6a444c665905b0fd64444a38910ca81b471c93c940d001639e46588f4b1daa44046f993ed23b630ec5688b211dea3d7c21e8e451c9618f47468e35222638e42be90872342380c72b941b211a3b8c784927918762b446588ef51ebe10f47228e4b0c7a3a3471a91131d8e33c40488d2b1f5a19dc59f930b19da4e14720879325613c26a288e1b1d022cfc67a8b871c8223cc7c88acd20d21e4c9585087a38e49e4a0683c7210e2c247248f57001637743c78f0919623d2c76a91011be6476c9f681951ebe10f47228e4b0c7a3a3477a8e5319ba44446e88ccb286e451493c8c3b17e62fc46588def1d023fe45688cf523b63d7c21e8e390afa4c2c87692791ebe10f47228e4b0c7a32c471c857d1a5634747718e091fba221c88150ed9f5a36b404881011dc63d847888d8128fa440a8a2c71b221950de8e38cb118762b4467a8b3f1dee3d2c880923f221a4c2ca1b8adf220550de8e39279170e32c46f78e811ff23d2c88091db032a30ec23e8f5f087a3914725863d1c7215f4a1b8d2b1a3a3b8c7048f11083a4b54804830d022e36c470e8eb3228a2b8c63e90ed268a39046d79190a86f3fe421e8e451f5a50dc7f78a451c3a363472088971ffd4c2e5c38cf5167e2e5467e89fb0cee205c7818ced20d63e447f090eb111e42aaa06d1db27da06546e54f09a38e49e46588f4b1daa44046f991db27da06545ae8f5f087a391477a91071d0237bca2894191c523c24a068e7900163cc48a6540d98762b447af843d1c8a023467891db1c7215f47018e57211a44247718a45281a4c2a76ad2791be6476c9f68195187611f45ae8ad11ebe10f47228cb11dea3b54005878f16120f1c73c90c316f63d148ed93ed032a3b5400590d31cf23a5c1e3878f1be630ec23e8f5f087a39146588e391ff2441c1a88bd10cde380c8a08e5717e24d0428a8eb318fa13742b091831b0636148818d7718c2435c6148e229e8b3a04a248def28a250647a28e290cde380c8a08f09211a2fc4a2793410a2a37dc96a8e1f279632c477a91db16ba3c24a278c3b15a233c47af94391c3a3f1473a867724a94f2e884940d24a92f4693c8f5f1876476c9f6819508fa2dec70e8ad1196210f47228e4b0c7a3a3477a8e5319ba44446e88ccb167e33d4886944f2872423c20e8e091a3a50dc33b8f03177950e661d8ad123b638e42be85151d6631f426e8561268a3f147718677287137ce93c91c723b64fb40ca8c3b08fa2b446588f5f087a3914725863d1d1a3d2c71c8ef51d863b3c7b58e5319ba2c241e391111bde338c6e88b3f1d02441c96f91010a2a3a1c7fc8db1087a3914a34835116f604cc720910d1c3a3a3c1369387061622740a38df2a5bf32c477a91111ba230ec5688b3f25be))) (q (ReplayFast.packedGroup 6 0xa1c6be8cb11ebe10f47228e4b0c7a3a3471a8ef5192642ec6078c0d27f20cec7d9879d000e34f471f8e7b1e46394c5bc52a7970a38e49cb857d22ba456c953810d172637128cbd3971e4a29f49a8c27d26a1505e3cb80131d76338c78b50f99ae248ea7bccd6d2479508e8258ddb28453e269cb85a50afa38e45d58b931b8a34c45da8eb11f124ac25d5d27518ea2eac9584f279dca51425d5d2751d624e5c6588f5f087a3914725863d1d1a3d2c71c8ef517662eac5688f2716823de46d686c908d613a400f9101265e43e46588f4b0d92440400f84e908d636b47af843d1c8a392c31e8e8d1dea505c8cb8b8727f143e687c8e5328ca44445c38dd1108244325d5d397039234cc7588bb3232614b479a87c91962440c93a8f5f087a3914725863d1d1a38d47a58ef521662eac9cb92b103923ac45d992751682442c78f8d0297573fbc5e794651b5a1b2423584e9003e2e0c880946b232e41e27f7cf3119623d7c21e8e451c9618f47468e351dea34546948d2b1a3e41e4a3582ab256e38a4704857b168f44f49a5ce17066641d2885d2c71ff23d7c21e84e92696442a87cccb11ebe10f47228e4b0c7a3a3477a8d291a3e394c66e91111bde38246658e8121f23fe2885ccb11e961b2488084e91ebe10f49638ff91ec2254c00f846b1b5a3ac47228e4b0c7a3a3471a8e391dea4cbc8c1924b23e64f348cb8e2920f237bc5c18d291906442c7724f2797263ac479393971d621f249f792b09e4f3c9c5e78d3325613c9e9cb8ad10b4a2d0475892b117663c7a83ac2ab09663fc29f7cbb327dd340e69993ef0f922f3aa3dcd6918ea0e8c7018e791c2e002c199914d1e7b21a47f850b39ebe10f47228cb11dea41fc89290b2979f3f645e78fa2a8cb505c6588e391e961b24880932f003e13a42358dad18ea2e4c8858d0528ca4e5c7af843d1c8a392c6588ef51e7a44446e8918d28f64e5c79a852d27de4ac2a3dd07f1dca337470f8fe9141a51ec1838a79134e340c83a8f26a82f32c471c8f4b0d924404997801f09d211ac6d68c7517263bd47af843d1c8a392c31e8e8d1c6a444c8cb8ccb20b651447408ff91ec238744a991670f1e1f046588ef5222238a471c8f4b0d9244049978dad272e3d7c21e8e4526023f3483f85fd10823cd4a0b910d06963c0c5a351979a9232c471c932f18ea3bd46b791971ff24b1c73d93a6a32f35d47af843d1ec238746c2895322ce35148c19185031e357c604919700823f2aa32cf5f21f23fe47408e211906506287ccd65087a3d8470e91671a8a01040c78fca9e7b3d7c21e8e451c9618f47468e291ca641fc7048b771fd134166cf8cb11ebe10f47228e4b1dea332ca2891111a0a3b92885ccb11c723d2c3649101265e007c274846b1b5a31d45c98f5f087a3914725863d1d1a3bd48858d6b20be3cf4665872f222243e47f48e52a2174e5c6588f5f087a3bd4799878f1612338c8b38f6122163fe47409023258e5064a288b410b4a2aa47e5915919f651928b3cd8512a6396a79ed39719623d7c21e8e451c9618f47468e351dea35ac82f8ccb28d629e48888e5328f628346818f3ca0bf3d7c21e8e451c9618f46588ef51ad635849b953ef9a6607248c94fe59cf246a276dcb951db64e5c38092b11a66464c7ec8fb1161633bc7f250a39a660f8c8c94edb99fe4ac2857d39714fa3e52a01cf5f087a39146b68d71187741fc66e4ee18f3a39e46588ee122054d7e658935ea56f32c477a8f6500161e3c73c8e0319493dde93c8f76a74f49e49d353e3a4f24f8a8e3d2b7238d449693c9124a0ff49e483f5417a4f2505a9dbd279276d3fee93c8ffaa89349e4a2450c7a4f2431aa2cd27928b13b0e93c8ec29dab49e49d35385a4f24e12928d27924a1492693c92489d7f3afc8e3509da4f242727a4d2791e91440688091c6a39f473c8e34e4ba4f2392a807d279201d3b7693c8edca0af49e482b50dda4f2437262ad27918a93ff693c8ffc9c4f389c8e34d3da4f234f27a9d2791ea5413e93c904ea34b49e45cd8b97234a3d22740d2791d01388693c8e20a5574e5c7af843d0e0a0504666507ba38e4e5c6588f4b1b360f8c7e8907b1c4d42ce71491ed2799439e7cb925ea72f471c6588f4b272e440487388bd2165476e63e8e5aa1cf471c93c90e723b632c47a5939722024aac76a8c3b17ba2f6c7af843d1dea4edc7b290510f1d42ce8e3927918762b448738cb11dea3d7c21e8e45220e51248868b391d023b5477c8f4b272e44045c191db21664424a0190af28a24e1c76d8ece9a0306548a550b3a38e49e46588e8121ce3bd461d8ad1289244348ed8f4b272e44049558ed5032a452ca018b0928a2338ca3450e7a38e32c47a5939710824402985cecf12de3b129cbd27919623bd49cb93a71ebe10f4722930b0e36441a9c7c71b220d4e5e93c930b1ebe10f472293971d021c6c8835397a72e2d7476a8c3b15a232c477a8f2528a233c45ca8b3f271e0234873902d066e030481d90b31c3e10748ed8cb118762b4476a8ef5272e51445ae8b95167e4e3c04690e719e240b419b8f25018240ec8598e1f26662c247ab83931ac2349c0ca8b8319fa4b5472a8d01214632c471c857d01223b8c4439102a1473eb44fd881721464fbc85650b39a4e33c45c18cfd1e7651d4183815321f242cc82f867722ce3fbc7d68bab1752) (q (ReplayFast.packedGroup 6 0x10f47228cb11dea492c2a494691f9639046a28e9ea2174a9c6588f4b22023b6c8168b7716a23bd47af843d1c8a392c31e8e8d1c6a444c7638b5320463cfc5b38ff92216324c816939716863d7c21e8e390afa290c67792cd20d63d843488d811b8a3ecc63a920ca217442c6908ed0a41b459c2d54edb99623d7c21e8e451c9618f47468e351dea4e5c19d87af1db61ebc28f939716863d7c21e8cf5199a41a276dd02328d63fe452192cd1ec143c683190651ebe10f471c93970afa36046be8f611b8a472e0078cf923952d9e5a98b5119623bd47af843d1c8a392c31e8e8d1c6a444c7638f3f15a235cc6b8946b27fa41e28ded397237a2ecc95851bda0da15f46588e391dc63d2c88092a7272e46f493a8bab16ce2eac45a90f321e2053469292a725620c7c6998edb1f7d2d9e5b38d831c4e48345a18cf507c641a2906cad124192d9e5b3927517564e5c5a190a5254e418481484dd12a646528dece39272e3c945c990730d2246f27becd25170a2ddc958831f22b146567af843d1c8a32c477a93971b4a2a5c2338e41199a408a814cc751c724cbc8c18e5b1c7e180c8148fb198ea32c471c932f22060aac2598ff0a0534e5c5a18cb11ebe10f47228e4b0c7a3a3477a907917c2394c66e8ad11bde33d474090291c8251a49164b6796ce34cc9584b679c724cbc93a8c751b5e2eac9068ad119fa2d9c08688b521e60d2c85a814d1a4a4a9c6968d131f6246546da8a791f4236b47be8ad1272e2d0c6588f4b1b06389c1f18cec9efb396c3e086031fe236dc7be8db11f9944de4209136a41b3d7c21e8e45258e2a5c720506d8afa38e47718d25254e2e149cb8f251e6a45748398bb51a622d94836502d9c720be41438eb2a67732c499d9102a6e73d7c21e8e451c9618f46588ef51ae6359c9b952a78a5a32c4953902d1d0a440c2318a43196238e49ef8f4b24e644045bb8f3b241940b66588e39254e4f7c6498f4b24e644045c28f5f087a3914725863d1d1a3bd48168e39254e4f7c65692731b7a195c2968b8516ee4e5c69090ab196238e47a592732202118c9c250ab99b2454c7858bb50d22455c5b7939716862d445c28d2d19623bd47af843d1c8a392c31e8e8d1c6a444c7638b5303722a8479f90ab19ea40a2816d02d1486118c5eb90bb1d664114881502d996238e49ef8f4b24e644046df902d2206324c6918d1519623d7c21e8e451c9618f47468e351dea4f9c6588f5f087a3914725863d1d1a3bd419d933b0f3a001c73c90991c7e48ec5f0907919ba15247048fcb110e01bc6a78fdea7cf4f9c92f91f319961074443806f2222394c89e83d51cf23aec3ce8fdf1aa23ed2816ccb11c724f7c6568c931e9649cc8808dbd1b7e4e5c5a18657102e14b46968f5f087a3914725863d1d1a3bd466c8f0b176a1a445e1902d15a2408c83c8ff91ae2409c6778cf724be3d8419d8d811f661e7473c9160a04f32c49cb8b43205a324c7a59027205640a48ca90fd215a33fc7138d7f18e63a1c6588f5f087a3914725863d1d1a38d477a8dad06763ba4a354e879d06369445e8d9b08cd48366498cb11ebe10f47228e4b0c7a3a3471c8ef517ae42ec7599045a08a2104886533b867638e4a05933b1ddd442e6588f5f087a3914725863d1d1a38d471c8ef515a251ac83c9103221632c477a8f5f087a3914725863d1d1a38d4a35833b15a241e464985e51dde48343ce510b9d6631d4a05879d1c2241d2906ce7921f140b667e8cf5204e40b48ca8d12a70b32c477a8f5f087a3914725863d1d1a38d48898ec7152e21049c2920d1c814a9e5a8852d170a34b46588f5f087a3914725863d1d1a38d47a58e391dea4e5c2be9235232e44049538a4308c62d945b0910b22aa37ec6cb8b931d0e371478f910b16c22d945a88b851a5a38e49cb857d28fe3b8c698934f233642e467f92b09e3f4f3477e91f31e3e2d449cb8d31269e466c85c8cff25613c7e77182f906763c7c7af843d1c8a392c31e8d93211a2fb278fcbe116de3c7c69b92b09e3f4d3c8cd90b8a8ff14545b08b6508c6290c7af843d1c8a392c31e947f1c5237bc7048e811e3e359c8468ff9022e0be49cb8bb519623d7c21e8e451c9618f47468e351dea2de47da8eef1a2e360419d851f1c0e3d84a358e41039a28bca32547f99623bd4888922d1ba20cec88691ed0a9251fa78fc2f90a2a118c5218d9919623bd47af843d1c8a392c31e8e8d1c6a444c08b8f1f1c52394c6f78e811a0a3d7c21e8e4519623bd419d88cd1fc63f5c9068e4126be51a49fc8eee9a0b341482d8e4101b6443278fccb11dea44449168dd106762334886947f23d93f8ea3f9251031e3f8c1a68f6c9fc71cec7f1547f89ea51fc791510b96c22d942318a43169e3d7c21e8e451c9618f46588e391dea4e5c2be8d0b1a2a34946908ee3221615f471c8d251dc6348468a8463148642ea885ceb31b8a2ed470381cd145e442c8888ec9245a374428a833b221a47b427a8f23193e15244f08cdd211e2b3c704510b85f232c47af843d1c8a392c31e8e8d1c6a3bd47148e531bde38248468e81022e442c3ce8e7916f23bf499a91f2a2173fe46588f5f087a3914725863d1d1a38d477a93971f6a3bbc6c0833b0a3e3d84a3594651c812de65678c0d181e1e740038d3d2132067c5bc54658796472a5bcc41d1fb94fe671f8006a177) (ReplayFast.packedGroup 6 0x440c5bb87c920be3d046da8c751e963cc42598ff10c06459c8808e4d1ad232c47988c751bda440a726ccb1172627e47988c75220612cc7f883331d2e26447a58e271a663d7c21e8e451c9618f47468ef520f2394c726831d222206547b591b5229a332c6dd8d15216142be859907f19ba1544857541f9ebe10f482f8f4129023fe47b08cb11e96440c5bb8acd1c8a392c31e8e8d1dea507c7988b77102e417c6da8c7518fe35a479e8c6d1ad2380c3cf8e1706664672636d25f1a560bdc9a5913d227e31b43998ff1066633cc93286c31f59507e83c8e5315a244446e884bf221a507c6658d6b1e4a2a5c880511ba16641fc8928cdd0aa223dc707934b265e42d4880541f99f234ac17b88170d863eb29a5cc75269552068cb8e811c4252045a350af91ee383a858c0911f412dde82f8f4119622e4c5d591971ebe10f47228f4b1dea4e5c8328b77220227e48588b471ff239048578cb122063cc4858905f1b6a31d471c84b31fe20ccc74b8d0ea15f42cc83f912515a238a466e92e3222251642a88f6111ce12fc88690af1b5a1d9c0488e1d283e332a6f6c4b31bd942c66588b931e962ddc88089f920ca417c7a08bab1ebe10f47228e4b0c7a3a3477a93971a2a42c46b48d6b1ac2337483c8e531c1237bc568911114f23a049718ccb1ff239047b080912236389c6998fa121e642da858ccb117263d2c5bb910113f2417c7a08bab232e3d7c21e8e451dea41fc8928e211c52337472091111ade332c04890af097e4432857d3970fd627ac83590b1215d2dde82f8f411b6a32c45c98bab232e3d7c21e8e451dea2ddc6a98d55203635546a98c7519623d7c21e8e451c9618f47468ef51ad235ac66e90791ca637bc56891111d02332c7fc8e4119e241ea80dd0b320fe38847148cdd1ff239048888d6f2036332a5bbd05f1e822e4c5d58f5f087a39145a38a971c81417e9cb905f17664ac2805c9531af5417e6588b93175631d47af843d1c8a3d2c77a905f1e62402c8118ff91c8239845bb8f61220612cc5f58cb11726417c8058fef15a232c47af843d1c8a392c31e8e8d1c6a3bd46b48d6b20f251ac87393ad237d3fbe4fc8f4b17563d7c21e8e451dea408c7208ff916ee3d8488d8e271a6631d456891031fde398479884b31fe20ccc3018e171d2e32947148cb11e623d7c21e8e451c9618f47468ef5229a48ec705907914f23fa49d68fbe97d73fc488091670c052dde5bb8cb11e964e5c69a91f51c4e2c2c8c9500b96ee4e5c85192b0a25f38448c0511b9b06352c7988c751aea39840aa8a352232446c7ba86031fe212fc3b2912f2015502688e91190016180ca04505f96ee465c9cb90b315a2428c958501b95a233c47308c7520f74e5c5a08f5f087a514c8348f6112a610c483d4b7799622e4c8cb8f5f087a39147258f4b1dea054c3e48b77220246fc80d905f20fe3b94a288d651ade387c7f48cdca03732c45c987c91e962ddc88091bf159a054c5d58f97170634a48ac505f99623d7c21e8e451c9618f47468ef520be35a46b58fe920353e5e65891971ebe10f47228ef5168e39047cb8f3120fe44947148cdd20d644345f593cc9f2f32c47308c75232e3bd47af843d1c8a392c31e8e8d1c6a444c7cb8dd1224a416c8888f3d1ca53e5e5a38ff91ebe10f47cb9396a0d74e5c8cb90b315a22d045c389eb0fd63e4285acf5f087a3e5c9cb4f25968e3fe47af843d272e3e5e25f8069221a3a3c3f593309e7b310c73c8e1700160ccc79e914ca56f32c477a8def2832514471492b6a37f34ac8df92b0968f32c463a91971d024b1c7108f31168d2dde0a98cb118ea38e49978b771d024b1c7cb8b4702a62e0c6949158968f506488188f705562d1a7cbccb11d0237bc8cb8e211dea35a46b58cdd1f2e51425bbcb9317563d7c21e8e45152e3902953cd0f1c7149ce74092c72832380c73c800b26014f7e0058f32a0db001c7708e971ef13b867af843d1c8a42cc83f8ee119b9485628f87af24293df67208cdd1d0237ba7eacfb319223f528cbd1971efa41b48e88c93196238e49ef9273254e2ddc7af843d1c8a392c31e8e8d1c6a3bd49cb8f250afa42d40508b4304fa41ac9668d1119de33d49a7946b20462d9c6e290731ff231d46be8f6102823ecc3ce8e111fe2369434d91e71f25465e71c93df24e6465a7bed3df14fa4e5a836ccb11c724f7c939906d216a15f477192a71ebe10f47228e4b0c7a3a3471a8ef5272e3c945a18a7d04fa4b348358d1119f633bc67a934f28d62b448118dc520e63fe46ba8c7517563df47b08e4120f236144cb8e61155e35246b7913f0f3e39e4928905511ce30248be8fc920a2233c0b48bfb1cb94f7e71c93df19623d2c880902d272e2d0c5a792a7170a3d7c21e8e451c723c942be8c931db6442c67a91bd1a46486c521906b0d2248346e290730b5635f466c8fb3069635c4a268cdd1bde4a7c74051bda21633d46498cb11e964404816939716864a9c77a91bd22164a9c6588f4b22023b6c5bb8ef51ebe10f47228e4b0c7a3a3474f8bd71e764dca74fcff921e233d4649902d272e2d0c6588ef51ebe10f47228e4b0c7a3a3471a91131f66001c2d5920d20d6118c4208efd221a3a7c82d51bd9d025124a28933b108216ac886920d08c641aa9efd3df2379483671c93970afa36bc34893471b893a7e71f8ff91ebe)))) (q (q (ReplayFast.packedGroup 6 0x2e4c63a8d7d168e3e5c7fc8f030fd60c0c95b8ee517a632747d98e11000e3fc474b915ea56f40d48cb940324ea32c48e88c931dea514495b87051dc23eca92fceb324be40d48e8919720d9497e797870524be332ca2891111dca394c7bc945900152f4e7af843d272e36b43048bd30a3a3d8293accb1206a474464991971ebe10f47228e4b24ea42cc772945b28ea32c48cb927521662b446788f5f087a391477a912523ea3fe47a5939728e63904a3190b5152e4402a3ad4032832380c9a59102a8b715f46588e391b8a3acc8cb927521662b44678939716823d7c21e8e451c963b948fa8ff9206a47446498f4b28b64b1ca3a9075196238e475992c728ea15f46e28d2f232e49d48598ad119e24e5c5a08cfd23ea3fe481a8b511ebe10f47228f4b1a4e51cc7208dc71a2e36046bf90f11ec2389c0a98b0b1e7633b48c44dc7a58e32c481a91d119263ed43ce9103150a437a83ad4191c0639e43ce8eef1f6a36b468b8d811afe3d848818e2709562c2c74c90750d5a31dc87e8da51b8d51d68cb927521662b44678939716823d7c21e8e451c963b948fa8ff9196240d48e88c931e9635546b394031c3e51cca3a8e411b36003c1f18f611c4e1824639911d25e5516e8cb927521662b44678939716823d7c21e8e451c963b94658903519263d2c301945b1aaa359ca018e1f28ea366c1f18e2718e64462a2dc9911c920ccc70b919724ea42cc5688cf119623d7c21e8e451c963b948fa903519263d2c9cb8e031e5e50646d68d2728e6516c7208fad0a3e02348805275a06a38e46b68d0f206a35b465891d11926002c5848e111c9249d463a8d7d1fe23ed46349102a4eb40d46b68b091c923cbc6d683c7196236e48fa8ff923a2324c6de91971ebe10f47a58e39272e15f475992751b8a2ed49638fb51a2e36046bf8f612206389c2558cf3150a2c2c74c8da5145e3b048548e0710fe15bc7dc9095011a36c47d452c7996240d42f291029e5f32c481a91d119263cbc71c51f5996240d48e88c93232e38e47108d6d23ea40d48cb8e211ada4b1c74091d1192638e46938d1d2902506470f8eb31c06279c5d551f5a3ea36b47988b091c923cba798d0351ada343c71c51f599623bd48118cf128923d2c9cb91f519623bd4811939728b63cc28fad10128b63eb4361884122193cbe7d98eef1afa3cba64ed0351ada47446498e3900161e748a68fb31dde35f464e8eb2975739e4005914c9e6332c477a902319e202347d65035a32e40d4798857d1c723b8c5d58dc523ea2b449b8838509e23e548204f319d0238847989419265e35a49394f959ebe10f47228cb11e964e5c6d28f9522022a5c7208eb10b4a11ac7cd4f95a72e1c0c5738091011a3e52820cff926e22b349cb91f515a22d042be8cb11c723b8c5d58dc51a622ed48cb8ef51ebe10f47228e4b0c7a3a3471a91131e96410481a8cb11ebe10f47228e4b0c7a3a3477a8f271ca644446e893eea08344043818ae72082410c87e8ec125c63d846d28f891c8239840aa84bf00d2119c7478d9b07c64de4713910d18e6361c892905b1e6235aca045035a6e2054c2be8e39206a3b8a9f7cff926e22b349cb91f515a22d047af843d27dd3c9e8cb8f2719624cbc7fc9371159a4e5c8fa8ad11682465c7af843d1c8a3bd47018e7900164a9c89293ee9e4f3d7c21e8e451c9632c477a8d6f1ad23c9a9f7c84126fa4432997ccb127b14dc69cb857d196238e47718bab1b8a3acc8cb8f5f087a3914725863d1d1a3d2c77a937122024cbc9f78f4125623d049cb857d196238e47718bab1b8a47d45688f4b26e244047af843d1c8a41a485193970afa32c471c8ee3175637147a5937122023d7c21e8e4520ca2a5c72050659e8232c471c8f4b272e15f47718bab1b8a4dc4880932f232e38846b493d924e5428e66e8def1d022a5c72052b1999651448888ee51ca632c488182ab20bd41a66788b410b4a41a2936c07b24d93d062be8e391dc64e5c5d58dc5176a47d45688f4121464ac2831d06320ca472a9f7d1f515a24e5c2be8e391dc62eac6e28bb527de3d0485192b0a7df47d45688cf5272e47d45688b411ebe10f4722945320d216949f7816f13963df29f7ccb11c723d2c9cb857d1dc62eac6e29371220247d45688bb5232e3d7c21e8e4527de3d7c21e8d8f1c724cbc8cb8f1b1d0238846b5941907464ada9f7ce27214636d49f78e39265e3d7c21e8e451ad64a9c9398b091ff23904671907ca7df388454b8e409e37391454b8e409abf357c5845371976a4dc28fac57d196238e47718bab232e3bd47af843d1c8a392c31e8e8d216647d471c8eb31e6232c488182ab20bd47d683c8f5f087a32c47a591f51c4e4e5c2be8e39175637147a08bb5206a054c5a98b511dea3914725863d1d1a38d48898ec721463cfc78d805f17064fbc7eb8b3d1b4a3b9a7ebd2c71ebe10f47228e41097e3f5a81acf411a522e0c8ac5189a31240d29f7cf411a524e5c9f7815322d1417e6b4923d1baa48ea5d5cb9317563d7c21e8e4520be3d04a408e4123ea32c4881905f1e8252047fc8b77159a36d48cb8f5f087a39147a58e391dea446ca0f8cb122062ddc566905f1e8236d48cb8f5f087a39148578cb1220631fc3cf8e17066646741998cb1232e3d7c21e8e451e963bd483f912519ba12fc7d8910d20d64402857d0af1962) (q (ReplayFast.packedGroup 6 0x388474d843d1c8a379c8838ef519523adc8928c7f1b9227e48e78cb105b633dc4178f5b152e390289bcf6112a636148c09183226e30da8dacef519621f2c77392af0f794a8e9518ff89bcf3bd46548eb7224a31fc6e489f9117a473a60bc6c3182d350677a8cb118a6313c94d93f29c1f308c5ef8e79219a44f47078d6f152e21046a051259dea37348928ca915ce473c6df8de71dea37348928ca915ce473c8e08e9b087a335c7108ee51ff233a43e38e8f236a21046e74de79cd63bd46548dcd1bce3adc5db8dc919ae18f474688411c4630e46108c23184a35a491e800b1cf2350ca1a4e239ca647847408ff92547210477a8cb10f963a6c21e8ff71d8e2d0c9be8dcea36b3bd465887cb26f1449677a8ca91bce2b9c8e791c11b7e3a6c21e8e45224a46d474d843d1c8a37bc9518e80a36b38a48da8ff71d8e3bd475b8bb71b920b1c65887cb1d3610f47228c23184a15bc6b48e23247a002c73c90d127ea22f495191091df24f8c3708ef11b9e2e4c74751b5a54638825c9cb3b270d449674d843d1c8a47849518e809bcf2e0c6f34b47984e314c611829519a239540599172a3c73bd49868d011ad2358477a8cd70c7a3a346588159279a38a47298f3b1c1144be8978ff0a8a7314c62793b1863e4fca955cd671ae247229a8d035153a2f8c9a84fd59ef235b45848e491fa94ae695c9142a3272a5c8e78ff71d8e3bd465884bf2646373a7b4c5cd26254fce7128e26a6772ecc6e6924e9e5f40d45a08bef23ba43547b092210879371659e89eb1f2148165c39204a8df2cac6ff944928dd343e74780691c812fde9d58e791d65408e6b981411f6532e63fb886d16bd3c867908cb89dff18247d9528fa22237449474c658d7e476a96bc29525ad319e6338c652115315e62b8e049dcf2cf414e8ee6a43b179417c8eeea8631cac14a943126654ea681a81591706455a97ece29206a056474692fca87f40d40ac8b831a52455a756c6631ac23fdc67a903504ba3ab481a8b3f19ea2d745ef91c5287e51445f790d523320234a2791c710824432756d1ed238a308c6298c271dea4c5c8a68b09078e3d5c8618e491d5a4ee472a8cd120b636342f98d271fb645cc84993a8a87f10741c98bdf0cc635847678f6b25aa002c3c78b09193638447ab919d275e415c6a88c73287d4be65ef8ad128a2471481a83d702b236fc0498185262e38e497c8d29249e2eec94b921d063e34cc21e910d1fb239143f38dad220e3b149d35397a06a2a745c28d23148640945e3915ca807359c08b8fb499cf339c38281411af542ce6078c0d1a792ffe5ff8bfb20a549d62b7914aa32f35a49fa83f122993ace5ed8bdd200146369ad91029ebf3d7c910929b1d452c7658e91111ba2463288bcad1181e303488b500b98f208748c1911509ba402a963cf490c79459633e935b22054746746903502b238a47298fe91c11324e6348e909d0b40d454e8e84a06b32c471c9035192647448b28e11258e3acc63a8ff10966440a963ccb1258e465c5429102a32f465c93a90b315a238848b28e1128062e0c658903523a2324c7af843d1c8a3d2c9cb8ff118e6440c71390df1dfe390293ad1651c22500c5c19275196240d48e88c931ebe10f47a58e391dea4e5c2be8d6d1b4a408c81a8d6d1c722fdc0038e971a1d2fde81a8d6d196247446498f4b1c722fdc75992c71f6a35fc7138dc51e5e500c5c19275196240d48e88c931ebe10f47228e4b0c7a3a3471a8ef5272e147c99d8e411dfe51aa6e2ccb11e96440481a8d6d1e5e45948688e1123a2324c71c8ef5272e15f463f92c71b8a3ed45da9103150a3fc46158f790ade1e3c9f9925108fa2b7c32853f399623d2c81a8d7f1c4e4e5c7fc8f5f087a36047b08b0b1a2e36b4a018d9324ea3914725863d1d1a38d477a93cd23e61c1472093f31ed2464c1c250239d02408ca288b411a1e2c247248f2f17ee4cec6d692ab0e0a05047598dc522024b1c5da87031f6a35fc8818e27150a3bfc7f88e7518ee3d8423393b11f052fde5fb9165a06a38e4005879d22ca35b46875165a80649d4658903523a2324c8cb8f5f087a39147258f4b1dea4e5c8598ee51c422b44a288ff91ae64cec79791011b5a4aac38281411c823d848b2848328a6478aa01ccb1206a324c8cb8ef51ebe10f47228e4b0c7a3a3471c9403168e374489291111ca62e4c0058d0e968f40d48cb9403196247447af843d1c8a2d1c8da8e3917ee002c68751b5a0fe46d466e934b22052d1e81a9197280638e47598b47272e15f46588e391b8a2ed492f8da524ea40d48cb8f5f087a39147258f4b1dea36b48318e3920f23aca831d0b31dca388456894511ff239045a085a5067605048808f610e0634e48318cf9159a3ad48358a2f0d5a443470390fd0e3650ca5a3cf2f0f3a39e483c91b4972732c477a8f5f087a3914725863d26ee3a3471a8e791c0634f4607928a97ef32c481a8c7523a2324c7088ff10966440a8dad035232e500c6498f5f087a3914859907f1c06337283cccb1206a465ca0191d119263d7c21e8e451c9618f47468ef5058e3de4765856f00162c2461590d122064b1c82f9079236a2b7c5fb8650a4bf369481a9197280649d465891d11ebe10f47228e4b0c7a3a347a58e391dea12fc54b910d2202497c6cf9035232e500c93a91d119263d7c21e8e451c96) (ReplayFast.packedGroup 6 0xb6c74d843d1c8a4c4c8c98e40a297002c6a08ef5264a452c6b68f32a297350477a93250f3a1d7c04a82e5056232c406f8e9b087a39146138c2118a6452c9518d7518fe35f48e08cc51ae64ee419d900d1f663cdc6a28db51d22302c1b185fd1f8e36946ce82ff25563a047fc91071c823d845118f8aa557350410291c8998b350477a9325254635f463f8d7522961e743af861f0562309c6108c53198a3bd475b92a318fe37246a08d7d1aea4c946588a9d19ae18f46138c211dca2e1408692ab1cb248b463a918112a644c48068d671ae24bf2955d05d0f3a35049518d7d1dea3adc63f8dc91d02335c772932523823a6c21e8e45220e2d448d5905b1fee4aac5a9810d170a350477a932519ae18f47468cb1153a3a6c21e8e4508c646d497691531df6390490a8d151ca6259c7d952ab9082373a662ccc525563502662d00d22621ebc4a98f371f9a17f460e92291d214a8e8a58d411dea0ac433f8e9b087a39146588cd717d22f7c6e690130a2a32649518dad0f5e147c4728cc51ff234e47208f611f4a01848a890050cd21b847478b931dca46bc9008ef5196209746798a431dd1480682e920097273bd465887cb19d22e4c6e74cc59d02331471052a39a823bd4992914b2026145430f8e9b087a39149d292a30c3e350477a93252296404c28a93a5183e32641588e9b087a391466b863d198a3a0488390c31c5238247428a4320ba4df2861cd411932430a951d07f1c4238a49519106a40348046e74cc59dea37bc7148cb1153a48b47d28cc4a18748b48614d399dea32c416d8e9b087a39147fc8e411ec2288c69c8da6a38335f463e84dd2301452e5f48be52001307e1588fa4a4eb350477a8cb1153a3adc66b863d1d0a2e145f18e0922b6365c08691d31b9144966e291cea1873fdc77a8c7f1b9a350465891ab17d22f948008c99254a416a7d2cd410ea2474a9f5cd611e9935066a08e9b087a391477a93eb239e37bc7408ca91962314c62788bd152e441c720929b1c4a389a9f5cef51a8232a46588a9d1d3610f472293eb1dea35046f78e811d3610f47228fa5220e32a466b863d1d1a4c5c8618fa51dea35046f78e811d3610f4722910718ee4c5c8928ca919620f5c5f48be5184630942b782c724ea002c3c783c71c2243448288ff10ca205546da8c1f1c8242543648dbb1b85430e86193012296065470593cd2382394a9f5ccb720fd430e77a8eb71b9235046f78e811ff244946548cb11d3610f466b863d16120e2c747885d028e430c9f58e08a187430c7ab8d61168d3e966a08e9b087a391477a8fa520fe4a0c6548cd70c7a3a348d58d5f1ad235ac6b08e092382394c7fb808d20b5357e77a8cb119524cac6e68c751a823a6c21e8e451f4a41fc98b8d5f261e3adc63f8dc91bde3a047fc912519ae18f45f48be518463094799800b0f1e2c2486890511eae430c3708195168e19447048db70d3629e418391e7208d4c3e6ba8be917ca47bc005930f1e8d357e77a8d411d3610f47228fa520fe4c5c75b8cb119524cac6e68c7f1b9231d46f78e811ff244941eb8cd70c7a357c7998d53230634546b08f611c1229e498351839aea30846128d850d7e460c8c290a1217e39f45598e2ea60f34d49834d5f984a3bd46588ca92656373463a8c211aea002c0ba8c369f4b3bd46588ca92656373477a8ca91a4a44946588a9d1d6e31fc6fd8dc8a5073bd46588ca92656373474d843d1a8237bc7408ff9250625847b08d8501223adc63f8dc91aea2a747228c2718423cd483f93171f4a3bd46a08e9b087a39146548def1d024a0c36484bf1c813e967d28d451ad6357c7b24bd59a4a2e3c8ae4fa5a0ba37146e752839dea3adc6588ca92656373463f8dc9224a0f5c5158a7d25063e946888d0917aa3e826a0ce291dea350494e931723c6473c8998ef5195232c40ac8d2928a6504a899ccdd226639e461193f521a23fdc7638ef5195232c412e91ab279a4ab477a8cb10f963a6c21e8c23184a2e1c59d87eb1fc23e440ca8d89113a23cc328925d1ce94ab66e78ef320b634ac67792aca267002c98052ad811a4ab28f1cd41253a3bd498b8e2923c6002c61c8ff71d8e32a46108c25108244cc6e78c37276205e47078cdc9a8338a47fb8ec7224a3bd46548cb1153a2e14692915d08c6373c13e8841239d4a7674d843d1c8a388494e91071a8222f48e74d419c4238a47fb8ec71a82373c59d87eb170e3fe477a8cb10f963a6c21e8e451fc23e4444e88f31a1d4a767148ff71d8e35046e7929d1c4238a47fb8ec726f94a768e78dc5970e3bd465887cb0fd637126a0ce211d3610f4722871b220e3bd46548e9b087a39146a084bf1c8134c63488d312539449677a8ca91d6e449463f8dc913f2473c6588e9b087a39146298c4f1bce37bc7408a97117a3904883929b1c4a389a9becff91dea32c43e58e9b087a21046e78b3d26f944ce42088bd1a85478e8f18f329bcf3bd46548eb7224a31fc6e489f9239e22f46f38e291fee3b1c77a8ca91d6e449463f8dc913f2473c63a8d751b7e32c40ac88411b9e2e1c8998cdd1a52514c8ac53b19a523bd4658815918a6313c5c593b122b144ce9808c21184a002c3c79133186d470677a8cb102b2514c7f44de79bce47047108ff91dea32a475b912518fe37244fc91cf18ea35d46df8e9b087a308461291372382))) (q (ReplayFast.packedGroup 6 0x3d4469091e49ea3309c77a8cb10f963a6c21e8e451c423d447fc93f31c820554034910726f23a3a921ce211ea24fcc7204ce99706309c66b8ce926ae3b9293bcc271dea32c43e58e9b087a391466b8f5127e649dc7fc8e4102aa2a5c25f8069220e473c7478be326f23b946748dcea4ef3d446278c531dea32c46138e211c4a389c5d08d211da22d4c5a887bd17c6473c69693f316de369493b8b3924854fce6298c4f0dde4fca93bce9b087a39144208a971b9e39047408ce89ea33bd45a88b53170632c40ac8c53189e45648b58e251a1634240dc8e271ea21ef271cd2771c712eee5dd8e38a4fb49f471c4e8b9d1638e28d9d1b31c713b8e7718e38984f309c8e78d411dea38546b691931e6637743c78e9b087a391465891ab17d22f948018b5d18423a24610919317d2350477a8e151ada3ccc6ee8be520062d7461391cf1962056474d843d1c8a46ac6fc91d5219a39e477b8d4117be44ac91f85171a7d37e68838e8116a62d446fc808d1fa6475473c912b1a813f4e8f093fd1fa53a2674490e11d02441c8a391d31fee3b1c82d8cef1b9e4e0459d8dcd182e31f46d793449843464c61c91d51d3610f47228c21184a4a8c5fa8e81220e300c63b8c3697eb350477a8e151ada3ccc5848f570f1e2fd48ea8e7918463bcc8e452a39a823bd470a8d6d1e662c247ab878f17ea2fa46ee8be520063a249518ff71d8e373c9b38d411dea38546b691931e663a6c21e8e451ff24c8c88353679d024722744cd4123aa39e48954c279a823bd470a8d6d23263ccc6ee8b091eae1e3c8ea8e791d3610f47228be917ca210461391071d02400c5ae90e117ea44ac8e450e196a237bc7148ce91b9e475487091e11d124d9c0ac91ab1fee416c5a986c327fa46643de4c2798ee21046a08ef51c2a35b47998ddd1872475465887cb17d230845f28c25186e2d146139003274a451c87091d325c23fdc60b8ec716ca373c6d28f90984f30946108c3923aa30dc4208d42982f3bd465891ab1fee3b1c82d8c171b9d464e6a08ef51c2a35b45f48be51e661e3c8288d411dea38546b691931e661e3c8ea90d11846309461388412325309e6138c7516be06543708ea6984f350477a8e151ada3ccc5848e490f1e413461c91d521a2309c6108c23184a30dc60181950dc21944163846916be35f49a290551f661f447b851939a823bd470a8d6d1e6647548c990e1187243447358e55032a47bc84982c72585424e3c78c7516bd39566a08ef51c2a35b4799878f17d22f9482851d399ae18f497e51479a823bd470a8d6d1872309c6108c531846198c8a3878f16120f1c7ab91d31caa33445af85f3212641548ed86bf1a8d464e8c993cd23263fdc7638dcf1cd6350477a8e151ada3ccc6ee89a516123924671878f209a30e48ea90cd17be47bc6e291cf067630749ba8b5f1afa425c7d94c1d9eda4f1c60e8fcd191e44e28c9cd411dea38546b68f330f1e2c247ab8bf523aa39e489592a399ae18f497e4bf597d22f949dc9050a647350477a8e151ada32c474d843d0f1e2c248258ddb19c64e9499191cea74b37744d2878f1a820cec9d2851517e947566a08ef5001647546b992a31c2a3cca951d2a3232633745c1914b239e335c93a93571dca47229abcef519622a745f1827d26ad464e9518e291fee3b1c74d843d1c8a49d48c992a31c523fdc76391251b9e336c61191d51de61e7c46a8d411ae6239c5f48c2117ca30946018dd72002274460c8d5720a5336e61191d51de6385c3cf88d51a8235cc8a591cf11ce3bd46138be918422f9480086e119b630d46188fcb2296473c9518e2914fa3bd466993511c423fe46d28be917ca40048ea873111ce32c45158eb71d3610f46a28f711ec233148a591cf1dea4a8c7148ff71a8234449a38dcc998b3db41b18e1d13e233147fc8ff71dea32c474d843d235633ec9898f611a8a2d3482d4cc59b9a31fc9a18dc91b7e03d47d34fcba01a3f046be8d811a2237328c9d1931ff2441c7e58d4123aa35cc5f48be5184623546018dd70dc240027e5cdcf1a8247546b9914b239e25fc17288e71dea32c474d843d17d22f948009323a6463d846c081411f95464e8a591cf1dea32c454e8e811c424e4c70f5125a296449293ad1d505622fa45f293b920014a8e8a591cf19ae18f477a8cb1153a3a6c21e8e4520fe4e4c70491d505622fa45f293b9200147568a591cf05623a6c21e8e4523aa4a8c83f827d24e947560058d411dea47546b68e151e6547568d58e291fee416c8ea8cd7232638847728ff9198a347470f91ab1fee416c8a591cf05623bd4658825d2356374474d8b4f011a443c9148d8d0be638745718f0c998b47547109193198a3bd4658815927fa452c7b491ce998b33748a591cf198a33bc0468ef5196209740808ee8998b3bd43ce8d411d3610f47228ff91ec236046628dad148a39044b392911f65331677a8cb119de023412e8faca5473bd40058d411ada385479951d5a296473c77a8cb1153a2f8c8ea5193a296473c6a08ef5196205646b88cdd27fa3da65a88b4f16a602347e9d1990f793f2e6a28fcb06c639b47e985411f9d34466a08ef519620b6c74d843d1c8a46ac96d905b0e0a344413e8b611c423fe47208f691ec134465a187031dea32c474d843d25da40947b08d111ff2491c71052db811a4b6a989cef51962) (q (ReplayFast.packedGroup 6 0x4ee66548f4a9f1b3fdc2d28f8c9657404c7a44c6998d23d7c25f8f5298d31c6c7a44ccfa25633c46674e71a06a2ce453e8cf51ce14e3681a938d220d4e7667c939ca42b4abc81a4fed989e3ada805cc5d18be316c9a2900b00ee3fb2627ce9b1b9146066f7863d1ad2358c77291811c1132e663b8cb91fe1404e2598c7720263fc271bd1ab1c6d404e3fb886d2025436e9278f4b0f3a436c89591ab206a493c7a58dad0f5e0cec62792151d024714a2890a719e2506486a8d2717de2d8c7d650dba43a436c6b88f392025436e3ce921d21b60a1c80950dba1b62b443ce921d1dde31a45958e4b1c8a4ee421e4b2b8c7a2cac887879d243a1bbc8a44b2ba0262d5463a8f4f1fe210f43018e451c822caa668c88719a13ce66be82871f654ee65aa8c48a2934784887879d202635f47d98d15170645a2887cad1251e3a3472950db8f3a487486d82872025436e86d879d243a443c8a4843d1c8a39048d590351c9618f43ce90131afa47047d9910725a63a345eb514996aa3122921cb4107c61fba887d035259e3904722843d16aa312286dcb551d023d3ca0c843d1c8a46ac3ce921d21b640d496790d517de2d0445e9108a1b7404ca059450a42b485486d903523560f8c88792431996392c72091110c7a4b3c7468e52a1b7436c21e8b551891436e81a8ad1251e3fe47228f611c9639049b2863d0dde3a34729521596aa3d3c21e8e45117a441a887d03507c64b4c9218e40989f420c9278f4b15a2313c887879303ca48545aa90daa21f2b4419d87af1b5a490c8878e811082314a8b7cd7d1f69420e8d58d7124761e7c9288e1706660f54719908313da285c005834709663fc461588410f8e4ffc8a1916f0ca217944439148a2df28048b74dff9c8a10f45aa8c48965746ac5958dff209d443e45e9106989f4df43d7924f1cd62ecc1f18c4f1ff236945aa8f4f087a47647b04c4fa39e40d48d583e3067636b45aa8e811e9e514421e92d3242a34ec6d352439bea33e49214c53a35640d48e29451284a443286dcf4f0879490e8e78e451bea10f469d8c49172e3a62658c3d72069308e5159034a39f0b6c81a537d898a40d27fbc0df2069335e54e9034a3c3056481a512b84ba40d2603c7cb206930166028c071f91309e74b8f64a0df19bc837527f9ada194c799528fa3564a3a9ead1a123d944a65e69128a1d72e545c387cb1f223f84812888f205e43ac9ea53a199f22ce49d04bfd9ad63ccaa37d1ab28dd445e88b8efc97ab118c5ea4d3d9dee30147e04ef7a3563bdc69e8bfb97f62ff47f551d5a356001c71f879d216615247b64d419c1241fc8c0c4631d093a0e97e933ba35633f481a87cb22222e5459f8dd1221a513c5c3902f111e3f82718ce4b0c7a4bf29e1d1ab26de40d45158f6b1d9e2c246718f2312de36946d68db11c9e3ebc8d5936f1ed62c246718f231d461c14767847d00163bdc4b787e7281e3fac61a8549278639248608e97078e35ac6df934316aa36fc0ca8c4908fa38945dd81bf0bca319c7184faf9f5e2d947d34ce59c9e36fc573934317cd34d67fc8e451ec247ec8838d351b4d324e0058f32a3b735fc6b893d715d6380c3cf8e79209a396c8ed879d1f6601dca3b851f1ee1476e1b891da9eeb39ac8f687e70a922d0481a84c51b7e2b4c90b8ef517022ecc42091011d7e3dd462d8c5f1e96373463f8ccd1ae612fc6498d7318be316c8248e5b28ee339c4da8cbe9927063c24c860311ea16ac7918f171fe23ed402a8c92997f001c71f8cbe9deb3bd42334ccda06a2a7475b8ca91e6a372290bcdbf1cd634b46cd83e31eea485c910843ca42f47b406d85a5001e2d0481a8e45242e33347208f2319ca39ec740818f186a50648b3933b257d3dd66df9035153a440475f8f4b1d6e373463f8c791b06372479a8ca91ae616247ba911d1d062ab48c081411ee13bd630787ee9dd7393c7518eeb17cd33a6725863c9d3731fc6e651aba3563a6c21e8e4519d23bd46a091d51cf249fc613912b23c23a048838cd70c7a3a347298ff71d8e2f8c9be91ce984f33a461391d51cf2350474d843d1c8a41fc8958cdca4ff33a466b863d1d1a35048ea8e792256394c7fb8ec719ba309c74d843d1c8a41fc8d591e11d02441c93f937d239d46ae6748c2723aa39e46a08e9b087a39148d5907f225633728d5cef523562f8c45e91cea35733a48ea8e791a82335c31e8e8d2356308c8958e52a357475473c8d41225633a466b863d1d1a46ac7298ff720b62d3c77a8cb1153a48d466b863d19d233747048e8d1ca6490c8ea90db1a8246ac6e88c53189e443c9dc8ebb2132278493f91cf264a3ce49018f19202a357463e9186a4ff2e1477a8cb1153a3adc13e915d22b6342c684810d1b9231fc93f8dcc98473bd46588a9d1b1e48b49785243a48633a461391d51cf2350474d843d1c8a308c5c292451875490e6748cd70c7a3bd474692431ca63fdc7638c271d3610f47228cdd20fe47547088d4119622a7475b929118ee3fc438d88bd058e373c8e78dc908c62f8c9545243a3aa39e46a08c23248933a66138e9b087a391467491cf152e490c67491cf0f8e210493b8b831b26475486890cf1dea32c454e8eb7184630945ef8d211bf645546e48d97058e4ae43284ce9a4ee2e0c77a8cb1153a33a47a88c271d3610f472284bf24862e0c9ab4f519b9e) (ReplayFast.packedGroup 6 0x3cea72cccd71cb14ce68f09338a65b4cb481a52bfa57e40d2968d2d120694dae9b59034a5a74b4c81a524da2564932928d1ab24a13f9e8e78fe69df7335c77d5249a3564922923d247206930a69959034a5334a6481a52eda5da40d2978ccd725e14a969529034a40f47849034b99a3c23cea80fd01f206943be8ee9034a3bf477c81a518ba31640d2812d025206939de73b8ed49ec33d847fc51fda3fa40d26fdccd71bf5336666b8cd8a373441c76a4f559eaa3b52764d1ab1d912c9659291b8a01f46ac8075057a356415a86ed1ab21b931568d58c549ffb46ac7fe4e8f9d1e3fe2720ce411da9413e8d5904e9cc746ac73151a5a3564442889d1ab2225484e8959212a6fb4df48d251d9a6fa4762819d033206940fe81f9034a05f40bc81a51fba3f63b528ffced523fe40d2700cc071c013bb68f08eec996f335c65b4f13a3c23c4a75ad1cf1d6945ae8f0916aa2d347848b4515d99ae45728adccd722b53f866038fe09abb47848ac4fdba2563f6a7ecccb11fb1455666b9154a2a7335c8a94dc39962370a74cd1cf1d313eb68958fac9f5744ac7d54ff798463e9a7d1ccb11f453e7e7fb8f9e9f3b3fdc7ce4f999fee3e627c8cc071f21490e9be84669f0f301c7c34f81980e3e027bfcc071efd49e68d5927911d93d9e8e78e4b1ea637d47b38cf907962f9c5e38eb496d3335c81a8b6916ca456c8ae811d265940462f290112489327e64f8bf697374df45cd8b9724853f06473879d1f823574a3e509da3561e7400390d1213237049c1909c9a6340d46de8ccd1d36008c6984e67a06a2b4467a901e9deb46ac6399056a02f0b1c80b4fff8a92272c7ff4ff598ea48ba91bd0351a6633c43c98899246d2c7e8e7937d19f22d0458f8d3b16162ecc28e8f830fde3fd477a89f11cce43bc5cc4d19a39e342c6848e989d031dbc593546f9dca5062710cf0f20693fe67fc8ed4a1ff40d45a083e319ea407a76accd723563b546cb90ff1c4251bc7408d19170a454c8aa8dbf1852506460d91ab1daa0e249d34c1b9c3e4e9c0308c1b28ba30d460190a71cf2385c6f288e7202e09e4a248e7b244635549a186df230951269168def1c51429e9d5922d1bde38a2614d1ab1daa3a0461491e11e7530a670f8389274d3b5687f8e2128de3a0468c8ed51852429ca2e9419141a4ea2a2ece85272248b46f78e28975f40d46968b91175d429e8538e811c3e43fc710946f1a323b546148b5528ba09f4a2491ab11064f3c52194510fce505c7f5545d99ae2e1468c915d28ba454a999cd631bd1346668c93331c3d3b567408e211daa4b2c76a8e8128de517c2a48bf7174e5062a2fd45f21fe51bc7408ed51106338473a93ab243e0f5463593d29ceb2e9ca0c4ce199c239d488090ff28de036ca2f8e811daa220c8ab941927562fdc73d921f07aa0df47199085211e45c401a8650a5973a149168def1c51455e8f08e21170a28348ab545fa3c23884a378e811b2219bca0c8b8922ad35566aa945e9ceb51bc73a8adf1c4939d666b91e11daa388491a8e851d0239d46df90ff28de220c71092cb19ae46aca3790ff11063a047108f351bde4ee471491f11ae21e7c1ea8e790e3637c48248e330f3a30d432884b31dba48b467393d6a5973fb45df8023277247c43cf83d51c664b2c3284e759e7650627f6cfed1e952e9e8f08f3a9dab429c7408ce128de38845aa94492356335c8f08b851c3e02ac9e78def1c5251748ae922d244e481ca0c544999ae46ac9be90a71d0237bc7148e21170a454c8aa8e1f21fe51bca248d2d16aa3b5467a8b3f16ca48b48d69227283236945d390351a5a2f1495f4ba79696240425f8ba7087a391473a9035259e335c81a8b8522aa34b480f92bf21ee485c8914e759cea442490b8f7508ce3a3c5d98259238d2e9e4208e4e9d5b42043b68fb69697478481a8cfd207240ec5a590331d5a3c4c5ce8217174e40ba756cba31739517681a811d170a33f46968b3f205e33d40868bc520762d2c8198ba721ed338666b9035214e3a04a378cfd1c4234b45aa8b852726387c9999395021a047467a8b3f18a209f4670902f204a45745e6945d207644845a58ba720654cce8d58d231a425144a0c922717ed4e5666b93949c4346ac87f90a728de3a0471093a7235647848d0941926661f9c79d94511c3e349ca098db51d5a37bc7145333a35647848d0941926662c247ab8ddd078e2e0c25f8625032a220c9b491a128321c6c6c792f90fce35ac5ee8bdb206a0564799878f16123d5c67190511e2e3cec70f5369a8a23cec9b48e1f1b2210746b08fdd1ffe46ec47f9008a7c31f9c9f04f1994ba4672999d1e126663cec70f50ffa356301c8539449221a2e1c87f8b391b4a3e428a4ccd722a6456c69293b922020e742e891b2a1ff46aca248e8128de43fc8a48e211e3247848d590ff214e5124a378e81221a45247108d6b1e76387ca188def1c521fac1c9872b25aa4ccc005878f18c6480c6da8ead274d3c66a0c8ec3274d318e8d58e11173e437452e8c632339480e8f094131a52493c8e3833b19514526231910ca38b1b0c74e50ffa356301c8538e8128a2512488686c316722e1c6d28f909d3b44ac81a8b87288a33c459c8cfd1a563a747d682f721fe43aa853d0a723563a048e24c3d980e40d467a8b3f203e33f45ca87eb204a2e1c7c88c3d1fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x46e45aa8c49087a4de47474cb9a34a374465c91b9251e2b4473890ff238d32e625f910c9fab41fc66e4faf99e2349c7ed546f9a523494a374cb1a6b6339471c918d181b303487c52d1a6b635a46728e39231a48ec606d05f0f3e3c8670b833323394d6e9108b551e9e4d6c7908ea91ebe4e9c6b68e3909663fc41998e971e653c867908f2b181a2d54624945d1ca63a3431e8f4925a234546b68d6b1d4651ac44c8d3308d63f646588fed15ce22f472752d1a8ba3c847298e8d0c7a3d2463b92d11b5a3ebc75186c9117a393a968d45d1e42394c746863d1e9231dc5aa8f4f26b612cc71c92d128ba3c847298e8d0c7a3d247958c0d16aa3d3c9ad84b3189238e444c8d331faa2b4468f8d2b19aa51ac3b08f4d052a4dbc005878f161243447ab8dc1270641427eacfd919623fb457388bd1c9d4b4675193a71fe20ccc74b8f32981b51747908e531d1a18f47258c0d1a16342496892210f263f54910945d1e42394c60692d11a2a346c65c4fd59e923f5463b918d0966345471c93a71d963fc45dd8603268a36bc35f8d191be93f56751889923162df480f52d19b5a342468a8e8d0c7a4b447a48c771faa1b2445e8e4e9fab3ebc7514c0da8ba3c847298e8d0c7a30346b68ea31faa3d2476a86c9117a393a76acc0d1ada3a8c9108ed51a6622645df8b569fab30346b68ea325364882606d221181a3d7c65c8c771a3636b47d74c0da44246343c9945d1e42394c746863d1c9638e47a484b318ee3034a2e8f211ca63a3431e8f4924421e4c699889923162ec45ab86c9117a393a606cea3274e3b2c7f88bbb0c0626446be93451c9236bc35f8fb31bea36b469d8cf91d313ebe9d3918d1c7212cc7658ff1177626446be8e4928f932e67af93a71766463471c8b9b09663aa47f883331d2e3cca68dcf5f28ba3c847298e8d0c7a392c63b93a7231a38e42598ecb1fe22eec3018e11268a470435f8f839c9e3e0c6fa4b5799623fb45aa8c489d2323d42d58fb31f6a21c47484f219e423a3431e8e3916ae342c68a8d291a363a8c66a93a71e9a002c3c78e1124424634a1684b319723d225abd2210dde504a88acc7308ca4452790ce351e422d5ca358faf24412d5e71a8f2124422b445a891131d8e1bbc9b78b8322d606e48f58f3f1ba22d5c7314f21a59e48827f2cfe51e55303e77e8c0f181a3c827c0c5f71f014ffe7fd93a29a9735fc6a593ff001639e43c78d6d18722bac46a8ed71faa43a43d78d46a7ab2f745ed8d6927aa37a473790029c0b35fc702545da51e2b4467a8b3f203e1e4c9104eb599f23ad2768cd211da13ad62558eb4a74f12548c64f399cf21e7470b8f39202a48748c64c1b8fee21b45dd4bcb95a239c47274ce7800e08746bf858918e6339c88a4bcf9b020504a3e918c9dcf125463b8ff10c962a149a38b5e9e5305047b04fd58d963f5293fc6531e5249fa8f0cb39139e3e42797cf2f1c9d3f267558ddb1c963d2458f84b318522ecc1f18b9b1bea42449218be71a8a265c6d78d8528463f242c28fce9c734c5c0c280931c723d3a96ec3e325b951ee6949413063e4882650c3a318e64e8c3cf8e791c2e4d0c0058333229a3fc4650947b16bd3cbe61e8ad099cb0aac8c65343830a024c5af5181999646948c08e289f4f2b4459c937aa65711f456885511ade4eac2a483d51cf230f469a88e71d5e4732649cad116722e5467e8b871fc2223c8178ba924413f963378d69261a3f94649512999ea407c5ca8b8719fa390483f87932742118c87590251fc24e2c1f5888f225240ba883cad1167e2b4467a901e9a6b15449cd5111968633bc9cb4faf9a4e1bbca094bd58dde3caa62ecea3201733340118e9aa27b0aac89e50c1a226416c52192f098b748cc91a8cd49dab34cc3c9889916aa462c5d88be6a71b4e3476a4c5f98be316c6a58c391ada3ccc3c78b091d2e43047248fb51f6621c48058d6d18b6317c7998b091c923ecc7da8c3918ba38145ee8d4b0f1e2ffc0a0947720a23b3c64d8b5f0d8a4d12805d00b16be500c87486311a8d43ae8759034a7434e8481a4cd799ae2f52611cc231f5d2c7676a90352356351458e91111ba247ac5aa8a2b05b634d421e8e4f220e393c515932b14fa2f9c7d38dbf2685441e8838df5066e33947d351cf9daa473c69a4ff99e5e3fe2902d1e1240949c666b9270a16746ac8594c07980e3b9a8acd1e122b14b6e96d9034a5d7301c9755413a3c2504a658ccb1179d2f868d58be0a46b335c91a528ba3564a2a9bbd1ab26ed4dbe8d5936ea79347849e44e1d9c3a3fe2925d1ab249550b6a1690349b4f473c6d34bd7a3562f5a5c6d1e117193cd666b8f3498a3314481a546da8da40d29c7d38f1da951ae8d5946aa5434a8481a4bef97de40d27c1d1cf1f054b3e9679034a5bb4b7481a5297a52e40d29b2d36520694a6e94d9034975b2eb481a52afa55e40d25a4d1e116913dde8d58f76a1ab435481a4f0f9e1e40d29c5cc0727154d269a49034a8a346aca284fe9a3c23fa27fdd1ab1ff52ef67fc8c0717794e4e66b93929ccb4784732512ba2562f2aa27d1ab289d431e8d590c69903320481a5211980e48429c3cc07270d4de66039378a6f73fe4603937aa333466481a51f3a35647caa12d42520695046a089034a88b511481a5331980e4cc2984d3092069453e8a79034a7fb47849fe4f3ba3c2) (q (ReplayFast.packedGroup 6 0x35bc4e593ab1cf2239c9e3910d17ee3c8c6d6854924463694722843d16aa3d3c75b8c9f1b92385c1ea8c4927723fd442086251c9e329c42e8b1ca6773dc49a353c79c8a10f49478ad127423cbc9e38df4965332e4722843d234a37449478b29234a374499d8cb9251e2b4459f93baa6770d448864b299e5e1c6c88653bb970e369447793bb1efd4c9e65c8e45087a46946e8928f2442463418e84bf221a2b7c7978ba902de22a49e6854908fa2ca49934ba9a34a3744886928f15a2332ca128ba926753216872921d28163212909cbb31a6e1c0c81f4f839c8a10f46d6851f0c123e0a9ced3b905ee4e7265cd1a51ba232e4909944f2372363c7208eaf1996511488680db25b64402738cd3325b93abe8d28dd11d5e44047388ec92219363e947921515a1513e65c92131c964694a2791011b1e332c7d38e41148a48b4772871b18a5363e880928f15a246946e893b3187a4432a27ccb9251e2d549098c49087a46946e88ad11f4e39049e6944f251e2b447d38e411c96363c9698e591dca0d44629544f99964ecc2a4910d24464e846a28f609f4f46946e8928f0a6a44345aa9213189210f47d35213997246949479213289e43aca2792131c96363c73b944f234a37449478ad10a6a44343619425192610f47d34e779c824e6c772835118a543ae66590eb115239ec9e650eba51e2b448d28dd121d6443459c89cb1ade39049d093ab1cf2239c67a93c7203e3d8473b9221087943ae9d9928e98a74a3c56892d319e2363c67e91a51ba244346298b390d864e849c58793204a43ac99d912703d9513e9098cb9234a3744a2788412219513e8dc928f15a24694a228ccb1d5e48547204eafa51e4eac73c88e7139635bc9e685491d5d5116947944515a1484e65c91a51ba2484ca2791b9164239c48868ec9a51e220c33791a5169e4b6c7648ccb0a9239ec43b921e9ce34a3c7388ad096434a3c56891b9234a3744720938d19962c8494793ab1c2e0ccc3cf904d1cde379456885a509062d04337888317ee15249c88e7b1ffe29f49118c351b5a36749218d451f1a2ecc5da8f711b6a3fb43129221087a3a3c8e7885d2772308c9a38dbf202d2c8661e910ca02f405c7f8544fa42632e48d28dd1251e2b44a2793b3187a4432a27d28f197246946e88ad11996513c29a8c3d2219513e046928f15a233d48d28dd11c82291461e8fad221a34546018df0a42732e472592131dca4f348d2928f289e2c849478ad119ea2cfc80f928f15a2366c984928f15a24dec6258e24a6f73afc1f1923726f54c269dc930927ae3afc1f1879326f52c866658e7b1b5a152427a8e4f087a2b4433793ab27224ecc90f92230f3e30d48dc8d4520923d848fd91cf1b4e4ee443b8d3b1af62c82a27d1a51ba24a3c568910d289e4a3c5688cf5167e407c9958e410f26471aa27cccb289e314c99d8d9b17022ea475f8e9d27ae4ee2984cd71186a37c29bdd1b90a6a3902909ccb9251e484c9bd9213234a37449848dad2426393c21e922d251e15246d68ad12766488c8dc8d45239e47749dc5309a21a4e6c231928f15a22cfc727843d26124cac6928e4127724e84794537b9cf64e6a590d3d71d7d484e9478bf7273548b68d28ccb251e2b44678922d242532e6725863d251e2b449e68b3f19ea32e4590937b1b5a3c3c66e937b1b5a2c849478ad119ea2cfc8d2901f21aa402c9478ad1279a2cfc67a901f1e1e2c8465c8e4b235a2e0c5cc8fd51c3e3b949038d212821402e6658d271f5a02348e34cdd99ba41fc80f900b251e2b4467a91a504fa484c7428c451995402e7279101087a392c31e928f15a24e6c8d68e09246a3d2c80581410e0a3d841e58e40988b46b4704500ba0164ee25aece991a76471aa08c0ab27293c3e8d28dd1221a2c849478ad119ea2cfc80f8c3d1faa337483f8f0f234a41fc2318b21251e2b4461e91012822332c9bd8b3f1c9644a4382914f28de4ee27ead0d5238d4dee590928f15a233d459f91a51ba24dec7208fd519724f349bd8e411642392c9478ad119ea2cfc5ae91a51cd631146658e591dca407ca0c8793238e02348cc4fd5a21a407c61e8793238d4dee65c853516424a3c56891a51ba2443461e8e4f087a32e459f937aa82332e49478ad128223f52590ccb913524f34590928f21fe32e45688b3f1c962e5431e91a51ba239045de8ee51906337499c8e4b279a2e549478ad1167e43fc7208cb916422ef47728c8319ba46946e891ad2252443299ccd4106a24432641cb85251e2b449678c83240e348424880ab257e42048908bc522a92ef69478ad1167e46946e89419259e2e6470f9221235a10f45de910c964343fc9478ad119ea2cfc7258b9519fa2c848d28ccb267246946e890ff19963f54886853519714ce6720901f0f26396477294191a4e3cec99c92bf206e42048cd9121179240ca72cd1a519964a3c568912b170a48b42048e589fab46946e8928f15a24d245978fd4a1ff43fc65c4f0fa51e3c3c56850ffa51e2b444d492151c8132e69478ad1237232e49578e40a3bb4a3c5688c511c9e10f40a08f6123ba40d265cd1b9234a37449478ad11972332ca22910d01b6469466592db251e2b4487f91c6a7374694665928f15a233d459f8d23245a2e149cb8cd91fd932e6947816f279a152423e8cb928d227849cd80db15b638948d28dd1221a) (ReplayFast.packedGroup 6 0x463450090f91cf21e746b88cb11bde36048f4918d140243e470b83331cf2404a8f4cf490c7a3b949c98e09110e306c7da5011a02646e2595d28f231a48849678e53140243e470b83331cf235c4595863d1d1a4042680cdf50b9a447276cc7af1e7140469479221259e463424a8e532476306c9108793231a1e7c73c93470f3a2eec2f28a851dde36b46d289ed202236747cc51b197363aa27b8c6ef1f1d317e6fa911d99f2079469d8e98a68b194c6b68195229a2c24724878f268a41346be8fb3223a01dc62f851f17f23dc262fc65318bd32e621e90b31cf235a47018db50dfa29cc70e8e8f003e09b46d28f9ea0072f6c5ee900298af15bc6b08dd098b3316462b4dd196123d5c00590d11bba06fc3b08dc12706400a797cec71e5e10f47228dd099d333a48894f2f9e5e32e48d88ec716aa3d3c8898e3524663a3431e8e4b1c8a3b647518d01226a23ac28a91e900160f1c6ee90b315a211f47678b7b201241747288d8d17e207f47d78fe4a3d32d5468091351e9e46c465c8f2f1d8e444c71a9233261a47a2680cec722263cbc71a923316aa46c465c8e8d0c7a3d3c9868d0124a23cec799927f1d8e444c7978e3524662d5465c8e8d0c7a3d3c9868f3313522c247a48ce30f1e31d45aa91b119723cbc76391131c6a48cc746863d1db2392c7a7930d189249448b38ad11bea20bc0079469273a417293fc00b1ea639e49ad8ce51c053cee71a8d611ad2335479d8f2a9a031e3c6804ed99e9e4c346b68cb11ea6459428f8ed9226a35f493f4ed99ada3b645848e971c923ecc90e8d7f201d3cbe65c91b116aa3cbc7b58e45087a3d3c6988ea3264a42cc5a18bbf264e44d464c905c968746c499290b30f3a3dac722843d1e5e2d547a78d311d462e146248cb917ce3fb4a15905d28163892992ccb91ed6391421e8b551e9e3cbc6988ea3264a2e14763911318922d0c5688cf51df62b4467a8cb91ed6391421e8b551e9e3cbc6988ea3264a3b1c8898e351d1a18f48d88a4320ba35cc19d8c811ea64594a34816f070e47546428fb31afe315277dd0251b5e1a445f38fed18ea4d14a158efb0f3e41749d58f2aa64f290c952542b9a46290c66c4f6b9d8e3746725863d1d1a38d48894f2f99723b1c8898e351d1a18f445e8f4899732d5465c8f2f087a3d3c6248e4f04fa2f8c5c28dd09e5f3b1c8898e351d1a18f47228e4a9ba345748ad8d0b1a1204347f680c1204a2df481f4cb99d8e32e46e891b11d8e444c71a8e8d0c7a392c7a48e45087a393c797918d25b63d4c82e8f6b26de0f1c23e8549285532e69198e35222537467638dd124663a3431e8e4b1c8a10f40aa92d11ea5374671a91129ecb4c5c7b251a59ad227b49fb4f2f99623d7a674cce91c6938a6714928e99d333a4746528fa51e2b4479791a51ba232e461e910c99733cbc6d98cb9264e35ac9478ad10fce36949e684f5281e4d34767941927c2378c7628d451b6230d474b8dad163a4f0c21e91fea833065465c4f2fa64e32e479781e9283237745fe4f2f9e5e5174727843d22024a3c99387e7197235ac568930b0e3636949e6934d1d9e378c7628feb1a8a36c474b8dad186a47ec58e8bb3278a4ee46738ebea6173cbc65c9327251e1f9c7f593cd18064c2c8dc8e4f1c8d517694793270fce32e498593cc9e5f46946e8910d1e5e4f3275ac00f1d693cbe797932719724a3c7678ad116724f1ca2e93870f2610f47478133238d3cbe797932719723dac5848ce300164a3c5688b39278e366c2a493a103ca3b349478ad116724f1c0f292209d9b10f47228e4102de51a47668ebf18e6242488e4f2fa64e4a3c65c8ecf16aa3cbc6168bbf175210f2797d32719723dac5848ce30f1e4a3c5aa8c2d087a3cbc5f3939b28d231d48b38bf697532ea47974bf79bea3902616d32719724a3c7228f611c8205bc6165327a51e2b448d28dd119962cfc99391a517ee332a993d10d0d862e1c6d28f90a8332c3c9a18cb897ef4a3c5688cf1097e1c6c9c68e45087a51747aa8b41203e0f8c91051fb9c8a46e47b091fb23b14e6e2b0846d16bd2ea628a9134965336946d7864b24854f5e6b893d7186a37c265cccb91c8a10f45948ba91972391421e939b1082393a5d4cba924414e6e5aa8cb91c8a10f46248b29273646946e8928f1b663cbc8868bf728323b9438d8f48a83332e4722843d283246946e8928f1972391421e8db31e5e44345fb932715a24884967871b1ea95066a0c922117ee4a3c8d28dd11972391421e8db31e5e44345688b29199633c49938b55189248dc65c8e45087a4a3c8d28dd11b663cbc38d910ca46f3d5491b87932772407c6b88b451be12fde65c8e45087a2ca48d28ccb251e2b445a08bef07c64882829d0530eca3fc27f5c8831fd52ca665c8e45087a4884594928f15a20f8c5a08cf5203d4f1e67a901e96534c9c65c91a51ba24a3c5688b291eaa3d249e38bf7221a2ce465f92cf0f26506480f8ee51a12118c8a74cbf99723914910843c97ef21049e68b551972391421e932716523d54727928f0fce4f1c7a48c491e9e15245fb928f15a233d459f83cb203d2fde6fa8bf71a8a35cc9488cbf179d2fde9dc8cb71dca3994a0c53c79c8a10f48d28dd1251e2d549d58d6f13961e7c73c904d11ce4f1c8868bf7193e15247919135244635149dd833b26754eee94791a51ba2))) (q (ReplayFast.packedGroup 6 0x30346e1863d1d2a392c7a98f4917722e146d686091bea34ec5cb8b0b248e34648088dfe981b370c9108c0d0c7a392c7a98f49177236b43048df51a762c2c6d34c0da51e38a471c93a7231a30346b68e8d22ca394a7a6c3331d2e3d328b2cb9925fa382c3b08f4d1ba62c246a88f5719a1374e6b688871e9a374c7da512fa23a2e5e9d38e391b5e2e5c4538be718ea35f48974bb99b863d4c5dc8f489c2738e48c68bbb096631d46be8ff11c263eca5dcd28f1c522ee48b28e39231a05542598e3f251e46342598bb922ca38e463a8d7d1fe226447248fb3166634546b68a971c9e33547298b8325fa4ea4a088e949c7f2eec2f28eef0f3a001c2d581cf1c22433c86890df1c7e3a5c84d904b1bb641347f8924b1ef230ac0348a97097e44ec8a18e4f1cda2594848876119aa38d47298efd2792484474a4e6da51e3fdc63885070da6194473687511c7a33548bc8e351ca63db45a7928b1ff24ff48f54ff7a51e42446c8876119aa4bf472992071d292ee68b28e3927f746346b88ded247631d473c8bbb0f3a4fea948c27d25d9335666a9232a3b731e48ed527d9bde38a271ccb551c713c4e18f8f129c7338e493e8e4f1e9e4a445dc8bb51d46370c7fb81551ea53fde7148def196e3b925dace291d4637bc7a48cb71dc92ee67148f4f25223a8c624927d1c9e38e46df8dc31bde2ee45f38fed190e36945da8e6b1e6a48cc83f8ee51c6a3d4c7fb8dc31ea633946a48ea31c9e2ee45f38c751aea40346e18f5319ca3a8c7278ad120de15443378b410f3e0f5473c88e7231a3bac5e5831d1ade3f22806d2db169e310c6b78d450f3e39e48068bff1812413a7fbcdf50a3a25847fb885d00d2329a5dacf4f25223a8c93e8e4f177231247f68e3918d34a3c79a93152466394a5e5d113169e416c5e58c6922193bae96d8e4ea62b34a45c19221063e45a293ed27d262a3d3a6e1cda516aa370c7758c491fda2ed48f68f5f26b648cc5c2810d04fa456a6e1cbb51b86484c8f68e8d0c7a392c5da8dc3254237d45aa8bbf226a405c9d38c1b1d521ebc8c68a85243a384c7f852139c9e484c9104bb596aa370c7a791ed1ebe4d6c9198be31dd62efc5da8bc7178644d47a791ed1ebe4d6c9198be31c9e405c9d38c1b1b863aa46248e8d0c7a367c9108e25150a3fc419989911c9248746d68f669dd7393c5aa9017274e36f460d8dc31d5231247af91ed1d1a18f47258e4517ce48847128bb3039222f42598ff10c06264477591671c9236bc6fa940b1e0e490c69d8e51168250b40d18ad11e563a646798b4ea02f370c751929b2441306e7a78dc325223a8c94d92209ebf370c7af8d71231a48840e491ed1d1a18f460d90171b863d7c8c68a011c2e43e280bc333202e1e7c7738ded1d5236949be5017940243e288acd7f1896385c88a9016a3db4a3c8f68f9d1ca635c46e18b551d5237b27cecf9d1c6a444c7638b5116a63cfc5c181b922d61bbc9104f9da51e47b46e192d31f3a2f5c7298cb12362463280bc79f1cf21e7482b8ef51afe4464a3b901700ee3eca8d8cdc31d5637b45d991b099634a3c63b91ed1f3a394c6e192d317ae37b6672918d183637b27ced2cf244147b66e18ea3253648825a7d11320b6332c5a791ed1cc53e7e7cf84d11f392cae4208c0e99ab4e4c66a4dc39b863a8c9d39221231a306c2598b2b1d1a18f47a48c771fe20ccc4c88e491c2232c49198d9f16aa3d3c75b8d37170a31fc8e08dc91c9e04341ce827d22b534de5f38bb11a6e463470b90f921323a3431e923317762f9c2f28eef1b5a3ce466a8c5b27262f1c7278f678f5e0cec7258f531ece37d4568892d1d32492c8c58cf317aa47ca79cc7612806359c3a88d5119a12cae94792211b863a8c60d93a7231a12cc6cf8b2b16aa2b4479c903f251e385c87c8f711ca540fe19980071fe22e0463a8bbb17ce179469b8f711dde394c87c903f13da31d45dd8b551e9e2f9c5f180231c9e3a8c9228e790f3a487454b9082a07f39e481f90830182393a79cce2915a248846e18ea318364e9c658918d096637bc7728e951e9231dc7f883331c2e492492590f917c21bbc5c1946f837245aa6e1ce29244246346f78dc318ee31d47a48bbb28de33945b48ee51c72417a6e1d221231a370c155935b1e7248cc5b4cf35170a34cc6de8b551e9e312462e8fed17622da481f4f39a51e39947294dc3a51e370c79c928f1b8651bc7a4935b24424b44729923309da22f47274f399e7251bc7a4935b2442226469992331a4a3f6436488bd1c9d3ce67328e52a5a322645c18d2922d151be714928f26b6488444c8dbd1bde18f4772946f1d1a2e147298f1316aa02ac7a78c5d24e1370e7149221113234cc6e18de51dae4b4479c8fa31db23e8c6de8c5d16aa3d3a76ccfd9246a3b649638e089f4738a4910918d13da370c6f28ed725a23ce444c8d33096637bc7728f491db23e8c6dd90c91b3a36947cf4ed98d9222f47274dc3a44246344f688991a6612cc4c88ff11b7e36941e78e4f0d923f646e18d151b7644f41ea90911b3a3e7a79cce291a4a347c74a8e089a033a64679946a9bf724046fd5011a72a04347f650178f3e385c6f293470666405a595d28f244246349678e53140243e473c8e1706662cac8088daf231a280487c8d712442340479c8ed91b5a317a680cdaf2442393c6808e291c9e) (q (ReplayFast.packedGroup 6 0x3acc5f08e7927553dde7228eab1c9618f471b8f7723e54ffe005878f1cf24ffa722ce451d5710f46e1d28f1b863aac7a9863d1d1a393c751934b28f6394a657c195195d3aae0aa8eaa98cb36146324e4f9c52370c7278def1c723b947a981551d5538e69478eab18ee38e46b693a71d964d2c6e192491ea618f48c68bbb1afa374c97e4be39afe3a42924c1551d553a463c78d6d27d63de47484e4f9c9e22f47554e4f9c9e49245f18b551e9d4926727924904fa2e148ae5249a51e4d2c7558dc31a42394c746863d02aa3d4a8f0ca4325e12e5e9138cb79cde400a9a5d34b117a3aaa9a5cdc3269632dc7a94ded970e4baa65bc1551d554d2e7148e4f26963aac6f7863d1dca4e4c7048d63196e3a8c63b8dec996f38a4727934b1bde32dc7724ec7a2263b1c5a88c0f169e2e1c4f591e1172d3396928878f1e6539c65a891131d8e39c26adcbff1ab641429a5d18d19ca4d2a738cc0f03362cf43618f90a32f3a5c70b9196a0df310c8378b4e9d573aac8c68e71249233fc71a934b2466316c67f8e351d1a18f47a48dc31ea63aac7518c751852329a63ace71231a12cc71c8e1706663fc463a8b5517cd316e76b8c5b18ba2d547a74ca7952e393a67fce2919fe46349248ca71ce23aac7518def1b8651ac9108eeb269631247728a971ea548867148b551e9e49247389221231a3aac7518e391bde3d245b48c7f1dca417c5dd4c4996aa312479a91111fd94d2e71c905f1ad22eec9a5923a99ff370c67f8e4f1eaa2ed471a8ca724422d041f191069eab2a5c7aa5107a20e407c6788b4e976b33fc7278dc31d1a18f454b8f5299ff49249108cff231a3aac7518e391b862ed471a8e8d0c7a3d4c7a48bb3168230a45cd8be71e9e4d2c6064bb5976a38a46d99249194e39c4910918d1d563a8c71c8def176633cc6148b9b1dd62f9c5a78bcb26964e8c7724bb596aa4924738918d1d5638e47a78c7f1776417c5da4c0d981a46949194c7f9c523d246e18f55249239c48c684b31d5638e46f78c7f18ea33347f88ee50666385c8d25249a51e49246538e71231a12cc9108eab1d4638e47298f2b1d1a18f47258f4917664c5494792491ca63a3431e8dc3152e3d4a98ace4f18524c5458f8b4107c62e6c6fa8be71b0a31d47f886031652396a98ad2db28d530367518d2d170a3174817811d24e14926755947b1d45329e9478e71231a12cc9108eab1d4638e46538e4f24923d2431e8b5316a23a3471a91131d8e303471492491e924c547388ca71c9e46342598eab1d4638e46f7933d1c2e0ccc7f88c751776417c65b8ee4981b394c6068f3f1c5218f46998def170634a47898b49063e43540558e0923164e546b28b811dca3d347f852499ce2329c727918d096648847558ea31c7230a45d99249194e393c7558ea318524c548c68e39267a4d2c5aa8be6a49349245cd8c4917ce3fb463a8c691fe2309c1995249a51e3a8c6148e3916aa3d3c5f38e9b18ea33347f883331d2e49246068e531eca48ca7c3c5f71f0d30365c18d2903723c4a98ad28f1ce2329c727918d1d563a8c71c8dc31ea63d5431e8c291d1a4c547298c0d26962d545f34e71a44246347558ea31b8636d4155881d1ea63d5431e8e71262a443a653ca972442370c5a88e411ea63d5431e8e8d1c6a444c76387c71082329c9bc911707c6441c5954c0d9ade48ea755ce391b864e9c7558d73181a463491084b3179e0cec6428e13082e047c2f2921d152e1e742d581cf1c823d546bc8e1117663fc46178c331b4a476419d8d731b0235148748fd10ea2102c84a51d99bea2c2c8ec4bcfa31a12cc7558d73274e38e45e7879d000e16ac7089099209a3fc46178c3318ea2eec89d85e5219e36046a2814121d2508c3b0875100823f72867ce29179e001c74b8e39231a12cc9d3879d1c223fc463a8bbb1ef217946158e7921f2434486781cf1c9e3aac94887051fee01a425f90df177231c485991430c7a2f84328875127914a467148def1b8639047a98f551bea4a447724bcfa31a12cc9108eab1ae64e9c71c8dc3179e4fec7148eab1c7235cc5e78e4f231a4e9c6f78dc30666180c84c8e9726762eec2f28f791e723bbc3828f530c7a3b949c98e08a7f73fc45c08c751b4a2eec2f28eef0e0a39047aa8df516164762606cb9f24413aae6e18eab1ea618f47468e351c8239147aa8c0d1c9e4e9c6de8e39231a48849fd83330c06264470890991c2e392486d90f91e0e334c7289347251e3ce497e5347977631d49a391671b5e37d469d8b0b1a0223ec67b8fe6a7f7370c7558f5524422ecc7208c0d1c9e36949fd87af1bea2c2c8ec53fba51e38a48c68e3909664e9c7f88c75177617946068e4f1b863aac7a9863d1d1a4fec90e8e53000e073c87290992136447471485e5045e328c28a9003279245ec6b387611fb9447684a87512791340669d911d1a013aae6068a971c9d3036606918ca677413499d4c0d9c52303479793a71c7237bc6e18eab09663a545a98b511d1a38d45998e291d2a3a3471a84b31d5630346f78dc319e63b9483f8f531f062ee2599cf5523723d2477293931c12359c4438761166639146d687430c1239446fa912f1e7e51ac3c68a4319de348c7d54b339c262ccc3a8879d21be4272679cc51172f4b6ca354f838c1236b47c18df528d634ec5cb8b0b19e63a6274ac4b31d56) (ReplayFast.packedGroup 6 0x3edc5a986091ff14536720914d0e362e0c94793eb00161e3c5848e491dde36b46788b4f067605048e38f6123fe120c511851d16a63e6468c8eeca29b1c6c8dc4d3d968234f25f7cf2f169e4ff45a98b3f17dd33c69698be3a7fa2d4a693cd271c9618f48dc93fd17c63edc5a98dad0a3e33c47d6808d1d7d38167518f9f22d636d4725863d1ada339471b910d171638147cf8ea322d645345d18ba51d56369c9674eab9ada33947558705259d45366cf8f9f1c9618f47518d6d19ca38dc886916b1b6a45347388b4f0e0a4f249f5800b0f1e2c247248eeea29b3e7c725863d1d4635b4672916b1b6a3aac5cc87052299381672086ef1d1a38d47028b3d053a3e447008e631e661b0c3f58ccb00161e3c58491c71c920cec7774e059c9618f46b68ce522d636d461c91b917324f2470593eb00161e3c7028e1121ba37448ce52cf9c9618f45cc916b1b6a45327dbcb99229939c65c58e4b0c7a3a3471a8e711f6e42043b6516b9e5e45ac9678f7f17fa2d445a752cf9c824b3c5a98b8328dd34f61f18beea2d73dfc797916b1a7a3904640cb83190251bc5a94d3d9efe2ff45a88b4e97c7312c5f14bfd9ada2ff41b5870500162c246718d3ca2d7392c31e8d6d187246e45c18fe916a22d3c5fe800b161238147ab8e491c4e382c704916b1c4a36444438cd127063f746a88ef7040e51f25a8cd2728253dfe7978e4b0c7a35b46728e37221a2e2c8b581b9102a2d4c59c8da51efd45366b68e0b229a002c3c78b091c923bba6ead3351baa2ff2595cb51165533a67228ce8981f2d446074e299c8a44a47144d419c5239146a0528fa51e3914718538d9c8a4e328e8d1d1251d4bf697e928ea7934f2471450d99c52391486c507f9c8a41fc7144eab9d5646ac9db4e1b96a2386a8cdcb5123353d867558f60a37339148dc4e4b9c8a392a729ce53251d3a3e7558e8e9c8339147204b5396a62d4479f4e099c1238a28ffceab23fd382e7058e28a47739149478e4b0c7a3a347294f9fa51e3914725863d1f3e48ec7cf8ea3278a39146b68db51c9618f46728be1232e35b487490f91cf24f7a91dce8d1ca64f146b48ca91b6a440c91d8e7900164c02874cd6d21d23cca8cbcdb5232e49147bc92891c8a35246b68ce5187235f47488d5b18f231f46a391b917fa4b6c5a75289a49e3adc9448dcca48b36d48d092449d231e7c87c8e909ef339146b68c391ef2417c00590dd1cf2381499a91b925b62d3a8cbd197238e35246b68ce51b6a30e4799800b0f1e3a5c73c90f9227e43746a59014a32f36d48d092449f3f4f149478e451d46392c31e8f9f1c8a392c31e8d6d19ca2f848cb9003140243a49805003a32e2e7c6a393009f3f32a47468e5327b23e7a70ecf4b22013e7e6b48ca9220648ec73c800b260143a65cf93a29a8f002c73c90f921b9465e8cb91a114022bac7128e26a32f465c5008aeb1a8d465e7978d6d248a465c9808e4516a22d4c72091b900161e3c5848e791c9243e499a8b4f271a3cfc8748dc31afe3bbc7da8dad10e23e7c2a28e1ca1d338947134d479c4a389a8cbd2451ada1ccc89f8e7900164c0280acd7f202a31e46ad52459c8a2d445a98d6d23723cbc725863d19ca38dc88692451ada4b5c61c9197000e4c046a4800b0f1e39e487c8c4321ba3bbc6bf86091a8e43a2922ce41242a301c79f53a3a1ba002a5a7ce451c9618f49d18b4ea34346846b68c391cf2491487c83f1229a381486e51a180164c02702cc7b1c092f8e7408be29eef3914725863d1eee4e8e7468e349d473a8c8d093a29b4f3aac6d686091b4d468672293c515a2392c31e91a1200646847228ad1271e39145688caf259e12fc7204caf9c8a4a3c6578d6d16123d5c0ca8d9324f14e3e72792cf097e3902801d0031bba2ff49c790031bba35b4799538f9d1a38d48f98e4f21aa2fbc5a0938ea34346848018ddd1c8a38a4725863d278a4562811cd812045468656891a116824f148298ad116824d1486a8e66a68b391494781951ada45345848f571b2649e2829ce4f21aa399a93cd2791c613bbe7d98eef1afa35fc5af85e521b9350e005878f1c22350c82951a19c8a38a4725863d278a46847228d9315a2392c31e93451ada35846b58e4f17423a0a9a2ce45251e06546c98e4b0c7a45345848f57268a39140aa91b8a68b39043778e4f24f24bf28d0d0031bba45669f593c8a4f30e4c20e92791fb94e8e7518db527464a3c7228ea31b6a392c31e81951d1a394c6b48e031cf2002c6e553a39c8a392c31e8eb317c239e49d14c81990234248ac4d15910e01bc7ee4da79b4e3d82751cea3278a34548d090031bba3cca8d0cb831b262b440ca914d23424d145be8b232069345668a9412a34306546c98ad1229a4d1486a8e66a68b39149478b091eae0654725863d23a20e4c20e8fdd1c9e49e674b83c70016221c08b9279202a3fd42c493449c9f32a49274ea39d464a3c7228e4b0c7a393c9ea8e8d1ca5393e73593c51c8a3664725863d1c9e46846b48195229a002c9ff8e7919524f649d151a19d6639e49d58f771d1a38d2751ce4523723a8c9e291a0a697002c9804ea39c8a4a3c725863d1d1a394a8d0d1a1200637749804e4f9c8a4a3c725863d1d1a394a8d0ce450cde35a45688195229a002c73c93f7255e39029eace451c9618f49ea91a11c6d32866b48ca09ea7)))) (q (q (ReplayFast.packedGroup 6 0xcec7b087051d7e2eb47204f39970a3a149358e091e72372299ad3351d36290c5a752f1a5e22d3c46a93351cf2379473788e700262fea5c8cca927b248ec5c88cd91cf2379473788e700264bc45a78d6f11aa2fea66cd23b266a4bc45a74d239aea1c6c8dc4b9197222d3c6b788d5266a39e46f28e6f11ce004c5fd4b919722348c5218cd9222a45725fdcbfb236e3ff2978ca4325e1362e6c58a012205362e6c58e351c9618f47464d8b9b16392c9e2927d1dca4a946b88a43169e235499a8e7911ce1e7413e93031c394a966dc8e4b0c7a4f1493e8ee51d0a382473592a51dae39e43ce83d51d76385c3cf8f2f19ce2cac811905726763ce45af52a5969e4bc65aa8b851a464bc466c92a525b63c2c8398656a6070cec9814e9b9d6e2e14725863d1d0a49ac7048dc905423a6c779820125e22d3a6bad23b1aea32a49ec8e4b0c7a35d474693c5277248ec8b78f2f1c9618f47468e351dc64f1493e8ee51c6e2e3c8dc8d411dae385c199846318ee3fc445e82c726424522935c10d1202456a6bad3b91aea48ea71bcf2f1c9618f48868e3726ee49aa6bad3c51aea3cbc725927d1dca18f47468e35181e369459e4d75a78a08147978e4b0c7a3a346ba8e351a8145be7978e4b24fa3b9471a8c0f22de3904231933100d23a3a59ecb3d170a38842318f8716a545be6078c071c422d4a6bad1b91ae2352476b879f07aa39e475d879d1aea415c4438f3922dd35d69288d7f18f6500c6ad8d7516bd3506725863d1a82303a9dcd3b9174a4e5a889d3c520fe392c31e8e8d1c6a2b44889934922192e965d28ad119ea2d728b7d16f16bd4e5e9cb8fc3277236d49e28e3320923f0c71991f101b648fc8dc8e790f3a4ee456893c520fe31446b88db515a235fc7d98eff1b5a3d8475a924f23b63732628cc511d7d4126568923f237247c483f8c511cf21e743cf904927ae477c4208ebea72f32a492751df9896389291fd1f11bca004c5ed8bdd0f3e414413c923e9f873f0c9e293b923be4e5c8dc8bdb17ba36d48fb879f20a24acc5688e4b0c7a507481e4fc39952493a807d3c520fe444c710910c9d034f1483f91131c5244329cbcbdb17ba36d48fb879f20a239e43ce8e1715a2392c31e8e6b272e3a0483f8fc3201d4e5e720939720463d8467c83cb167e407a9cbd07f170a33a49368e291c4e443467a905b167e4e5ca158feca7734ee45aa8e4b0c7a46045ee8bdb1c964f1431e8eb31bd63d4c9d5879f257a41427a9ce4b0c7a3a347294eb39c9618f47598f531c964f1431e93b3278a152423e8e4b0c7a3a3483f8e530cde4eac90f8b270f3e39e470b9013275639e43ce83d5210a35cc6258d7f15d63ecc02a838b22e1404e7fd83332026403a9d9d41d23713ace56893c51c9618f47598ad1278a4ecc7358ad11c9618f4746907f19d2394c5938e411c52443482d912b14863a129d9d03d2371460674691811ca5445610091b2a7732b449e28b9527722b445ee8bdb1c964f145ca8e3323e21e7c73c90510f3a44548f88bdb17ba1e7c8288e6f0cde220c56893b31cf63ffc8dc8dad0e0a36746d28f8d1c81445688a8d7b23722d045d9936507c64b747b08d0b1a2e3bfc9c694511dca2e14a36811d22a62d946d29242a22b47c46f2801317b62f743cf905104f235c4568923f237241fc25f8ffb18a2210488a8ebea7734ee483f8b851c9e1c6c8dc8b4125ba51b4685811d272a21048804eff9ae2259c77f4d7ba3e237940098279247d4f5e6b88e27220235fc7d993d70f5e35ea719ce4b0c7a3a3472951818cde2f6c5ee918127561e7c8288e6f08fa3ffc2a48e1706660f5471989cb1952440c6338c6b185546069e2907f1c9618f47468e3519522b44889910d22064d2471091b8a69341fc3378ad11c9618f473593491c5246048f993f71a8211f41ea841d1a69444e5c28e4b0c7a3a3471a911319ea416ca158b3f272e46ca8efce4b0c7a3a3472952bd95a2272c9d58e7911ce15243ce92bd1c821e4c33783d508fa422c70b83330f3e50747fd91b90f3a35cc5cf90231ec2477c5d88d7d2026440a6becdcd20ae35f46378fb49bd72b445ca907f19d22e146f58ad102aa39043c98cf516b937ae8dc8b4125ba3884a368d0b221a04748a98a4320b530ae7f88c2b1bd63fd25aecb3f203d50762a48d731d1a41fc72989cb275639e4473879d257a50745688e410b4a33e44178c511cf636b419d8b5ca83b3d840a0941ca57b35cc382896725793ace7598e3717c2436473c910d1ae219bc9fb8e211c5140f65a08cfd278a2e5483f8ce9170a38848868cf520b64e5c691942b148640f481d8e8525da466c88f8d129c532ce4714526d9afe31ec93691191ec2366c67c8b3f203d2c9e3378d7112ce4fdc3cf8e17164e403c7e1c66f1ae24fdc70b84b112ce1e7c59383d50aa211f418e8d351f86107428f8e0927263afa9e2d3c522d632a47cf8ea31c0a440c7f48db5174a392c31e8bef26de315c9e44fe9a2d632a48818ea31c9618f47cf8d931fd2474470593eb1ac21d84005878f161243447ab9383209e12cc6e04c57a7d6315c005878f1c224672702d16b1c9d34f63778e4097c734f45f1516ba78a3e7c751916b1c0a35b45d286ef1c822ff45f74d6d9c0a3a8c7cf916b1b6a3cbc6b68d93229a38147518f9f22d636d47978e4b0c7a2ff45a78d2727fa) (q (ReplayFast.packedGroup 6 0x440e98b9102a6034f1494d8e41173e4c040058e79234a4e8a8c5cabf262e3872863d3c51a662b448638e4111321e4c8c58b7d278e2b42799cb9f1ad23ccc82f93a29d6f313c75b4f819f0230f45a9527d9c9649f483f93bd1c9618f47468e531ad22f745ed93f70f3e39e4828800b032a372a93ed27d24763b9463d939b1c4e389498b8f4a98f7392c93e8ee518f64c5c9274bff91ce2ffa9cdce251ad235249cd879f0f1e2afc625910118f24b6c5a78ef307e2372a63ccf2f1c6e31e4725863d1d1a38d47128025157e312c8808ec718864d0c3cf4c79980e39029cdcc39278a49449cd8c7916be2f048e38c291739389671290571e5e392c31e8e41180e38dc61c8d6925ae38246ea8c591e6537569e28d1f25ae30e46b48d491e5e37549c48b4f231e4b4c2358b53078a49347ed91d71ec13896713905f1c49301e603921516a5415e25f8e3720ae3cbc725863d1d1a38d483791c51bda2d4a82bc5d32712417c82b4c7998f2360c6ad506f804a41bc73c800b26012ffe5ff8d5b209e321c602899722fd4bae71b92eb169d3e0647987eb1f0147169e291c52849312e6258e2498f7392c93e8ee518f6417c7128e26a0bf35a4155905f227a3c849c4513d93da44f263dc3a3237231ec6b48ce5187235249c48d5b1b063b2c60853899ad21e7c3c79388a5af30e46b493eb18b24b5a9fbcd6927ed4ef683f93bd1b7e392c31e8e8d19d2377471a8e53269639e472b8cf51c814ef69de8e4b0c7a3a3483f8e531942389c98b8f4a99eb2b4459f8cf5172a33f49e290251f5a4f549d08b87271630f481753d5a7aa443477e8ec320b53eb66958faca18f2f745ed8e570f3e41440ca90c6a77b4ef46eecad117ba2f6c9e28e4b0c7a3a3483f8e5326024d2c337878f078e377473c90511cae46a40ca847d1c822fc48048b6323720f2c6328dc3197131967b08c65245d2d8e5b18b61203d4ef656893c51c9618f4746907f19d2394c9a5866f1cf246a472b8e41277a2b449c5936b1c354ef69de8b871c3633d46958faca77b2b449e293bd1a1234ac70d8b39274230f47f09025280e223c99653bda78a2b4467e8b9519ea2cfc80f902507963eb470d8c3d205f3f84a03888f205d3eb62358faca78b4f149de8dbf1ade34845c491550156481a9e2d3c520fd4ef69de8e4b1ade4f148fe927d1dca2e246908e21240a45a425f8d3ca40b48147274e219ade392c9e2927d1c423b92902d3bd1e5e392c9e291fd24fa3b946b7920519023882902cf2f1c9635bc9e2927d1dca48149de8e4b1ade4f1493e8ee5255e2e245b78b411a42367ca098ead175e37ec08e8b9d04024552a09cd2128254abe9578e40a40b3b445a94c81990248145f18b4f06d635ca902ced116a5320672086ef190138866908f2f1c6e38849028b529c43388471b53bd9e5e392c6b793c523fa49f477293bd1c6e1c6c8dc50819712348490380ab210245529decd21240a118c9de8b529ae735cc7c790ef1b6a3d8481193f91d7147f68fe8ad11ade4ee45c491211682348490a8b8d16aa435467a901e971b34846fd8201171a2e765ce92b3207147f69dc91fd1add2d567568d5ca24335bc9dc8d93172a44845aa928f15a22cfc6ca8b4b257e435473351219ade4ee45c48d2122aa02ac90352bf9a42420684092bf178a44825a5ccf5167e2e246908dfb04022d2a9dcd3c520fd35be72593c51ade49f4772923b277236fc31e8b85246a4574725927d1dca35c47fd8dbf170a118c8ad89f516763f827fdcffb1c6d45767048d631ff638dc231915d22b604740868b3b253246cc5e6932c9cdf3bcc46a8e791bca39bc473801317f53fee6df92351c9618f470482a123c22d3c77988d51cf2379473788e700262fea6b7d3b91ade3fec80788830cde09e49e28d7520fe32a45ee8bdb1b7e392c31e8e6b246a38246b193330f3e0f546ed90511d7642241c4841d192e3f749d7908b1d163fd463791731aa2353c9ec8c8920ae225c53289f71f9e51da6b7d3b91b7e4f14725863d237235bc8fb8c0320fe48d47048d631be147de8fb8ca927b247dc725863d1b7e4f1483f92351c12358c7468e350cde46e45688bdd17b6380c3cf83d520a23aec1c4841d1fba324474592271d0243048898bf9164935be725863d1d1a394a807c66f278a35d483f8ad117ba2f6c6df8e4b0c7a48d48078e091ade272c9d5872b0f3e0f5473c90511d764224473847d0712487c97a8fdd192231bc9154c979922325c7ee4d759aea47c4714879e9aeb41fc5ed8bdd1ae24fdc3cf90511cf2239c1ea8ebb0cde36fc725863d1aea272c2a48d15246a38226bacad11b7e35d268ac3891fba26b497a4d759c9618f47468e351c4235d2714c7f710da2d7a9fbc66f15a24fdc90a8e409ff7392c31e8e8d1ca547de5688dbf1c964f1431e907f23ee259c7468ffb1c6a1e7c9d58e28a3ef36fc9e28e4b20fe48d48dc8bdd17b618f48fb879f20a247dc1ea8ebb1c2e1e7c6b88ad11c120e2420e8d1524da415a5cbce29172e4eaa714ce291aeb430488653b9a78a392c9dc927d24763b946ba8d23172208147258d8b1ae24f1493e8ee525e2392c31e8eb71ae24cd43cf83d51cf23aec3ce8f391cf21e74725863d1afe3ecc7428a4304fa2d3c19d91df22013a165c28e8524d63824a018dc89e73415c79c8a4304fa2d3c46a90231f82) (ReplayFast.packedGroup 4 0x49f49e28dbd1b3248ec93e8c031bad36f68dc8b851b79366693e93c51b2e366475b84ed1c3a4a6e45e91b925362a5c7204dbda53639026ccd27d1b32365c9e28dbd2536390491d8b8524f9366666b8e369b7b48ec93e8dbd1b31365e93e8d971c9618f47468e529d6f008c0d38eb6a46b392c31e92351c12358c15091e11cde2d3a6cbcd971a623cd26ebc2791c9618f491a8e091ac6067c6eb914109ea32da79ac71b2371365e9e28d971c6e335c79a80231d6e493a6cbcd311b2e4f1479a91b91b3213b40118eb7117a38726cccad11b32392c31e92351d1a382471a8b969b2f3664725863d1b7a365c746916e9b2f05548dc4cd799ae4f12698d3c51a62493a6ded3c51e6a2e1427680231d6e2a5c70e4b858cde15445ee8bdb170a4f146de8e4b0c7a49c491a8d971c12358ca00879f07aa37948288ebb211211f420e8fdd1a6a422c8038c9b112e45ca93ed27d247641fc7999301278a4a6c7209103234a4d0c3cf4f33a3723ccc8638f811b7e4f146998e4b0c7a462c29a8e4111321b247ec8d1f1a5638245a788d523453e0679990c71c6e3cbc7c08f33218e46e46b48c391a922e7c9e28dbd157e2e1c9b78aaf18ee4cf43cf8e791c2e2ffa5c3cf2f1c6e2e1c8dc93c5169e3ddc975925116a61e7c66791a523993e067208f812315))) (q (ReplayFast.packedGroup 3 0x4a5c6984db995a236e493e8e411a5a4f147c7831f167e420271bce3719ae2e2c75b831f249d39069e2927d1c8212fc7254e419cca3902725ce4b20fe365a5c5d27d17164f146948d5c9c973cbc71b8e4b180e39049bc80691d1d392e93e93c5237239940aa8e40a0ff41fc725863d24fa4f145c18c3915a23994720929717ba2f6c6c98e6b249e4c5ca1f8b9924624bf46c88e0b1ac24fac005878f161238448288f57083a3f749d78f191a9a3bd46a14d97a37249f49e28e6502aa390293ed3c524fa365c75b8d9909da210470e4d979b2e48ec6cc923524f9365e6cb93c524fa36f42768eb7253638726ded23b1b2e) (q (ReplayFast.packedGroup 1 0x4f1471b92971a6138de9e28e411c6e46e45c484ed1d6e0d4470e4b89a4fa39045c493c524e202aca1f4e37a4fa39049e28e3715a249f472093c51b72) (ReplayFast.packedGroup 0 0x24fa390479793c51da22d4a9e2d27d1c82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000020000040180011000000000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000020000040180011000000000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  exact peel_all [8,29,34,47,58,66,102,106,114,156,160,175,176,186,209,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
