import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4309289)) (leaf 114912724033613)) (.fork (.fork (leaf 55614063) (leaf 1262776220732490710621275799678)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 67627817787491)) (leaf 138004616012003)) (.fork (leaf 53332555767837) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 124807791796355)) (leaf 123710025179351)) (.fork (leaf 4522423) (leaf 56711925))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 443777786579)) (leaf 74225826193411)) (.fork (leaf 46734143692805) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 48934106603545)) (leaf 4497955)) (.fork (leaf 47834058006599) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 1109271653573455062323789299776)) (leaf 55056939)) (.fork (leaf 123709622509721) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1084509830141125496230477217846)) (leaf 4325661)) (.fork (leaf 1079557465668652625655670014100) (leaf 54483429))) (.fork (.fork (.fork (leaf 122) (leaf 836910939368709853920291733522)) (leaf 4309293)) (.fork (leaf 635) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 648721082183211673325238550535)) (leaf 58186665)) (.fork (.fork (leaf 56548065) (leaf 47832447000599)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 105015105904783)) (leaf 53332287299617)) (.fork (leaf 1158785629363652716749034520660) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 16408554645524209763)) (leaf 4587989)) (.fork (leaf 99515801968661) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 53332555702301)) (leaf 139104127393965)) (.fork (leaf 4276533) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 51132727140421)) (leaf 4440531)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 57285435) (leaf 53025075)) (leaf 91819355463811)) (.fork (leaf 132506789388457) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4227369)) (leaf 87421443301511)) (.fork (leaf 4235779) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 57056031) (leaf 141303419248833)) (leaf 35737416605713)) (.fork (leaf 4424161) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 100615985504407)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 67626206978075) (leaf 53975463)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4538837) (leaf 461630923525)) (leaf 931005867666333555936184696888)) (.fork (leaf 29138736029701) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 109411541508227)) (leaf 443509318355)) (.fork (leaf 4473267) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4571543) (leaf 643)) (leaf 970605442699177659059233914888)) (.fork (leaf 140204713140347) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 441898509007)) (leaf 54876693)) (.fork (leaf 469013799703) (leaf 460288582399))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 58384737)) (leaf 1153833264669796396540917596242)) (.fork (leaf 132505178595533) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 119311307448473)) (leaf 114912724066449)) (.fork (leaf 141304358969569) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 437468783299)) (leaf 435857973953)) (.fork (leaf 123709622493385) (leaf 4210947))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 140200686117023)) (leaf 4505993)) (.fork (.fork (leaf 58384665) (leaf 4473257)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 56679153) (leaf 85221748859011)) (leaf 131407143362735)) (.fork (leaf 121509793800269) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4489645)) (leaf 35737953542169)) (.fork (leaf 1049843277800734667185862017064) (leaf 4276553))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 29139004465157)) (leaf 4571535)) (.fork (leaf 101716973658265) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4473337)) (leaf 139103322218701)) (.fork (leaf 44535388905489) (leaf 53746059))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 68726792429613)) (leaf 56138415)) (.fork (leaf 583) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 454113813233)) (leaf 122608365592731)) (.fork (leaf 1005271995260933923337441165334) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4260113)) (leaf 54335955)) (.fork (leaf 940910596906454227163330347068) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4555259)) (leaf 141304358772929)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 106115288703129)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 136903762043093)) (leaf 140200686117039)) (.fork (leaf 4374813) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 55237185)) (leaf 4260193)) (.fork (leaf 55528894341157) (leaf 4374825))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4268551)) (leaf 455590388467)) (.fork (leaf 4424105) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 55974555)) (leaf 1015176725534081272640691126410)) (.fork (leaf 92918464454791) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358443)) (leaf 250)) (.fork (leaf 138004481728715) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 438945358537)) (leaf 46843117578)) (.fork (leaf 112707257344069) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 135805726941411)) (leaf 24740957888517)) (.fork (leaf 68727329169461) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4374811)) (leaf 4407703)) (.fork (.fork (leaf 4489697) (leaf 4456849)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 136904835915945)) (leaf 473443525411)) (.fork (leaf 118208171548823) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 443375084243)) (leaf 4407783)) (.fork (leaf 990414902064898750246514917392) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4538779) (leaf 4506057)) (leaf 125909315919971)) (.fork (leaf 4432411) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 881482221023039860632889884708)) (leaf 44535388905541)) (.fork (leaf 70927023349823) (leaf 55777923))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1064700371882249584611597336622)) (leaf 53332287332425)) (.fork (leaf 53959077) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4440571)) (leaf 436126442177)) (.fork (leaf 127007083520135) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4456959) (leaf 1129071441495734758279226654792)) (leaf 673482905652448238364382052360)) (.fork (leaf 103915460059181) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 53385567)) (leaf 54303183)) (.fork (.fork (leaf 107211712913411) (leaf 138003542139035)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4538831)) (leaf 85214231765019)) (.fork (leaf 137997098901619) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 57072417)) (leaf 136905775440087)) (.fork (leaf 34636696870935) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53762445)) (leaf 67626341195803)) (.fork (leaf 55530505150469) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 39058595863)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4210971) (leaf 4210983))) (.fork (.fork (.fork (leaf 435992208065) (leaf 125908377215173)) (leaf 4571537)) (.fork (leaf 53332287348809) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 87421577420827)) (leaf 121510330736837)) (.fork (leaf 45636067449) (leaf 44025258081))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4292941)) (leaf 57269049)) (.fork (leaf 132507057627309) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53331750363153)) (leaf 57645927)) (.fork (leaf 134704738771141) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4563499) (leaf 34636696870927)) (leaf 1109271653573455062324326301760)) (.fork (leaf 57416523) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53286355050)) (leaf 53332555767885)) (.fork (leaf 4522451) (leaf 4227345))) (.fork (.fork (.fork (leaf 4374827) (leaf 54843921)) (leaf 4301323)) (.fork (leaf 1059748007188411278803332268172) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 139105067032699)) (leaf 57088803)) (.fork (leaf 141304358985951) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 106115557138605)) (leaf 727958917284696619459446849542)) (.fork (leaf 56908557) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 92919001325703)) (leaf 141304224555201)) (.fork (leaf 439213826761) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 732911281978543932467369508872)) (leaf 476799378221)) (.fork (leaf 4522421) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 137997233135739)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 31339772813353) (leaf 85218258296859)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 673) (leaf 21442020302851)) (leaf 461765157637)) (.fork (leaf 136904298930329) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4588003)) (leaf 57730333810761)) (.fork (leaf 4571529) (leaf 47245819920))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204310323383)) (leaf 4473301)) (.fork (leaf 935920755438411884356153589818) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 85214097530899)) (leaf 4587977)) (.fork (leaf 42334217707533) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4489723) (leaf 990414902064898750246649167888)) (leaf 4456953)) (.fork (leaf 18143888236565) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 140202833862863)) (leaf 120407194820635)) (.fork (leaf 53008689) (leaf 4522487))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1158785629363652716749034913876)) (leaf 4325655)) (.fork (leaf 970605443289509498214958530568) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141303956250849)) (leaf 54494462076)) (.fork (.fork (leaf 7194383321030331514884) (leaf 55531042086981)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4506097) (leaf 70927023808609)) (leaf 111610833232003)) (.fork (leaf 4424133) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 56154801)) (leaf 693292364427837485998026178568)) (.fork (leaf 48051224604) (leaf 4555183))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4465183)) (leaf 463241732871)) (.fork (leaf 57039645) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 47830836387863)) (leaf 688339999733990172990170652690)) (.fork (leaf 106115691372719) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 112707257475149)) (leaf 112707257376845)) (.fork (leaf 655) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4325753)) (leaf 629)) (.fork (leaf 4489725) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 119311441666201)) (leaf 812149115899509319876720771140)) (.fork (leaf 732911281978543928618877485064) (leaf 119310501748873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440541)) (leaf 5014110)) (.fork (.fork (leaf 4325683) (leaf 103916265447477)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 2163392811492445440261135065858036871672676356)) (leaf 58383297)) (.fork (leaf 4358441) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 35736342749209)) (leaf 1143928535060736335292688089166)) (.fork (leaf 99509896388629) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140202699514015)) (leaf 4456945)) (.fork (leaf 4555201) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 57809787)) (leaf 132505178546321)) (.fork (leaf 1064685864255900868649226977326) (leaf 681))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4587987)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4243741)) (leaf 4522491)) (.fork (leaf 56187573) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4538769) (leaf 112713163448397)) (leaf 121510062301261)) (.fork (leaf 1129071441495703231432567619656) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 123709085573325)) (leaf 29140078370853)) (.fork (leaf 1252872095844639916863203786938) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 577)) (leaf 56892171)) (.fork (leaf 1228113899115946189564484649072) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4522453)) (leaf 439079592649)) (.fork (leaf 44) (leaf 4571545))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374849)) (leaf 732911280207620468745741565960)) (.fork (leaf 665) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 26)) (leaf 52822711)) (.fork (leaf 58203051) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 56367819) (leaf 812149115899509319876720754696)) (leaf 871577492225609516479488393296)) (.fork (leaf 4522457) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 625)) (leaf 39035280089091)) (.fork (leaf 31339638497305) (leaf 4424081))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 1188490447982663666200514658400)) (leaf 4506063)) (.fork (leaf 55401045) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4391293)) (leaf 68726792233005)) (.fork (.fork (leaf 4424177) (leaf 657)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 475054334761) (leaf 4555241)) (leaf 985462536780692576485103419406)) (.fork (leaf 120406926319643) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 40266702889)) (leaf 69823350956063)) (.fork (leaf 136905641205941) (leaf 58384695))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 135804250415303)) (leaf 31339772813337)) (.fork (leaf 130) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 101717107974297)) (leaf 46732801122309)) (.fork (leaf 53330676293661) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1247920940039705221737177874552)) (leaf 139105067163771)) (.fork (leaf 105015642808479) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4489713)) (leaf 4588001)) (.fork (leaf 4374789) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4391269) (leaf 633)) (leaf 1178595087991454503742496538716)) (.fork (leaf 4538783) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4522393)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 841863304062557166928214392852)) (leaf 172))) (.fork (.fork (.fork (leaf 4292893) (leaf 4571575)) (leaf 4596271)) (.fork (leaf 110511187435657) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 57990033)) (leaf 1084509830362490931464203714614)) (.fork (leaf 137997233119323) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 120406926254107)) (leaf 792339655980340863884071403552)) (.fork (leaf 48933703852101) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 990405230067978467210733617168)) (leaf 55253571)) (.fork (leaf 444985893593) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4325659) (leaf 141304358904033)) (leaf 85218258313243)) (.fork (leaf 473577759523) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 114912724066501)) (leaf 67627683438675)) (.fork (leaf 53823291506) (leaf 4456897))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 132507057823917)) (leaf 4211007)) (.fork (leaf 4227373) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 53332555735117)) (leaf 53331750395977)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 112705378295877)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 42817151055) (leaf 127005338443943)) (leaf 4210959)) (.fork (leaf 130303739076653) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 66526963769429)) (leaf 846815667870933741150711365654)) (.fork (leaf 4440475) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 69827109511223)) (leaf 4227357)) (.fork (leaf 4506001) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4473305)) (leaf 58384717)) (.fork (leaf 4473321) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 5021876)) (leaf 599)) (.fork (leaf 85214097530891) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 46574649350)) (leaf 47833655336967)) (.fork (leaf 1143928535577249675705230868558) (leaf 442032743119))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 57432909)) (leaf 1064700371882249584611865968782)) (.fork (leaf 80814775779332) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 127004935774343)) (leaf 99509627953173)) (.fork (leaf 4276503) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4260137) (leaf 56875785)) (leaf 42336097181701)) (.fork (leaf 4506031) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55630449)) (leaf 136904298930377)) (.fork (leaf 117111747322053) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 132506252353737)) (leaf 72018749874179)) (.fork (leaf 100615985488007) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4358523)) (leaf 66526426865737)) (.fork (leaf 132506789404841) (leaf 4473289))) (.fork (.fork (.fork (leaf 54352341) (leaf 46173003905)) (leaf 140204444672231)) (.fork (leaf 4424129) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 53328528744465)) (leaf 4342043)) (.fork (leaf 4588017) (leaf 4456873))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 127005338427527)) (leaf 4325657)) (.fork (leaf 434515632827) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 132506252353741)) (leaf 468879565591)) (.fork (.fork (leaf 17043571204103) (leaf 70926889590881)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4227425) (leaf 469148033815)) (leaf 4473241)) (.fork (leaf 99509359501333) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 50064736314)) (leaf 70926620958785)) (.fork (leaf 647) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4260135)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 140204578824415)) (leaf 52229017165851)) (.fork (leaf 453979579121) (leaf 53002939))) (.fork (.fork (.fork (leaf 58384681) (leaf 46734412161093)) (leaf 4391251)) (.fork (leaf 76425118900227) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 66524279136309)) (leaf 136904835801289)) (.fork (leaf 53332689936415) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4571561) (leaf 58384705)) (leaf 4268551)) (.fork (leaf 35737953558581) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 70926620958809)) (leaf 127008023044231)) (.fork (.fork (leaf 4374801) (leaf 4489665)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 53598585) (leaf 140204578889967)) (leaf 653)) (.fork (leaf 70927023825015) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 136904835670185)) (leaf 69827243532351)) (.fork (leaf 64328477483107) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4440523) (leaf 99509896421429)) (leaf 87421577486363)) (.fork (leaf 138003407855771) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 466060649233)) (leaf 70926889607285)) (.fork (leaf 673482905652448238364382035976) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4407727) (leaf 35736342732825)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 123709085556937)) (leaf 454248047345)) (.fork (leaf 53332690018391) (leaf 39192829977))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 99517815234611)) (leaf 119311441764553)) (.fork (leaf 54532587) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 42280214599)) (leaf 139100905971885)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 473711993635)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 673482905652448238364382052364)) (leaf 4407799)) (.fork (leaf 4325697) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 52642485)) (leaf 727958917284696619459513999394)) (.fork (leaf 575) (leaf 4440517))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 66524279119897)) (leaf 53582199)) (.fork (leaf 4243835) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 30239321546759)) (leaf 4210987)) (.fork (leaf 21441483431939) (leaf 4342113))) (.fork (.fork (.fork (leaf 42145980485) (leaf 72018481422339)) (leaf 4325755)) (.fork (leaf 931005867408065628105368862776) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 107212249784323)) (leaf 58384685)) (.fork (leaf 4407767) (leaf 55990941))) (.fork (.fork (.fork (leaf 4506083) (leaf 713101823203226734181224775704)) (leaf 35736342700049)) (.fork (leaf 80823433846787) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1188499817268455151218130681952)) (leaf 53778831)) (.fork (leaf 130303739125805) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 139104664461493)) (leaf 4571547)) (.fork (leaf 68727597867061) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1257824460501553204927940493436)) (leaf 140202833862815)) (.fork (leaf 58384725) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 47380054034)) (leaf 54680061)) (.fork (leaf 871577492225609516479488393248) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1049828770395719859609753681960)) (leaf 965653078595662189055595044870)) (.fork (leaf 100617059377319) (leaf 4424141))) (.fork (.fork (.fork (leaf 4456857) (leaf 16516641038191779955)) (leaf 136901614280857)) (.fork (leaf 101716972740661) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 42334217674757)) (leaf 469282267927)) (.fork (leaf 641) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 1105924)) (leaf 57727649128487)) (.fork (leaf 4210967) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1158785629216065251710269030484)) (leaf 35737416605737)) (.fork (.fork (leaf 53565813) (leaf 871577492225609516479219892256)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 16084304263614980227)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4456905) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 53332690001999)) (leaf 45501833335)) (.fork (leaf 4587981) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 4555261)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58384761) (leaf 59930430972003))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4260111)) (leaf 464718308107)) (.fork (leaf 53205321) (leaf 4456919))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 137996964618331)) (leaf 841863303177095435342177665044)) (.fork (leaf 53331750035473) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4292897)) (leaf 4260161)) (.fork (leaf 57105189) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4571585) (leaf 118207768879239)) (leaf 41877512257)) (.fork (leaf 1228113899115955198964373258352) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 138004750229731)) (leaf 457066963705)) (.fork (.fork (leaf 54663675) (leaf 140204577906811)) (leaf 58384727))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 457335431929)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 140204444672215)) (leaf 43432789811215)) (.fork (leaf 4292907) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 140203907735783)) (leaf 46440415236)) (.fork (leaf 85214231748619) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55531042054213)) (leaf 98416693764227)) (.fork (leaf 113811198697607) (leaf 43085619283))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53332287234073)) (leaf 70926889394241)) (.fork (leaf 4211023) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4358445)) (leaf 53330676293649)) (.fork (leaf 66527500738601) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4309321)) (leaf 106115691372703)) (.fork (leaf 138004481663099) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 67627683438643)) (leaf 4407759)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 109410601984131)) (leaf 56859399))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53331750395921)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4243717)) (leaf 58006419)) (.fork (leaf 140203907735727) (leaf 53401953))) (.fork (.fork (.fork (leaf 53926305) (leaf 4440525)) (leaf 136903762026697)) (.fork (leaf 4473315) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 762606125262424593148619816980)) (leaf 128104447402121)) (.fork (leaf 812149115309177476872504115208) (leaf 475322802985))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4440501)) (leaf 452368769771)) (.fork (leaf 70927023611969) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 14844950634499)) (leaf 51944013910)) (.fork (leaf 443643552467) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1228113899115955198962762645616)) (leaf 39033669476355)) (.fork (leaf 56531679) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4456951)) (leaf 68725718556749)) (.fork (leaf 4243837) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 54696447) (leaf 4522395)) (leaf 64328209031237)) (.fork (leaf 4210951) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 127008828350631)) (leaf 4456961)) (.fork (leaf 70926889607261) (leaf 133))) (.fork (.fork (.fork (leaf 4424185) (leaf 737863646672391243276268879882)) (leaf 58384669)) (.fork (leaf 4424149) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 119311441764563)) (leaf 4309253)) (.fork (leaf 4276505) (leaf 4440451))) (.fork (.fork (.fork (leaf 4325695) (leaf 4366867)) (leaf 53331750412365)) (.fork (leaf 30238247673863) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53221707)) (leaf 123709622509769)) (.fork (leaf 123709890896077) (leaf 4522489))) (.fork (.fork (.fork (leaf 53017886822) (leaf 931005867666333557036501762104)) (leaf 4342019)) (.fork (leaf 615) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 72019286777859)) (leaf 66526426767385)) (.fork (.fork (leaf 140202833862871) (leaf 136904835899561)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 54139323) (leaf 141304224686305)) (leaf 673482905652376172523805573128)) (.fork (leaf 4432411) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 85222151577731)) (leaf 56171187)) (.fork (leaf 53795217) (leaf 4358465))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 58039191)) (leaf 69827243728959)) (.fork (leaf 4497955) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 16084238292916330507)) (leaf 132507192058031)) (.fork (leaf 623) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 55040553)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4260169) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 970595771292620742025836265480)) (leaf 45631544647683)) (.fork (leaf 53330676293663) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 70927023824991)) (leaf 55433817)) (.fork (leaf 437603017411) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136904298930391)) (leaf 136905372803303)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4407779)) (leaf 4309291))) (.fork (.fork (.fork (leaf 470893077275) (leaf 15971647750865510403)) (leaf 53942691)) (.fork (leaf 52212482138) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 45099130993)) (leaf 127008023060679)) (.fork (leaf 127008828317795) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 18144022454287)) (leaf 14844816416771)) (.fork (leaf 48934106505241) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1109252612881106658073752371264)) (leaf 124808194449539)) (.fork (leaf 124802288099427) (leaf 4211015))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 57219891)) (leaf 4227333)) (.fork (leaf 112711552868493) (leaf 668530540958600925356526526474)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 72019286745091)) (leaf 110512261111943)) (.fork (leaf 693292364427837485998026178580) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 51129505521691)) (leaf 56351433)) (.fork (leaf 72019286728707) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 92919001391241)) (leaf 96217938911367)) (.fork (.fork (leaf 123709622493337) (leaf 585)) (leaf 4538755))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 445120127705)) (leaf 4399639)) (.fork (leaf 123709085556881) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 112705378295821)) (leaf 53331750412361)) (.fork (leaf 4530727) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4407775) (leaf 4456841)) (leaf 470758843163)) (.fork (leaf 4358501) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 99517816152117)) (leaf 137997233119347)) (.fork (leaf 141304224751841) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 48934106112023)) (leaf 4555235)) (.fork (leaf 58399683) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 16516702610843853027)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4325729) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 55220799) (leaf 66528305913909)) (leaf 122606218076311)) (.fork (leaf 4391241) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 931005867666333557035696324664)) (leaf 4506061)) (.fork (leaf 4292909) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4227393) (leaf 4563499)) (leaf 30238650343447)) (.fork (leaf 4407711) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127007486189767)) (leaf 4530727)) (.fork (leaf 140204578660475) (leaf 56498907))) (.fork (.fork (.fork (leaf 450892194535) (leaf 125909316690019)) (leaf 132505178595473)) (.fork (leaf 473846227747) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 841863304062557166928214507588)) (leaf 35736342749201)) (.fork (leaf 131403384971431) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1010224360840251973481320742936)) (leaf 69823350956087)) (.fork (leaf 83022322917507) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 767577834835439091427274276902)) (leaf 4456879)) (.fork (leaf 128106594902153) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4440533) (leaf 54499815)) (leaf 96218610196615)) (.fork (leaf 24740152582149) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 135805324288227)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 57465681) (leaf 33538661785629)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4506029) (leaf 4424089)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 139103322218709)) (leaf 87420906365063)) (.fork (leaf 57662313) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 693292363247137775041065943048)) (leaf 123710025162911)) (.fork (leaf 4555177) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 43891023967)) (leaf 129208120270947)) (.fork (leaf 105014032031895) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 55450203) (leaf 1049843277800703140339202981928)) (leaf 95115071070253)) (.fork (leaf 1188499817268455153417153937504) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 67626072694811)) (leaf 4276521)) (.fork (leaf 66526426865689) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 49796268086) (leaf 110512261243017)) (leaf 110510650499207)) (.fork (leaf 57449295) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 673482904471784551806394269704)) (leaf 645)) (.fork (.fork (leaf 4276601) (leaf 4555257)) (leaf 4325717))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 649)) (leaf 52231030431771)) (.fork (leaf 437334549187) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 76424849481731)) (leaf 639)) (.fork (leaf 1247920940039705221736103870584) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 48453926946) (leaf 464584073995)) (leaf 4522465)) (.fork (leaf 136905372803273) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 451026428647)) (leaf 53332690001951)) (.fork (leaf 4489679) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 4473303)) (leaf 132506789159081)) (.fork (leaf 99517816021045) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 43435608825863)) (leaf 822024830477183337389646970892)) (.fork (leaf 4473319) (leaf 4243813))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 56515293)) (leaf 113811198828687)) (.fork (leaf 134705007239381) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1025081454921766890906921844766)) (leaf 99517413531813)) (.fork (.fork (leaf 130307497500845) (leaf 56924943)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58219437)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1163730740281207899548793618518)) (leaf 4440573)) (.fork (leaf 464852542219) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4571523) (leaf 57629541)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101716973494325) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 78624276406403)) (leaf 98)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522493))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 34638307581975)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4538849)) (leaf 131407277777123)) (.fork (leaf 58022805) (leaf 57826173))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4571567)) (leaf 141304224751809)) (.fork (leaf 792339658304644129070137081888) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 478275953455)) (leaf 1168690358493065901385463300184)) (.fork (leaf 51407077454) (leaf 5021748))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4325653)) (leaf 990414901474535384244131266576)) (.fork (leaf 141303956250817) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 43431850270727)) (leaf 955748349207967563039883952259)) (.fork (leaf 50601672770) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 58384741) (leaf 137997098901595)) (leaf 4407803)) (.fork (leaf 455456154355) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 688339999733990172990103502854)) (leaf 4588031)) (.fork (leaf 457201197817) (leaf 4391243))) (.fork (.fork (.fork (leaf 4587983) (leaf 113810124972175)) (leaf 473980461859)) (.fork (leaf 48856629288) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 130306155323469)) (leaf 66527500640329)) (.fork (leaf 57613155) (leaf 58384765))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 7129)) (leaf 15976151900248694787)) (.fork (leaf 35736342732817) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x300e5d789a3175930065d7830317592ffe5d789e317592ff65d7828905692fee5d7876f05692a5654a8bae97f32ebc1508bac97ef11345d74bf581a22eba5f9c9b1175d2fc63418bae97df0c445d74bed8ff22eba5f5c6bb03c52fa6334851b0ae21d2c13088a5029a2124468842b00f92ee65dc812297cf1f7415f4be5975a205c1d8886d0c9e2f8e00a8bcf870e140a5d0cba1173a27fc01b857f05be0bb413a81850d922e9a5e6c36915f22bdc5798bcd0eda26cc2c98a3d17821a6c5e784c897bf2f145df852710a2266405e859313a22eaa5f0cb5911721a0429a8bd90b2e10e45f08b9d13fe2e845ab8275030a2f5c3648327174e112c17683790afe11e4147812717bd2f8616f83b7156a0bb25efc4f303f52f6644c8b5717b12f76141876b16862d1c44f4bdb91322f6648181fa97af2e744ff8ad515a209d40c286c917492f565df8a7514e629b45ea8a7314da2f341524bd593662c7415286210dba02f25e9c99917a3164c4e84bcf91f60ff25e6cbbf06d202f43b686dd0b2618844e88b1f04962ec25e5c5d90b2e10e455a83b705d92f2649a861505512ec64b08bb1146628d446e84c9010a11d25d8cb9b112603cc3d8808511ba28e42644bc7977e2f1c29380bd1762299c1524bb18ce2149c4cc8593017a21445d84bc7977e149c05e8a6b05492f163388bbf84162f0e40c824b12c22f045e18a3514722efa5e1cbc3058a1cd440c832f049626cc0428af509912f0e079847511262e6c51988dd15de2bc426489b30c860cbc39a4bc1946e28ec5dfc9f3173623745dec7b111252eee16f83b708712ee62198369020e1d3c4fb85b301aa251c0748882976f10cc5908a11006a18345dac62114ce0a925d9c3fd09912ec63108bab163e2744264824b01092eb64ae8bac975f18fc5d6c74d08292eae5d58a6705492eae3108b1d054a29a44d94ba9884a2b343b04ba7959e2b4c5d2c42516fa1d825d1c2ed159e22e45bf84249743261c5cfc91f173b27fc1ab4b9b8d7616aa5ccc6cd0a912e5e4218548972b06242a44b93924615225c8c2790a912e3e3ad8548971b00ec2a44b8b8d1e15225c4c2350a912e1e2a483eb03812e162a482b703812e0e2a4879b03812e062a4887903812dfe2a4854d03812df62a4839103812dee2d0862c96f3087c3164b7787b218b25bac05d0c592dce4f6862c96e31e5c359854896df1e5c1a4854896db1e5c415854896d71e5c280854896d322ec3cb4b6783fa1e5a5b2c0410f2d2d8e4e4879696c3203c3cb4b5f89be1e5a5aec7a50f2d2d6e379879696b31e5c0d9845e96af1e5c153845e96ab1e5c227845e96a71e5c4db845e96a31e5c3fe845e969f15240ee80de969b15241d180de9697152400d80de9693152450c80de968f1e5c3d0838c968b1e5c233838c96871e5c072838c96831e5c440838c967f25e43164b3d877218b259dc62d00720ad259cc62d063a0ad259bc62d04660ad259ac62d0e460ad2599c62d07d20ad2598c62d00ea0ad2597c4f101bd2cb60af80de9657175c06f4b29849e037a593c44901bd2c9606f89ad10e92c8e06f830d10e92c8606f84c510e92c7e06f88d910e92c7606f85a310e92c6e06f87a707192c6606f846b07192c5e06f80e707192c5606f888707192c4e1b3862c96230e3429280de961f0e340cc80de961b0e3449880de96170e3430580de961303c41c64b0791220e32582c56107192c0e00e838c9603286c1c64aff8dce0e3257ec37707192bee42f838c95f30e34469800095ef0e3410c800095eb0e341e9800095e70e3402c800095e30e34356800095df0e341a1800095db128c0e04aeb8b0e0702574c1f903812b9e4e381c095cb0c8c0e04ae385760702570c79f03812b7e23181c095bb0704515854895b7070437c854895b30e140e04ad78382252c2a44ad583820ab42a44ad38382115c2a44ad1838226fc2a44acf83820c642a44acd838220142a44acb8382206c22f4ac9838213b422f4ac78382240422f4ac5881a0ad2561c09905692b064b882b4957f14ec22f4abd8c3e117a55dc2a308bd2ae63c5845e956f117c2d48796956b117c1338796956707040948874956307044678874955f07042cc8874955b070410888749557283c15a4aa982d20ad2553c5e105692a963a082b49547102c15a4aa1856a01e43164a9f8c620ad254ec2b50a9e18b254dc2b5038e18b254cc2b5001218b254bc2b501ae18b254ac43505692a4e29788749523068443a4a8f927221d2546c29910e92a2e3c088749513110c43a4a87819221d2542c9a710e92a0e4f3887495031abc43a4a7f868a21d253ec8750e8a037a53dc875012a037a53cc64d10e929de43a87bd01bd29d643a80fb01bd29ce43a856d01bd29c643a83ab01bd29be43a802701bd29b643a8a0501bd29ae43a835d01bd29a643a884501bd299e43a851901bd299643a84c70001298e43a81330001298643a88db0001297e43a85a7000129760a882b494b723cc15a4a598b920ad252bc2450569295639682b494a70fdc15a4a51800201fc43a4a4f800218ec43a4a4d89ea0002525c905000129262ed8000948f094c0004a458e7a0002521c001115e0e32520c0010b020e3251fc1f5000128f60008807071928ee00088e7071928e600085bd071928de00083e7071928d60008073071928ce00089530719) (ReplayFast.packedGroup 6 0x11e41bc8681089614d419388991b221cea6c2cc991b0934ae2ad8d2a9a5306dc6944ba19742007a5e2c26d178935566aa829e97472e8c2794bcd99f20ac25d2c515174936266c488ac9a7b267c50982ec9a0308042e3846d07061e3c3ff83e30a1e340469e82db0e56164c2c482bf19de32fc5e64d9f857e36762c4872a9b3731b45bd8bad116633f41728d99870e16126cbcc670c9e21cc6cac82d1b2712dc0014ae799461b5c57381ee9b232e045c3842505da22e42fc870b0936284c4cf4d8f934a07dc67e4d8d909210aa6c5c5050f8136263b08d87907e1d5a6c2cac7159200126c1c0cb1b0304e41c74d7f992e34ca680cd01178935f61c3867c9ad32b4c5c08b85170e10943b08d6911712e9e28a84210bf220fc5d34d7b89362e9621085f9107e2e926bcc9dd04a207ea6bbc2970cbd35d664887129ae70e1c4b74cb7996e0bb26b8c2db0db935be0a6807d0a0a09fc24386d29a6b34d41764d6d8a0a121a681c7d50e3535263698d489a172f146858bc31a061e326b5c297135135a665985970bf210e424d86de9acf1c2c39d4d658872165a67fccff128d358e63688b29a072ecc681837e9767310c5d94d61999e1bf26afc3e11abb0ea41694d5b85b604ec03585f09ab304ec03589169aaf26bc4f74d55943e2e86165816117472e8c5d0828e9a8b02d44248d451149354e36987649a7734ec2f84d518da60f6c6a7c5e7090d35360268d4b9a3a19f25edcbdb10c600fa6a4c27f00f92e7e1db8b9f0161351e49b87e89a8b179c4888487029a1b4c6a0827f057a01f26a1c52d0d6935064e28baf0d2134fe3c787fe9a7b26642938491122e34ee035888302761ea42a084509a73114409d806a9a6f0ea40b14d3597022e1c2128bbb91722e745dd85969a0334041364d3396362d1c5a681c89a632f3c1144d2f928e34b63a780d50b6627da5d1c20f024e2e8c21c4d2b8c4a34a64dc822b0d8210645e24d2793e62372692c14d00fa24442158d23914a2122690c52d0385347e3ea830a9a3b0e1c4664d1b896e0492678cb1319e1346662181bc9a2f2c5458c8b1b18ae202c3978139022134561328d139106073c3d4886e9a1f343c51988dd08ea2f1c248874f13ee16cc06a894701d2220a688cadb07e12bfe2a38aff05612a160bb8a8504c5343e5cd889301e62f1c248874f13ee16cc06a894701d2220a686ccbf1365342e4cc8527092234263a7888313ee03a42d9894701a9341e57784c89a0b164c3b682a49a0709b4680c9f70b6603544a38cff81d2220a67dc7c7049217dc5898c4506c21a2c67d81bc9997332c5184cfd99320af44688c41028d33ee1c78ced036933e667188cc99ef0e5409c88de99eb329c483861913b52ece6338872978328f45d98bc097570da434d83c70b2626643b686dd1755337e6448cde99e717dc4394cf18d1606d2677caf315ee2ec2676c93703a933ae589831719ce335c4a24ce996260c5c6738cd70551339e5898b7b08e20c5c3f34ce597e62a6452e8aab0b7601c4080821b0f6a2faa671c387146133863ea899a99bf05e44334cdd824a12dc2d74cdb8752106a66cc9370729335e4cd87d514513356296855899a71a2c3f34cd18616333e3ea81f6999b19f4665c387002933261ce84b70019331e5188cc5870e288a5e6caf915ee26cc51e8a6f178213245e683fd175623ec36e8cc30d352f4e5338a690c4226cc36e8bd2998726642c94cc1977e149c24881ae997f27441254bc5835e22a40cd8bc4974722e45bf8b83174632cc3b08acd15a632f25d1c6df093609d42fc82df076e2e8a65ec42505da2e7465dc2df076d32e66598760996f09d416f83b708720f3c2cb899f1172284c5bf8cb5893617e42124cb393fe1b225cecb9d03092e7e5cf80ac996321445e24bbf817a2efa5e1c8c9178532be35d8914995b029c4be4cab8caa0b62654c7c50915329e08288a6994b0ed40184ca3941a1b62650c365109d327e2918194993b24bc3034c9b85061daa64cc42f0171325e4c8866a992b0bcc3f04c93895e0472648c3c10089323e4e68696991b0cac4094c8b89ca054a644c8f50b95321e1238730990b0fec0404c8381de2232640c55d03b531fe50b86e298fb0dc442c4c7b926a185263cc2930ef52eb60ce8bac98ef24cc5d64c758c222eb2639c28d175931c63ba8bac98df1aec3944c6d975a104c3164b3f967e2eb2635c573175931a60f68bac98cf0ec45d64c65805a2eb2631ca091759318636a8bac98bf0d8c5d64c5d909a2eb262dc51f175931660c98bac98af0b045d64baf975a1eac5d74c55975a03ac5d74c53975a07645d74c51975a0e7c5d74c4f975a005c5d74c4d975a28545d74c4b975a1b845d74c49975a0dbc5d74c47975a215c5d74c45975a1d543164c43975a107c3164c418c6e2eb261fc6bb118d30f635d859098771aec1e24c398d7612fc1c64c378e062eba61ac3c9175d30ce0258bae9863275c5d74c2f8d3e2eba616c333175d30ae5d7803305692aae5558bae98532ebc36d82b4984f264c5d74c258cda2eba611c2f5175d30863f18bae983f12c45d74c1d823e2eba60dc8c3175d30662c68bae982f08145d74c1587862eba609cbad0dca2eba608cbad06e62eba607c85b175d30365d7852b1759302e5d78295175930265d7877d1759301e5d6843d175d30165d780c31759)) (q (ReplayFast.packedGroup 6 0x31045e54e239782164c71182db035d389e5ab8dba9ab732143ef4bab8d162c4c5e44bb7990a12b26cecd2f0e56220c10085890b8e36745db87a90496048c2a08bab08a2356c0d74cf39886320c1248cf2998b33144384bb791062edc3d48e270f9139be1c387689cdb136c45287150e9538c661c83a90fe1349e64981089a0f190c16284751a0e28e451a8d269a0f341c7184df38f1e1ffc1f18df29ccb00ac16a8b9d82ea37fe1108d559aaa033c1bc8dff05be2e7423c8e650bb134ae695888297bf0de42254d2f910634bc6604e6b9cd62d5419c8bdf080607ea735ce6b0d4622e2735c96717bd39a635b8e6781462f9e2b88e1f8a3619a45cdcb9b07ea387a5ecc14f1cc7398c5ec8e2d17cd399671683269cc735a45ec4bdf874a186c09886b7014615c428d8669035e2e6c1fa81d7128e03542d989f70e9e12445ef824b1b3a220c69583bf07e92e6e021872b077e2e6a687cd0f0e56162457c82be978f06bc5788bc69a1f06bc5788d0e97372f4415f4ba78dbe2e9c24d4d9d99de0afa521ca431b3a2e6a521caf7057d32fe0d78aef178f38c42488bc6973706bc5778d0e977b2ef45cd4e339cc238cc2c94e619cc232fc5218a351cbd398651e8e5d1365397e4f98bb09cbb397472f80df12160e3272fce5f10ea211c06f4e5f8002249c1c64e5d9cba397c00085ff0719397e43a835f01bd397606f81710719396e65582ae978333bc1258af915ee1a6c4e888fb178226ca72ccaf31c622f1c24881ae9cab0b1c55383df1526395272bcc890c39334e5a28b4119a539563d9891b005d2f2e64c8b47168204ac63a880a9c331f1c2fb8e189bff11e46ff8bcb117138666418c4318f638644364e53994e31ec30c80ab009a392c3114e518c720e0a716cad715aa2b447164cb1990a23da5dfcbbf05492ed65868b0f0bb9342e63f825e9c872adc5fd8c091c85340657982bf0b121cac63f81af1a02342c47c837e998306bc5908491198232c45da4d2981d234a2727ccab181a301c4fd4d33992e21ec6994e4d96262ddc34581b5066a392e6a381d49c932d245a787e69c8f1d2462889769c8b27442e84e4390d2301c0e68beb0a2e0b32720c9890e4a2a7a71fc5b9099d38f63fb89ee9c771d2c4524e39952a08b25cfcb9f05d938a635d82089a4702d43a58d2297ab1a041ed85e7090e1b4c3b28b8514820afc08d81af0b8e343c3958589016a2124452874b13de26bc1938bd51c52220a71bcc9316862d1416e4e35894a301c3314e179906385a669cb7719a538ce5358e23020e1d3c4fb85b301aa251c074888297b3176423c8379019e08840ba82d50056180c45e87dd0eca0afc3698bd9090e14d42f3868107b538c60798475112623745198b9a9c5f2ad4716ccb71b432eec65c4ba7974e3682715c58904852e9655b8c8317f627e409e898911361bbc5f58c0d10d12f5e24d8aad15622b4456a8bd7174a196c15980b118620712714c7a905b6389e2a08d399a7217c2712cc8f13d22c042cf4e2386d21db41524e21967e32244334ba9968a2d045bd86410fcd32ee56b8bd719760bb25e8caf31a1e06ba5e9cb3f191225025d5cb2516462c841b48bab17a623ec1528bc10eda2f444d94cb380de302441b4b9d970a2e0413a8b9d19662ea2697c0e91a5d387e69588829c3b12dc1ce4e1b94aa19144174e19999621ca70bc8171765385622c8c53129938366448c291c19384e3eb8633022538466538b77053602444ed4e0f994e2ddc14d896d13b5383644a8c1f0b59382e621887319962f22704cdfb199a2f22676c39519da2f22703cc99168e2d046a089f51a07340c0fb4e0591e21e8a701c2750cb538060c7883d129d37fe23c8ba316aa07ea6fecb3f0c3a04d44334dfb96822d0c10e4df998da11c45bd88b29bef0c1c5138b5a9beb2cfc2048831035937ce0be89809be3322459f88669aa30e1c4384be7864e3554110817505aa00ac30188bd17ce1d945f08d5097772df45c1842517760bb268ecd1d10e137be1d483369b6705e46e34db799122cfc4f08db31b6d37b66448b3f0a12024414d853913b637ae68d800c9bd3124465886209bcf097c6f2cbcf1445378e4688c4107121bf4001838f060e269414b893701c207dc41680cb1a82028410e8c97031634ca6f0c0290c6a27a26dacc89167e13e42388db49b4f369c5668cb69bbf2c7458f81791b8e0df4511830708821fc45188c390bee2eca6d5c18f1b5535a65c388b90b2e35a421c4d5988a235641bf4ddd875202da6b4cb851ad1376e62088d10c9d35a66b48acd159e1d841768cb31a6b0edc13a82de9ad335a469a4dd991a235126ebcc351459347e68f899a9bab126c21085f9107e2ea26e9c7ef12ed374638582509b9f1d2c07f4dcd85c2002c56c4dcb913214d26e3cb3f1b8d37265b68b710bb9371e64488669b8b2d045a18710979b01b45e64da79b4210e41e78597133e22e46d382ec9b8732645164dc18a5a072a6dfc4e30f452f3662186190ade2f340264dbd97b214d26ddcca90ea536e62f387c1047d35966b288b89b6f27842854db58a1636ce67b861c9a9b14c46a64db191061ea42a04daf816210945ce865a9b5b1cbc62b4d4d916e1d8c6a6805a9b570ba402d4da98b0a0e1c05f4da794262e0c6d2c49b0ec2368e41f84209b43145413a82df076e0bb26c8ccb70bb2) (ReplayFast.packedGroup 6 0x355c1934e699cd20c3c1934d8b829a08fc6ff8d8a9c3f053411f8e1f122203fa5f3cbe704c205326b6c14d1bfe35b25cecb9d0ca208fa6e7c23f1b9e387a732c2bf00fa3994495811a9a570afc3d18e2b1a55354e15f8d530235402e01a8620a013109405885f90f9d36266c484249b4702c43b08da30f9d380e70180b09aab35542d284daa00f1c5426d4d8d80fa36345cd4dd1917237440fd4d679ace22e2802c8b900a2022a801c90303f52e8e5d181faa00300fc23c86e89cc700fc44c88629b7f398c6df4a9f8e72170454f4beb8e7211ec5f54fff8e7227aa7fec7391001303e2dc83a1181d3fee2dc80f717d53fe62dc822e9fef16e43584ff58b7209ea7f9c5b904792e2609c880917112d6e09c855716b536b609c8dac9fe304e45174fef827224327f6c1390d493fae25b81d316b52cf625b810f167930e625b877f18713fa625b833c9fcf12dc2184fe5896e10da7f1c38705de04627f0c38707362d6a7efc387018e30e27eec38704b93f6e1c3885c9fb30e1c3ce4a7981a620a453c4e8f81a60c247474fd781a60b345f54fd581a626d27e9c0d30d113f46069822295b325ec43e8ad89f9f25ec4758a9e9f9b25ec3434fcb92f60c527e4c5550fa62cf2780c5550e123c02593c5550a662c9a7e3c555033e30e27e2c55503213f0e2aa85b09f8315541424fbf8aaa24b27dec55513bd3a461d480231d213eee1d485bf17113ee61d484a902313ede1d483371e013ed61d48787164d29061d487af14813ece1d485129f630ea40cb4faf875203827d6c3a908513eae330825914f13a86330833b1d413ea633087d1147d3e9e330836a9f4b19843334fa38cc217b27d0c66107e53e7e330851c9f3b198432c4f9b8b860e4c56c4f998b8600646074d118b8608ec6884f978b8623547474f958b86226c5f54f938b861e627c8c78d050e0be27c7c78d086612d27c6c78d13322f0a683c9b30d0a0f1c0ac4e4593661a147228d069f171f544748b889f131f540098b5a98af1f544ad8c569f0f1f542c18b3c9f0b1f5414e8b269f071f5433d8c389f031f5440a4f7f8faa11827bec7d503453dee3ea86929ef320346884f77829234427bac6ff1a213dce0718ad89ee3154c56c4f6f8636303a7b6c237153d3dae1f68a9e9ed3134c54f4f67825a3a3a7b2c4c11d1d3d8e3f98e8e9ec316747474f5f8b763a3a7aec16d14f13d6e27e8a789eb31edc5f54f578ace2faa7aac07117d53d4e0f48e909ea311fc7484f4f828a2e227a6c31f17113d2e26a8b889e9322145ad4f4787f2315a7a2c8b116793d0e1e68f009e83013c7804f3f83522c9a79ec93b164d3cee0418a409e73185c61c4f3790aa267a79ac9dd0e753cce0f0893c9e63212405a4f2f91121502796c43302452f164fb8bc4977b13a45de4db391f62ef61fe8bbc9c13323c7044ba59c862e925e6cc83179936d66518db499d731ec6754ce998f633a273ecc831cf9381e6518e069bc3323c6f04dd398fe374a68bcc991a2d39d66188e749bcf31fc5d78c531bce36ca709cc7f1c25386e63d8e1a950b31ec5424f2b994627d26edcc7f1bb5375e64c8dd69e53326c24e4f2799320012792cc9d01893c8e64e843e9e43329c4ed4f1f994e1c1a78ecca70d413c6e65383ca9e3332b41094f17994601a278acca3069d324e64982dc9e27324c24a4f1199261f2a787cc7f131d3c3663d853e9e1731ec4a24f0998f6188a783cc7b10d93c165fc87889e0732740b24f0194f6207a77fcc7b105d3bf664288c09df732142c54ef998fe1f5a77bccab0a213bd664c84d69de732ac3c94ef19932202a777cc99028d3bb664c83209dd7328c35e4ee9994620ca773cc7f08213b9663f80a09dc7328c2854ee1994627d276fcc9b113d3b7664783d49db7323c4f44ed9991e087276bcc8f00b53b5663f864e9da7323c2cf4a41948211ca768ccab13f53b3e64281549d9b32ac3144ecb9956036a764cca314153b1e63f81129d8b31fc1734ec3994607ba760cca30ae93afe65183b29d7b32640e24ebb99560d4a75cccab0d853ade647809c9d6b323c2074eb3991e25d2758cc8f04b53abe65186d69d5b328c0174eab98f6098a754cc8f0bc93a9e64787469d4b2adc4344ea398f6244a750ca4110413a7e63d85069d3b31ec2f44e9b98f605da74ccc930c1d3a5e64787109d2b329c0264e9398f606d2748cadd140139ce6148e729bdf29ec2708c63082e05e46d9881f1bde0df272bcb3f1cad3a3e555821a97af32645eb4e39990638e26e3cc631b8d37166478dc49bf7323c6fd4dfd991237f25d9cc831765350664c8d409c2b32ac70a4c2b98fe391a5f5cbfb17d534466158d10996732ac6594e3598fe38d2746cc9910ee30342a54cdf967e337a745cc631b65364655a8d909cbb39741ee4e899d123a2c3cb88d70a913a2e74581c112e61522745c45f01fa1e5a744ce891d16117c45087969d17070404d85489d131e5c09785489d0f323c20e81b112e93a1664c8aad156230dc43588769d0732645568ab107022fdc2a54e81967e318c72b4e7f994e0cd273eca95184627e273dcc7b168a2d0432b8cea9aef053448888a49bf32b6c5a28b4119ce37e46bb84369cf312dc2fa4e7798fe188c00a839d070e12dc28185af12ee2cac4194e759932250c23e8a2c9ce7322403382690b5939c665287be9797))) (q (q (ReplayFast.packedGroup 6 0x43364b290cca28f259475651459b0640626bdc5150ad60d6c6bd514396b235945d389c31c5a2a9c7288d391b62171c1008f311c76355c7179035216630446108c1d197a34fc5bd8cbd173e1cfc63881eb20c215147654e2f9b7a15ac1ad8e2e9a47171c6ab8d230401450669c9010a27f295c542513d968a2d045bb88030fcd44ee57c8cef15e62ef66838a37147628f45de5139802242ba89bca5714e229bc3908e9f0406089489acbef224144ce471912aa26335dc2b48d48a25f40446d88d38a25b2d5c851512b9ad63f9c5a18b4115e637ec76982f7187d44a65f083db17a22f9c6bb909fa13e355a893d12516ae400c731512597a238f47348e3b213d448e5a38b41175a3bd2890c53d1ea9447e7998b5716b2374288ec273202d446e611904aa233157c41a8f16a22f2c7c58e8f82a22b42045088a7514e629b45e1900b163e2c7472f900d1a19444e5f88ef8a22338b42ec510f8662100478b510d8286199482d8c092095442e4f980651cba3f1a884c6770ad63dd2883cc69202d441632b8f06a20714248135101923a405a87fc7bb173d43f65368a731ae22efa87dcdbf1b6143e65c78b971e2943de5908fbaa1eb2ffc1c3829101812f1e5c08f3c997f396465f8bc71f0543ce7658d1d1cfd43c68078f8d12c62efa877c6191d2943b630c8f20a1d7363471d86811aae0f6c6ce90e99a9e3522873ca53143a2a12872cd71177d34962af88e3057a3b646a087d91afd35be8078bbe9bff37fc0e886f11add2e6e5cd80110a7a34925f4cbe9173541364c6904ca1c71a540c188f918ce437c1a68bb318920e24870cddd1ab5437e2fb8c6711f240746ca8d0aa1bb40445e150d1a1a22eca86dcd3d1acd43663f7821721af35dc6c650d58c7a3afa869cc1f1d8d43465208388a19f307481750cda0ca02247204f2f9e5e34e4865d0111a09432623b83ff218f402c68250c1a0224302862cc6915fd430e6f4900f14ce2efa860cbc3216e3e3285fcc6919e542f67968a112016299c73550bb946e28ec85cc9f3202542de5338d709cd338f47348e3b216b3cc46ce50b393862b1433b84eb1eea302481a50b1986e416a857ca5b215b2fdc7aa50ab9c76373c0f98d8ca15302ac7854dd58a2a3752853c6df174e3dd465e90a5996a2b4c65c50a397464002850ccff1a59427e7989092a13b270c28a8fd5196a380c0128c2d1ef1426e3ec8ede9e6b41cc56b8ad515a23cd46b38e2b16fe2e0c6c45073a0e62b5c69e5099a02229b45e15097955a2abc76187011d814256536900f177d424e1008d9f0b8e424669d8e22a11f2f047c44af595ea32f2846ca6d177e4204539900b1a0a2f046a98d710b8e34ea845d08114e6402c7c68f8f1ae22f0483fcd391aa641fa844cb15162e342a843cad515a242167018daf15eb2df465c4e459c8a2bd4342869b02b12bd65788af51761420e8058bc2a10339446f9507f8b8e36c283ec48f09c23c1c5f18d0aa0f7318480e507998c209cc1329077a03a331c7104e2394da388a83ad0111a0932be53b8a751cba0894657507395aa2b4428a8d7a9933326453a8a7314da40446b88b1f163a397c6828d0c993329b45df4e77994639da6f1cc8f1932378a72acc89194639526a6cca7191e35326cbcc831886365a657c9f300ca32ba5f2cc7f17c9382e6418e0a9b6f328c6db4ddf990631846ef4cfb98f6320c67d4db380ca132446e89b3078e36ca5dec065099223743428047177937b66538dec9b57139c6478daa99eb2dd467a4ea597fa1ce40078ea4a0e32a5c39c8627137541be5ff85b90e1a1aa26b1cadb0272262c6b1506d952e034c0dc89baa0d72ff44bd83971d4941a654b897b129226ea833cbff0cc201543545065952e198422989baa0c72ff42e186ef1d49418656d87d5093e358a82fc7d50eee030282ecbfd039a3a9282dcbfd037e3a9282ccbff042a1aa282bca97055626ea782ca5f127e3c1282acadb05ca358a829cadb015e358a828cadb0cbe358a723cc7f0e6613847234e0f9006383a700cc431906139c7004df5991237d26cdcadb0c82366a827cb1718fa0bc2826cca90301412e54a8c8307c9412654a8c830e39411e54a8c8313f141166508b4b0175410e5278c79085941065278c790c0940fe64681169aeb2acc6ba503d990e02a281dcc9f1692173281ccc7d14c221fa81bcc2919121c6281acc291912019a819cc2919120f7a818ca95190627e2817ca95190616d2816cc291912089a815cc29191216b2814cc810af1325e64b8b4d0aa1409e6448b3f0a7140966448b3f1281408e6448b3f035940866508b4b0c11407e63c8b0d0a1940766218c8310e534666418d18a037310c641894e95ff320c6218afea033320c62182b0a02f320c621854699e331ec6784c91968a32445a78782a02b325c53289c0a027019426488dd0d3636ca637cc8b168231ba5ecc883039e2f6431c86f69a53220c69481ce9ca3220c5ec8e509a7f0dfc69f83e30a1d2f161bf8bc501aa16ca6b8c1af1ae218826f4cde9035d37ce6f981aea02306bc16d8368a01f06bc2488526a01b0a943c6860d09692f0e152878d0eda2f0a735c2a50c1a048a6c3c2ed084a02c43b08d871cd604342944e6b8fd639aa69acd3505d938ae176836d05fd399e19384db1cce26bc02f4ba1864e00fc5d0844a97bf0c9c23c8bde9aaf) (ReplayFast.packedGroup 6 0x2d6457b8b4516823cf45938fe51a36339c7078f4ca3eb351c70752019ce239fa73bc79118f6195c73b51b792863aca5cacb951dd147063c887ef23f70cb47045213a2f602ac0bf8cd51e1547c689691f1230228445e092131a0a39ac89d91fb227631fc6de8ab51b62171c1008f311ad22f841ed8d4f16b235945d382311006470471d8d6917c20f6c5ac8d65174e460413891b7226e32743dc83a7201635dc803855f0b1e381a8e0cd49238244ec63f8b591b7a35945d389c3156a34d48c08aa7183e469c7398b9f22fa32e425e900b096644cc90051c1a1f6470464e83d1097a35dc5cf8bf1240547066de8d6915f22bdc8998f3d226600342d79025165e3ba2909d12d23e246045088bc11a0a39ac806913b23f636f46d885c704023cc46b48be107b62d0c57c8af7168a2ddc4019213021636e430c8f2105fa08345938cdb23f1484e6de8db10b8e080452b8d6917c20f6c6a78b591aca2e9c390918124263cc46de8d6915f22bdc53d8f3d1cf24702909d00b2426200c5bb8a571b7a36c42e382011e6238ec5ac8d65174e03746b48be107b647d487d8e8b18c647cc006837d1bda32741a082171a3643dc8038d771cfe33d44a18ca51b72090475452139a921fbc8f990fb154e3aaa902d2051a6948462388f4ca41f36f46b48af915ee37045938179204948361828b9ea4170ebc904ce7f1a963b4a903ce8121f5481620484f922ad480e6138ec6a40316bc77451ff94ae09c475551fda26616bc77151fb96b236f46b28ba713862ad469a89e1104a43ec5cf8aa7234d47e62f78f12a3ef352c73f51f596b236f46b28ba70e422a9c75551f390062ddc5ac8e8b18c636d41be8ded21ed47c669c90cb178147be6308e56a3db080470251798ade1fbc8bc51eba1962f028f4d0070cea32ca8f3cdb10b8e08047988e3b1aae2e045c2914aa3cb3b243d68db8a16b427c6dc90b4a3c729b48edcdb10b8e08047988e3b1aae2e048ed51e1938645446068c07206a40dc54e8aed221236828efcc2d1ded46be0488167067e45628e3ca7114de471c71a8bef235d47765388a6f046246e48de8224a3b72e148a65161a2c2468a84fc68107b62f446e78db9213d45ee5a18b45015645ea8eccbf31ebd465e8cb8918a1db2ddc8764a4594d629a4390823122e63a7471a8ce51489475e5fa87791ebd29165228224a3ab31d40888ff11d954656536868107b63cc471d8d5716922d2c8ca51d38972370a8e8c68107b62d0c5a28e3b1b72355c5a58f110d7e324a8e7caaf155a3b0a8dac721046246d28aecbd11b7e38141008f3122ba38ea8e6d183234236c28e5d181142239aa8e4cdb9092e35228e3cc231d8d47165f691509b8b04fc6e251c3a0a637048134dc58ade45168a28dc4a3832d646b28ba70e4235a45f083db16862d1474e8c79095636e48dfc61906a23c4a6c1cd831d2d46f65f791bb94b644828dcc1ab1c6946de52b82310e422be45798e9d1c6a293c5308a45226a36ca8dace9d151638d28d9c4c3067e39fa8d8c1eb223946be0d58224a35b43ec69c51859e6238bc6de8d6917c20f6c6a78ab51ca22d646b28ba722a210745fa8d491aee23448c251ab9b7a2d646b28ba704622fb486951a99e3a33e488e51a7984239cc81a8cb9004a2eea8d2cb212347355c6d891a19c76467e2e3919d9e6208028cdcc9f0abe3d7c5fa8be6a33308042e38db11a7145067968db12281465e6a38f20a32b295464a8b4703be459c7af8cad17ea3c5c6818d44a30f39645a18b411db23b4c4e78ca5230d464e6a48200a2cf270c5538a5522ce40d28c8cc9f0abe3d7c5fa8d76a31f2d646b28ba7138634d45348bc115f233bc7968f8f1a0e2fb460f8aa714aa3d7c81a8e7315c636828c6cce10e35462e6be8ed2a313273c5e651879ab23074818517d93861c845538a571dfe2a3c8be902b21ce301c7aa517f9f9a29b45f68c1f1f2e40d47398ae315b146165ac8d65224a447c69e8d3922ea270c8c29035154634fc63389cf22fd46166088c21183a2e7c69f88a3139e45e28c1ce2d1ad2355a8c0ce511be53fb67f68918a2ff15bc8bc517d949e2be45798a6f040636ca8bdc6191e2545e65a18b41228a3b7274ece9d15363a7a8bbcd411aed45d6892911f16b22e9c8398d651b6236f42e382011e6238ec6ab8b81170a37528b8cf311c76319c1ed8d4f193a12841dd8d431aba3b945ee89cf22e145ce52a8eaaa2e335241ac9006a2df02fc8948d991a8145b6309914ea2d707ac8795169887630d47ba514f97da29747af4a9393864534549900b1a0a453c81990371536459e6038f5ea2cb40d45518db11ab1458e5c28b810cee2a4a8b0cb851702457e69a9157a2ae32f2848cbc122b6330a8aed15d164242446ab515d9782330c6d88d3922b735c453390caa2b336bc7019157959a32e28aaca11201a3e3c8a9ca672015454652e89a11ebd453e8a68951138629744d08f5f1d5a30346038aed206a32e454e910919692a4e8a6895113863ab431e8a93197240cc81b8cb5153a30247ba514d8ad60d6c8a5ccb9196945265a28b4116ee1f9a602c1431c7e35ec3fd90349cab334476c4a9194ae2a12751ca7114ae2a9c6148ea314e229bc52b8aa718522a3c54882032066089409b83131f9a2fec8328a9f0ca6451a751cea30d721c5c4f88fd11f9a029481a8e55180a)) (q (ReplayFast.packedGroup 6 0x35a45f083db156a34d45e08b770d16414c69c8db121f6484c2e38e2f040248e47988d051b7248b432b8f0b145207546708d4719a63c8464f829b247a3ab2829cbc120222d646de8d65174e485486589a1229e3e3c8eb909124761a2c5bb8b13194635a45f083db156a34d45e892130cae3c2c51481d519c2333c7c08d4719a62f2c790903b1aee0a6c7988cb9040245ac7178e04a47b1eb465c522d962648545ac8dbd1aca2e9c4a88d6923022be457b8f3d20163f94161922d19a548ee5bb921516b236f46b28ba712a235a45f083db156a34d45e0923b241e128417e923d2476483c17e8b77242a36f46b48be107b6353c5ac8d65174e254455a8d3515e6319472b800d0dda288c7f38bcf20a648ec6de8d6915ee2be455a8c651cae1bb47c2817914462f3c0068fe706fa483c17e84a116ee48545f083db1a9e2d646b28ba712a234d45a38b4115e604fc2ea9229197a3d3433b829b1e3607ac7148f511a7236c42e382011e6235247618569193a45da7a8d21516b236f46b28ba717824044865915122da2fe47c78d0b1daa2cac0a08f50a0a737b473f8cb91f160ebc0f592291c52327c3208ae7193a414c69c8db10b8e08048988f30a0a748545ac8dbd1aca2e9c5e09011219645448a78bf91daa3e3a91ecb9f241a36845dd8cbd197248f455a8b591b7a359469a8ba7242a48345dd8cb9197a36845bb89511ad22f841ed8bc106a217548298bad1c3e479291ecf210c3247948b5d2151b7a35a45f083db16b235945d391511c3e2fe48d5c641224547968658d391b62171c1008f31242e479270fc9511342475c75687ad1c3d48ee90a8b591b7a35945d389c3156a34d48c08a11247648d410091ab242a36f45ac8d65174e1c8455a8d35230228448b58d3921f638bc91c8e6b2276295c5538eaaa2d748d41008f3116ee48545ac8dbd1aca2e9c3908d6917c20f6c5e08e592022432c796923722a2475c89d917321f62fb46bb8aa51f1e31d46ac8c6b025645aa8d5cb9f1b4248bc69c90fb234e48e455391439cd644ea917cb591b7a359455a8ba7242a483465e8f311ad22f841ed8d4f12a234d45e09011219645444d091d717da48bc6bb8f8f0c8e366c6a4523b86a2175490a8dbd1ad22f841ed8b591aca2e9c4a88ab51a6a4604508923504023cc46dc923b1a7243ec71792391cd644ec8a18aa7216632748d58bbb1d922bb465c523ba42a2d646de8d65174e1c845e0901121963cb45348a6b22a244ec5f98225117e3a7291cc951134247847565237a42a38bc5ac8dbd1aca2e9c5e08f2d1a0a44ec4d09166a3f318648fc51c99a9e47247985235a42a2f445e085c71c0a36c47178d39246a2684865523596b236f46b28ba717a22f042e38e051b62450469c913b22ce432a905cb4316822ddc90552339c3a3c1a918cdb91b19461e66c8e809d232f044b585691a063e3a6d0ca03124a3682761cc6516ee38ec1ed8ae71d8632e4650829b1bda3a441a888ab230e36e2917cae71d5e32e45018bbaa45b327c756522b975a2ea43208fe520a148a65ba922798e24182912d215124a36f45e090cb1a7236c42e382011e6238ec6828b591aca2e9c4a88d6917c246045088ae71d5a023c3658ca10c7a4034803900b1d020ca40bc865724473edc1be5221a31e35da681cbcb1aed461e4459006a3ef484c6dc518fa42a36f46b48be107b6353c5ac8d65174e254455a8d35168e2d045e58b9f241a2eec65e8cb9175a3bc464e88d115ce10746a44a45923644ea90bcf311a9e46045088bc1011e191c44e900d1a92366c6bb51aba42a2d646de8d65174e270c7179032a41b19dc5628a03241948565ac8dbd1aca2ad48968e7b2429487e90f8d34a41b30b47ba4cf5971204428c8c65709663c2c77491f199aa13326b1cbad1ac54856896921516b236f46b28ba723e2475c8c88c9d225a200c5bb8d6917c20f6c5e88bc11cb233d48c88c9d225a200c5bb91f116b236f46b28ba704622ad46b4870f042e2e7c90190111a7248348f88b591b7a35945d389c3156a34d48c08a112356469c7c88aa72275483687d920f05fa48747088f4c99eb35dc79882010b8e45046d8913b1a7240448488cf5154e483267ace05241e05e414584cd05fa33d48128e111cfe387c90b800d14463d340858aa51fd22f3c2389053148a35648a48f1518a62ebc7c78b3516562cb4685845b04a947ce10b8d76a31b2c4c4018cd3231a3c52901cbc11f1e2fb49015191a25a200c5bb91f116b236f46b28ba717a22f048c88f310402171c6d88d392022424490a91f31e6208042e3914122762ad46de8db11a7240445ac8d65174e270c0a187211a6a463c5539173234e09c45cf91f71b1947ce702920f23e613347c78ee3193e453a8fbc3af23ee461a8c8cb591aca2e9c8eb8a5d1ad22f841ed8b47168246446818d76a43f0b4412b91569cf739ec69a521d807a2eb48294d039dc6340c6a0521b9dc6358c46f520da3e244b45ac8dbd1aca2e9c4e18ab51a6a469c906918ea433237c5ba8c711ac5485e5ac8d65174e475c3908d6917c20f6c89d9173021609c46dc8e1f07a2363267ac2fd02fe36f46b48b590c3233d471b88c51e99475e52e91d6a2e745cc89d51f1a25a48548f84e7b920e25b48ab521596261e446de8d6916b2485432b8e7b1e161bd40ea91f51f7548566de8d6915f2) (ReplayFast.packedGroup 6 0x3c2c84f801503e635f45e88be91db14656090909ea1b343648ca91989ac346045088bc11822307460f8d3f22f2403289ecc1f2055468e59091a2a2ff449488f8d3d20a645745e08b5922fe414c5e08b59227a2c846b08b1319d6449c6b291cd1a722ddc34590cb0cae29748eb8f0b22521bd451481d519c2351c5d48cd3197a43dc64f8ac505363d7c7908c0d195a3dd26b0d053227a2c84691872122ba44ec52b8aa71d5545fe28a8ba720e645d46b28d39224e404486590911e5a29745908d571c763cc410085c7100633ac89d9231154e1ae438b89f11f9a45fc7c78d6123e92f1e3bc8bf51f2d2cde4b689071ba947d65908a5d224a447c83985151a7a414c81a8e731b4a37342598613004a3e5c7018bf5060a44a42af8e069ac329748298e591a5a2d1c5a08c11180e308460a8c1d1f2e380c6898d59193e1de418281eb225235046b0911ca347388c8d14ceb862e2c4c5ac8b451682195c6758f0b0dea07548fa90f6a1f30c5c589905317822d645a28b411a72388c865865714ba466c6758f0b0dea28a466a8d3721ee338426680630fce43e459b808ca3bb25b4483914aa1af2d0c5a090d6a2c332ec8b0518599964072691d181142239ac8a08a6d1a4544f64e182310e42449488f8d3d20a6457434083db1a9e46045e08af915ee42348488e511a7247348938803227a414c34083db1a9e42347289091224a447c69e8b77100634e45e0918113861c848ae8a111682299c735918522762c4c8b88cad104a25b487f8aa31a7e48bc5a48b4b1c920a2c6708cd50e362f2477088170d32327480691dd17a144f68058f2d1a0a29748cd92311626484c89e828b0ee23f9466a8d47178e2f2470791f7195a20947178a5d180e30847af86131b5d38be81a8aa31a7e205c34c915517a22fb48b690d3080e36ba8fbcb13227a338438d86731f62200c8c68ee3244312048225231a2762a9c8b9522fa0a6355c71d8f310402171c6d850ffa06640d424690fea2e345c45a48b4b231945c6829868107b6353c84690911a72355c71d8f310402171c6d85185a0a645745538a90a1ff308465c8e02a3372d246ab919aa45b0b0c76451fba3f62f4291ccac52211435e3f78ed89b2b36545d94bd18d020f6c6a78bd11a92424c875509d958a42728bcc9cf22f12bd669a835b0ad62bd28f0caa3183a39ca8cece59065a205c8758d59154630743329030a42b34d40b3809122ad48d61328e20a0a72d646de8d65156a414c91a9215224a447c69e8ba702ce48dc8d7518f9a6a19242ef9156a46f483465e5235a46a48546de8d6917c20f6c5e09237192a207420e857b231e2c4c2b2919d1626414c656921516b236f46b28ba7071625444e18d6917c20f6c55a8d3516862d048a891d723c230345fc8c071d7e3dd481b8c9d177632f465c8b8d0e7e2bac6698b9f1da202fc6528d7d1b323b4c89190d6a33b4674865518fa42a48dc20e881d192a48d46de8d6917c20f6c6a78b591aca2e9c5e88bc11c0a43ec1008d391e62352480890cb22a2475c8a78bf91aee3e3c468918f065a22d46b58dfaa46f36f455a8bc116b235945d38d35242a414c65692372472432c69c8db10b8e08047989235162634146b48be107b61a2c9098db9245a195c78586f5145233846698b8d197a3eec90690fea46f414c656921516b236f46b28ba712a235a45f083db17a22f0470290fb040234e479890112196424471d91511342475c5fc8bed1d5e3ab46bb8f8f193a3284171918f200e0eec1948d5d17b948d691a8201242a2d646de8d65174e460450892371236207489d8f2d1cd646148a05237a0a632b490a8b591b7a35945d389c3156a34d48c08a11246e34e487d92391cd644ec55391a721662e7c39f8cbca46f48d41008f311c76414c656921516b236f46b28ba712a21c846b48be107b62f0472c901121964244796923722a226848eb914f22e644ec87d8bf91d5e3ab46bb8f8f154a3284171918f1ab2401c1949170a0a748546de8d6917c20f6c8298c951236207420e857b245e48c46de8b59242a414c917881d1ad22f841ed8d65174e46045088e6b228245448eb914f0b8e2fe47c88201241e3cc42509220a46344ec589919d162635a45f083db16b235945d38bc12022432c848914f1f1e3a040068e1d17563c2c196897f246148be6de921520a615ec64a8d6917c20f6c9178b13233a48548298c950af636f45ac922f162647dc7178b770aca107440e8d65174e25446b48be107b62ad469a8bc12022432c8a891d7229e47846068f8f1d7e442464e8cbd245635dc8fd8d8ca45f4854829881d12362d646de8d65174e4604508913b246a3cb4735914104024616808914f1b7e46147c8519d9a7236c490985c71b7246728fbcdbd1ad22f841ed8bd11c0a08048fb8f30a47748ac6bb5053a0a648ec55a8dbd241e12841458b591aca34d45d39215245e2e7c9068bbb197232f46d08b130d16334c9098c9f22d64892917d23b20a636f46b48af915ee319472b800d0dda38747c28b130cae1a2c7855053a42a2d646de8d65174e25444e18d6917c20f6c55a8d3520a62e7c9068da1177632f465c922f1a7236c487d85c7184248e41009037242e2bb4764522f9b7a2ad45ac8d651a6a48548298b9f1b422e9c5e88bc1219648bc91c91eca0a748ec589921516b236f46b28ba712a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3bac47f84b31ac637526f3cbc122ea34e486590531642348c89d91991cb245cc55281791ab2200c5bb902518c237b400686ed144637046ea8fe51a363fa47ed84cd08e236d491490611cfe3c548a4921d0ade163c5968b2b166a3c8c12a845b1bcd480e64e870f042e480c7014ea38c822eb4830519ba0a62c84691913b14ae0374390919916ee466c8d18ea316ee466452b8e511642414c5ac8eab154a34fc0bc8c61204a37b4006837d1b8243dc68d8db51cfe327490e8ca5236e44a2751cbd121fe3aaa8cdcb772332414c5908d232276295c3908bc11cb22d645a38b411a72388c86591732336475c0bc8aa5225240946ac86ed06fa37046308ccf1bda3a8c6a050ff9ca22a9469f81790ade40946b0cdeb1cfd2a4e53b91a49d47487487b4a458e42414c5908d2322762f044018351224e427c8e68d39148a432a8e8c721227629165348a6b22e63a7467288bf0449442664a905322a644ec8cc868107b6353c8c08bc11986442482990911a7247348938a73192a414c8a9913b021629145a48b4b1b3a3c5479885af1cf24742522cd3920a629cc6ab8e3b1e6208042e38db0a213402c6b88d39239a449c8468d0514aa466c0ef8271229e2f447c78c630fde36da89fcaa51521478e829835123c54886892911f244234f28f1d09f09563a72910d0911a7245d4829868107b6353c8468e5121222ddc401919922a644ec8c08bc10e42295c910905322a644ec401872114ae39448488b77233244dc5e891e3001a395c6308d3f154a44fa910d00b1a0a45cc8cd8aa51a7e318472b8ded001a0df46e08d1b1f6213347908ee31e2a186491051e396ee200c68d8e7f1d5615bc5528d3ea26f299c39090530d020f6c6a7908d2332454c89d918114222f0489b900d1d3a3a04255800d1a3639e479091d10c323cc46ce909ea2a746047969153239538de6b5800ca3b7414c64f855f1f2e2fd4894523196922d2c78a5199956a414c8ae9125223e2f0469e9199246225444e187212332449488f8d3d20a645748c08bc123b629b45339151134239446068c0717da38dc8f191a5206a40dc848900b22aa2a745518f2d221234fc52291e718ce205c5768dc51d5a10745e84e37a3b646648a88bed180e2fe48eb89a114da270c390905322ba2f0472c8d39202242447968f8f1642355c8948e3b1e6208042e38a4518f62c4c32b8e371626449488f8d3d06b615ac241868b210a3c2c7518bca9c6f459471b8be5083a2fa2918d1751a72404486590911e5a2c849188c95123615ec89d90d9213d48c659089a114ba449488f8d3d22ea34e48088f2d1af641cc28a92311642268452e905317822d1c5a084cb1f9a3f547cb8653181a2fe45fa8bed1d5a3abc8948f8f19420b8c64e8e670652458c5ee8cb50c962eb46678ef0a46348c432b8d7b22ea34e48088f2d24622c4c892911f20e6414c6ab8e3b1e6208042e385151cb22ddc3458f0b145200540ea8ce119c6351c66991b1206a40dc8b28a9d152614548298adb1baa0a6c7908e950f7615bc7018bd1185a191c6889170952732d45be86411b4a44a45768bf515263ab28cbcf6320d23f3a549ce8f014945c62448eaea36334b46088c21182a30747018d1323623562918d23122762a9c8b85163958a3de28b8c71713e23f348b88f969d47366400a4e3798f625444e18eaf22ca32745f24a45948a48c28edd19920a646045088bc12196341473591db164238dc64a891b0af644ec86c909e9c6f414c5e090cb1a722c848c08a111cd625443909199224a447c69e915d1c6e414c8ae8a57154e3aaa71bd13b16261a2c32b8f0b145233846678cd3193e469455790971d5a32744118cad210e482c71b8bd0a3b734e48cc90530d020f6c8c0900b23b6325448d857b22762c4c90990b4a3b7414c8ae9125223e34f48cc8bc123021a041ed8d4f211a476c5bb8951168e2d04751913b16261a2c909916f16922e045c28d9d22c639245498f3123ce02fc25c8d770c7a36648cb8ec8a1b32c4c9095197993a35028b7cb1320a62d1c5a0909f05863ab47648c9f097232748b78cd29c6f46045088bc112d615a48068bcb225145fe5d58e4b1cfd29d653a91a4a333449488f8d3d233245d469c9091164240447968b59174e3594893917f192a414c59b8b7719d644ec085909f024218648cb8e36a2fb3f347b15171980e40d28ccd17f192a414c8ae868107b646045e081df233234e48e6912722e229b4533914f234a45548058f2d22fa475c829868107b609c486c517da2762c4c8e0921317a207cc85a5171a24a447c8298d3916ee270c64a8d3d22ba1a041ed8d4f230228445e08b411a0a39ac8b88b7713863254829915d16862d14553827102162f448be8b21213e39440908d610bde186481a8f11195a465a8bed181142239ac5e08d0520a645748be900aa2e344ec6758b13211a402c7289171195a20944b6921321fe2a8c69f922f1b3a3924798828b1b7233540f98bab0d322f428ccd17f03be050c64a905322ba2f045a18b411c46404486590911e5a475c8a78b2123463e3c6ab91991782432c8eb905321222c84894901103be453c7c791a31e5a388c44b8c9521f2466c10b913b1c0e042c8ca5199a24e46645ac8d651a6a475c0ef89c3192a414c553827122ce469c5e88be9195a482c5cf5199a2762c4c32b919d2426) (ReplayFast.packedGroup 6 0x44fc769509fa13e44948c08bc1230e44948c08a1114ce158c8a15187a0163cb468291cf8c8a44ea84fd12523022f04661909f239644ec8e7909f2396461c89d51cfa39e44943d99127230638ec79882010b8e36c469c9090a39f402c6b88d39239a449c39b8d04a15f00448575187a24a46045e08af915ee200c8c38803224a46045e08af915ee11dc8ae89e122aa3a043768dc1099a48c47c25187a0163e3c68283ff22ba278474086ed1b8213349188f84a13f44948c08bc1213e461c8e7909ea30f44b43d98737201634128e7d12523022f0466191cf156a2d646de8d651cf635a48c08bc115f22bdc8aa91871e7d473e8e7912514ce11dc8d691eaa39f402c6b88d3921f60ffc682509fa302284489d8f2d2016299c735513f974e050c65283af206230945cf51d18ade273c8a2519b928615a4759523b8fb645be561905aa38f085c6a04d039a062e7a6b1c3011ebd46662668f14a24b2ad489250538cae318434c8cdf19923c22892d12520a646646b18b59162605e432b8f0b0dea075466c8d4717a638440b390f6a3f7195c7458cc91e1544de58981790cae3c2c0ea8cd91a8e2f4c7089136a44331246ad522b96b2359465e8b77242a48aa86ccc631d1637946ed51f7902e4062858cac3216144963458d62a0a7358c8299125192a424469c91cd23ee449c2bd90d9216945ce6a18dda99db3a041968ceca24b449488f8d3d22e645d469c9090a2e745cc6b18af915ee2d045898b77244200343768fe51c923e12910cd63162645cc91089512332449488f8d3d20a646045e091fb16ee358c5899173212234e4829868107b639445e09181244225441189199224a447c69e9213238e414c85a82c316ee358c5899125223e34f48cc868107b62d1c5a08cad235e45bc7568ec91692367472484b9193a191c05f8d991a89471e7408e57204a45546308c650a1234fc6d891c70b8e023c07c820122b248ec79851fba01634144d0914f22aa3a0465691af1d5e327432391faa2e71a2c6b14a458cca2e9291acc592469488682990911a7247348fb9126a2a7308c81751f79ac60c5c5898af915ee2d045bb91f7001a1bb47f28e491f0947de18b8b13242646644f08af916b22bdc8128e570a12314c8fb8df916922c9c7a64f13984a1d7c8184d63a0a6358c78991cb123644ea8e5cf2d2396454c8088a6d234a34e2691c08f1d8d3c4e8298f131642348c89d8d63224a447c69e91991782295c910872113e23f4428a91751a72404486589a1178e3e5c8948c0d17f22fb47c78a45094237047455221a0a63c4c5908d232276358c892911f1a7a46645e08e592442414c7898d63224a447c69e9173234629d454990531642348c89d8a571ca246645ac8b7723362ddc8cc90531642348c89d8a571ca22d647558e9d02f22a9469f8c611c42474400686ed06fa346c667913f12a2037452b9053230228445e08b47168217541a8909f117e089429e8f55215e2fbc894900d1a8232740b591cf221144fe6f690f7227e14f47aa90af17f246ac894513f82ce089479088bf227d466e5e8813f02f2466c55290ff1a7e059c0488c6121ee479a8b9d0531e262c84691913b1ac6449488f8d3d23322f0472c8b591a724044865917323ae26848a88aa52252453c5fc8d591f1e318474586ed06fa333c8d590f72332414c5bb91d123b637b2910d1751a72432c8b989a1154a05e45bb8d5918c238840068e79244229ac5348a5720a62d0c5a28e9d18f2371411288bf237e42d2910cbd1027e35846f69136948b2f2c8d58e03196a280c8b151e39cae37f489bc1671ba937165f9853d1bcf2fac7b251e786fa38828cdceab227544fe30c90b4a2133ac41208e669e27449488f8d3d1e26414c8a9913b14ae358c892911f1a7a46045e0872121223944884919920a61a041ed8d4f211a3944848915322761c8489f8d3f18c2299c69c8bc123022544508919b195a46bc90691e70c7a379c7648bd1011e37144e7900ca3372ddc8cc90531ca242448a9913b0e4244fc69f8c611cae003468d919b16ee1c84829915322761a041ed913723c60d4474e8d9d095629128cdcea317a144268058d0522e626848848aa5229e34fc7c791d117a2273c6e24f13a2ea34e48484e379c6e3b4a6b0cc610ade358472b51d1934246644a887212276414c5a18b4523a23a7463c90b50c320d44789817f1b82395c65691af0c8e3aba85ac68107b642d2751c13f0ade39fa522cdb91e61476e09f8bd0a21346646308d3f154a3aaa6f3c647124a3b226b1d0531ac6379c5908d23227644248298de71642348c89d8d63233227848ed5109a24e2d646b29199242a476a6f3cb591bce449c6b28ba71ac6466490a91089bcf449488f8d3d1bce45d469c90909bcf358c8cc89e12211358e6b19125223e34f48cc8b591bce414c6b18b211a4644ec8cc8bc11cb22d643908a451d4646644f0919a9d47449c6b291cd1a72432c8b991d7154a44a40bc921516ee35648128c610dda37b47518f8a9bcf2e9c6b291271bce102427c8dd49ac7414c6b1919913c248826b1d127239a34e4848520394da46928edcc95164246648298b43168a05e40859025213e00342f78e790c323c4a6f3d0531642348c89d8bc122ea34e48658a55202214545a38b411bce27c403091db178e3fd489492031a820444667871b1dc6)) (q (ReplayFast.packedGroup 6 0x2efa6d3cc5d1b4d4ace65b8ac71c5a35a46ab8e3b1e62343c5218d9f1c6633fc696900f198642ec72f8bb1256646fc9588e4516264ad47168d691aae38ec7988d9f19fe1ccc58984171e0e075466c8e8b1a56442469691bf17e62aac5fd8cb71b8e43e455190a5256e31048578be6a56f3274514873316262fcc5558a5b17f632dc159907d189a313c6298c6b256e296c1648f54a56f3da454b8f870d3a01245bd8d3322b22f9c61887790022370a95ad1e717894ace7168d691aae38ec7988d9f19fe34b48079177177d4ac65f98a5b1c5a35a46ab8e3b1e6242bc7aa91210f6a43ac5f48f5f02ae0ffc953cde51a553dbe77f8a8f2055429669e83ce9b8f367c60b8c1d1a5234ac2f58dc6959f2b3c85252a5804a452a6d3c6951a1532de65b8acf1b4d2b1e7168d691aae38ec7988d0f14862b1c5c18d9f1c6633fc696900f19863e3485d8e5f1762296c5f78d65174e46f487592a5082e46fc9568e451626173c2688e930dea075470e8d3719b23dbc031841712c634ac5e98b91171e4aa47a04f6f9ebe1ed47aa52a9960a25a2952ce3b1e62403c8bb8bbe958f38b46b48d571c763cc46878a431b3e38cc67f8d2d201e330c7c690bb1cbe2ec456392a5237e4aa48de92ad21d64abc72252a59c5a35a46ab8e3b1e62367c67f8d2d201e45dc5df4ac79c5a35a46ab8e3b1e62290c6878d9f19fe34b48078cc32176397c5f78bfb17620f3c9518b7116da34f45638acb159e32dc8de90eb254a105c8df8aab1ede307c6118d2b178a3b7c2fb92a708094abe20b85cf09a22c4c74981d519b228a437a8e3b1e62367c67f8d2d237e2fbc52d90af1eaa2f9c64587b5229e258c6958b3f19be313c6288c531ea234cc3208fba9a6728a466786f51f5e3bd46998eeea55b2fbc52d86451eaa1ed47af52ab954a439a954cdd515b632da953cd3707114a9671d8f31201e45dc5df52a38dbe3592950cc6115fd2a4641c929f1d562a4452a90c6a5374a6c790529f8f661cdc863529d8b2a39fa8eecad515a2477294dcdeb204d4a665838edc9fab3f540525297849a0b1c872529588ee0ffc872529399163d52693c6191a4d4a465bb928f888e3a526cbcc4118fe085c6cb528d98163e525dbc7b30e6e43927d6cd131a2a3eb46ee8bb6a51703d404390c6a513402c4b18d04a2271ee488952878f723a0a942cc2725073b1c4ab8f0ea5032e145c08dd51c7a398c5c38d67156a34f2804cad7201238aa6c3cbf71b0d49fe6bf8eeca4fb0eb47aa527b993a38ec1ed83590ad2401c6bb89cb18823b926f2c4e11d16379461552799bbe423293bc68107b6353c93a8d5716462c9472f90bb24e6354c2e350bba17628f46865275993234e46d88d530b8d49ce661926f14da299c6d88d571a722c846b84d799b1235e2804c51515aa2b446d18b7d201149c658983171e5647c4785526f9b6249b669c9074a4d72c4c18b92690dea3c2a6d5d0fd163e2c7485d8bb09dbf17dc92d4b01970e2d345a48ccf1f1201ec6a04d7399c635cc83d8b0115fa3b7a6f0c4e71bc236ac84751f598c22c7c58e8179217638845d8800d0bee364c92d4c979c7a0e9c4b590071cc607fc9114d8787023a0c780cfd700ed426e7988e3b07b6353c6a4909b07b6353c6a48f311c763274780900724ce079c3769025081213e46c3509b9df2288480384fb1e0307fc2c78b1d24d23c041f089550e863b8484d855f192d499620b8e21144639bc0068fe906fa1bb484a8d2d1e6238ec71e8f351cc649a480392671df231f45108d1324ca47d45bd84f908e2312c830526983fe163c7db5267993a333c7bf8f311c760f6c8038d7f108235dc2af8d44a4cb105c1de83551f6e37242598f8aa447163c6f8d2231be1498e8a18d571a123302930ca231c41461658984d10d324614749525f98320dec787525b98c2496a703c9fd1c0d3cde58984d10b9e1f647858ccd1db132de5d38515079e359465b8f3716fe2e0c5698d889b4f14546d34fed9fda349a92dd25b20f5497680e925b85ee405a5dbcbb71ab602cc827525997ce34961e88d24a4af09246308e18a4ab163c74991f11dc1494e2fb8c43162613442e78e93145200540ea8ce319e634646268f51031e00a45ad5251989247d2927cc190a6e3c3a926c1432061492e63e8f0ea4933c1c70e8c63001a3882923ccb5004a380a922c4d1179148ce919800ca3cb367c8f28f8ca2ef299c6cf9176a0bf1a548fa4bff97fe417a751cb771d45490e08a826b1481428685091bea48334248df523f99864796850900e9c3f23e42fb8bb2a26323e45d951779a1237a2761cbf707023d527a8cb7116d63e1a8f6c9cf20f548964f98db2a2d7310410b8ed49c5f06346d251f586aa356a6efc8f91bbd35e67158d789753050c7aa90311916329476d4d9591f213842fb8d95185546de5fb91b6a34f3ba417d8eeaa32b090474c4d85974e0acc6c28dc318622e7a703c2e9148143e65638acb1edd48be0c68cb8a36f0e045f5862f186e370a908cb771cfd464632b8b13062e3c2c66a84cd2322484477151bfa01e2efa8edd02b0e0240b28f3c73318ce386287fcc11183a33cc6ac50bba1763432884c7331c8e2f8c78351eb9b3e38cc7228cc319fe34b48074e45a17639128a1cd092129461e6cf8cfea10342045088a6d201946065ac8dbd1aca2ad45a18b41137a) (ReplayFast.packedGroup 6 0x171c6d8896b1c26308c67d8d58a5d3307c5f78bcd1e1e31f47038ab7211d4b9e34083db1a9e42346ab8b23164a4b9685d8bb0a5ab3a4c964c01519aa338c68c818f25914aee5f78a5b25752f365f78a5b0bfa0e645f54d7995ae2b545688f3316aa2dfc6bc4aa997de296c1cc8beaa59b2dc45b6808ca5a72dc45b68404a45b367c8504d73983e2a8c81751ed96da2dc462185f71ea213dc20252d99852296c5fd8a3525b133ee2fb82490f8e2c4c3458cfb19e247b437a8d1904fa37da930c5f704922c4c34591ed24c22f6a8a3cc2914b62fec51a8e730c7a0d6c7e692c50ca615948a3526184fa346296ccac50ad64b627fbca5b17f628d46e68f731ee23d5c83682c9153d4b669629034a597436c7314d9786b615ac6c452c798c24b1a8f6cce3002a3cae3e38e929ba32d545ed52cf8f8e3c22919c7c7246648d295ed2bd259e4af4535868107b6353c6a985c71ba23cc471d92731c8a3cac34083db1a9e354c2e38f311c7636c45338de914da355c5928b2324e642ec5d88d3924c647b46cb92950e6e381467b92809b2f171c71d8db114da355c52e868107b63fb46e28aa513421de46ac92811aee17dc47c8d96a3db29b47988e3b1aae299c34083db1a9e354c2e392731b6234e45a492631bd235248f692950e6e38149408c630fde238c6db51ed8d020f6c6a78d4914da3cc471d8d57170e2c9459190bb17622d345a58b491aa6171c6d8926317e629747f68de7154a2a9c6ac8e050bee319c8f68b770ade04fc70086fd1a4222d42d7844505fa376496592d91bc239fc3bc8489250232747fb4f2b8b8e36c45338de914da355c5928b2324e642ec5d88d3914d639145a68b4b1692498c6968bf31466297434090c10c8a3fb46f38aa5154e356470285f71e562ddc5368d57164a2c8c85d8bb10bee29ac7228645170e297476f92610ade04fc37e8d211a2a111417e8c191bc239fc64e89e11d8e4a043ae89a11f2d3cae875853d1b8a3e544d0834713e21d74425872725023a748218803257232741d38f2b200e35cc1144dd1a2ee4af2967d1771e6249dc71d4cf793c2200c67b4ff7995a3aba67bd23119ee3a028b9d17309414b2e9618f951aee322c4688d40a3ff14f48ff8ffb00c13f460ab87ef18554b5e5828b0304a94986630925b19c649827f6cbf314ba379c75589f11f2a1ed47cb4de797e629740ef8a1d1bcd4af695e8f311c7649dc34083db1a9e423495e868107b6353c6a985c7177e36c469c8d711fda3cc471d8d57164a1a041ed8d4f1aa6171c9398b2321762ec46d88cc1169e2d2c51a8e4514b6498c96b8f311c76171c6d88cc1156a2e046ea8b87169a2d2434083db13e201847e892cb25863fdc0528d591aee319c47c85f722621bf46908d93199e0bf44168dd90a7a4b3c71d8e3d1e6634f41ed891b0f6649ec7598ca51ba22ddc2238e951e360d44656922d1b714b3e8b59280a5af4b5c71d868107b6353c6a985c71b62330469c8b2524e62c8c85d8bb1170e2d2c5a48a5b24c64b3c0ab8cc11c76296c34083db18c64b4c9668a851ab22aa476f8d2116ee15bc09f82fd179a39fc6dc89e109564a043d98e9ea59f381494a8aa7259e2a146ac8c951236319c70092810b5e4b5296bd0eb04e24acc9668aa71ab2381463385f722620e246718cdb14464b5c74f87b31cae27849404fed9e6238ec6ab8bbf0b8e36c469c8d71164a49cc59190bb176233046968b4f169628d47228a5b17f6498c34083db21822fbc2b18a8b1ab217dc7f68bef14b627c41cc8f949fdb4b447028fed17de296c6308edf19c6498468a924f0bfa0e645f54feda1d609c429e8e9d17d631e425585fd1b72493c1a886191a2a3fb44b450f598c648d487a8daca5c73f440528ead195a3a8a970ca5b17ee3fec4ec8ac309dd4b7e5528a5b17f628d435c871713e241941cc8f9518162b0c7e74d879b0e35da96eca5b14663bfc755810b143a410c7cf8f56a5b70d6c2b58dcca5b3238c3f78ee0a5af31e42558db906a2349a96ac7ef1dc14b4e6318b49192a246c96992809bb33cc46bb8d4f1bb23522969c7ef1b6d4b462b18c29154e2a1477f8565151e4b1470652cf954e30a452d8bfb146a307496592cd1dfe159454792c520554b3652d8aa5150a4b2e5528a5b17f628d438b89f107323e54605906915863f3a964c0291e9138066c98e0115fe00a47f552c79c4200345118d931c022bfc0148fe0948b14f452d8ac314894b1609b831320ca2a7a961ca5b00222fdc7ca52c188ee40aa95fcd9f247d4af66cf91bf19fe34b295dc53d17d54ae671a8eb11d8e090460c9038a56f2a5c12a4eef9dde3bd42f18d7e95172a946118bef14b6158c5458563154a308c5f78a330d721c5c0308f9d1f963fd495b902e95173bfc9558a8b17d617f478752b7a49e40a2852cd9f247d371e1648f94a5631384031841718ce479c2fb8cf3166a0e2469b8fb7172e177295ac72114ba3d7c4308eaaa567295c1388a84958f38b46b48d571c763cc46878a43158e4acc6cf8e3319fe34b48078cc32176397c5d88bfb14b632dc95a84e1237e2aac5f992b11c8a2c4c399848f23ce018c7838bc524921bd46958d371f6e2a8c60e8b9721f202345dd8a97158a3da2958ce2d1ad2355c71d8f311a5a46fc5218bb12562397a95ace2d1ad2355c71d8f311b3e33fc696900f22ee))) (q (q (ReplayFast.packedGroup 6 0x212c5f38e9f20864ae41d384071cce07fc9118ab51ba24b2c6ea91af16ee2eb48e14b079b3e33fc9318e3b1fda1cdc1ff8d2b1bbe2f145838e8b14462f3c1be84e1082e450c73481571fa2381c8018e62960f29146c65173956a4b2a581cddf1a552ece6cf91bf19fe34b26eccd09201d35165f78f54a3ff296c8ff508b89c2048441a81570fde3f4408a882d1a8635ac2668ed906623b82973cc611c4237c40068b051b2641ea95fd00f237e19147c652eda5da49dc71d8f311486343c72f92bf217548b652d922ca1ff2b0c7b452ed8d020f6c6a78d530b8e296c51a92ed0d1a43fc93192731b3e4b9c8458d451c8a1ccc5898dd9198234b46d887c723ce3c1c6ac801503aa2f3c66c8bb3211628d487f868107b6353c6a985c724e64b9c6a28e450e6637643e38b131e0e07546a38a2919c2335426892ea9767352429e9121181a2fe46008c071b4e344c5228a9d154638146318e211a16321c63e8ecf0be6416a6ecc68107b6353c8468d569a8b422c87f92631b3e3cc434083db1a9e354c2e3927325ce296c97680dd1a8a23e46338dd916962d3c2fb8bb30712364c66d882d16064bb434083db1a9e354c2e390ff24c6367c8458d4524e64b9c6ec88f9169a2d2463390af22e52c0e6a482710a7a44845fc90df1daa272c5818b07193a401c75882411b720d447884dd98d020f6c6a7908d1aad351693992e714b6050c390868107b6353c6a283db1a9e42326a2cd5716922d346608db11ab22a948578d451e6235dc6478157057a23446ec9173116a12846088d6b1a8640c46158ca5253135166a4912125662fcc8f8508ba1fe1a041ed8d4f1aa6171c93992e724c6367c976908b162635141248b79170e36c469c90c10f8e17dc8de8f07259235225bcc68107b6353c8468d569a8b2c4c93992e714b608c434083db1a9e35146a7908c9a8b355c5a48b4d169e2e1c6608db11a72356486087c718462fbc8de90af1eaa352464585cf09a2491437a8a2919c2333c3f38d4516f232748478ef918fa381a96ac4d125a9422e51a85c724e64b9c9318a5b04621c8434083db1a9e39148458d57198234b46d88d3921822fbc8de92ad1a923d548f890e70ac64aac9278aa71ab2344c70284e720f1422e6a7908b236f2fbc52d83991ea94a968ac8c21206a39cc9525271940e24a47c451f1977e34ec6b8528196c63a528b9cc8f1e6235dc8b98dd896633fb48724e498942350c77252bd8b3631d477650ff9c763cc48bb8d9f214148b61388eaaa487055c921838922612ea660f8bef04622a8c8698c9d17514bb6976868107b6353c6a985c7245a43fc55a92bd16263924399922d14ce37a46968a6d1cd23ccc34083db1a9e354c2e38bf314b645dc6d88cff1e6238ec3e391e71aae3c1c6ac8b4916962e045c38cd5200a13347158b310e662c4c3e38f07002a2f3c5368e691e6638ec6ab8b87200a2d2c5a4868107b6296c631928123e245ac93890eb1aee32743bc91b6a5031ccc58987c71e0e075466c8e81195a318c5368e3b1aae38ac00a8bcf0dea336c5c08bf314b61a041ed928125b22684875853d083a49ec5f5868b1a4e0cfc6d18db8966338145988db11a72299c6f489a1252e365c8be917096634a0418b91f11dc243ac64e82171aee1de48db50ffa2ee3cc471d927325cd4bb693b8e3b1e62290c68792bf246342ec72f5171990630748b24da385ae3b043d68d891b462b146168f769f2f3e5c8b84e49a45a29b434083db1a9e354c2e38bf3257a39246ab917724c636c45a48b4b1a72430458987c724621a041ed8d4f0f8e2c4c5368d5717e6296c04389a11eca4aec6a485cf09a23a4c51481d519aa33846a392eaa4634a0418b8f0b1452075466a8ce11a8e13349188ee1193a2784702896325d64bb2724d22d1c763cc48bb4aa997e62aac52d8bfb146a14f46e28ffb12ca415c7b65077849217dc6309076a45b1a041ed8d4f211a4af49168f311c762c4c34083db1a9e354c2e3927325ce498c6ab8b49169633046d887c715521ccc8f38f071ab233542668e4923e20c5c78a90eb13c238145518a449c934af49168f311c761a041ed8d4f1aa6171c93992e71aae330455a8db10f8e2c4c55487331e0e07546a38cd9002a338c5e78a2919c23dec37a8d3719aa2efc69c8d71170e38f479990051c562e0457892632502392469c929721fd39267028b3f18c6492496c868b16ee39245988c4516ba3e1c0c38e9496633d2463789fd088e31042028ed5166208e487a52d98f8e2c4c3998f0703aa351c5148ce119aa1344975cb8716ee392431a8f49088e1d8c74a4aa9a57a48b47988e3b0d020f6c6a78d530b8e49cc9738d57198236c43e38bbf1a7235c45a58b491626498c8608bef155238ec6ab8cc10d020f6c6a78d53170e2ad493192eb01ea33042e38db1170e38ec71e8f33200a38ac5c08b130b9e491400a8ce325b2173c58980f517de330469692331a262f3492752d99c0a307c96c8aa31ab217dc8a352eba5d643aa554d281062e3c2c66a84cd1dc232745548bef24ae35646118bcd1c252aa6702889525da225460f8c9d17de38ec34084fb200e21947628aa90bf94bb687592bb0bfa434a8a3c56f1a3147c639987ef23e1349e5a78b4b1a4d47c606c8ee123e24b3a87fd0ff25b22a8c6ac8c6719e54b6696c91471b114bae95d85fd17de) (ReplayFast.packedGroup 6 0x2ea67aa8f5920123f2c1759030a4a73814929815b14b62ea46bc92e8a4a7494c6ac4fcf97de105c2e78b1309a23a4c00a8d7d1452333c37a8faf0d020f6c6a78d5316423cc471d8d5724c638f452d8bfb146a3f3c5f784170b9e2c4c2688e9303aa336400a8d7d1452333c37a8faf0d020f6c6a78d530b8e2c847988e3b1aae38f466f8c11179a2aa4692927924c93f3e7028c29155234946bb80111ff63d6482b8ac31f9d2ece86e9109193a23446bb8011176547d66a491f5212a296c89a8d7919f629146ac51f5a1ba479c5228d58a4f342bc6bb4f01a5da1a041ed8d4f1aa6171c59091eb1e6238ec6ab8db11a722c7c58e927321762ec484a8ab3155a29b49318a5b146a3c0454e8aa5154e3564702927921ba2fbc8fa8c8d1a913c069768b2123d63cc471d8d57212a1a041ed8d4f1aa6171c6d88ac7163e2c7493990bb176234e49318f011c0a3cd46ac8a6d14f647fc86e84e114824bb459091eb1e6238ec6ab8e3d158e1a041ed8d4f1aa6171c93990951b622c7c58e90bb176234e49318f011c0a3cd46ac85f7082e29ec53691ff21ba44c41c48d93105a348417e84e111f2319c5568aaf14b6490c7038dd31b72042c5ed84eb25c64b82520cd4914822fe486f4c8d84e214f47eb870509dd290629e8271082e13842fb88f922620e245208c8d14b63f5c1eb8eb1193a36526e3ca5b17f628d46e351ff9852296c5fd8a3517de47fc6e3c6b90e2e27c48328dc71f9d3cd656a8cb914da3cc452d8a7b07b6353c96f91ff21ba4b745fb8d7725c23cd4270841715662ab471d8e3d2116055c56891731cc632d45d6864119fa400c70383ba9e6b29146a452e1923613ac75552dda5be2acc5568f311c7638f453d8d4f25ba13ac554908b148a3522845c4e102ae3f44845882d02e636e46b58f7f199e042c6928d7700224b828ffcbef0ba64b72780cb1f163a42ec5d8868107b6353c6a985c716423cc471d8d571b6234e484a8aad14da2ac47808179163e2c7485d8bb1082e1a041ed8d4f1aa6171c5908f311c76355c6d8909515662ab471e8a5b17de426c6ac8c6123fe28d48fa51ff9a9209c429e913523fe3f5c8398f3511fa0f5c3828c971c424afc2778eb3001a27845508ca51a3646da780d0dd1bbe35646f28a451a9137967458a23179e318c2708a5b02ae43646f28d0b1aee32745fc80111e0146de4018e7ea1372fbc5908f311c76355c71e8a7b0d020f6c6a792df179a4b7447e8aa92136308c5f78b211e6238ec6ab868107b6353c6a985c7236e499284dca451a9149964718c8f02f2105c84a8d2d15ae2b545688b2124ca319462c909b1a252aa652d92bf20e60e647aa4bb397ee3c067808e8ca3d7296c9768b1d163e2c845638d9f2286498c7348e3b214a42ec5d891eb091e2ecc5f98cff1a5a403c5898aa921a62aa48f592ed214a367c5898bb319fe34b48078b1f163a42ec5d8848f2286498c56385cf09a23a4c37a801503aa34dc6718ff5163e2c7485d8bb1091e173c58984d11d26075466c8e69164205e48fd8cdf17a63e346088f3713c213445909173255e44da7facd2b15462f142fb92d31a32063c0148b5aa1a73634869853d16262fcc2478a5b02f244847fd8beb0bfa40e47fa50d39a562a8c5e2824923ce3e348788c1f257637146e885fd193e434c9418c9d1cce498418b9254a07333fc83b8bc502f22c4c24791431cd22c8461192a720720c5c9358f0b1cce07541d38cd91df248d45108d28a07345cc3459136955347ac97690a51b3e2c4c5d98cff1a5a2c7c58e90bb1762498c71d8aa923d64bb48528d9f16262ecc67f8d2d201e2c7c58e90bb1762123c8a19263158e173c2688e930dea00540ea8d3719c640e458f8b1d21762ec424785cf1626134474981d519b200546be8a29199e1bd47d78bf3228639a49318a5b164205e49198e8b19be34a47c68c111e6e3fcc92c8d2524d62fac5f38e670bfa21046f34ff389a22c848b992af226d40e66959039091e173c58984d11d2607546a380151afa2f3c5148ccf0dea3ec46478bf31cd2296c53d8c1d1fe613848848be913ca3f44703877917b609345e38b030996321c81a8fb7195a43b48104ff39f5e2fcc7348a5b1f1a43c47f98e9f24b234947fd8be70ef23d9a74fcc1d1d3e2f349258e069d3f400c7315039978a17dc68c92d3031e00a45ad4aa99b1a2aa483b8a4517892aa66958a45178a479c8788aa89feb49247c64ff3983a2fcc52d8a3313424a9c5818ff31fea38fc78792831ae6257c81c4de794423be279bcbf314b64a9c0438ff51ff63b1c9418c8b193a3cdc7334b03a2fa40aa6e8ca5b049a26846e251739ba245ca62acc4f18aa41f283bc17920ed4a9e04389a11ecd4afe6e88d671cc52ece6cf91bf19fe34b2924c7332491496629e801124b243aa8f5d2ed163e2c7485290bb1762367c931914314b647ac5d992bf17e64ab467f9121215e3d5469690eb0f6a403c7af8f8d07fe2fa40ab92a6a57f367c8df8cff1a592ece97690a51b3e2c7c58e90bb176247ac5638bb319fe4afc5838aa5154e2c0c5e252bfa5da367c5d98cff1a5a403c8f58bf3163e2c7485290bb1762105c9318e3b228639a452d8a3314f62c8456392bf1f1a3fb46f38aa5154e2f146958c6102f23a7c51a91f49d3f363429e92bb1b8a3e542e285fd193e26843bc834713e2)) (q (ReplayFast.packedGroup 6 0x32d2944c895251146a662d91a89f6f195c78450058f7637528f8cc1d23c22f5481e902aa4df30847399035004a37325eacc1710a640ba8ffcc751e8d4ad65538a5b17e60ffc95a4f6f954e11dc7b74a8f954e30a452d8bfb146a307496f8a851dfe159454792c520554ad695a8f5499bb3374771518998ce4622968cc2917de296c5fd8a35154e371c96891fea3eb1a041ed8d4f23ea2e145c18bd51aae29b453b8d530b8e49bc6d88d391b5647c48028e45091e2c4c0318fb70d020f6c6a791f5170a2f546ab927517de29b46a985c724de29dc8028e451b6242548f88063162634e46d5848f24c6367c52d8b970d020f6c6a791f5170a2f546ab927517de29b46a985c724de29dc8028e45162636c484a8d391b5647c424792631b3e3cc45568ab11c7a2e0c56385cf1e1a3c9c37a8a29002a4aa46ac8faf199e35f47028aa3258635dc6928aa902b64ba25cbcd490a7a3e5409e829b0d163c2c37a92a91a6e38144b48c810bee35cc6ac4fb7a13213843998f070dea075469b8fb7172e25a44fe8ab716b53c3658984d11e1940168fa91f1170a2f546ab868107b6353c93a8d530b8e36c484a806314ee29b49378d391b56105c9318d9f14e638f4563900523ea47c45c28bd51aae1a041ed8d4f24ea354c2e38db1212a29dc536926f1a7236ac9318d9f1e622ab45588f331ab22a9484d90991bca29146a450059c0a2a9c8ff909909c240145538f3114b6353c96f92dd25c22fdc6bb92c709c2105c5598aad02ae23448458c2b121e381c5ed52c7948a3522802cd590bee44c41c48d371f6e2e5c4b4509ba3ea2e145ea8d570d020f6c6a792751aa6171c6d891f114ee29b49378d391b56498c6cf8ac7154a426a799d1f123ea2e145ea8d5714ee1a041ed8d4f24ea29b46a985c724de36c469c8dab24c6367c7988a5b170638f4799900510624b1c6308d491bfa09c400686ed1446364c5e78aff194a49c489a909909c223e46858c2b188232746c351358a7a296c5f791351f2a40241a384071d653c9e3e385f725923c1a8f8cbd50d020f6c6a791f5170a355c6a985c714e629b48f852c398462fbc52d801125862fac09e862f20622aec7934e3394522eaa5ead1f517aa38ec7988a431a1e38cc8fa8e3b1e6242946cf8a351e0239145898f571a5630a493b80631486343c85d8bb1082e450c52d8bfb14f62f545c28ca123ea38ec79890a51b3e28d47808e4516263d5c695927700c6290c68790bb1762105c8a18e6914b628dc53d8add16fa2e0c5c28ac717de307c96a8bef18fe30a48a18aa319fe34b48df90f114b62fec51a8ab51fee2b143099196a5ab49cc12485f725aa363489a92bb0a2a17f47ae89631ba2371494186131cce32d493591729943376427087332562442478392730dea2a8c69b8fb7194219bc4ca8b971cce373c0468969152e320486788e1027a3e7c7d392c31c8241045f48565034a4652719ce5f2176367c4f98e331e5e29a45dc8db29e0338ec7988f571a562a9c78091bf230e34b27abd1f51c763cc48528d9f1486343c85d8bb124ee105c8a18a5b146e28d453d8ac71eae47d471d8f31214a367c93b8a431a1e42ec5d88ac720722c1c0318f311486343c85d8bb1082e450c7348a5b16fa4ab432285151fda2a949398c6125da36346e289a10c2632d48b984b325cd2c1e6ec8ddf24e62a9458350399c763cc48df91871a593d5e7228b1325523c1c39985cf1bb236345f7853d226a4aec7fd8f570bfa40e47d552a980c6105c37a81d51a6e33645e98b91171e4aa47db52e7a5ce2bf46f852cd99f23a525d9c29b012211548128fcf9bd63c82780c3ff1fd949ce67f8bc49bb337647c652779c763cc48bb8d9f21414bb62fb85091dbe31841c48ce31a6e288c4b48b8f204d47d68fa92ed1e6249dc71d52eda5da2c7458f91f51cbe42ec6cf923e9a6330ac6988ee0a3d72dec63184f908e23a043768a2320c22f3c5d7cbaf1a1547d68fa92ed0d020f6c6a78d530b8e47ac7988e3b24e628d47808e4516262c846ab8db11a722c7c58e90bb176242545368e3d24c6296c5638fcf23ea4bb434083db1a9e354c2e391eb1e6238ec9398a351e02391458f8b1d21762ec45908d571b6242549318bb31ab2105c2e78b1309a23a4c0ea8cd90dea34dc5518e0502f24094966816721ed3f3e6a48fcf153a2c4c20b85c71b6234e45368aa31c0a05e4924853d16262b5c56a8ad115662ab471d8e3d1e66296c5908bef226a4aec7eb90731af218bc3829005250e13bc7158d77192a10746c48b771e164afc0b38cd5243a4642924d24921b93f3e6ac91e721ba44d46bc8cfa9767105c2e78b1309a23a4c00a8ce30dea34dc0ea85f71a324b4c0c7802916b547d6976868107b6353c6a985c723d63cc471d9273146a3c047228b13163e2c7485d8bb11642355c6d88d39212a29b471e91f525da1a041ed8d4f1aa6171c8f58f311c7649cc51a8f011c8a2c4c58f8b1d21762ec420b8b211aae36c469c8aad14da2ac452d8bb325da1a041ed8d4f1aa6171c8f58f311c7649cc51a8f011c8a2c7c58e90bb1762105c2e78b1309a23a4c00a8d7d0dea28a45908d571b6242549318e3d158e3f3c9298bef03aa336437a8d37082e425471d8e3d1e66296c590817920ee337c9668d5918a2314c6088c65200a2ea40ea8c8b002235dc69986411711) (q (ReplayFast.packedGroup 6 0x466469c9281174b2c9451e8a3b1646343472f8a5b223e36745908ba5164a28f451d8b231a1a397c64e911f056635a42ec8b2114b64a3c86083050256400478c8d6c974b4a3c6a4867921814a3e5f78f54a17f1f1c2138249217e348467182fd002a4a3a80ecd691b96400c5928d39147a28ec5918d0d1762330480e8b25147a28ec5918d0d1cbe296c5618399174940766ac824918d220f480e8ce3002a2eaa8e9c7c7251f3a4c59d928ea333359c6d885c7250235a48fa8ab51a7a17645c28b81164a2c8c8cc8fdf017e1a2c5bb8e8923a64004637870f1bca4562637cb130d162c8c59291991fbe02fc5bb8e891c620c947c18a2925022adc637816f1791474e6b38df31ca22c8c59291991fbe02fc3458b771d12322c5d890bb147a3e0c2ca8a291e7236c42e38d532502327455a8d3d223e0e2c1598b8517022c848e98d671be62ddc6d885c71aa632748fa8ab51a7a372c5c38b21195644d473f8e95195a46bc87d90c723ae35b403d844716b5474e8ac8da91bca35b461891d3180e2fc477b915517560bac40b8d3e9bcb322c940814b1bca39928ebcdf3223e25445c28b81164212e48b491d7196a341465c90d52015347e25c8d6ca3331a2c4f98d691b62171c6a98d4f250232748fa8dcb223e0acc06e85d9233240045bb8d1f226a0e6478c8d6d0b3624247328d55083a349c5ce82411d613c661cc8bf7097230dc6e14d1f9ace27cc55a8d3d223e0acc5c28b8122b237f46b68d67170a2e046b491f5156a34f48ac8b7713e6372c88f8c2f073245bc801908b194a0af42e782e91d12347c74b51359ad244d28cccd671b62171c6a99281156a34f45c28b8116262ddc8cc89f31aa64a0488f870f215e35b28ccd159258e46645148cad13c2338487d8e891842322c8458d4f193a447c1c58b85170213ec1e88d551ada30c48b48eb9196a19d465c5135884e400a8cccb4b169246649634f7b8b8e36c469c911f138634bc6608b21195a46bc702929722e14a063458d67250235a48fa8ab51a7a372c88f8d9d170a2e048018ac31ef632943b18427226a45627bdd1f51ad2372c80184471ef647d46b48dcb20063c645bb8e949ef72ddc55b92811d2a16547bd8ce118de3a2289acc2f20b6426c5129134999b173c3e38ed7199a3a4a78ccb2516460bf44668fc71afa3c6289acd6d1a9149c663390189bfb2fdc00891d29b53447c5c28b81124a48348a551d3986222748e94f198b9e3bce1748ed6a5034a047798b131e322d3c5a68b490d162ddc8458c8b1a8236a43f3508b9ace2e145c08ab51a7a4564617911f211632948b7508b9ace2ddc3458b85170235a48fa8ab51a7a45646e59003211630bc6b491f51b96400c88f8cc105fa34846f2916f1cca0bac2e38db11ab220f41248d18a117111c74a52819de62c4c6b491f51b96400c5a68b4918ea109c3458b7725021a2c58988b51c3a4b1a940ceed18a24a0468d928ea5031bec9408e4b258d404e0ad9012a58f3c2c57d8bc896c3396c5b08ecaa5bb46f48604ef39ace35a48fa8dcb20063c6455a8d3d170a2e045a68b49164a2c8c7c18bb1187216542a290bb116a28f46a08d39191636c42e38e651bca456463a8eed18a24a06213868b16ee4a047794de5a23e30bc3ed916ea13706c48b74d27a1de02ac1068cdb1a4d3cce3998f08a5d3021c87250139be62c8412682c721052a8612485f71a313a265a78b4916261f9a78ccf191ad247d46e5900301b23a242e782e9057a395278cc4d11ca237cc8fa8d690bb240046e5911f04622e1c5c28b81169a2d245928b2316423c642e791f51ad2372c80182e90ec63b5c2228cd5259d3c667c18bb118723ce437e85950a8a12ec85d88b51a82322c4ac8b5b21b61d8c51e8d391b623c642e391591aa631d495e8d4f18a22fe462091011de6455469f84992516308c9418d549e33394488f8b85170232ac61784471e3a3a5478c8aa120b60bac69f8c61220128f66618b2122b5447e6b38b851702375455a8d3c9d132d345a48b25164630e445a82bd1a8139565a68b491caa350276ccb751e4145167ec8d991afe3502722ce611c89436666192c31a5a403a92dd141227542865ef8d650bb145de8bb8d9f214142ae5218d0f176242ec6cf923ea0a72ad48969127239a34e48488e2d20a643ac8c191cb18c232540bc8e21001a39e4138913b22f642aa829d1831c763cc410085c7239a34e48088cb7071635a471691cb224a39646968b591aca2f045a18b4118c23254865909102f2414c710913b001a19146c98d6b1f1e496c4e790d904e6451476c91291a2632944518c9d13ca2e7c7338c3118361dcc75d52a3a546359c7448d3c9acf0f3c6b38b551c7a447c8fa90031b95359e71e911f23ea359c6e55093964237cc85e4e69942237ce7288df29c7b38f471d8f311cd2450e8499142947728ec51b89f3147a404a7d7cb770c323eba554ca431a1e48c26c1c2e909ce496c0c78d82a1b72ad486d4d2594d641fe83f9074a58733fc6a98e049dbb3b744768ed69f5f46bc94d519999aa4662793ca5d17e64482563c4b3234d48666568e2f24323b8a863c2c7049a431a8b4cac522d138be28a92471c062df47174b979c0630c465a92470876458a61acc3522c548f62bd8951195a48f48d7526396260c5c78552459626491284acc7521e548f69068ec9247a) (ReplayFast.packedGroup 6 0x3b9462482651ab53d5e6b48c6f20053c067328d490b8e35b46898d4118821a542508d431dcd4026652911f1fe23b2c2a28ccf1b0e2af47aa4d87969a2d245fc8bf71dda35b27f8d11f18ea35b45fb81d11ea9349e8458d2725023914529911f1846351455e91989a4f475c9408e4514a6447c5c38b4d16922c848608d391b62171c6a98e651a4e294c88f8ff1180e2af47aa4ff19be6329459090c11a72294c88f89c30e422d345a48abd1eaa2fe45f98bf7178635b48058c75257a3dbc08890fb1fe231947654d27a33230446038f55191607446b6909598ea35040888ff11d962d843688b5aa3af4a047228a53223e19948cc8c070de23d52845cdf323ea447c5908a3d1a7236c42e38d53211637cc51e8d391642475c6d885c71aa647d46e5911f17de37fc54d8aa31eaa43ec008913516ee04fc63290951ad9475e8eb9154a11739948458d6d1a4e31d46b48dcb169a2d246358c411dda04447f88b612005349e8de9154a3af47d46e58d69226a42fc8014de598e62dcc87950bf827e2ddc5928b231de63c7c5b18b651c2a1bec6b58c3902ae3b5a779cb2516460bf44668fc71afa055c7794dff9846447c0a19031157a296c94752e99be628f469c8aa51ad2447c4e185d9164232b419f882521f640048639034a15b2c8c5928e5f217628f469c8c17183a2f6487d8b23164a27cc7c185451e7247d46e58b87226a42b2637c7cd0c023852856c33f1d96385463987cd16b5474e6b38ab51a7a2e145c091d322b242b46378df3180e4a048fa911f0e4235a42ec8b2118464ba469c8db10b8e354c6ff9155060a04ac33c90011ada39948458da9154a2a426ffcd532502447c5928b23147634347228e5f14a63d540e88d6d0b361bc473252e9a50247d488f8d9d164a2c8c5908a3d25d2430451d8d0d1c8a04ac72f8a531bfe3d52637cd671ca22e145c08ab51a7a474c8ac8cc11ab234fc6d885c7164a28f451d8b231a1a397c6a9911f164240748608c6f164a28f451d8b231a1a397c89c911e98df35b42cd91bd1cc940765928a3d14762c8c6868e5f1aa6447c09590af1ad9422e857911ea15b359c5c28b81156a34f48e99159215a422c6f99281203a36a48cc8a3d1a7236c42e38d53223e2c848578d6d0b3604ac73291bd22a9422e6b38e51215a2e145c08d6923ea2ad469e91d322b23274940911f01ba17646608b251646356469f8db1147a171c51d8d0d1c8a354c72f8fb92002246c8458e650b3631ba80ed11f02862a948185199a23e050c7228aa52061422e29e8eb2a15b39448568d67170a2e046b491f5156a34f48e991590bb2422c80084bd0cca39942e38db11a724662856cd3f2331422e6b38e511be62e145c08ab51a7a474c8ac9281223e08c4590908b2332359c7288b8517022ad469e91d322b2447c5928b231a7234fc6d885c71aa6353c55e86651cca166c33c86ab1ada35548568df3223e08c4590929f22aa2fc494150ad9476343472f8a532159422e7228a3d1a7234fc6d885c71aa6353c6d486651cca166c33c86ab1ada45546aa8bf725164a0a6d4d093164a2c8c4f98ba5977a397a8cccd67164a28f451d8b231a1a397c5c28b8123ea2ad469e91d322b2447c6608b2123322af43328ba4a33335646d885c71aa642bc6b6859b02564b7696e8e64a3a739449409093164a2c8c8e98e51193a4a048fa911f056635a42ec8b21233236c42e38d531b52301c6128c271a7e430451e8e4514a63b0c8008dfd1ada23448908e649b53394464e91991b62171c6d48d67193a2ad48458d3c9b5334fc6178d67250228f47228a531ad2354c6a78c9d23ea2ad469e911f07160acc2ec8b8517022c847dc90011bfa48346d48d6d196a3bdc75c8cb9157a19d46a28d5502d643028e9c9f31cbe42ec5de8a3d1a7e2a947924e89970a2e044928a0322953c96612911f02860bac8184ec394a6354c88f87ef042e39947618d6c9ac71cdc6b14fb99aa6447c7dc911f164246f485790c1042e35b27dcce6507a231be89c8d6ca333359c55a8d3d1982422c6ac52819ace2ad469e8cc1170a2e045928b23250232748cc8d39147a28ec6868e5f18de45647dc8d6923ea2c948cc8d39147a28ec5918d0d1762372c5c3824916763c9422a8e890dfa348467182fd002a474c6b48b512005474e8e98f889d1335a48fa8b3b164a466469c8a3d14762c8c6868aa117613ee66ac908b984a447c1c58b85170230bc1758ef71d762b9465c8cb515c20e6482d4f259ad247d459d8b25233234e451e8a3b164634345d882491e4a49c437e8ce116ee422a59dcdcb04fa400a792cb25233234e451e8a3b164634345d882491e4a2cec3e38aa119c600547834f259ace2e145c08d6923ea2ad469e8c6f22b2466469c8b212182309c5928a3d14762c8c6868bb104924a0464e8dcb223e0e2c6179003107a34641c48d931a42338c1ba82fd002a111c8e98f1b0f2232b47928eb9084632a47dc508b98de2c948cc8d39147a28ec5918d0d17621a2c8458c8b1d114ba65928a3d14762c8c6868e5f193a447c1188d690bb22c8425e8679200243045f78c231d8e384c9744c6fa3ea2c948cc8d39147a28ec5918d0d1cbe4a0488f8c6f203a2a6c1cc916f174a30348904c6f9ad247d46e59003164a466469c8a3d14762c8c6868bb119821a2c6378665217e3562637cabd23ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c8008b091a72354c8458c43156a34f455390fb16762ddc59f8c611fbe288c46690c9027e0d440ae8e65173a3d149528df3154e43ec54d911f07162e145c08b2516462c8465691af241a191c65a923d19724a7c91a8a3b1a1a2f6472f8c1b133a44846068eb8a54b409c0c38f1aa193422c6308fdf119a35a48fa8b3b1b963a5422390029daf2c2469c908b1ad247d476b90c9154e43ec59d8b771006318473f8fdf119943266b38ed721922c2469c908b156a34f488f89c3170a2e04952908b1dae43246308fdf119a3b847518e64a54b43ec9528c691fbe08a48418b4b169226f425e8f16a1073b8473251b796ee46da770c271223e1c8452b8eaa9fbf35a48fa908b16762c945918ce315fe3f7a76bcd6721922c2469c8ab51a7a447c4e18b85170227844128ed721f543266f98b091a72422c5928b23164243246f98b091a722d2c5a48b2110062ddc7708df31ad247d48458b3b164a2c8c5908d931a3630e473f8aff13c2319c8414ee18b5e3b8478a8ec313c2420a864c9f31cbe3e0c85d86ed219243ec4f091eea10743ec2e9847707fe420a584d08b1ad247d42ec8b4b16922c945918b21147a28ec6868bb11cbe2cec5848cc1218223e49388d930b5e2edc8008ec310063b825dbcb21176d2c266b38d6916422c2464e91f50bb22c9451e8a3b1646343472f8fb92002246c95690c114a6354c6a78ab51a7a447c4a88721170a2e0480e90af1d563a748ac8d6d19ca3a240b58bbf1d9235542378d70a55b2c9451e8a3b1646343472f911f16424ab48da90e4961335a48fa908b16762c9451e8a3b1646343472f8bb1223e2c845848b25147a28ec5918d0d1cbe354c88f8b4d16921bf46678de1080235048578d6c9bc347d46b485d91bc2348417e86fd1ad247d45bb908b16762c9451e8a3b1646343472f8d53223e200c74a90af1ada111c5804de1a002246c69082fd088a1bf45bb908b16762c9451e8a3b1646343472f8bb11aa6447c3908b871642378474a8e651e4e3a748578bbf1ada35c458084ab019a2e72584caff1612319c27392dc961335a48fa908b16762c9451e8a3b1646343472f8a531762354c88f8b2124e234648608b09237a351489c8e65191635b409f8e5499832c842b1864521c9422e7288d67170a2e048fa8ab51a7a422c8ac8cc11bfe35646d885c71aa62c9469f8a3d14762c8c6868e5f2502391452991d31b9644d48048a91154e43ec5bb8c65235e3fc48794a919ca240248458dff1a7e28f46b48cc11ab236c42e38d53250239148e991f50bb22a447288d67201247d46e58b8517022ad469e908b22b233046ff8d591b62171c6a99135164a34fc51e8a3b1646343472f92811c8a294c5d891d31fe24ba4779911f0ea209bc6678d7d1b0e4a4c7124ef39de635a45a78b4b022a324c06690029de7042c5ce4a919cca2a449748ef310724002804ce5123ea422c6ff8d3f147a33046ac8db10b8e354c9408e4523a632549748e511ace2e145c08ab51a7a422c8ac8b251bfe34fc51e8a3b1646343472f92811c8a294c6608d591b62171c6a991d3223e2a9c87d813f18ca46bc73291212012303484d52e99ace372c5c28b81156a34f48ac9135164a28f451d8b231a1a397c529911f0e422c847f88eab252a43ec63291af1d96331472b50ad90064002691cc2711fa348a548ce51164a37fc69f8a3d14762c8c686853d1cbd3bce5928a3d14762c8c6868e5f14a6447c4e1872116922c846a28f552182301c5f98bbf1ae23dbc87d8db798c636da845cdff198235646d885c7223e30bc845813f1ca235a48fa8dcb20062c946ff8d3f147a28ec5918d0d1cbe4a047228a5323a6447c59083990ec635148608ef316ee111c74a508b9cca1f6c84d4ed7954e4a926ffcd6725022ad469e8b85170237fc8e98ed70732422a76bcdf323a64a046b491f51b96447c0a18b2516462c844f98e5f1b523e0c85d8aa5132e0c2c2a28a3d1a7236c42e38ed71be62c8c5928e5f217628f469c8db10b8e35a44f98f830e364a046d48aa523ea447c0a187210bb22d2c5a48b2115222c8c5928e5f217627cc63591f5250236a485692e91f0615142ca8f391b962e1c89a8ecb1c2a31cc5ad8b6316ee04fc74a4a919cca199454890312002307487d86a71dd53b5e8aa8c3f18464ba48189003194a199470a8e6516ce04fc76b4dffa2b237fc6d48aa51e4937fe88f8f25153a349a809c265204d349e61782eb0732416a845d08b1a4e404a724cc6b169a2d246208e492579404e6f98cad250235a48fa911f13861764590833f104a40048098e6925022a6c5298a591bfe40347225013a51e45548608e451a722a9487d8c1d202640d2693d11f0286349c6b3908b195635a48fa8ab51a7a1764332882520023dec6a98e6514b631ac88f8b2516463d547f88bf71b0e35b445a84a11872350c0ab8dda9a4f349c604919902863d546068c0720b62a748185199953640c2693d16f223d475e52d9121181a426a845d2811ad247d46e58d9d2116391452991d71a4e31ac8cc8ca52012352485f9002a333349c635908b23ae4a047228a53154a2c9451b8b231a1a2ec488f8143198234b46ce8b4d169246648248c07182e30746408f55191607447808c6b23ea372c6608d2d02ae3d5c5c38b4d169242527abcd6d1aa64b0c2e38d130d2a3d5c0038fbf1a86) (ReplayFast.packedGroup 6 0xdf470e8fb50cae3c2a915cd6916b236f46b28ab5242a2c4c69a8cb707162f841ed8acd133a32f49158df91aee44b41678c311b423ae2708d0251a7205e48484b09a24a2f045ac91a3152a2c2465b91831aca38ec79882010b8e36c469c90111f1e308c70890cb155629fc4b190f922ba48545898bd31c3a195c7854bd3801a05e48124e119b6234e48484b09961242445e08b0920223e3c89290cb010e33ac89351a39ca239646ac8d3f23464242584ce691c7a35a469c912517822d5c5ac8b131612480c32b8ceb201a3c2c5ed8a2903aa056c66c8d4722ba38440bc8f8b02ce2f4a584cd6917c20f6c6a7908d1aae38ec79882010b8e36c2944cdf3224a4a245e04d699be635a45848dbd224a2f045908cf71ca235a4584911f164242446de909f14fa335c40b832d250234fa67bd155251633dc5a69126a23f39446f98b091642424484f8bc1223e34fc5929155102e335a592cdf316422c246b48dbd224a2f04945912719ee2c948ae4cf79be62c248928bc116424a2288fcdf3161235a46de91251782447c0a18b2119ee385c6ce8b4a99ef455494591271cfa2a8c5a6cb2522b92d2e6b48b091b7a447c0a18b4b051640c46e08c1d169a45726cece3d192a35a45848dbd0d020f6c590909f16ae3674551915d162633dc66b921317b60cb48e44e179ca238f46f98d69161236f434083db224a2c84848909f17822d5c88f80dd1b3a3cc453e8e171a7e2c8c5ed928b218e45548ae8b4919ae2d2c196828b017e43ac6e08d9923363a046bb8cad17092d266b38b211612427c6b48ab51a7a36f45a18b4114fa329433290eb08aa0cb474b844505d637048d78e80a16328948584b4d9ace2ad469e911f02863a048d78c2520612e063d68ec0970b359c5848ab51a7a2d0488f838b170a2e045a68b49179631046a08ef522b232746098c251ded2d2e5908b09213e2d245898cd296472c246b48dbd164639445908b092122385c69f8c1d1546359c5848ab51a7a2c8484f911f02862e145c08b4b16924634412915905d640c2591d15d164b2c24590909f16962d244f0918ca50319948754cd796122c8484f8b491626334c66b8baa9c2f4a0470b4a3d92423e1a70bcdf3161244946b48dbd1642427c5e08b4b16922c4c669828b1a42385c8aa928b224e46344f0928922b94a065908b09213e2d249408b1319a62ddc145877119aa351c7858bab08b6079474a528196422c24345909e96132c242e38db11a722c8488f9281147a39145928a3b1646343472f8d2f2262381494a8aa714a61c847558b31180e28747aa4b31a5022c242e38db11a7228f47228d2f226238145538b21252a2c9451d8b231a1a397c529911f13861c847b78b3099832a9c52987211a8a287475551319612171c6d88d39147a4a047228d6923ea1764590913119822edc8608cf7200144c66b39131164a2c242e38db11a7228f451d8b231a1a397c9408e45192a1004975908b18c2294c5d88d6923ea2ad469e911f0e4236747988b8517022d345a48b211d3a3aac8578ce5177e35c459d835109562bfc5ce8d8b0dfa352466791bd224235048608c0d180e3a246d49158a2634a0458485c71b6234e451e8e45164a28ec5918d0d1cbe294c88f8b21226243041cc8d44a263422c5928b090b8e36c469c8a3d14762c8c6868bb11ad247d46e585f72262348417e8d832522400a6c1d08b1ad22cec8fa52eba1162c9458485c71b6234e451e8a3b164634345d88d6923ea372c975813f0bee360c80152eb91da2c242e38db11a7228f45928a3b164634348458bb113aa3b7c37e8d2119c20bf49754da9969a2d246208c7502563bb2584cd6725022c246d48a5b156a34f488f8b8517023fc48ac8ed71ace37cc5c28b811ad247d455a8d3d1fe245646a9911f25022c246d490af1ada39146a782310bb22c8484983d111a2178c80091551aaa4a2c5f79284a12737cc8458b2521262c8c9408b091b5228dc6838bb11aa6447c8578d6d14b639145a68b491642420c9408b09073236a2841cf5517de4554633908321162e1c7005083916a0af46a04ed79cca14f48908c0d24753a266b38d69156a34f488f838b0bb2327410b90011d123b5a7f8cdf31aa6447c9408b091b5242bc6b68a5b164a424c5918a371a0e2ec4722908b170e2d345a48b2118d23fc48418df318d2296c88f8b4d16922c848de912122aa2fe447c812b254a3bb2841ce650b36420c451859b09ce31a45a68b491882392495e8b05203622d2841d15517de3d546458d411c0222d280dcd9320354a9645a84a11b26350c7728b0522613b5e3ed8ef6961335a48fa908b161234e42ec8ed720024a948418cad1fbe447c4e18c1118c243ec27590349fbf359c6f98d6923ea2ad45bb85d91dae40045849083195a422c59d8d391aa6310c69e911f07160acc53e8b2516462c847ef8a23229a4a7c27588fd0e6e1ecc7308a3b1a1a43ec8058a791762397c59f91af246a43245e18aff1bfa48345ec813f0dfa364c6b68f73183626747328bff1882191c7a38c131d7145366b491f50bb23b5c800891b14ae4a9488f87211d55420e6b3908b254a47d46b485d91dae40045848d39156a34f488f89c3170a2e0484190fb229a13ac81a8c111fbe23347705083a11631847ef8a2323dd48f65bb8f1a9dc33b847518e64a54b359c8fa8d690bb2)) (q (ReplayFast.packedGroup 6 0x435c7388e7f1e3a2dd414d8fba9fbb38445ab8b5316262ddc5d591c1002a07547ee8d47240139de63583051cee4242758ce111cb23ac4708912517822d646ab8e111795355e8ae8dbf156a36f46b28db1247e34e470282011e6242448658a831aae429c7088d57156a2d646de8d651a6a32dc4a88ca718f62f841ed8b5716a632ac5898b771e7e484c67586571fde351c6dc912d1c9a3c842bd8da11ce20a6c7048cb9193a2e02853cb9f1a7240446538c7b178233ac32b912d1c9a429c1d78a7d1f1d3ac66ac8bcb21f5355e5ac8dbd1aca32dc55a8e7b225a455c5cf920d197a2c4c5d58b8d145233848a451579a6a1eec39f91569a4f2b0c6934bcb9e7e33647488baa9e7f2be457b81d51e12195c79f4e9195f22bdc37a8e1d22be40940bc8f3ca2bf2be45ac8af702ce024487b8fb4964b3c2432b9090961339646ac8e511bf243ea708ce1116120cb45f083db1a9e39645ac8b251ab239448d18ab5202236f465b8d651b6203742e382011e62352471d915f1d2236f465b80dd0c8e1f6c7434e91973e31ac6fc90fb1d021bb4511837d199e35447488bcb1aee10744a190af1aae3ac45a68ca509ba401c02b8e151d9622ac940515f97c20f6c6a78b09065a39645928d59156a468c6de8db10b8e08046a48b591aca32dc8af8b25234644b45848ab51c2231ac182919116b236f46b28ca5164146465f083db1cb235648d18dbd1b62171c1008f3116123844728912d232235dc8588cb6a2bf2e7c3ed8c2f21354a066388fba9aaf10748cd4df9a24a33dc5e04d5f9abe2f728c8c30518d631045e584a1199e350c38d8ee71dd22cac84851d598d647545e54b219a6a47ec65e8acd19722e5414d8f1c972b233468d8d510b5e2e5470a51fb98e22dd48794b259c222c241968be107b6353c5ac8b25156a36f46b291fb1a92080453e912d16420bac5cf830517c20f6c6a78d490402171c6d88d3923212c865e0923f196e050c8ce8b211c0929f66de8be107b6353c8fd8d4904022f0491f8cb7028629f45908e04a3f736f465b80dd16b2359455a866523f6475c84d81b115862d346098c33221a32f45268df91d4e1074896519196b2464484851fb9b7a34e45898cb702862be457b919d21f63a048fd8f850dd92d3667a8b4d044935a66409048964b2c241968bd11c222c946b48cbb1aae38ec79882010b8e36c469c8bc12502432a592cab51a7a2c948ba8d3916b235948928bc116ae2c848ae9091219633ac1268bda97bf35a455a8bdf17462d548af90a09be735a4850528b9be64a2a85ecdf321792f6e5ed8e3ca32335a48c84ba19ad229cc1638ba0a25335a489451559be645526b3cd690d022e848889000a0e741cc6b34e699cd23e42593cd69164d3cf66b48f3c9f6b35a47da500b9be6402a728ce511a7d3d2e6b48f4a9e9f35a47a74f4d9ad23d327ddcd691f753e2e6b48f8a9e7f35a479f4e6b9cd239aa733cd691ccd3e166b48f84969735a45ef500d9cd2403269ecd3d1acd385e6b48d5697c335a45f04b219ad22be457b8e8116423e143764b25964a19940a190311812426a592cd6915f22bdc551915d1d021bb45908f84969b2f04534907499eb2f045359074a243296c890519d983a2a8c81852819782330c69c8a671ae22e9c65d928102864672940d15d16432c4c8fd4e1196120cb45ac8e11164238b465b8d650286447c9408d6916b22f0491f8cb7028635945f083db1a9e2ad473d912d14fa43ec7028d3904023cc46a490cb0cca35a45358a6901ba050c5f083db16b23c9c20e919b044a35dc66b8b9f0e7e1eec67a8bcaa50345748c18e3b1e6208042e38db12339335e61286472096293475b4a7d9ad22f841ed8d4f224a2f0460e8aa3049a40c483a8d391b6219948c985c6a23f39445e091251cb2356469f91a3156a43ec73d912d19ef093483a4b219ace3844584832d224a2f0455a8dbd1a7a468c8ae8bd1183a2a8c3329031028645d469c9075049a2cdc8934e119ace2c241968e1116b24a8c5678d649c232ad46de8d3d23462f4433291af1c222b749158c2f213538466b38ab5235e34f47088665185e426a708c0911b4948ae0b38dd4a35f359c8d78d3c959f48540b38091159d48d65ac8ab5246a48546b252359ca2359c71e8d39156a34f48ba80dd1a7e2d5c6de8bd10cca27848d78bdb0c8e3a1a87ccbc1225e3e3a853d1251782021c83a4b099ca239645e08b5916122ad46de8d651a6a429c6ac8d3f1b6240442e38f8f04022f4c79890fb242a43e491a8e57204a2f646298c1118ca14245cf922b19712f4e8928bc112c641d2853cd6916b22c246de8cb70286359455a8be107b6353c5bb90a71be62d645848dbd1aca2ad45e0921521f240945e98c2316b236f46b28ab5242a34d472b902518a6319462c8b9f1c2236c45ec85c704023cc4915850919712f4e0bc9154a14f429c611926d225a39ec5e98db121f6171c55182012062329473f82eb0cca23345cf8d491afa12f48c04bd39a7233ac84850a79ad239a45ac8dbd16ee2f0465b81431aca2ad45f083db1a9e44947c790111a7236c487d85c7183a2a8c1009031194a0bac3328abb15722e7c6a490a71cd22f048928b43168223346be8ed3097a44b4126900ca14f39fc656873f0f76403454190a6a4db2f04892815b010e43ec93650f99ad22c4c57c8af7001a) (ReplayFast.packedGroup 6 0x39441758b9f18d619e492d912d137a2c82895cdb11a7235648408b4d05d644b45cf90af0fde28e2758cab5194a2d646b28e11224a2be46778af3239e39441758b9f1d62427c5a18b59168226f425e8ed322561fd42d786c50df63ba470a858f09663eec7138c7118be3b2a758d12d20da399a8a0cab516b239ec6b2524d956a2d646b28e111a72420473d912c947347546bb506d810e23f4836525ba24a2be46778af309d609348364d7596b235947148e1117c20f6c6a78e591aea329465b814316b235947d78e291c222f841ed8d4f1cb234b4892925b14722f5464a924d1c5238445f083db1a9e3cb48a08e6b2022171c1008eb11a91493689d834b021649346528b591aca4a8c5e0909f247e39646968b4316823c245ac8d651c5a2f841ed8e3b1b72385c55a82eb225a2e7c90f84bd230204846b585af234d3c2679882010b8e36c46898d3919ae473c7028c5d159e395c0068d6b1da61f9474b524d9a922f441008ab505d644b42e38b9f243e36c46898c5f1a72473c1828b209aeb356472891a3156a36c48408cd7225a171c6df8201240a35248c9ce111ca242048d1912d239e427c9078c889c6f2d0c5a089bd1c6e395a92dce291c222f841ed8d4f15f233bc5798aa5177a496c7968e6b0b8e404475891929f5f38448928af919de2bcc52b8a8120db39ac5de4a39996e050c5ea8b591aca38a4708909f17c20f6c6a78af919de2bcc51c8d39156a36c45ec82eb0b8e2e7c1008c5f1e6235248368cb702862f5469c8bd90e424a8c74d88bf148e36e4867813f069a3ebc87d506d977a3ac47354a3994722a5465b845d0e4238448928bc12022432c7968aab150644ec74d88bf15722af47b484ef20da19fc6ba4eb19a722ad45ac8d6522c20bac5cf9157224a04fc758920b225a19e40438e669c5338445e08e292396468c89d924d1a72432c7848cb70cca466a784ce11249a34e471491a3239644ec5528f091c52468c70891cb2276427c5e0924d1a72432c332919b0a2a42048938e231c2e38ec79882010b8e335c8ae8aab239e33d4552827114ae2a5478988e1027a38fc7e9806107ae3a6c52490651d4e0b247204f13956a34f43328c631cb234b47898bd51c06344c68a8e8b060a37e2784ca451699466e552827114ae1c840a1919b1e11493671491a31c22472c89d8aa504e2295c647909f156a49345498a751a7a301c8ba866522421c840a19049044a291c74d4e299c5236c48cf8dbd196e050c3908e1117823f9c8e78e510cca45ac7088d0321f636f465b8fe7239e394433281430462323c5f083db224a39ac7348a7f1e12308c043911b246a44b45258803241e3be488984cd193a34146bb516ba276295c1388aa51d3640c48248c23148e3c248064e299b7a32dc0a187211c22449472c8bc11a72356480890cb0cca3cb45408f09227609c4552919b9d36291c8244d058abe3b8a8e7d125178240448658f2d239e3e3a7f3cfe71a0a44b2681cdbd196e050c7088cd71ca219948ce4cd7a24a2f0480890cb1e5a0ffc89d4fe79b7a32dc06e814316b2359455a8e11213e2f841ed9081083a3944332919d21f605e46318e210dda333c7f38665083a36f465b80dd02862d646b28ab517c20f6c66b919b1a053f9e7848e6b22762a948cd8f131a053c268928a7f22423c22682cdbd196e050c6478d0520223944332919d1b6a43ea682cdbd196e0acc5ac8d65156a323c5e08e11213e2f841ed912515e63cb4682913b14fe2a0c1ff90fb02f248146318e21241e003451184cd1fce2f3c714916b1aee39d46158b9e9b6b36f465b8e11213e2f841ed8af302f2318c710800d14463f9c5e78e2922d642c46bb4c2b860a469c5958c2a991313346318b5911c61fbc6da8c889e1329a453582249bf3288c6b4ce6f179e35a2840d125178240448658f2d210135a64088d689ccf44945e0900d1cd2420639b913aa46f30bc77b4c89958e3d32758c8e3156a2d646b282eb173e487c25e920a9ad33b9c6248d691ab538463458bc11c223ac464491a3246e3ac464491a3154630747088b59168a2d048408e67154630745a18b411bf2195c78486f5002a336c6be917b21ae37ec85a8c9d11a2279484b91289bf334e46fc8b25002a35f486b8e97224e329465b8143208d399e5e8924d1a7237e47338bab19d21bd487b896d1cee3f72840cb131d6232248d18aa3183a38448408bc9002a35f45a18b412382382474b8c9d11a227946529129242642d484b8d391bf2449c8588cb6a103493469c9090a46f2f4c69c923721022ad469e917502863074551924d224a2d0c5a08895201639f46528e97088a33547db5081a102385c71d8f310402171c87c5237a24a2f047c789631a092f4e5e0901117a63e3a926cbd1156a34f4332924d22e9399e8938cb7028619948185097a24a2d5c55a91cd1a7a2f6c8ba8701097215ec4a890971d82222c7334cd3a0163412644cb591b7a359465b8ab51c22322473d9157225a2e7c5898bab145233846698b8d246d32267588c891c222ad45ac8dbd1aca2d4c5668cbd16ea32dc0a18f3f1a8e39fc652919c96a72ad45ac8dbd1aca34d465b814319722d4c652919c96a73cfc14d8d471e3945fe5bb917e99132d646de8d651d6232247088bc116ae2d4c728911f161240445e9912d1f1e39dc79f8b251fde351c37a80151afa))) (q (q (ReplayFast.packedGroup 6 0x45e473d8d491c52306c5f083db23e616546678e75168e2d042af91c69ceb39d46bb51f39cf6200c69a8be107b6383c65c8acd197a11c473a91f31dc5306e5908b9ea5472f6c55a912d196e4a8c6b28c1b22ba03741598b77159e003437690531a363a8c5e891ab06a242d479385d5169a23bc7168ccf16b22d1c5a08c411a82448c64e8f8b1d6e0a6c6528f1a9c5b44a473a8b9f03d6489c7168f1aa35738447518bd1199e2ddc6338b591bda39fc7c581eb173e39d48948c41235538b614d8f8a964307ac1828b209c5339ec4018b77224a2a0c53f8e1117c20f6c5ac85af0e36346c7078e7f1f1607ac2389061173e2eb473a8d7695273c5459a8b2d04a92f4e69c8bd299132d6427c840921ed46b67088c6102f238825e9cbd322b9399e13988111df541b68368e66a51744945e0928b22a944165899104a4db2f04892926d1f1e4034808824d235939664ce8cb29837473469c909f19ae473c745915ca4e3273c93850ff97fa43fa8e8ce1118ce474291bcc1b246d3846708909f1cb236f46448d39152638a472c8dbd156a34f47168c891a72385c7088b57235e20948ae925b17b538a672c8dbd156a34f47168c891a72385c7148bd11f5e19e4708909f191234e46ba8e591b7a468c8e5913b154a29d45ea8bd91cfa39646de8e11213e322469c9203239644ec8928bc118b231749044e7d9cfa32949018e2917a244945e0900d0ba62ddc09f834d22ba39fc6f590229f5f35d472c8dbd234638448e5913b154a3ebc8178c111c22427c6448d391aea39646de91a3239644ec5528a7517aa2f647d790cf22ba17ac73e8ca51c522f445a18b41204600346b5813f1da5385e8438db11c2e4682904d15d0ba640327d7ce7d194a322469c8a751cb22ad469e91750e4236f48d18e11239644ec5528e2917a23ebc5a18b41148e3a6c64a8b77241139f66448d391cb22ad469e91751b7a39f48589128991338a472c8dbd17a2384484f908119ae473c893915d13c23a046e08c8894eb38b472c8dbd1c22472c89d8e2917a22ad469e8faf213e44945e08af915e6480c53a91751b66117485791291cfa329455c8abd1a8a403446891a5155a2acc84384ef23aa0d2c8ee91269cfb39646de8e11213e480c6ba8e2d2346472c89d8aa51c522f4455a8bc1233a40c473e915d182e40348d78bd911a23a042f58d69144538b672c8e11156a34f4716814322ea34e45e090cb155633d409e88e11b7a468c8e5913b154a2a547d78ac320ca39026bace591b7a384455a8d3d028645d469c909f239e335c8ae8c631c522f4484091270fde478c59b89bd1b824932716ce591b7a468c1758c251c22472c89d8aa5206139667148e11213e39646968b591c5a32dc6b281431aea460c65b895116b235947148e11213e2f841ed8d4f224a2be46778af3156a34d46da912d2102496c69c8e511b6243ec2e382011e62352490a906d1cce318c740800d0dda39e489f8aa524162d0c5a2806d23f1482e9058bbd1b722ddc09f8b9f1cd615ec6f68da1150632e47c587ad1b3628e4760513f9c2236d4896925b210234e487d8b59156a359469a921520da399c740800d1a362f841ed8d4f1c5236c42e382011a923cc4905813f21da2e7c6dc8da10af638446da912d24b6420469c90fb16b22ad46b28e51242a2f841ed8d4f1c5236c42e382011a92449457c8cef15e644fc7088db5225a496c8408d3921f62d6455a8d651a6a449490a88fd1cce3a040068d1b0dda318c39b8be107b6353c7148db10b8e08046a48f31196e25445bb813f21da37b473f8db919723e2c1d787ad1b362e7c6bb9217232544fe5de8e6b010e39a4740800d1a362ddc09f913f1cfd460e8e591a317a2460c8d2913b1c7634e45528f3119ae473c100915d0b8e40c46128c171a262ad42f58c63173e463c33c8d691446408a51cc89d1aed41b68928af919de2bcc836520b98ca395c0068d1b16ee04fc8d9920aa32712e4760521596b248546b24db5956a2d646b28e7b1b6a384472c91931b6a35d465b8be107b628e46d885c704023cc475883d1216235da758ceb11b6a38448fe51939ab2394466b919321f547f684f8b5911c647f489984710b5e2b1c7a54eb1956a28e46da87ef16b2359469a8d75196e050c708909f11c649346e08eb10fde238c9268dc1233a43ec6318df49d6332e45668cbd1d622a8c9034d6998ba35a251ccdb516b2359455a8d351c22427c69c9011239e3cb43f7913b154a3ac465e8acd197212cc8d385af1a36383a758c8e316862d042388ee30b5e35ac89f8ed2a49b2d642668ee91dc612cc2388f4c9b6b35d47148bc11c2248fc5f083db1a9e35246c682010b8e36c469c8cd7239e36d47024d7596b2359465b8e291c222f841ed8d4f1cb232946ba924d1aea32dc7d78bc1224a3ac479882010b8e36c469c90cb169a29fc55e8f54a49b35245e88d8d04022ad42e38db11a7235649269081239e2d34175912d215e2e7c1828a389d6338b47088e3b1c2e2ad4758924d1b624504896908124b639446df82eb235d3ac67168e3b1c2e2ad46ba8ca516b2359465b8e1117c20f6c72c8eb1225638b471d8e17156a32945ac8d651c22389c7168e3b1c2e2ad46528b591aca38445a18b4118c63c246318ca50fde38da784d12d210239441758b9f0cf2395c0068d6b027e3b4a713cdbf19ae) (ReplayFast.packedGroup 6 0x2b265518a95156a38fc6148a3520ae296c7b682c9159228dc51a8aa3152a050c5d38e3f20e63ff409e88e11852415c52d8f6d158a2f2c6e68d9116fe0f6c6f18d3d1a9e2bdc8fa8af9183a2a8c71f87fb1ce6050c44a848d058e40b48008e2f100611c490c84bd060a35248f24af79eba2fcc7ca4de5937a2e4a675cbf31f31400e5be8da51a792b265518a4496231d8c273883d1d46324667c8d1895a32b449068ba71be541665568ab309dd452e5ef8ad595a22b548a54a77888e27f47f14f2b8b9e3caa912cb7502ce39fa86dcf7d19c22dbc3f34eef916a0ae47774dcb9b962d5486d8ab5173e421c6f94bf58ef22fd46e14f1f86a2033478f4d639c2a3b2c24c8c5124fd334e5368a7319a539365aa84471f162dd40b38f1aa26f1a2c89b507d8e6641f270cc2491c31329e63d8ca71c9931563998c54a5c32a9c52b92e0a1db0d4487650b3954e15ac859523b985e06c491d4a5594aa358a953ca5d17da4a9a8fbcc6723ed397672e92249b5729dc6d5506f94c641ba565cacb20b1419e531906697ff2c645ff4b6f96de2c44648501595622b2480a4d659b9635948014de39aca17628d8cdb1236131fe63f8de2a3f71cfc8fd4e538b6e394a6a6c06d1a9945fe345917ea0bf317482f5109891e44228dac5632369358e5fa8d629983174c660516787fe459a61ac43b1869475e33291d6959f2b3c36f4d4594a63512914c73f2451433e55190cea173398485c4b9395f219e43dd8b8317262dcc14d8f1d0b2a23347c48d5119d52e4e57c8c6b0cf21eec5c18b57172637946fb4ceb8afa38525c9c7bb041a06ec78f8b931c292d5e3dd89ab0afa3c7c68e8e149ab7199484d4b95972a3c728d3c2d1060a12cc2d791a6a4431cdc7af4ee5a4423b928add15b19852c5e58b8b191ab549b65a585d9174632f45aa8d649797145465a8d3c9b2314548398d9096b338448df8db11ab138465338db11ab237a28c4cca72311372e6e591f595f247d284fc56f24e12cce5118d511d953ed6126815b2019447662d911c95f32be47da8c6d1666427c7088b591796205c5d586f51a6e43dc32b829b00c602325e5cbcb213e49b46758b5695f3427c7088af915ee2f047c288171c653ed65e5909f1f6a2f4c7da8b7717b6427c5898e1118f6310c57c8c67102e2eac7058a2903aa33847c08f871a8e09cc32b8ceb229209dc5ff8f21171a40ec6208be507de36b25e9d26d19d62d5e5ab912d17a53ed684f8e1115f22bdc5e0881717563ed437a4bc197822f2c84891551a724a2487d4bcba13e384457c8af71796205c9458bdb213e2c4c84081d519b23a42840c6571e154a2e848928b1a722d5c4f091ef1f0a1bb25e5cbdb1796427a5edc68b213d2d5e5ab8bdaa13f427c7088b59210234e45bb906d100644946338fe5213e38448408d3916ee41b44019125234a45e44018b590652163c1a08bdd0126192c6ae8d1b07c2383c67789071f1545e66339179156a34f45ac91611aca36f45e88b211c2d3f9687d8e8b02f227846f6800d0dda33647c58fe51a363fa446f8471229239fc78a8b35165a2cac12a845b23d546967088c6716b207ac41283051cfe47ec2ca8b951f152c866de8ab51a7a2c848d28dbd10062ad469e917517c22d046d885c704023cc471d9007225200841598e84a25344a42af8217228a08a456a8ad11dd23b8c259847122952c868ee91a4a2c338446339179156a458473d8b2123d20ca42c783411abe33ba590ce7b1c22319c5904cef8b1e0d047745125a0da420469c909f224a2be46778af32276200c5bb8e1116b231848d689e11bda1bb45118cd91b8235847c58fdb11be4934238921d1e2a48a42408f22a27743ec89d83ff12c639a45de513ba24a2f04735900d0ba644ea8f4cbe107b6353c55a8dbd1b62171c1008d4916b235945cf87db18423cc471d8d3d22ea0e2c803802123d2477c5dd51e9956a34f48ba838b17c20f6c6a78b591b7a35946d88d35173e171c65c8201031a3cc46a48e3b0fb647a28efc02523bd41b68408d3916ae41b48408d3916ee2ad469e91750716384484f8be107b6353c5ac8c67246e47448e58dbd225a35946d8925b1a6a171c6df82011d1605e4567920f1a92288c17e8e6f1b4239fa8e5d0811a72384491b91d116ee2ad469e917501ba427c89291cb239a2f4489d912709d643ec745800d06fa346c8af8e7f194a07ac70b86471d0d41b68368bdb97b644b48e652379c22319c8408d39156a34f48ba838b213e2f841ed8d4f16b204fc91b8dbd225a35946d8925b1a6a171c6df8201167e3a2c0bc8acf1a92003451190171cde368291bc13f1c22319c8408d39156a34f48ba80dd213e44948e591cd17a244ec89384eb21f62cfc745800d06fa457c80b8ca503d6385c3238e869b4332940f58b9f0c8e36846598ca9246e399c5ec52378c8e48da80bcd1b1b262ddc6218f1b202e09dc0ae8b3ca10338448928bc116ae2d6484091cf19ae432c53f8a83254644945e090cb150629fc70891cf18ce335c91f8be107b6353c5ac915d1c22473c633909f16b23a2c376837d19b2322446f8cb7239e427c7458cd911be0df4644800d1fd2346c7f286ed02f238446338b5916ee200c6f68e7f1f16116c2388a93229132de5bb88031bda3e2c23891eb16563c528aed15d1c0a2ad46de8201196e359479882b31006)) (q (ReplayFast.packedGroup 6 0x2e9c55a8d3d1b222b0456e8dd51bc63e4c800847116f62e5c57c91f514f629fc53481430a2a2e9c55a8d3d159241cc6c88df307b6353c6a985c71b622b0456e8dd520fe378c7c990011b76380c6108e2f08e23ff4472813d1852304c5fe8f99159626747688eb9100628ec64e8cdc972f41842ca88031cfd486e7688cb31826327490d4a7ba3ea2be40a18515174e2ad469e8ac920e636446f983db1a9e354c2e38db115822b746ea907f1bc63e4c8008dbb1c063084717847116f63ff44728dcd14f6241c4018e7f0b2a346c83085af18263b8c5cb8c9d0fde3bdc8bb87db1a913e4e163824d1b9936ee6808c7116f6095c23892270dfa20ec2a28ecd1d960c144138f8d201e3564880911d1b752e5e69c9011178542ee6c88ba7084e35926e6caf902862e9c8398d911be60f6c6a78d530b8e36c469c8af711c22f2c7d54ac1a3ea2b040a18ba7156a41cc4708dcd1a7a400c6c88df307b6378c28a8fd3158a42ec7988b9715f247d485d8f311582050c5d38ab520e623846e68d911be60f6c6a78d530b8e36c469c90111bc604f47c990ad193a297c61a92db15be400425e870f1a9235dc4a18bf5178530d657c91f502862e9c55a907311c2373485d8f31215a297c64e8ac11b2237cc1ed8d4f1aa6171c6d88d391bc638fc3e18fd3186a35dc387859b2002352420e86771d5e093486e4b979c5e380c5cb8c21185a35dc7bc91632002327c3da8c05249e13fc82e524fa3ea050c5d390731b2237cc1ed8f311aee378c8008c05249e353c7fe88e500a6352478188e3057a326c32e91451da2233451dcca502862ad469e8b77166e39fa602d24f02862e9c8398d911be60f6c6a78ab51a7a3ff44728ef71aca32943ed8d49027e0af45bb8b371cfe2334855cd7d228a129c769524f82862e9c8398d911be60f6c6a78ffd11ca32741e88ef70fb6352252fd1f5028636445d38de320e637cc1ed8ab51a7a3f4c182812b200235dc6bd8c34a56348c486150ada3ea050c5d38ab520e623846e68d3d1b4a36446f18b77186635947bc90ad19ed34066358c691f1a356480750bb95f2050c55a907311c237345628e3f15ee415c5608d3d1b4a2b246148a431a1e367c91f8dd924e62aa485d8bfb14b62ec47b685f7154e340472286fd25623e12560c143156a41cc4708dcd20fe30cc0a18ab520e623846e68e3f15822fb43098a5d1ecd2b068fa8af902862e9c71f87fb183e2ad469e907311c237346d28d911bc62bdc6f983db027a30a47bc9001158240ac81b8a991c5e297c7d5924f17e22fbc4f990ab1e6235dc3878c04a49f04f452f8ffd0bfa3e649278acaa0ff2be40a18af7174e41cc6c88df307b6353c7fe889512c63d7483f8a3a94bf297c5318f98958330a409e8c1f15822e540a18af720e63f2c4708bfd1f32297c7d58a8d147e47d40a18d91174e378c55a907311c237347bc90011a7a36947fe85fd1cda38bc78b8c9d23713c5e0a18ba710062ddc6c88cf71ac939b657c91f502862e9c55a8a7b146627cc8558f3111c234f46c88de320e637347bc90011b4a2b246f983db1ffa17f47e98c351aee38d457c8c9d174e2ad451989f321563cc48398d911be60f6c6a78d530b8e34f428a8b371006157c6028e03080e079c6a48e6d040e3c5c2d78d1b1d462d6251fc5fb147d2b060a18af720e63ff44708a63159607c47d54b9597f62fbc7cc4f79958a050c55a8d3d1fa635ec33b8f78980b200c5bb8d91174e359467bc42716ad2b2657c91f5028636445d38de315ee41cc6f983db1a9e2ad469e8ffd0bfa38fc3fd88e1154630745648d530b8e36c469c8d6519ee28ec5549231180a40045ca91e1206a40ac6d28dcd1c5e2b0461984271bca43047a991f515f22b2467b90b902862e9c55a90731b2237cc1ed8d4f1aa6171c6d88d3924622aa46f18c05200234f471f87fb172a47846d28c1d154640d471788e11b9a2b046198d65084e3794860902b1ffa17f47d18a6717da497c81e4f539f562a3471a8b77100632745ab4de582862e9c8398d911be60f6c6a78fd31bca352433281b120b92e565ca8a8115462a540a18af71c7e04f46149057158639025cad1f515f233dc0a18af7174e2b249188ab520e636446f983db1a9e354c2e38db11a724a547228de3180a400451d8d65202230745518d3d1c7e1fec4708fab150e22548168bc3195a38bc63583050f22109c8fd8dd513562e52602caf9159233dc9188143174e2ad48398d911be60f6c6a78d530b8e36c469c8c1d154634f494b8c0499ef2be48fa8143174e2ad48398d911be60f6c6a78d530b8e36c469c8c1d1546378c69e8cf715f2330c0a18ba7156a36446b290731be60f6c6a78d530b8e36c469c9011159227cc60e8aa31a7a3ff44728e3f0ff614548658a671ae2445c2a28f5315ba39cc6ea89631f1e48647178e03205a30bc1758aeb1da13d4e57c8143174e2b244f98cc3156a41cc6c88df307b6353c6a985c71b6234e48658a671ae2445c58f8b1d1872404469e8ffd11c236946e684b3158230cc7a98a8312c63ddc7c791a71c5d3d4e0a18d91174e359460e8aa3156a34f471f87fb206a40ac6568e2f190e26ac2be8f5299ef400467b8c04a433095c6388c6b060a2d8257bcaf9174e41cc6c88df307b6353c6928e60a4632c7c58e92309b232ad469e8b7f170637525e5d0751475) (ReplayFast.packedGroup 6 0x34f48399003213a3e6a5e5cceb07b6353c6a985c71b6234e45348bca9c8733ac1ed8ab51a7a14546098c7518e235dc65a843b1a21293e6c88ba7149e3592771c6fb149f0c1455a8d3d2432293c70a4ad39a86001a6d3c6f5002a37745e78da6a0c731a4880527f9efe333c93f4a3b954628ea7bbc515156a34f45649003196a30b456287db140619dc7528f7695931f6c5648af90e3d2b265d38d911bc62ad469e8ac9185e1f6c3238ac30362418c1a38e86959347d459b8ac9185e2e9c56987db156a34f46c888031dc62b946088e4323c6003468d92251db22d7c6b24e438fb630bc5728ac91c86458a771cad308e2200c5bd8c9d08fa33ac1ed8ab51a7a3b8c266871b1b8240048308d7718a63cc48f18d2a959330bc5d38ad316f61f6c6c88de3156a34f46108ae5193a191c6b291f5166e200c2388ee30b5e346c5644c9b86c239fa781ce051bb1493e69082fd249d390e4f9853d14b61f6c5618e42a49f09f42238f1a95f32b0c57c516399d60f6c6a792c321b2458a572cef715ca3aea602ca5b0a7a3e52800cbad111e418257ccc2f0362418a83dcd9320f54b2657c92c89a4b2be4692517795f245da86ccaf921b14b0e57c92c299f72be467d50a595f2429293acaf924e9377e57c8ddea22f2be488b510b95f2442a7e3caf91f8d38c657c8e30a3eb40048fa4d5395f2354a7a4caf91e9137de57c8df69f132be47c44feb95f23faa7f0caf91fc12d6e57c8b5a9e732be479c4c3995f230e2732caf91cc93e0e57c8f829b3f2be46cf4d2b95f234aa8b1cd2d1fa6430a7bccb7b20c130d60bc902494bf33fc6968d6e98af2ffc62b50ad8e66391266ecd91174e1d8c6b24c5d913a3ae27fcc7fb1ff230846178ef6a1a323e4868510598ba4412870cb1323cd332e124827d19e2332c5504c4989ce3462922c5cf2489401655a90051a79417e57c8ceb07b6353c6a985c71b6234b46ac8cff0cca35246cf507d95f233ac1ed8d4f1aa6171c6d88cc3214a403c6a486651ab144161aa834d09c22c4c399907d2209369e1a68da71892417a51dcac1147541f683e86f51892438251dcc1d2061375612b92269fa313847e84b9395f242ec55a8ceb07b6353c6a985c71b6234f47c68d010cf22e4c8fd8dd4959704fc5d38d911a364a446b24dbb9fa6430a53dc68b252137ae14d91031bd63c6a58ccb151632315a782d10119f23c6a7ccc13f2521486e57c91170dda3a2a94ecaf919d60f6c6a78d530b8e36c469c901121823e3c7e94e4f87fe4b6a768c18f1ac940fe13e8d64949f15f46ea4a6195f233ac1ed8d4f1aa6171c6d88d3920223cb47228f671ffa2ef658f8bbd17613a863458b1321513ea657c8a431a1e42949724f9d95f22c7c58e8fc6a00b1cfc802522b956a34f4048922a9f3f1cdc6b74db78abe36da7d0cac1233933ae6c88cea9f4b2fcc12691509fdb19147f64ceb974e41cc6f9506791c204f48328e40953320c48124e119ab238448df50b7a0223e3c7c68bc3246242da52eca6914de4b6a851d0a323e93d9e8ad8e44972f2e8c65d8b4a9ffb2c7469dcd3b22b53e4e57c8d9f247e2aa2569cad315ba3f2e6ea8d3ca4df2be44018b7716fe241c23890511a363fac564ce7f16be3b62708cd591c22403c58f8b1d19864b9296dd075177e35c47e9cb1f163a4b9283fc7b5143a3ab27b6cad3159a2dfc65e50e5a0ea48c48725057a0ae3db2560d1f502862e9c55a8d3d15822b746ea8b7b20e636446f188e120fe3f4c65692db1c5e40046388471100641842ca8e7e9fa72be48fa907f1fa6050c5d38ab51a7a2b0456e8dd516f641cc6c88df307b6353c6a985c71592378c57b8e3f0ff6145409e88e1185249bc8fa907f1fa62b040a18d91174e378c71f87fb1f963e4c8008ffd1822301c5cb8af902862ad469e8add1baa1cfc6388b7b1b223d9c2ea922920aa16542a28ab71e363b345b18fe09ecf2a6c0a18ab51a7a2b746ea873f18e238fc3e18e7f23f6165464e9061193e43547b38dcc972f40cc2468dcd14ba2e5a7fecaf923ea050c6c88ba71bc63e4c8008ab51a7a2b0456e8dd50e7e31c483f8fd316f641cc6f983db1a9e354c2e38db1159238fc3e187fb206e12345768dcd254e26846808ebf1d5a327464a90f2a4df380c610926f1ffa40dc54c8a9b154e12342bb8aed1b9a419c6758a690f863e947d08f9f1f3a4a9c4d08f671d7e3ab45f986cb09fe15ec7d48ea114c231f42324ea19d42293c63c87669d433a8464084929d4340fc7504ceba00211c448388031cfe165465f906113e6304c6754ffda3ea41fc7e98143174e2ad469e8ac115ba37545bd8d911bc63ff44728e3f0ff641cc7e588e1184249bc81b8a9b091a2bac6e68ed11c9e304c7b18c9f13424004483880320c24a7265fcdb105fa16546908cbf1a5a356488e8d12972f26847b14f9382862ad469e8ac115ba375439f907f16f611c440192290b2a39fa83fcfd302862ad469e8ac11ffa239471f87fb0a2a329485d8e2f1c06308481b8aeb185e3b427e9d1f502862e9c55a8d3d15822b746ea8b7b1b22378c7fe88e51c7e1fec28a8fd3027a2384614907f1f2640042388b97194a241c85d88031c5e380c610921b15d626748169067153a2a64617905d1f320e645128a7f1e092e5e8fa81431b222e9c6f18f9320022ad469e8ac115ba375448391f50286)))) (q (q (q (ReplayFast.packedGroup 6 0x35246f48e571822319470984071c05417667583db1a9e27cc1cc8ac30a2a34ac9618d49178a331c8628e03185e1f6c82e4fed99aa2c4c963503b827e33ac1ed8d4f1aa6171c6d8903b1986403c66e8b771a5a27cc66a8fed1a8645f45f78d21189235648ce92c3245639fc1068af115de3ef46c88ab71bee111c4fe8e8f164d3fee5f78a5b17f62bdc82b83991ff5467652d8bfb15ee30a45608aa3233a2ae41cc90669e572c4c795503b99aa3fb409f8e4516263caa8bec13f19d60f6c6a78d530b8e36c469c90111f1e39145898f2a9a873fb409f8cd51b222e9c6f181571a8647d47498e451a4233ac1ed8d4f1aa6171c6d88cc3201e387c4f98a5b15e22bbc6e08d390a2a2c9c8658e8b17e6268486c8d7b236209348be91649d272c4c3e38e929fdb3fb409f8cdd13e6296c5fd8d2119d60f6c6a78d530b8e36c457b851520762b2c37d8cdd13e636445d38de325be2a945c98b1523ea29dc4f992df162a2a9452d813d1c7e2b04545928d11962a144e98b7517e63e5253bca7719d60f6c6a78d531b222e9c6f18515184a30746118e03258638148028d2d1bb23e7c52791f4972727cc55292df14b62fec6c88ba71bc62bdc75592e5143a15948fa928d14ee300c6039066a07740ec9618c2925a22a9c8a48c491ab2403c5c98e031c5e3d4c56192c49a872bc45778d431fa22c9a8a4c9f325a233ac1ed8d4f1aa6171c6d88d3907fe43746b78f639c3e356258acceb07b6353c7cf92e11629419e7fd905694ef337459b91b7119a2b2c6c88ba70a2a40c46b282eb05d229dc7018fa30afa3d2a946c565143a296c5fd8af7027a4a348334fed9fda48ac6e08c349fdb323c9158b7715e22bbc67583db1a9e45dc6a48cdd027e39fc59382fc95172a945458fed1b993a3e20b817912d140ee5e28c498bee31227b5ca5b17962bdc8398d7b1ed625942b2903b17e63a3c7b180a51f9a452281dd03b1f5618f42468ead1faa40ca7b5cd7b1852296c5fd8af7258a40cc81a848d180e3dac4d08f611eca419454f503b826e040c8a4cead15da40ca7b5ca5b17f62f2c57b90731f563d748388f6a9d4b370c752862e959733745654f8198ca177c72b4ec58a2a3ddc7014a8d938608c444a9037151a3b12705cc4d20313d16621856f0d323d1468c87591d252f6e6e08e56a5832a9c9604bd398c6395a719c3ff1c8948be5d28f669c9f30845538f53150e393a76acf9d1ece4a547a94b15a58634b261ccc39162a3b5261cce1d18722c2e5858b0d1e0d491e8ac922f248d2f067648a831d8147960068e56a34f2dfc5c18cb9196934f61988f789bab359c6e58dd524d941be6a985c696fb2df465e4e0d96ee1a2c73f4ab5956a307c61492c520ae383460781f120dd29ce5398d3c97af2f5c69e4ad595aa34f28a5d14b1a79400e55a9002a2af2ad48ab5247a48e34f2717ce2f1a7946be55a91aea3bb477469e4af5956a2bd28acd1591a7946c68d88d3ca3c7478c69e4b37966e34f2902cab5240935ee6bd8d3c9cf72ad473d4cbd956a32f26d7cdaf1a7932d665a8d3c95b32ad456c4d35956a34d26d2cda51a7940f655a906e9ee32ad47b84f9b956a3e6a842d0851a79380e7018d3c973f2ad45cf5087a10e34f28e2c08723893e8e6388b7b08e2414285ccc59202531766188c5c9ea730845539034a1ab18f486a881d1d9137962038ef6a28b451478d500d93e633ac7aa8bef215a394412488f9201a3912856d075215a43726e5cd3d210e372c5d18b4aa4db2ad49364d3d956a34f2814d0a316aa3e2a7e5cab51f9528ce52d8a332052260c1cc8f94a5cb295c48d8eaa9a1f2c3c58682549487290c68790a525c93bc669084451db535fe70f8d931e792a1e5439034a0d341a47ad527f98d604ac7654a87950e40b2683c73f0f763e2a5d8cd0717613dfe6678f7f24fe35fc26c8ef09b77403c6618dba9e2f19047bc4ced89a233b2625c57d05a2385277ecc4b1df939b65b58d649c632c7c58e8e30947f2c7c58e8c38972b2c3c5858f8694e732ac5368a7317ae402c1678bc29f2f14248124f3d95de2bc479e4d8d98c237aa876d17f1c892e6e5cb8d6497af2f5c5fb8bf1222939666208bc2a54f33ac55a923b1b962e8c69e90871695430e4018b7718d207ac73f82fd1a4244048614ba593e62c7c58e8ba4a26f1804861cb97156a34f46b28b7f1706452a960cc1503e24b02678ccc71541298e8078cc32562298c6788e450732430c55a8d3d226e2c4c34591bf13422fcc7e9841714b6400c67583db1a9e354c6c8851517d63fec4728f65254e09347c68cfb1e164b0c7029105221228a45e28d29193a48a4701892505d63962678d1bf201e330c9588f9f17e6296c4d08f6517e6296c1cc8bea94c7403c66192b114b62ad48018c9f171a190486191bf17e6298c8078cc325622fcc7e9841714b633ac1ed8d4f156a34f428a913719e2403c66192b117e6296c67583db0b9e1ccc5cd8f8d1ff64a9a678ccf1194e075466e90bb1a8e380c8768ac9124a35246c68d2b1aee36e4126889d0af63e5a531ce451f3e3d941cc8bea96eb0e644f94f0399d60f6c6a78d5318ce31847814cc79b222e9c81f510398c2440c6639100a49f2dd49274f05888e3c12912cbad16ea04fc3209225228b346c8284d11985a344276ccd49178a367c67f4a899d5e2a24760509d956a) (ReplayFast.packedGroup 6 0x34e487e5059a1b241628ddcd9118d2310c8dd90af17f247fc6bb4f9f98e2095c7654cc798e23b326a2cd91247e37646a28e449f8b0e2c6c84da592a236425c7c62b1b212b261598d90a1771e546c850d988ba3642915c0dd1b2140164e18d9099bb1a346c84b378286364281dc2311b2140f63908d90981f40f46074ba789a23caa963c1a713fa25a2661d00f1b76330c9638e449b2336445d38de30a2a2ddc81d82fd166e47d466e90051c0648ac86c90bb15923a545c78da4a1b333ac1ed8d4f21b2367c7e28d48a1b348ac6c88ba721b240ec17e9273198e4a446b2522b8a2a33748028e03245632b46c88ba71bc62cdc8fa8ceb07b6353c09f868b1f3e1a2c09f851519ba4014701922b195a36445d38de3166e47d467583db1a9e354c2e38db11a7240447968d9f1c0a352476287db0c8e14f47fc89f31c9e48ba7cfd23f19fe39146968f9f25622fec8668cdd200a36445d38de3166e47d429e8ec4a19b35246958c2918422a9c866903499bb33747bb8d91174e378c59b91f521b233ac1ed8d4f198e42ec76c50d99b222e9c6f190d923ea2cde4018b3720760bf45bb8d91174e3c842238d64a1b340ec17e8b7719d60f6c6a790d919ba3ddc85d8d491b3e3e4c67f868b1a5a3c84531829b1f953e4e7c98d9f214a33fc7228d2d25bd42ee85d81b11d893dde81d82fd16ee36445d38f1b088e359296fcaa51f3e4b7a66ed03b05fa2ddc66e813f1cfd4b7e96f92e4a1b314548028e03245633ac1ed8d4f1f8a436428a90051c060bac7d050d9a58634ac86c8d2d1a924ac429e8f769f8b40ec17e8d91174e337409f92911ac940ee67583db1a9e354c2e38db10a2a348481d8dbb1f8a458c56091b1253a38445518c19200a380c1759046983333ac1ed8d4f1aa6171c6d8903b253a38447e29163183236ec6c88ba70a2a4a5c7d08ca520be0bac6b28acb1dc6380a94bcd91174e378c8fa8ceb07b6353c6a985c71b6240ec6dd8d210a2a3f148b191b11a723e7494b929d1af645942658e1118323ea47988d91174e3e8482f82eb1aca2b2c7018ac30df631ac33c8e4316c1433626590cd1ed64272866c4cb026e2bdc866529d9a4230646c88ba7198e319c8808d649f8b30646e0922b1d01306667583db1a9e354c2e38db1207636ec6968cff1f52145460c8e111f8a352482f8fa11c0a48ac94e813d15f2380c6328bdaa53b33ac1ed8d4f1aa640ec6dd85c71b6230647088fc520be4a747e08c3b184633548188aa514c22c4c3458bc89f8b33ac1ed8d4f1aa6171c6d8903b1b7634b467f8fc51c0a48ac565929d183238447d48f311b82364428a91e318a6319470182eb1f2e30bc561922b19ba2ddc67583db244a41446bb8c9f17e228941678ea49f2f3e5c7a551e399d60f6c6a78d53207636ec6968cff1f8a38146e091e29f8b33ac1ed8d4f1aa6171c6d8903b1b762b2c37d8cdd253a30647088c231a5a3e747e28fbf1a7240447968bcb15ee36445d3851518522b045518d6515863fec72e904705d6433c5ea8e031902344c8028c5f18de1f343558ecd209e3bf260cd03b19d60f6c6a78d530b8e36c46908d3915ee14546638c1917d6458c6148d8d18d2380c7179003123a34645fe8ac30d32298476a8a57154e4b12801cd91174e35926c6cd21198e36445d391011ac9306681d929d1b7634b467583db1a9e354c2e38d21198e44746898c1919fe3ea45bb85151a9236346908cc71b222e9c8318d649b1b380c6c685151c0638bc3ed8ac9080e400c65a8ac5185a3bdc472871f1ffe34440ef87b51d6536365648e051b4a48ac6c64beb998e34846c88ba718c244046b2503b9a4233ac1ed8d4f1aa6171c6d88d39202240ec5f5919d19e233ac1ed8d4f1aa6467481d8cd51a423a4c8398ceb07b6353c6a985c71b623d8a839d00f198639148398cc718ce2bfa839d2731b3e35248398e0524563d62678cf8d1bb23e3c8078d9f1ab235246788cc715fe3914781907393e6296c5fd8af720e630a48a48aa7245a1ae438b89f11b8e41947e68c071c8239cc5628f9aa33b2fac81d89f319aa46746038bf31f2a3a4c51d922b1eb128ee6418ceb07b6353c51d8ceb07b6353c55292df20fa352433292b31b9a40c283ecd9f19fe34b48df4a3b9c8a436483e8a3a9f2b27cc5f98ceb07b6353c6a985c71b6234e48088bc2a33b2fac81d89f31b82335467583db1a9e354c2e38db11a7240448ce922b1eb23e3c7ca868b1fd93e5667583db1a9e3e546cf8d490cca301409e8a449f2b376463191e2a33b27cc8ce8a5b19d60f6c6a78d531a56381486c8d491bb214f43328f95027a3a4c5224f599b823a02522ce45154a40c48248c1714653a4e34587331d252fae81d89f319aa33ac1ed8d4f17de2fac8ce8a450a2a27cc1cc8a5b17de3d645f58fd715860bac617906a9faf380c6e08c6523c5291669590d91a9229145528e4516261a2c9634beb93e6348481d8bef14b60e645f585fd1fae36445d38d651b823ef467583db1a9e354c2e38db10a2a417481d89f31a4233ac1ed8d4f25a22f144f992d119d60f6c6a78d530b8e36c46908bef14b60e645f588e519aa379485d90c51ab2403c6618e4516261a2c9634de5983e14547018e2f185e1f6c6f24bc59a92367c8528e4519e249ca82ed05d24562f146308cc715fd2f166ac8bc519fe111c4fe8d9f1d1e)) (q (ReplayFast.packedGroup 6 0x2aaa703c4e71c0d2c3e5878b0d08092fd676c8b9b1a363e663b18f989eeb2ddc09f91371cfd3f163328e509b4b3b645cd8fa30afa452a825cb37149a412a546ca8d1b214b0680292c09c9f40147274ed5a00a3b525e0cda5178143566d290d4951336945444a87a00a2a1a62ecfc518b933ae6758f75195a00946f58e04a4fb49f46c851c5a38a3642572cfc515c94b9681e92e49ab7356c6c84ac995922fd283fcda520fd3e967d28d90a1ff43fc6c85169a2d23642947d28f1b213c665648f189bfb2b246fe51d7a3ae36428b7d16f1b21349e6938d90a16342c46c8523ba4763642793cf271b21295652a8d9097ab2cdc5ea509ba13636427b7d005207a3dba660ccc11b2145c68029170a2a72cdc8a950a5a4ce4292890d1211b21497e81d925ea5c340f49705283a0764a0a89ed005227946f68de8d90a22740ec88951e1a00a47828b2d00522c948e691c8d90a41b48346c85151a2a236428b3d1671b21446e59b911aa37340ec8dc51b5a36a36428b6d16d1b21453e8a78d90a19f2cdc8674f559eaa3642857d0af1b21416e82d8d90a16742cc6c84d779aee3cc2739d0051ce53a1e9158e869b7336e47984d499a92429274ccf751b212a1681e8a849c732cdc71c4dd79592375a573cda515cd3c3e81d8f0e99bb2cdc8255049966e4122823cb37208d40de8029036a06b401481a5033a00a40ca77fd03d1dfd40c659b90309df340ec77c4ef79f8a3bda816d005205940ae802902aa1b343642774cb199ba32c2659cfc519653b3e66e8ece9b872b246e14ec99b4a3b2271ad03b1c693b1e81d8ec69d8336947604ebf9b4a3afa75ecac91d793a365648e8c9d773f1475d4eb99f8a3ae275bd22b1d6d3ad69158eb49d5f36947574ead9b4a3ab2755d03d1d553aa69158ea89d4f48ac7534e9ba07a3a6a85dd0bb1d313a0e5648d531cca35b47418bf7070249b45718dd69b573ddc6d550e39b2227cc0ab8f5517de2fcc86e4b7396d62dcc7c44f4f96da0a6c7a74d9f9a9e2e741ed857b1acd43a66c890a523ea359c7c983db247643a279dc4e111f23cea725c13f1f32392c7954a43959230246038dc2a4e738149394eed8abe3bb295ad2b51b2134ae30086d116b53cc679890a4955332948bf4f5996ee39fc7ac82fca14b40148528b131552321c6958a431b3e438c3e38e191b3e290c69590a522ee34247dd5177a14a2aa46958a431b3e45dc878900516522cbc0318b130f8e3c1c70e85af03aa351c00a8bcf1452321c87191e722122ebc62a9273154640b48ed8cad205232b418b83051e2a11c49235029a05231b45bd8f791f0e061c2ea8f20a1e343c467f8d2c9c3340ac55192731c3231348f68cfaa05340a45144aa99b2242946958aa91486367c8718d7f152e30a452d92a9166a49cc55190fe966b2cd48f38d6f1bb14aa66958aa9214a290c6cf90e31afe2a5c9548b7122862fec5518cfb24e52fee8028d9114b62fec51b8a3518523da4739903520562b844b281f115b247647ad52a99a56290c6cf90e31afe2cd459b8aa9214a34ac5218d9f255234a43e38f07002a338c6798a43220a4292679cdd917de33cc9398a331ae533ce62d8cf2a20b44148bb4d6f92c635bc67f8d2ca1c730548718d289aff35fc8528a430f8e367c6a291f5205e0c5c661502f966e34ac5218d9f190217dc9398aa3205d2ebe6298bae998731ec12a8b131a6e1bd46848cc29a8b429452187c716261a2c6a289fd1745351612a8d370dea3c2a920d1a72482378a7ddc73321e14aa659b82490e6649cc6ec8d7317de28ca6bfcd2b1552367c6c88fa519fe34b46b750e3983e30746ec927321c635fa8edd00523b534ae69590a5148645dc66fcb130f8e1a2c66f868b189e31342478b131e161bd451481d525523d4466c81791f76059c8124cdf9e16332466f50a5955242947228d451ebe367c52f4c0b959e39fa91fd03f1cfd35168528e451b3e351469583ff1ade33fc6964d459b3e290c6a2923f155242946cf8a431a8a302c0bc9176981740f46c88c631c4200347f48e45154a294c5fd8c0b1806301c60b8f551a52287416483551d363da463c92b698172cdc7228aa514a640bc6408d9118c638845118bcf001a3fa41cc8f5518162fe487f8a9725ae095457d8d0aa47f49cc6ef91769ebf36445298bf31ebe1ed47aa4d459552367c1cc8d4495532aa46cf923e9f272e7c7c98b9f15b643348ac4f939b5e2dfc6f14f7794da41d2683c27d1db237cc6838cab1eee09f441e8c8313e6296c9538399201a399468c8d2105fa3e62683cdcb22ae431437e8d931a420bf49278f4b1356341a7bbcc832443171c6d88ccb9ade34e46ac90751c8a1f1c76c8ccb17353b665bf8b83229541a648d89f314a641a476c8ac320b141a65648d9113e632b4834920d1bfa3d4c910926d171a2e2c7bb8aa502ce3e4c87d8d6f1a5a356467f92c31c3e38146b686fd1b1e39927c9cf77154e27cc91081670e7e43ec6e58d391a464372834d23b1b21348e81d8bef1a453dde76c8d911eee27cc910891b14a628dc51a8f5518162b0c87f905920d13b661cc89f29eef40f448d89f314a62a12910cd9114a626845f992209ea740142758f52a19b2e0c6f152b19f8a30840128eb89ff32fdc6c24ec59e4e3642920cd3516fb2df465c4d0796ee341c78d4aab955649028ffcb4b1b62) (ReplayFast.packedGroup 6 0x299c5d890fb15ea359c6c88f4d1c9a2ddc5a58db10b8e323c5d189ab1e360bf44668d51189632747414f059ace41649368ab71b2231c49374d91a476372a5edc18d17b539367e791572476372a82ccb3314b614f45619058966734045338bb121f632646f98e5094cf4a9c76c8b9b1d2e299c9538ed9173624a4690906294cf0bf45338b330df9299e49490629a0336ec6968d011a72404479689f314ba29ac72e8c991f9e299c7268ac3036236445338c6916ee3c126c8cd590cca356c6f98d912162304c9618dbf10a635b46898d7118be29c26c8d10d1b2129c68ab8baea373404479689f314ba29ac8dc8e5c9ae332746808d3920223cb44f98a5d14d63974533870f0256359c85b91b9a38a439407a91b89a0336ec5bb8a6723ae35648de8d011e0b48ac76c8b9b1d2e3c12533d23b1b953e368088bc31f1e3e345338fd31ae129ae5358a7121c93ade75b84691d693a0e38783051aa639947418d6d13e621ac6e18f9d20b62fc47e290c0986b370c5f890b69beb387479e4f4f8dfa3484671922905fa3d3a6f9c6651f4142f65fb81d1186e370a718cf2d1c620f6c6a78ddea05341bc8084e319c6240a485e8f2d14da3b646f990111a7243ec6d885c71aa6353c6fa8dcb186a2f7c41884b3153200341be8cd9147e27cc20b8def24d23d0c7348d5518fa2bf40f3900f23c92a665368c3517be3b646f990bd205238c479690111a7243ec9028a98986b3cb48088e311a7243ec53690bd205236c42e38ed91be62dec9028c35222e3e0472b8f491e5a40447188d3921f629b48148ed91be6481472b8a23179e1bb45bd8a6d217a40a47188f2d202234e487d8db10b8e37d46a98ed91be648145a59117200227cc6b6877900223f447fc8e689e9300347328d93176248ac57f4f8198a611c48304c358dda30d26faced91be648146328e4d1cca44dc25e8df517be31c47c04df598ca37d45118dc11aa23b2c6258c731e9138c67968e311a9e0f6c8088d391b62171c76c8a6d1be640a485e8b1d197a2f7c25990511cd22c7c73288e30fde44842708fd102ae20b46988d6b066245dc712505192c645b258fcf2713e6448685e90291f3a0bf47188d4f07b629b458e8e0f17bd2c7681484711c62353c1ed8b7b15b63cb48088d391b62171c76c8a6d1be6328c85e8e7b163a0bf42ca8f9d1baa489c4f98b97254e349c7328b111ca12c768148e311a9e0f6c76c8a6d1be639ec79690111a7236c42e390bd163a27cc5f991b722ee44847324b1d9cf611c45bd8ed9163a2c7c51f8f391f46414463b8b5b254e3e647324e319e5a377e6a985c71b6234e48085029a17a3cb481490111bbe0f6c6b38ed914da37cc57a824d169634e48a88fa5181a301c4f99239206e40d4718924115460e242bb8e5117b248ac88e4ddf9e5a404469c8db10b8e353c6a9521b959e3a02745cc61123a4972814d0bd205243ec6d885c71aa6353c1ed8d67238a39a4745921b001a377c5fa8bb11cc940a67968d39202141be8378d3898ab34ec7224baf9e9a3b6476586fb0a8a346c5998b9aa21324949204ef19de240627a8cf511fd534b66968dbaa0df41bc6d851e79ada35225f1c0f517c52cbe76c8b9b165e4a42783cbf31ea92cbe1cc8ca5084e45bc6178f92a1e32b0c61986771d312f8e76c8ad1011e490449290d49e33353c1ed8c9d097a166c78c4f0d97e645427fccf93059e3fe28dfcc2f1c3131fe15e813f18fd46163e391849e9f3d3c78d52c9956e3e228c2c5f71626461462682490bee2e9c6218a291ea24b226ddcdbb13e646fc5f98a5907323d52723c5cf091e391c5f18f0c97b700949204fcf9db237ca807cbef18463be2939cc25184249ca726cbb124562b5476c8b9b20c6440c37e8d2105fa39325d8ced9176239448078c991be62e5c5bb92a71e9a319456a84471e360bf46e08e56a01f403c632923b1b95403e9538b77201e3274526cf4d1db22e6c56a84471bd63c6c8a588cd18e235445b0500fa54e403c5d88d591b62171c6a98e8796ee3d3476c8b9b15aa111c6f58f1b2296165468d92271f46190478ccd671e3235b2618c2650c324a6a5d8d1d7176230246ad4bb19db22e6c3328bb11b62171c6a98ad519ba4a9c858909b036231946b68c131862359c20e8e871d4e32745268b612216001a5d8cad51a7240447968bb123ae27cc64c8a5d16963f3c85b8c232476372c7a68ba30cca40c45528f6714f62f6c17e4fcf9f9e3024332909a9f9f2b5469c90111e5a475c4f98a5d19322d2c5d1866520622a947b38b77088e1a2c7e78bd29763319491d8dcaa3cb47947284f679ece2c7c58e8bb0999333248544fbba22e334a5dfcc332135403e8078dbb13e63b145df4d099cca171a5abc80316ee20947a68b571c2a452c2a28471245130c676c8b9b10062ddc4128f4d18ea1c3c5b08b570a8a40048a54f4d9db2109c5cd4f9f9b261bec6908ed91f3e3d346258b9a9d2f1cfc3dd914a9667109c5bb8e7f1e3617544d592291f153e062ef8b331f01352e08a90ef1a963a5a75ecbf718623af2915ced9245545de76c876317352b5676c8acf02ce024456a8df29c330e648b7522b84fa2e6a81dc16701223e2a83dced9031e2e6a8f2c5f718c2481483d91e49ce739cc920526793e6139c73285c71b6234e452d8aab93e623e47aa8bef17e64372614cc291c0a))) (q (q (ReplayFast.packedGroup 6 0x3d3456a8c9f155a1fb49368b7b18e24512786d1c51e1a42da5b3ced9173644dc56a8b77027e33dc8a58c7116ce04fc37d85451a3635ac69e8f1d16ca3b4a5b3ce1516ce2d8c78e8595119a34f48c54e6b99fe34b251bca371db20f6c6a78d52946f171c6d84d0994d2353c1ed8bb11a1228da534ca371aa6171a51bca6f1b6234e2537ca6f146e29a48724e319c6239aa730ce610b8e34946a783db17623992730ca351b6234e2692cd251cc128d651a8a6a95ab32b456a91dd24e63a5c6e590691a5a359c6699177155a2ac476c8b9b1d7a30bc6d890fb0b8e30846a98d6d113a3a3455e8ef69d7b34e464c8dab1eee3af46b692c31ea6392c7224ebd913a3af2669caad15622ec46a48e651ada171c44e8ebd1b6234e464c5069976241a46d885c71cca45dc6a98d4f23ba359c6568ad521f63d4c9398ab3155a29b45578ed916ee04fc15e8b9b21b23e6417e88cd1f3a35f46698e451d42367c7608c9d0d963b4c2538d54a1b327cc52d917715860e6469390d9201a352c6cf5069a4e629b48ee8d671a7232646d590691a4e332a939d2732456310c7e78ed922ae372c8ee8d6715a249b45a592411a022e345c58b7b18da2b546568bb11d5a34e46d890fb0b8e30847a98d531cca04fc5748d6d057a3b245d88d391b62171c7328ed9058e093472c8d0717353b2681b857715da2f64764907f18b6447464e8d170dfa3bc45ca92671f053ab6939922b19063f3c76c91571b9647746b38ad124da2d2c9208d01171a2b546568bb11d5a354c7328a5d20d2394c76c8d6715a249045f18f0d238a295463f90b697c74b6c5f190d51f1a227463f522197c6471496d4ae98972227462e8ae91d8131fe6b689cf24e2319c63f4ead9a5a372c67f85c71c0a36c46108f5319a240dc2468aed1d5a268491092da99a30b1c1268ccb25b549ce6dd8d2d1db23f3c8ab8dcb23ba359c5688b4b24822b546568cff24e63b647e791571b9647746b38ad124da2e345c58b4b24822b546568bb11aa639946688d391ca243ec6128aa323c23d4c8ed8a8702b6321c2bb8aeb17b231746b682bd1cb227cc6598b2f20160a0477783bd18a24942668cdbb1f9e455c6e591dd1ace2b546568a5d20d23d4c87d8d591ca63342939c5c71c0a49cc6d88f5322ca34e46ac82c702b60934551907521ba4b6c8ed8e450e6615dc34592cf1a2638746d38f3c9cb3056c1268e5920163e747e984a119fa3ed272cc2bd1cb22fd47774e538e6e1ecc96d4cd1954a4b9252ecbb11cca45dc76c8fcf22ae372c8ee8d67169629745f191c520ea4b6c7228e4b173529765d88e65027e404479691771aa63f3c76c91571b9647746b38ad124da2d2c9208d01171a2e2c5bd8cad196629747c68f67065a33446b684b9113a3b043d68e531739334615e8cfd11a2334476d4cb3976239948bb8d531db23f3c8ab8dcb23ba359c568926d171a2e2c5a589f31bfa35b459788b519fa3e3c7228e4b17352cbe09f8d1b165d43be8e290e49a032e345c58b7b22ae372c8ee8d6715aa32b464a857b1a0234b46dd8d670af63b646e58bb105fa34842b28a1d21de372c50e85650b2a0bf46908d67123632545d88cb31a7236c487d85c71842399485491771c8a30bc82d82eb1ca2427c88e8fb517b215dc81b4cb39a5a36ec50e8565199e34845d88cb320223cb46b3891b192a42a473d8d2d1c8a40446b38bb119fe27cc6fe8d6d21963e948e28e051f1e33f47324cb39aa6352496185c722ee36c4617905b05d635646248ea11da943be5ce8d531a924b0c2e391771b622e6c69c8c2f20b60bac6ac891d1892346434c8ed49a0334048778d2d1b762ec467f8ca5245645dc73285c71c0a49cc6d891651ab214845518cb315d6476a680ced917622e746a4917725222e6a73dca5d1ecd42a666a8b1321513a8666a8ea0a3bb477473d8fce97632ec420e8d671a0247747264d019a023d346c84d019a0236c42e38d53176207cc5ce8c951db22ccc5bb8d1b0b5e16545338d011b62171c6a98bb103e62e7420e8d671db240047a588c522321c3c9534b339e3a03345cd4a67976210746b384691db2299c6808db10b8e354c6b68b3316ee3644655916915ba2b345ef8e830b2a23346ea8d51193e2e6c61b90b11ab648642428e51215e30d2741cd011b62171c6a98d6d16663b646c88f4d1c9a2ddc5d881f3173a3c6c0668b9aa2d334046d885c71aa635b4599916916963a0c92051699a0236c42e38d531ada2ccc6808db10b8e354c6b69169176207cc5ce841d1ace3b645bb8e4d1b2249b47a68fa31a363c7c5cd4b33976211a45588aad16663a3452d8bf724f92ec66808a67176243ec6d885c71aa641645a58ac515be49047828ae720b2364456f926d18e23c145a59241158a3b647a68e4d16ee34045338bb121f636c42e38d531a9e48a42a2864120c148a693f8641245241542ca8fd91b322e6c0d88f1f1ac62e7464e89090f5a35547648bc10482056c86e8fc51d512b9e6b689430ad212e45218e8d15ce3b045448a65049a2bb4076902d202a2a7454d854321b2294453c4adf958a2b7c6808db10b8e354c56291691ada416456d8bdf1db236447a68e4d16ee1c3c5cd89ab1896347478d4adfa1e2359a562d0591f9e34045338bb121f62bd47828adb158a2b8c56f8c8e9d072b6c5628ae315be323e5ef8fcf1a02) (ReplayFast.packedGroup 6 0x2f5e6b384fb0fde0f446aa8d6d144a2f5c61a8fcf169610ec6109241222219d487d818d1d712eb65d68f16955f2e846e58c2f193a30941758d271dee42c45578d2d1742372c61782eb22de1ed48588c25193a3bdc5728ebb1a4e2b0c8bb8b7719fe13ec1e88d6d1aee354c93a8d550b8e3f3c5a587731a6a49046898cb9004a33ac62c92c2955f359c8848b4b155e2ac493a8caf1a9e35b482588d10bc644546aa86eb171e3ca2888ced91bc630848888ba11b9630bc56a8bd915aa316472b4bd997b21dcc75d8eb9157a30d4571926d24de314c72b4c219b762ddc5d08ad51b96320c6088c21184a356487d8c0b05fa370472b51099742372c501910898bb317433a8d54974334b476c8b9b174244dc87d8d39176233fc7028e652586479c6b38b67088e19e48a251379b7634b46418bb11db22b5463291371cc234246a48e650b8e36c469c8d5920223cb45bb8f4d1bd62e6c526914b088e32746388f1b1d0e404c17e8595119a39746898dc1244e354460b8853204e327c3208ecd190e35b46548cb1186e28946008dc2a26f44dc6328ad516ee04fc8d982fd1b82395a89bcc6515aa44dc69e80071b822b5472b51e79a5a479c5d08cff17623b645ab8e651c0a31945cd8b771e9a200c67b91fb22952d5e89b91e71db22e6c56a8b7716ad479e6dd8c83176232741828827097a479c7308d091a9239946a785c71aaa36c469c8d5920223cb477c8bb1215e479a77cd0b71cba308c5f886eb1df12e865d091db060a36928edd1db15462a548b28a3517422ec47d08ac315762af46d28c9d23ce2b2461a90af011242dc8728bf1156936965d08ed91e9a2ddc56a8b9b16af2d5c6d28b631a363c6a8f3c70f097a479a8edcdbb1742320c5d891db1ab145965d08bb11a72476e6d885c71cca12f45b34ba19db23d346418bb11ace2e8469c8e511b622a8c60e85c723b6354c7328c87027e45945cd844725220bf45da8bd916ce3c645ea910a976b3ef47df8c5f0d8e2c5c5da8fc6a2cb27cc5d88ba11a7236c42e38e651aa63c645b34ba19ace3b647a68ad517622e844f9916515ea1c047e78f751eee38345f7873322fd2fbe46690991aa22fbc3e38ca70b9e3b1c9418d49193a353c70a8d5509322e6a7bbcd6722ca2bd47e78f770e02391455392e4a2cb2e846b38f4d15aa3dd48b284eb049a056c83a90ad21d945966dd89f31db23d346418bb1206a459455385c71cca3e9483a8e4b17353dd66dd8ed91e9a2b546418bb1183a30546ac8bd91b62171c73283551eea2e6c466844705d21f347f14e4b9c9639125d0cd671b563f3c5a58af5174236ac7e78af5169640447968a6f1e9a471412689a11f1a45448b38c6b181a301c7b39239206e1a2c920926d15da47ec64e8ebe97434b6c5d08add21e2490256ecfcf15ea2b5456e848d21aa2f7c81b8c9d18e230445d750c388ee0ffc96d4c8395aa320c8618d2d249e33fc5d8907b1cca38142e3922b15aa320c8db82fd1a4236c488e8d13182a34e476c8ab7161e2e6c55e891d217a440468c8c5324ce49bc6d58f8d24da009482892db112a4772587cbb120f648ac56a8c83236e165466782fd1f7a34846a48ed9158630bc85891bf1736416c6b689f3123a44042238c8b0abe31446298b0f1dea2c6c7c150c3a186372a83dcc8320f62b548db8cf916a241ec76c8d19123a2e6a5a8cb511a420bf491f4b519db22e6c34c84e715aa273c76c8b51245e30f4927911720f6320c8db82fd1f863ef446685af1f3e372c61788e3220224742238c5324de3e2c56e8b991dd23c5464e83d1012e327c7f18dbf211a32a4958926c9b7f34b487d8dbf258634e48ff8f8d248235b45128bf11bad2e664628b99203e25a2917cd1b247d3e7e7cf922e94e7158c96d50ab91c60f442af90aaa11b29cc846522fa0f63b648318b9a9f3f41ec6418c691f3d48fe56a8ea2990748ac56a8c831a420bf47518d2d1ace493c67f8bb11cca381491f922f09d634b45d88e650b8e36c469c924f19fe38146a48d671906348417e92111b261bec56a922f154e3d4c81a8dcb1822301c60f8d3d22a2437464e812b1a3e3aba91fcc831a420bf456a8d671db2120c57a8b77247e372c2ea8f4ea45f34b49178c831a420bf456a8e0ca45f171c6d88d3920223cb49278cff1c0a359c722922f1f4a432a641cd2d1ace493c6418cff176244748598c7b154247dc5358e650b8e38146d88d131a72334460a8dab1e1a3f3c96d8af523b942ce88e8d67249e2ec476c90b31a7236c487d8bd90b8e39946249271172e3b648318b9a972f372c5cb92e11c8a3ed460a8ad5241a120c81b8577248230f47dd8b4a972f346448e8b9aa16734b488e8d67249e33fc5d890b31ace31246b58dab1f9e2d2c9108dcb20c62e5a859ce650b8e38146898c15216627cc2fb8a5b1a320e6455550b3a0223cb45378f671b562a9c27590b31ce62d2a8eec1f1206d29ae76c86991a3224745cd521195aa32549084c3d932e16547518c3ca317445c3768e5696332e5458c8f84a49f3b645cd922b249d42366b6908c9f3f12f47cf4d3d9db22e6c70a8ecb0afa31c48a54d6ba4e231247c64cc592c64b6a927cad5220631848a5924f220142f66339100986b30dc85e8c34a1df43bc85b51458b36327478c8d6d216e30dc8a28a2517e2370a809cc650f9a404c6628ecca28b)) (q (ReplayFast.packedGroup 6 0x295c82490311812416c70c8a1d1c2931968d78c65175a39946038ca5148e395c0068d1b1c194a3e52d928e9d8f32742cd8ec717e235da523ce65175a301c5238bad1c62354c2e38e6518ca462c69d8e45180e32948978ab715762af46d88d3922a63e345648e6f14ae2a946328b3f190a2f5472e90af1e0e35dc96d8c7524fe2a1459c8c9521e539be6328d151a2639bc81386c7001a346c7f58b6d1e35291e3328d48a2a7354c2e38aa514ae36c469c9153251e39745238a73207a386a539ca731dfd3c6e5b58f1a980f38c46328c0719b22adc6038e311aa6171c61c8f8d184633748188c8121622c4c54d8d770b364a3c72e885318ca462c59f8d151cde409c300837d1ea2311c7d64cd99a92475c72e8cd923ae39746118d5b20962afc7538b13192a07cc72b8cc91b7133667c68bd30dda288c66c8bcf1aa2237c6ad90b1036230246098d77209604ac6208ea71cb62d847738c95083a428c7bf86cf1dd14a3e1cc928e987331945e9832d0cf200345118bcf1871301e7188d530b8e31948c58d3b1c8a2a9482490311812301c5298e5d148e295c8b78a1d1d35294e52983991ea9385672e8a471d3539be6328d151a26409c00686ed14463fa47378d51162e38547c18b0d1b9146e68de896b237140a66a790289bbf353c6ef506f9a9e41bc8654f6794d23d9a692cd2520ad34b66a792c31a5936ee8b88dba9f5b3eb469650719a4a41c26bbcba11aed354e6a78d529ab335646dd4db9974236e26a4cd4f1a9139766928a691cb9344e6898d2c9ebb34945348f5c9a2b345469651039a9e36ec6a985c71b6235625d6cdbb1a9e354c2e38bad22062eb473291af1a9e31946a985c723162d64652906316e647ba881cdb11ab246bc6308b7f173e32946b291011b2600348f75063988631948c58b3f16aa418c88186fd1f1631c45bd8b1896e72adc00686ed1a363fac5b98b6d1e352eb68d78dbb1a9e39946a985c7175a353c6a985c718ca462c5ac81eb17422adc632918b167e42c46bb8c751b9647ba5d6cb9f1b6235646218c6116fe2eb46b2818f1a9247bc8c58b3f0dda426c5df8c131b5e2dec58c4de3a14647d45aa8de2975b2dfc6308b9f1aca440c88091590dfa2e848588bad1aed2dfe5bf8b8322b1372e621800d0dda364c58c90631b953d460068f510dd93e366a78d530b8e3d647c6527f98ea310493f8c570a893d666d88d389ccb39947ac92a09edb34d45c18f6d19712b265d08c9d0cf2166c5648bc29eb346bc6a789f314b632946a985c71b6234e48eb839920223524947813f1eb22f0c5f98f5498e731d493f4e159d9638546388c731f1615f47f552a19cca32949508dbb1a9e39946528d530b8e05e46d88d5918c22bfc6c9800d1c414a866a78d530b8e3cf45ac8d9325412b265648d769ccb27cc52d83991c3230347aa5231a19639126e5cb6b1fd53c9e8de8f27178529a66a78a689a4b34946a7cd4f17430f6c5d8cbb11742372c9188e650b8e36c469c8b4b190646fc64c4c839a5a36ec5a58bb1246239942e38db11742372c6418d59184a33fc7be8e051546411a5a5cdbb19062ec49188e650b8e36c46ac8ba105d6372a7becf7d1b762ec49188e650b8e36c46418d5916962ddc69c90111e5a2e846e58c251a122b548238aa51ece2c4c3458cd51cfe3c845af8ba29efb2e846e591bf13e548c69188c831efa394483a8d1b1e7a45dc56a8fb122fe36ec7d88b132462320c7be8e5121fa3f3c83a8d1b1e7a2d2c6ac8db10b8e354c5d08dcb185e04fc5bb8ad52442309c6b38cd521f635f464582bd1ada0b3c5f88d85159210ec96d9241031a2a328bfcf8d065a45fa6becdbb20ea23346be859519063df46ac8db10b8e354c76c8b9b155e45dc09f8b771742372c76990ab116e35b486d8a25059e2fc464f8d8499ab0bf46e08cd50b2a2cfc72b8c4f1e1628f48124fb19b7648c46418f7d1ca243f483a8d1b1e7a0bf45a58d591742372c7d88bdb1f9e41d417e8dc124352f6e87d8bdb1da93ec676c8b9b088e48c46418f7d1ca243f483a8d1b1e7a16bc1068fb1119a35f417e8fc31f823ef45a58aaf22ee04fc5bb8ba115aa372c7c68c3f2442353476e8edb1ace2da4253910f1732411283aced91f322e6a918ced917363e644668d7d05fa33542ca8c831efa39445579177027e445c918907513e6389452c8bf319163d52918d117246249141748e251c8a3b746458a5321c53df676c8b9b1f3223346be82fd1efa36c42e38d531a9e2e846e582eb184a30bc76c8b9b155e45dc09f90b11a4e45bc6b6910b191628743c290ab20963b4c6b388b7094e33745ce8d55148e222c85d4f7d9a5a2e846e582eb184a30bc76c8b9b155e45dc09f8b771a723e6417e8595119a3df46708d7d2162349c8b789f31932322c7ce8b4b208e3b6c769915b15462a9445b8e4516de0cb485b92211ace42ac6738d6d22964b0c2848bb2955f2adc6dd8c9d22ee04fc5d08dcb19063b645cd8c2f155e35647288db11f32171c17e8d531b82353c5eb8dbb19062abc6ac8db10b8e354c6a78e51193a2e846e5920d1bfa36ec5d08dcb241a320c5578d591b62171c6a98ed917363e642ca8e5115aa0af4468926d194604fc5bb8ba11b9629b45568ab3193236ac84c8d2321b149b65d6926c9bfb35b425c8dfd144a290c64c8c35169627948848c5d2481) (q (ReplayFast.packedGroup 6 0x2a5469290ff20e22a1c2e38dbb1f422aec662906f1eba391465d92e1104a378a54bcd53235e30a470c8a571be632b460e8aa3205a27cc52d90ff20e22b0c54a8d250b8e36c454b928f1a7240446dd8e3317861f1c5368a7f1e5615dc55d8c0e998b29b453f8577181d295e8d78d2c9be7354c8d78e6b1c0a38646f98a57198a354c8d78e6b1c0a38641968aa91da1295e6ac8a569be737cc6a44a579c62354c2e38db11a7238648d78e6b1c0a2a8c60e8c291a76295c86190ff20e205ec7b790c3256a2a3c96d4f6f9cba3dbc59b9005154647c2768caa3183a411a662ce311ab2354c2e38db11a7238648d78e6b1c0a2a8c60e8f8d198a3b448f0902b1f42433c6438ca51902454c5cf8c81194a354c2e38ec71902354c2e391bd1cba2f545258d13222638d462f8d77193a31d2763cd491d8e4a3c7874b9f9f262e7c7018b7f210a359465c928f0cca15ac70684471cba35248fa8595119a2f545258d131c6a261485284a71fc542965d890a4a2a738647188f8d22a634ea787ce5d17aa292c6898f0f18be2fc46bb8c7598ea3b2c37d80070a8a3fa47df8d809e5727cc8eb8d4909a23cac37a8d3703aa2adc5898e39216232046bb92d3080a166c6958b5b16ca33326accd531c32356455191af185227cc52d8af115de40a48eb90ff1a922a5c7de815718d627ca7decb9f16fe359422389fd1f320bf47de8b27082e1012635cc6b1f4242bc6528d7718e62b4c6ed5029a052296c1cc928f1eaa2fcc5e14a6d94da2a0c7b88c331d3138ce70c8d530b8e36ec814928f17863e3c7194d59a35e34b270cce31235e38646ac9103150a354c7358e05195a47dc6348d531cd6381488386fd0712377469b8d0f1f1a205c67151f7973e2dfc81f91f71a420bf453d8d64a3ef2e7c5bf903f23ee2dfc5cf8d530b8e36c469c8c1f198a40dc81f911d1a2607c42bb92db22da4212542cd53235e35647358e05220638646568d3b14ae2a9c6a985c71b6234e48618a85206a40cc6a48c11182a321c689827324ba1bf45858388a3ef47dc7c64d0f98d2354c2e38db11a7232b460f8cc5206e321c6878c1f1aa6171c6d88d39198a40dc139891d1a2607c42bb92db22da469c55b8f889a1f343c7c18b171a2607c42bb92db22da469c6a34ed1983e331481a5107813e441a585cddd1a6e360658b8d0f1f05338e6c98ce31b0220b400a8b0a9ab338646ac8ed1235e4b046968b9f1bbe2dfc4f987c721c246146a491bd17863e946f19263002a338c81f8aa09da346bc9608d2d1aa6171c6d88d39173e377c5bf8e0313e6296c5788aef0bee3b4437e83891b2634847c28ddd1a6e3ecc41682fd082e2aac5bf8f9925912aae6a4853d1d8a2aac63384e121a23d041a689691dca3bec223829b20993d066898f41154e39148658fa522b2378a7a0cc15195a40b464385771e822e4465c515992da241c8ac4ed193e6387c7628d491da23122960caef15e231a481492c10dfa3e1420b83891a6e17dc9698d478e7e1eec7c552c18bee27cc70f925d1d8a35226accd530b8e36c46ac4e19a35e38c46a98e191cd6440c70292c11a8e07ac7188d53235e39ac70291071a420bf47064d47973e2dfc81f8d530b8e36c469c8b7f173e351c69082fd1c19351e8818c431aa6171c8fb8f8d183e33145898e0d16ee0bf42ca8d47197e333c8808c4d18a2314c7e48b951e722c6c68c86991a9246f48dc8e5d1bc60dec8898e351aee32747765101a202359268ccd190eb2329a883cd530b8e36c469c8c6923ee441c80c911d1f1a320434c8d13183e33146a491bd1cba0dec92f8c0117da36e4767513d998a44f492f81f12111331644a8cc4a1132fb496d4b0b9616422479c4db983e24b6a960d10325822e7c5bf903f1aa6171c6d88d39235e38647358e051a762a9c8818a57150a35246dc8ea305fa3e7494a8eaaa583440c0f58e191c62295c6a991af1cd638142e392c11aa6171c7b38db11a713d9e70c8e312206295c6a991af1cd638147b38db918a94b066a492c11b6234e2960d1031aa6171c7b38aa704e24b045bb8c85223a32fc7a785d51cfd4b0668992c123124b6a542caa704e22a141388aa723112a1654292da9a7738c46a985c71c8a34ec7fe8bbca3130ffc7554db9a206354c2e3810b03be36e45bb8ea3231232fc7c692c10ba6453c96d4c55954e354c2e38c55154e447437e9117252a3aaa62acd1325824b6c1ff8eaa94af38c46a985c714b6295c5d28c549c33354c2e38e191622303470c4b119b6235644f99029173e2dfc6b28b110bee32945788aef1c3e1bf46908d811f0a0bf420b8f3b16ca48f2588cec516223522606cab7194a2bc45778c0d218a1bf47c28417218a364c37d83891a6e1bf42fb8c6913e64b4c7c492c7069a2ca40318bff1c0e3e2c6a48c6d174246ec79852c7a5a625a49638b63198e3e2a606cd530b8e36c46ac4e1993e6296c1cc8e19181a3d52762d1bd1d8a2f0a8d7d1af1aa6171c6328db11a722dfc5cf8bad1cca35946d786651a923e6417e8dc11d0238c409f8b771f1a454c7b38b1319a936be6328b7f173e35947188d530b8e36c469c8bad1cca42c46bb8daf20922f4c3768ced1a92356c5df8c129b5f38c46a985c71f1a4a3c72e911b22a6214c7b3844716ee344c68a868b18b24a6a609cc131e2e36ba676cb1319d941265618f67154a) (ReplayFast.packedGroup 5 0x220632ac55191af184a0bac8234caba35e440c6128cab1c62354c5528d3b1a5a39ac7028d271cba35247188d271cba34ec6968d531cd638145528cad220646bc2e38455162633b47c68c2f05d645bc858911b191635dc4298b769a9335243af904b1d6e1a2c64e8823080e43a2693d1031a4e46ba5bbcb771a26345462c90b918624a6c6f686ed21b62db43208f8a9a5b34b466f8d3b9a76440c4f98d27235d2a968d79103184a32ac7188d53154a3cf45528cdf1a593cf67358e051e7a39746db9103235e2adc631832d1756005417590b1179e376c6bb4ab79e7a3e345bb84551c6239748d79103184a354c2e38ab7185e0bac77b911b011e214c5be8d131a2a316485c929b001a2db42238fea9b6f35243af904b1d6e1a2c64e84070c8e43a623e8f8d21d236dc6bb4f3da206349c8d74cdf8f8e1a2c4f98d530b8e337c79e912f1c3a2e9c7998f271a912a9669d910313e6349c8d74d3b9a76440c55291af184a0bac8235103a20647bc55b91af0d1648ec5898b771a921a642b78f9918863e247f08a290dfa382c7a24c4398862dc45b68e9505fa34847058fc89f3315bc48e8c911f3147be88191af23de38c47278cad090600940c68d351bc6469c6b2903f189234ec2238aa71aa6171c4018c9b235242f47c68cc11cba36c46898d3922793126223923b1a9226f46248cf91e39393e8f78e4f235e27cc91d91bf1a9232945788f6d22062adc62486fd1a423e2417e8f9895e3440c57891ee9c9f393c69d4d35804a063469a4af193e62bc45778d530b8e36c46ef8d390bee387c37e83891a423e1469b82fd082e4b4c7d28de31936383c48390f69f4b46bc7d28f532461387e4f98e1f1d8a35242b78c489937200c5bb86fd1a420bf464d91b71e422d7c7c44e4fa35e354c2e38e4f1b6234e28f7d1031a5a46bc91d8d4923de3a8c6308b551d1640ec37e51efa35e48ec6a491ef159e46bc91d8d491dbe364c7104acf9a762b3c5aa8e8b20761bf2567cb7d159e2ddc09f856f1aca2db451b8e951a720bf46909270a3df46bc91d8ea39a923a8c17e8dc123dd318634c8c61159e15bc22a8e6d1aca40645b692cc96fb27845678de29a6b2df469a5271923646bc9388d6b1a46023c8da90ee9c433cf40068c6102f238828d7cd530b8e46bc6148e191be632b452b8c1d154636ec5438db11a7240b44f991d71f26421c52d90ff20e23d748ac824d23e940b660e8aa3205a2a1c54a92db15022b0c87f8d2520e2331455d9046a3af38644f991d71a922a5c33c8fa1174e391c6fa4fa19aa646bc6148e1914ae37cc6568c1d154640b44f98ac314b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180051000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180051000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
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
  exact peel_all [8,34,46,58,66,77,101,102,106,156,160,162,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b78,b80,b81,b87,b88,b93,b102,b120,b121]) rfl
