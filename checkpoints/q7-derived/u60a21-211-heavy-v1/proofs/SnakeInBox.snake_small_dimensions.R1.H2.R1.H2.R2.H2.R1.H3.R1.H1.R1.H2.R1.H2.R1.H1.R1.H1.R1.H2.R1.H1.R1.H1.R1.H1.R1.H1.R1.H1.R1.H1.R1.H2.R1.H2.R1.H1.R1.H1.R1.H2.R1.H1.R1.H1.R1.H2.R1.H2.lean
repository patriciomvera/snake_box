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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1163730740281207899548793618518)) (leaf 54876693)) (.fork (leaf 1252872095844639916863203786938) (leaf 4424141))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 140203907735783)) (leaf 91819355463811)) (.fork (leaf 4538777) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70927023808609)) (leaf 4358525)) (.fork (leaf 1079557465668652625655670014100) (leaf 4456873))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4555257)) (leaf 673482905652448238364382052360)) (.fork (leaf 68727329169461) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4325753)) (leaf 136905775440087)) (.fork (leaf 132506789404841) (leaf 4571545))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 56515293)) (leaf 136903762026697)) (.fork (leaf 95111849844781) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 35736342732825)) (leaf 55958169)) (.fork (leaf 57613155) (leaf 141304224751857))) (.fork (.fork (leaf 44964896879) (leaf 18144022437911)) (.fork (leaf 950815326183454880137596502080) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 43431850270727)) (leaf 35736342749201)) (.fork (leaf 4210971) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 118207768879239)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 55040553)) (leaf 123709622509769)) (.fork (leaf 1143928535577249675705230868558) (leaf 4456929))) (.fork (.fork (leaf 49796268086) (leaf 99513654550581)) (.fork (leaf 72019286728707) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 141304224686305)) (leaf 4530727)) (.fork (leaf 99515801968661) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 476933612333) (leaf 657)) (leaf 4309293)) (.fork (leaf 48933703852101) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 58039191)) (leaf 990414901474535384244131266576)) (.fork (leaf 70927023825015) (leaf 132506789404873))) (.fork (.fork (leaf 57465681) (leaf 681)) (.fork (leaf 668530540958600925356459376646) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 76424849481731)) (leaf 124808194449539)) (.fork (leaf 623) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4506097) (leaf 737863646672391243276268879882)) (leaf 132506789159081)) (.fork (leaf 16079734143533146123) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 577)) (leaf 436126442177)) (.fork (leaf 4374789) (leaf 470624609051))) (.fork (.fork (leaf 58384741) (leaf 15976151900248694787)) (.fork (leaf 132507057627309) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 625)) (leaf 127008023060679)) (.fork (leaf 57662313) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 7129)) (leaf 792339655980340863884071403552)) (.fork (leaf 4276533) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 812149115899509319876720754696)) (leaf 99513654485013)) (.fork (leaf 4325697) (leaf 54319569))) (.fork (.fork (leaf 135805190037703) (leaf 53002939)) (.fork (leaf 53331750395977) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 119311307448473)) (leaf 57730333810761)) (.fork (leaf 70927023349823) (leaf 4555183))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 57432909)) (leaf 1084509830362490931463398277174)) (.fork (leaf 55073325) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 68727732084829)) (leaf 1188499817268446144018875940960)) (.fork (leaf 66527500738601) (leaf 55417431))) (.fork (.fork (leaf 112706183635021) (leaf 990414902064898750246649135120)) (.fork (leaf 767577834835439090877182820374) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 673482905652448238364382052364)) (leaf 46843117578)) (.fork (leaf 58384725) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 56924943)) (leaf 121510062301261)) (.fork (leaf 4424149) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53762445)) (leaf 95115071070253)) (.fork (leaf 57416523) (leaf 139104933028021))) (.fork (.fork (leaf 56548065) (leaf 693292364427729395758477246472)) (.fork (leaf 68725718556749) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 45099130993)) (leaf 1247920940039705215139034103928)) (.fork (leaf 47834058006599) (leaf 4440451))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 47380054034)) (leaf 4227333)) (.fork (leaf 58399683) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4571575)) (leaf 87421443301511)) (.fork (leaf 53330676293663) (leaf 64328208916533))) (.fork (.fork (leaf 4374827) (leaf 476799378221)) (.fork (leaf 123709622493385) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 114912724066501)) (leaf 4440573)) (.fork (leaf 53795217) (leaf 133))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 54499815)) (leaf 463241732871)) (.fork (leaf 55530505150469) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 53332287234073)) (leaf 653)) (.fork (leaf 4456905) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 4424109) (leaf 14844413698051)) (.fork (leaf 5014110) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 438945358537)) (leaf 4309253)) (.fork (leaf 461496689413) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4260137) (leaf 713101823203226734181224775704)) (leaf 4440493)) (.fork (leaf 30238247673863) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1049843277800703140339202981928)) (leaf 4473241)) (.fork (leaf 53332690018391) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 55220799) (leaf 56859399)) (.fork (leaf 55401045) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53332287299657)) (leaf 136904835801289)) (.fork (leaf 4292907) (leaf 39192829977))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 585)) (leaf 767577834835439091427274276886)) (.fork (leaf 871577492225609516479488393248) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 119311441272983)) (leaf 1049843277800734667185996464168)) (.fork (leaf 121509793800269) (leaf 29140078338053))) (.fork (.fork (leaf 107211712913411) (leaf 66528440164439)) (.fork (leaf 4506061) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC true 23 5 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 127007486189767)) (leaf 53332690001951)) (.fork (leaf 469013799703) (leaf 4506023))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 58384705)) (leaf 871577492225609516479488393296)) (.fork (leaf 112711552868493) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4325653)) (leaf 469282267927)) (.fork (leaf 56187573) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 95111044505613) (leaf 43488321625)) (.fork (leaf 792339658304644129070137081888) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53328528744465)) (leaf 35737953542169)) (.fork (leaf 4530727) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 85218258296859)) (leaf 132505178595473)) (.fork (leaf 57039645) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 46173003905)) (leaf 56892171)) (.fork (leaf 58384693) (leaf 141304358985967))) (.fork (.fork (leaf 31339772813353) (leaf 62129722466349)) (.fork (leaf 54494462076) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 46574649350)) (leaf 87420906365063)) (.fork (leaf 100617059377319) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 42145980485) (leaf 119311441666201)) (leaf 53582199)) (.fork (leaf 58384761) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 5021876)) (leaf 931005867666333555936184696888)) (.fork (leaf 31339638497305) (leaf 53188935))) (.fork (.fork (leaf 66526426882073) (leaf 58384727)) (.fork (leaf 1064700371365736244199323451438) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 127005338443943)) (leaf 114912724066449)) (.fork (leaf 70926889607261) (leaf 4424081))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4407779)) (leaf 35737416605713)) (.fork (leaf 635) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 99509896421429)) (leaf 4571537)) (.fork (leaf 76425118900227) (leaf 4505987))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 43085619283)) (.fork (leaf 132507192058031) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 136904835670185)) (leaf 137997233119347)) (.fork (leaf 4243837) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 464584073995)) (leaf 112707257376845)) (.fork (leaf 931005867408065628105368862776) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 136904835915945)) (leaf 47833655336967)) (.fork (leaf 139103322218653) (leaf 437737251523))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4506063)) (.fork (leaf 57449295) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4440571)) (leaf 4555181)) (.fork (leaf 647) (leaf 4227345))) (.fork (.fork (.fork (leaf 4407727) (leaf 1105924)) (leaf 139104127393965)) (.fork (leaf 4555201) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 57219891)) (leaf 101717107974313)) (.fork (leaf 136904298930329) (leaf 4587991))) (.fork (.fork (leaf 44535523156041) (leaf 117110136316053)) (.fork (leaf 1010224360840251973481320841240) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 140202833862863)) (leaf 4522397)) (.fork (leaf 4473321) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4563499) (leaf 110512261243017)) (leaf 473980461859)) (.fork (leaf 83022322917507) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 137996964618331)) (leaf 66527500640329)) (.fork (leaf 58022805) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4506083) (leaf 4538755)) (.fork (leaf 4227373) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4292891)) (leaf 136904298930377)) (.fork (leaf 127008828317795) (leaf 57826173))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 473711993635)) (leaf 55433817)) (.fork (leaf 101715094462601) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4555261)) (leaf 4391251)) (.fork (leaf 110511187435657) (leaf 4473271))) (.fork (.fork (leaf 4325683) (leaf 4210983)) (.fork (leaf 53778831) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1257824460501553204927940493436)) (leaf 98416693764227)) (.fork (leaf 53205321) (leaf 4374825))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 137997098901595)) (leaf 56138415)) (.fork (leaf 136901614297269) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 34636696870927)) (leaf 67627683438675)) (.fork (leaf 141304358969569) (leaf 136904298930389))) (.fork (.fork (leaf 4571561) (leaf 4522391)) (.fork (leaf 56531679) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 92919001325703)) (leaf 43432789811215)) (.fork (leaf 99509896388629) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 56367819) (leaf 1262776220732490710621275799678)) (leaf 54680061)) (.fork (leaf 91818818592899) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 106115557138605)) (leaf 52231030431771)) (.fork (leaf 123709085556881) (leaf 476665144109))) (.fork (.fork (leaf 55614063) (leaf 141304358969537)) (.fork (leaf 58186665) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 16516702610843853027)) (leaf 45501833335)) (.fork (leaf 444985893593) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 51809779796) (leaf 141303419248833)) (leaf 123710025162911)) (.fork (leaf 4497955) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 117110136348821)) (leaf 445254361817)) (.fork (leaf 4473319) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 57056031) (leaf 4309291)) (.fork (leaf 434515632827) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 445120127705)) (leaf 4588001)) (.fork (leaf 140204578660475) (leaf 4243813))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4489665)) (leaf 1064700371882249584611865968782)) (.fork (leaf 455456154355) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 69827109511223)) (leaf 4596271)) (.fork (leaf 4227417) (leaf 38521659407))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 55777923)) (.fork (leaf 52229017165851) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 140204444672215)) (leaf 98)) (.fork (leaf 42334217707533) (leaf 56711925))) (.fork (.fork (.fork (leaf 53598585) (leaf 125909316690019)) (leaf 70926889394241)) (.fork (leaf 140204578824383) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 85221748859011)) (leaf 629)) (.fork (leaf 4571549) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424185) (leaf 141304358985919)) (.fork (leaf 1129071441495703231432567619656) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 454113813233)) (leaf 69827243532351)) (.fork (leaf 4587981) (leaf 54483429))) (.fork (.fork (.fork (leaf 4325761) (leaf 931005867666333557036501762104)) (leaf 125909315919971)) (.fork (leaf 4506001) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 86322064891931)) (leaf 53942691)) (.fork (leaf 464449839883) (leaf 56335047))) (.fork (.fork (leaf 69827243728991) (leaf 5021748)) (.fork (leaf 54303183) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4489713)) (leaf 4588031)) (.fork (leaf 106115691372719) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 58384681) (leaf 4292941)) (leaf 69827243728959)) (.fork (leaf 48856629288) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 72018481422339)) (leaf 673482905652376172523805573128)) (.fork (leaf 693292364427837485998026178580) (leaf 95119232573485))) (.fork (.fork (leaf 40132468775) (leaf 57731139264581)) (.fork (leaf 4522421) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4424089)) (leaf 45631544647683)) (.fork (leaf 1247920940039705221736103870584) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 109410601984131)) (leaf 435857973953)) (.fork (leaf 473846227747) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 66524279119897)) (leaf 841863303177095435342177665044)) (.fork (leaf 1228113899115946189564484649072) (leaf 66528440148023))) (.fork (.fork (leaf 130307497500845) (leaf 122610110881943)) (.fork (leaf 57645927) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 118209782145159)) (leaf 965653078595662189055595044870)) (.fork (leaf 851768033450251791294590943256) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 56679153) (leaf 70927023824991)) (leaf 69823350956087)) (.fork (leaf 473577759523) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 46734412161093)) (leaf 4456879)) (.fork (leaf 45636067449) (leaf 4342033))) (.fork (.fork (leaf 4571585) (leaf 4522419)) (.fork (leaf 54532587) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 67627817787491)) (leaf 114912455172233)) (.fork (leaf 140203907735727) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4587983) (leaf 106115288703129)) (leaf 72018749874179)) (.fork (leaf 4432411) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4260135)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4588027) (leaf 66527500509225))) (.fork (.fork (leaf 53565813) (leaf 460288582399)) (.fork (leaf 4407703) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4227369)) (leaf 1143928535060736335292688089166)) (.fork (leaf 141304358985951) (leaf 4276553))) (.fork (.fork (.fork (leaf 435992208065) (leaf 132507057823917)) (leaf 470758843163)) (.fork (leaf 4555177) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4505991)) (leaf 4399639)) (.fork (leaf 439213826761) (leaf 57252663))) (.fork (.fork (leaf 136901614280873) (leaf 4325717)) (.fork (leaf 141304358772929) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 105015105904783)) (leaf 4522491)) (.fork (leaf 50601672770) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 140204577906811)) (leaf 812149115899509319876720771140)) (.fork (leaf 970605443289509498214958530568) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 18144022454287)) (leaf 599)) (.fork (leaf 4260169) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4276601) (leaf 4424073)) (.fork (leaf 46732801122309) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 16408554645524209763)) (leaf 4210987)) (.fork (leaf 4292909) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 455724622579) (leaf 120406926254107)) (leaf 18144022437905)) (.fork (leaf 132505178595533) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 15971647750865510403)) (leaf 51944013910)) (.fork (leaf 53332689936415) (leaf 58384765))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4473257)) (leaf 54335955)) (.fork (leaf 1228113899115955198964373258352) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 72019286745091)) (leaf 58006419)) (.fork (leaf 457201197817) (leaf 56498907))) (.fork (.fork (.fork (leaf 57285435) (leaf 4260113)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4243835) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 112707257475149)) (leaf 4210959)) (.fork (leaf 99509359501333) (leaf 26941055115281))) (.fork (.fork (leaf 35738356211743) (leaf 125907840344261)) (.fork (leaf 68726792233005) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66524279136309)) (leaf 121509793849421)) (.fork (leaf 812149115309177476872504115208) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4227393) (leaf 633)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4358443)) (leaf 4342043)) (.fork (leaf 136905775308983) (leaf 4505999))) (.fork (.fork (leaf 55531042021381) (leaf 1168690358751333830316596461656)) (.fork (leaf 138004481663099) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 136903762043093)) (leaf 53332555767885)) (.fork (leaf 64328477483107) (leaf 442032743119))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 53975463)) (leaf 4268551)) (.fork (leaf 136905372803273) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4268551)) (leaf 55056939)) (.fork (leaf 52212482138) (leaf 55810695))) (.fork (.fork (leaf 67626206978075) (leaf 96217938927759)) (.fork (leaf 645) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4489645)) (leaf 44535388905541)) (.fork (leaf 92918464454791) (leaf 4358465))) (.fork (.fork (.fork (leaf 470893077275) (leaf 132506252353737)) (leaf 119309428007063)) (.fork (leaf 132506789388457) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4563499)) (leaf 53330676293649)) (.fork (leaf 66526426865689) (leaf 4276531))) (.fork (.fork (leaf 122) (leaf 136904835915977)) (.fork (leaf 86322065793051) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 767577834835439091427274276902)) (leaf 4407783)) (.fork (leaf 575) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4456857) (leaf 53332287348761)) (leaf 4522465)) (.fork (leaf 138003407855771) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1010224360840251973481320742936)) (leaf 4596271)) (.fork (leaf 4358441) (leaf 125906229502117))) (.fork (.fork (leaf 118208171532423) (leaf 66526963769417)) (.fork (leaf 99517413531813) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 107212249784323)) (leaf 56171187)) (.fork (leaf 113811198697607) (leaf 4260185))) (.fork (.fork (.fork (leaf 4325757) (leaf 4571567)) (leaf 31339772813337)) (.fork (leaf 935920755438411884356153589818) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 48934106112023)) (leaf 985462536780692576485103419406)) (.fork (leaf 53823291506) (leaf 41743278143))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 55024167)) (.fork (leaf 139103053652125) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4260161)) (.fork (leaf 44) (leaf 4456897))) (.fork (.fork (.fork (leaf 53926305) (leaf 47832447000599)) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 4440525)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4506031) (leaf 4440499))) (.fork (.fork (leaf 4374801) (leaf 57731139051561)) (.fork (leaf 99509627953173) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 443375084243)) (leaf 58384717)) (.fork (leaf 453979579121) (leaf 4473289))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4374849)) (leaf 53332287332425)) (.fork (leaf 53332287348809) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 649)) (leaf 454248047345)) (.fork (leaf 112707257344069) (leaf 4391245))) (.fork (.fork (leaf 4342099) (leaf 4342019)) (.fork (leaf 80823433846787) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 43435608825863)) (leaf 4587989)) (.fork (leaf 55528894341157) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 732911281978543932467369508872)) (leaf 14844816416771)) (.fork (leaf 4473315) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 141304358904033)) (leaf 111610833232003)) (.fork (leaf 120406926319643) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4440533) (leaf 69825498701855)) (.fork (leaf 96217938911367) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4292897)) (leaf 66526426865737)) (.fork (leaf 673482905652448238364382035976) (leaf 4243789))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 66528305913909)) (leaf 4473301)) (.fork (leaf 4424129) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58384737)) (leaf 461765157637)) (.fork (leaf 4489725) (leaf 58384657))) (.fork (.fork (leaf 134702591025205) (leaf 1109271653573446052925511303232)) (.fork (leaf 24740152582149) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4555241)) (leaf 120407194820635)) (.fork (leaf 137997233119323) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 138003542139035)) (leaf 110510650499207)) (.fork (leaf 665) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 643)) (leaf 250)) (.fork (leaf 68727597867061) (leaf 4538829))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4522493)) (.fork (leaf 827006209981051255601953816590) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53286355050)) (leaf 139103322218701)) (.fork (leaf 1064685864255900868649226977326) (leaf 58384695))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 1158785629363652716749034913876)) (leaf 671)) (.fork (leaf 53959077) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1109271653573455062323789299776)) (leaf 39035280089091)) (.fork (leaf 4325729) (leaf 463107498759))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 136905641074869)) (.fork (leaf 4424161) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 130306155323469)) (leaf 140202833862815)) (.fork (leaf 34636696870935) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 54352341) (leaf 136904835899561)) (leaf 4301323)) (.fork (leaf 48934106505241) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 443777786579)) (leaf 30238650343447)) (.fork (leaf 130303739076653) (leaf 4260121))) (.fork (.fork (leaf 140202833862871) (leaf 1010224360840251973481186525208)) (.fork (leaf 136905372803303) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4538849)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1129071441495734758279226654792)) (leaf 4456945)) (.fork (leaf 130) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 121510330736797)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 4334095))) (.fork (.fork (leaf 136905372803241) (leaf 172)) (.fork (leaf 66526426767385) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 58219437)) (leaf 58384685)) (.fork (leaf 117111747322053) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4440523) (leaf 4456849)) (leaf 119311441764553)) (.fork (leaf 35737953558581) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4465183)) (leaf 452368769771)) (.fork (leaf 18143888236565) (leaf 17044242358287))) (.fork (.fork (leaf 54663675) (leaf 66524279119913)) (.fork (leaf 464718308107) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 30 11 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 56154801)) (leaf 48934106603603)) (.fork (leaf 51407077454) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 42817151055) (leaf 29139004465157)) (leaf 4424093)) (.fork (leaf 100617059360903) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 457335431929)) (leaf 131407277777123)) (.fork (leaf 53008689) (leaf 70925010083873))) (.fork (.fork (leaf 450892194535) (leaf 96218610196615)) (.fork (leaf 4243763) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4358445)) (leaf 846815667870933741150711365654)) (.fork (leaf 4571529) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1188490447982663666200514658400)) (leaf 87421577486363)) (.fork (leaf 4358501) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1064700371882249584611597336622)) (leaf 53332287299617)) (.fork (leaf 4432411) (leaf 120406925860891))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 452771472107)) (.fork (leaf 139100905971885) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 970595771292620742025836265480)) (leaf 57088803)) (.fork (leaf 1010214688548219814063071363096) (leaf 53401953))) (.fork (.fork (.fork (leaf 54696447) (leaf 437468783299)) (leaf 74225826193411)) (.fork (leaf 56908557) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1247920940039705221737177874552)) (leaf 138004616012003)) (.fork (leaf 4235779) (leaf 4260217))) (.fork (.fork (leaf 4538769) (leaf 132507191861423)) (.fork (leaf 940910596906454227163330347068) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 16084304263614980227)) (leaf 955748349207967563039883952259)) (.fork (leaf 990414902064898750246514917392) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 103916265447477)) (leaf 41877512257)) (.fork (leaf 101716973658265) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 693292363247137775041065943048)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 43354087511))) (.fork (.fork (leaf 123709622493337) (leaf 475322802985)) (.fork (leaf 29140078370853) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4522453)) (leaf 55253571)) (.fork (leaf 53330676293661) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 836910939368709853920291733522)) (leaf 136901614280857)) (.fork (leaf 655) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 56875785)) (leaf 822024830477183337389646970892)) (.fork (leaf 4407767) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 55827081)) (.fork (leaf 80814775779332) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53221707)) (leaf 639)) (.fork (leaf 1168683104938148213610415063128) (leaf 55990941))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 70926889590881)) (leaf 732911280207620468745741565960)) (.fork (leaf 121506572230797) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4366867)) (leaf 131407143362735)) (.fork (leaf 137997098901619) (leaf 96218744414351))) (.fork (.fork (leaf 17043571204103) (leaf 698225385127853240133640929290)) (.fork (leaf 141304358985975) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4211019)) (leaf 69823350956063)) (.fork (leaf 44535388905489) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 55450203) (leaf 99517815234611)) (leaf 970605442699177659059233914888)) (.fork (leaf 4424105) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4440501)) (leaf 114912858317001)) (.fork (leaf 641) (leaf 84122371432583))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1247920940039705221737177612408)) (.fork (leaf 468879565591) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53331750395921)) (leaf 4276521)) (.fork (leaf 4522451) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4571523) (leaf 55531042086981)) (leaf 141304224751809)) (.fork (leaf 135801968320663) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 57629541)) (leaf 4555235)) (.fork (leaf 141303956250817) (leaf 99513654517813))) (.fork (.fork (leaf 7194383321030331514884) (leaf 106115691389111)) (.fork (leaf 4587977) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 57990033)) (leaf 4440531)) (.fork (leaf 4571573) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 54843921)) (leaf 85218258313243)) (.fork (leaf 70927023611969) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 139104664461493)) (leaf 110512261111943)) (.fork (leaf 57105189) (leaf 4571551))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4325657)) (.fork (leaf 4391241) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 42334217674757)) (leaf 693292364427837485998026178568)) (.fork (leaf 136905641205941) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4325659) (leaf 127005338427527)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 16516641038191779955)) (leaf 473443525411)) (.fork (leaf 29138736029701) (leaf 5014111))) (.fork (.fork (leaf 53017886822) (leaf 139103053717709)) (.fork (leaf 4407759) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 67626072694811)) (leaf 70926620958785)) (.fork (leaf 124802288099427) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4489723) (leaf 1228113899115955198962762645616)) (leaf 455590388467)) (.fork (leaf 46734143692805) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4587987)) (leaf 140200686117039)) (.fork (leaf 127007083520135) (leaf 4243757))) (.fork (.fork (leaf 138003407790235) (leaf 48185458718)) (.fork (leaf 615) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 461630923525)) (leaf 4407743)) (.fork (leaf 1049843277800734667185862017064) (leaf 466194883345))) (.fork (.fork (.fork (leaf 43756789853) (leaf 112705378295877)) (leaf 35736342700049)) (.fork (leaf 1059748007188411278803332268172) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4456841)) (leaf 139105067163771)) (.fork (leaf 4407711) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 120407060602907) (leaf 4235779)) (.fork (leaf 4407731) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 55630449)) (leaf 52822711)) (.fork (leaf 141304224751841) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 135805726941411)) (leaf 727958917284696619459446849542)) (.fork (leaf 99517816021045) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 990414902064898750246649167888)) (leaf 141304224555201)) (.fork (leaf 443643552467) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4391269) (leaf 38655893521)) (.fork (leaf 732911281978543928618877485064) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 469148033815)) (leaf 439079592649)) (.fork (leaf 464852542219) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 871577492225609516479219892256)) (leaf 4407803)) (.fork (leaf 85214231748619) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 123710025113807)) (leaf 42336097181701)) (.fork (leaf 1158785629363652716749034520660) (leaf 54628696190))) (.fork (.fork (leaf 4424177) (leaf 4342113)) (.fork (leaf 457066963705) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 123709085556937)) (leaf 70926621139049)) (.fork (leaf 4276505) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 87421711769627)) (leaf 67626341195803)) (.fork (leaf 140204713140347) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53025075)) (leaf 85214231765019)) (.fork (leaf 4588017) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (leaf 30239321546759))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 140204578889967)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99516339658901) (leaf 4522489))) (.fork (.fork (.fork (leaf 48453926946) (leaf 841863304062557166928214392852)) (leaf 56351433)) (.fork (leaf 437603017411) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4506057)) (leaf 123709890928845)) (.fork (leaf 138004481728715) (leaf 112705109844037))) (.fork (.fork (leaf 58384665) (leaf 53746059)) (.fork (leaf 129208120270947) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2df618a8ad896f71ed456c4b79898a2b625bbc16d15b12dd61408ad896e72b643918ada96e32b640678ada96df2b640d58ada96db2b641a78ada96d72b6400b8ada96d32b644b38ada96cf2b643338ada96cb2b6418f8ada96c72b6436985ba96c32b641e985ba96bf22d456c4b5d8b8a2b625adc27f15b12d66324882696af192429b4b558c920df25a9c64908ce0cea5a8c68915b52d3e1c08ada969b011456d4b4b92562b6a5a4c62915b52d1e1758ada968b2b6c018827296872b6c32f8272968323b456d4b3f8bf62b6a59ec2b915b52cee3ad8ada9673116456d4b3782122b6a59ac82315b52cce2998ada9663076456d4b2f86f62b6a596cad90cd62b6a595cad906462b6a594c7c515b52c9e56d84d115b12c9656d85a115b12c8e56d825515b12c8656d86f715b12c7e56c83f315b52c7656d80ad15b12c6e56d88f915b12c6656d82c315b12c5e56d893715b12c5656d824b04e52c4e56d86e904e527464e88ada96232b6c1308ad8961f0ff456d4b0d920e2b6a585c60f15b52c261678ada960f19240db4b058bea130428a86cd0452201c09a87b310620f7c0384b038eaa09f2580c3a707b12bfe00a8afd866a12a2566cacd1592254401a8525054a0acc11d81610ca62b4a57ccae3099a1ef44788539124e2b5a57dca851036183426c8af50a7a0fb457d8ac912a22b34541823b02c22bcc32982e315a60fec15983270a4a109c128811315f12bee152836d13da0aca57cc499039d2bd63fd8a8315e92bde3fd8af590be073a579cac912a2282c503823b02c2194c5684af18ae614f41f689ed06da0aca577c8910b3e099a576c8bf15da26144c3883908e201dc20f4aed958e1fcc06c872b00ee20e44c5847095d72b8c57584cd11e214e43de8ad7124e085403b8a5908e12bae57187bd135e2ba652a85ae95c717fc0ee8ae78f12085445f8ae515ce261c4c58ae295cf2b9c14386b90f120b9c10a890900ee28ac2384ae781b2107c3f98ac7130a20e45128a2708e224242e882e70d712b964c4898d15c72514563883915c31cac3f94adf854a0db41f64add876a11c256cc8b915b12b6e2e68ad98d9e0f2256bcad7135a295c4844ad794aa16ba56ac3d914061b7a569ca0514122b461ec8aa50dbd2b3e1598a0510362a9c1ec4acd91c22b2e43d8ac992a20c22563c6490a9d2b1618684ea95871eb42754ac182ca13aa55fc87f09d52af62c684ea957708f42754ab98db213aa55bc3d709d52ad601b84ea956718742754ab1840213aa557c4eb0746064a556c4eb04ea064a555c4eb0e2a064a554c4eb0fc2064a553c4eb09de064a552c4eb067e064a551c5450b752a860f685ba953f0e442dd4a9d80aa16ea54dc93d0b752a66388863f09d52a5e38882ff09d52a56388879909d52a4e38884a709d52a460e88710951f00ec3884a8d923e1c42545c7850e212a262438710950f19dc3884a858e22060c2064a838e2209942064a818e220ffc2064a7f8e2224342064a7d89d606bc0614a7b89d60d4c0614a7989d6006c0614a7789d625ac0614a758e221c6c19d4a738e22104419d4a718e22032419d4a6f8e221f9419d4a6d91aa16ea535c36f0b7529a62dd82db04e5299e2dd86ad04e529961ab80c294c7030c48187dc94c3030c16587dc94bf030c23587dc94bb030c2a387dc94b7030c0f787dc94b3030c1c987dc94af030c02b87dc94ab030c49f87dc94a7030c38f833a94a3030c20a833a949f030c065833a949b19842dd4a4b863216ea524c7bb0b75291e19d84cb0185291619d81710185290e19d888d0185290606b833a947f1fc419d4a3d8a020cea51dc355067528e600e833a946f25b419d4a358cda0cea519c325067528c63e4833a945f0cec4198000945b0cec0f4800094570cec1c5800094530cec0288000944f0cec31d8000944b0cec17c8000944711340c94a218a5a064a50fc1cd0325287648e819294370b840c94a199162064a50bc2790325285638c81929427064c4be84ea9423064c33e84ea941f0ccc0c94a0d832622942754a0b832609ac2754a09832610142754a07832624542754a0583260b5c2754a0383261dec2754a0183261e2c20649ff8326125420649fd8326217420649fb878609ca4fcc08704e527de2ec827293eb16b420649f384c610324f8c705081927be206854d0e2127b6206822f0e2127ae0c981150fb927a60c9882f0fb9279e0c9853f0fb927960c981e30fb9278e2bc827293c31b0c13949df877e09ca4eec5bf04e5276e13984f10b75276613981990b75275e13983410b75275613980090b75274e13980bd0b7527461f38272939f13543ee49cd82f21f724e5c8950fb9272612d87dc938f1bec3ee49c587ea1f724e1c0b10fb9270647e87dc937f0bec3ee49bd8fba1b1c06149bb8fba021406149b98fba233406149b78bae1f724dac7dd0e72030a4d9c7dd01ca030a4d8c7dd0a1e030a4d7c7dd06be030a4d6c7dd004a030a4d5c7dd12b2030a4d4c7dd097e030a4d3c7dd08da00024d2c7dd023e00024d1c7dd0a9600024d0c84f04e5267e1068272933b0eac139499b800201cc3ee4999800217243ee4997893600024cac00110220cea4c9c0010a4e0cea4c8c1c70001263e000877d0675263600088430675262e000855d0675262600083a10675261e000806d0675261600088ad0675) (q (ReplayFast.packedGroup 6 0xcdc3408003067a0b1c47d8259112603140e5879b0166315404681eb176a059c6234c77804e170c49d4c0f975229b424f841b181d32ae6558a0317ad32b60b58cac955f2abc40d853d18ee0fb2636c40118da0cb266bc35d014931de5568c7699ab2d7441885da98ef31dc5018a050dbe0acc5e98c4986da08ec1524c7798ee3122669c83118b133465a7897e999b12ec6664ccf88860f54666c5890f522b52665ca8510362a0c0da89ed056625940e788f719931a4410c4cc78d9a03a2662c2a70016283a661c7fb09b133065d487d0997b29b465e4cbf952a2a642ba4cbd97521f42655cca507da0e1429e88f7103632ac1594cbb976e25fa65cc4d3033932de245871c996b2bd426c4cb38afe1cf41034c7398e6206a607c4b1181e16aa630c4d718c132c63f3872109c532be05083d91592179a630c8190dc231840294cad855e014a655c965155632a622186df194f1ea41ea4ca5897608ec152836d0565324e5eb8573084e0c9c30683fb09b20b8c3fd8c930d7932265db8c88988313ec6204c3f830e30fa566cacd003d2b8e11a8ae298d731ac12f4acf959e1262568c4bb15a13236646880e98a323dc4b282b2983307542b2841706621c243ba839d096a3064628829f0d6214e4297827d18122f7c5f24c95992a24ea651c27d194314bc3584c9f971a2a8c5cb8815182a0aac64ec3350a55326e3cd8c9988c2000a50ecbc10cb628740df4c9786da31ca64ac3f7186e22a2649caa9155e0f64159881b0b121a44221896511ed324647d81cb1829323e3d983de991b1b7c645c7a90da932264fe89ff0009321e5da8c46983330645714c85866a182a63bca0915522ab455783d90dbe31dc40d4ad389760f542c487a915a5320e2218ad187aa16243d48ad0990324c410c81ce98ff09642f54c7d975e1a625ebcbd7056531ee14f8662989331241594c1b895610ca62ec65718b930865718c2115ce306c3834c7984b223fa63bcbd30a7a16241f684430cc931d634886bc98e70fb429e4c17982e2282638cb8d1029306e5728c1b06592b965b08ae498df0d7414b4c6d824e019443a4adb974a2b6a56cc90512812b6e1d886b515b6045c56c4c6b92e22b361478143159f2b3c566825098b3028c3d98c59100d31a632b86e298cf0f9418d829f189f313c2c14c658cae0e54631c57f086531860238c5f9866182a57bcaf70f9a00e262ec24300e12b2e1b68acb0141316e449876298b315fc4378433026a195c62a824304f601c262bc4d30c81315648d8b730c3d314e384877498a323c4266843b10ea313e03287e7024e1c842718400989b1004093806498970d740a24c4995522abc1ec8adf90362b2456f853c9833306411a4c4794a629d453d819a988b1b4405d855512912b3e0f08113159e0fb2621c1c914d531062d98c3f921e07ec32683cd15c530f64a2883895af2f4421d86d11292155405d88a1019a1ac40ea852f0aca105c390833109c61c242008775024e0e74032815b0b06236c14f80330cc60f94478810d0a722b5c42b8add1212249c10a8c0904f930ee09a807110de0f7c61cc8070f6530de2698194986b2fcc3394c33866a20b2618c4610221302e5258c0a985f2d840c74c2d8fce068439087d6984b30944c28839083e2bac21d86d11292155405d88a1019a1f9a615ca11074d30a62748a3504dd309e0ab89c10455309656387f301b22bac21d86d11292155405d88a1019a1f9a611cbdf1211308647884cd0876307e36887e7129203342aa88a1017530765128470983708d460cc9490aaa02ec4508c17819a1f9a603c7430426161c5258b630626185c603818e97d72fac4c14c15976e09ec4188b5d0261304e58489a11626137c5834c07867a301c0c24c11980620b2607c345024a20ea572cb850fb52b764c78add15c92b5e313837f0a7223c43318ad6981b161c3ed4c0b8c2e0612604ca29145a2bb2603c893034d30165258aa308360b543b04c03866a260a600c74d11e52ffe0d987f911f61a842584bfd86ba0f3a5fdc89306892fe626984f897ef185c3b04bf585922fce3a681ca97e3072c3a684e697df1a8441d88fb11261fe41a281b316da16aa5f6c60b17d70cd400a4be993062f9e19a897497cb28bc5168909131e2b9423883b515ae215c3318be10c4d2f8e493890897c323c429c4bdf924e0852571c17f101605cc5714acf90362a9c5558acf17a61b7c5018a0917b92b3e332844304761624152836d159d2f761ec82b315922f6e152836c97b32f4c36f4bd784760a941b683ed070a14f447b881b12ca2a9c5eac4430b120f625e9c9510ca52b26564816095972b2c04d4bd18f7a2b8a573c82915cd2f3e3248872979b025446c4bcb8bc20a725e4c74108692f1e0768808978b146c0e04bc386d600ba5e0c9610cb92efe18b87b8977b13240b74bbb911616625dcc2450dcd2ede1f180a6976b23ac2fc4bb3856e1d625d8c457020d2ebe1bc803e975b248c3114bab891a04e25d4c8510acd2e9e10886b2974b0ebc03a4ba381a61fb25d0c4fd03592e7e4b48668973b0c843e14b9b9122167a5ccc2530de92e5e0ba8ad8972b223c56c4b938b362b625c8c24f15b12e3e3788ad8971b2b641e385ba97172b6404885ba94db29b456c4b898a2e2b625c3c1bd15b12e161b38ad8970700ac56c4b8192ba2b625bfc65915b1) (ReplayFast.packedGroup 6 0xb1c1958b8b1a9a34540ea884d1996110c5c58bd30b120f6428689570e3a02845c185aa9a9b1b7c440830f01421c745c185aa9aa73454358803d0bea130428a808f0c86296c6a782e3059a2a1440d8ac9054a337c3e6803909b224144a086cd100e1ecc0518229112e332c2218ab10abe0b1c1b886011aa635340ea85651996110c52a8c09145e28b450183d90fce162425d88ab02fe319c56b810d0b5e348c2e58d550c2229245fb4d4d8dbe2f4c580858913f60f625fbca7314de2fda6a8ca7514de04d45af8b9308fd2c061ea8a7514de2f4c3d485890d060f645a28c2b165a2d3c09a8b5f08fd35665e68d150d6200f42fa84c10a2a023c3218a5b1a9e0b8c1668a8510362b241528cdf0f9a00e426c890512821b3440387b3014607542b283df0452225c66585e708862ac42af82c706e21db42838b8b14aa26e46048215145e28b46ac8bcd1a2a1ac401e85f509821454047864314b6353c17182cd150a206c56482a519be1f3401c84d9120a250436688070f660f7c0518229112e332c2f3844307aa2ac42af82c70eda19e452a8bbd14ca22ec09a8b0103aa15946658443181208545178a2d14060f643f385890e4212ec27188ab0802049c0bf806518ce2b5c2c1810d0b5e0a7c69185cb17ca249c22f8bbd179a15c46a88bbb0a320da41e8887701b601c430887070eba2bba580c6df17a61ea42c4868307b22d145a789fb160135666a98d591a2a1ac401e85f509821454047864314b6353c17182cd112e2a1440d8ac9054a332c2218bd30b120f640bf8cdf09b224144a086cd100e1ecc05181d50aca1f9c39084e30802049c0328583053e302410a8be5124e14e4633845f145a28bc0868d23168a0f543d4868312322f3442687cd0bce2ac42af82c70c02141c5398a6f149a2a7c3b089fb0c2e353458086110e3a2c8467e89e300c1356636f8a0307b21f9c2c487210976138c4558401024e05fc0328c6715ae160c08685af053e348c2e58be5124e117c6aa86111492356406d8d569ab32f3453a8a6f005a0da45d98bbb1aa2315409a4d5783662d6c3834d558e5a21dc0164d539a2a1ac401e85f509821454047864314b6353c17182cd150a206c56482a519be1f3401c84d9120a250436688070f66028c0ea85650452225c66584431562157c16383710a0e2e2c52a89b9181229d45378a2f145a18143c6846307b204d42c48c5516be12ec5e98bbb11561b7c3f3817f18ce2b5c08685af1a46172c4af872d036629243084d51979a29c45378d510a161ffc03880a10116150a6a8ca7114de14641b483d110ee036c03881eb0c220b943834d4f94aa281c1ec8d150d6200f42fa84c10a2a023c3218a0b0fce1b7c6a78bd3112e16242218cca9a9f296c52c8a570ede0b344a082e30d9a26c40bf88070b5e1ecc0518ad695e32edc53a8a6f02322e4c3c04d098e86161c6844ceb884e33ac578881a9a132e8c5b08b9b1a121f526a6cbcd168a0bdc49a80a100722d1c3028c2a9a972f1c5cd85a7012e011c6a085b09a93171c1984d1d941a282c5038d1c9a8f2e944294d45948629142ba4c21973e089a69bc9ef16262c8469b4c19945209f429786b1173e05fc60c8c2110aa0cb261fc0cd187d350e5258a9f0c2e06141768d4198b6069a69fc6cb16da234a69ec6d11292155405d88a1019a159442687210e3a138c59b8c6c9a77249c2b64d39859228da69bc7d3163e067c58384bd05212f8e4c3898f132a26bc4a28ae915da14e410a8a5717c534d647186af13b934ce2ad84769a632e942b44d2f8ede2502696c6cd100d2b2e56582b29a572e2c5ad8a4d0e4e06ca67eccfd15d130e605186cd187134a65d88a7114e60a82693c44f163e17c2683cba31a0d2fde54f8bf69a4b26bc57480ef0da225242aa80bb114203343f34d238082124409e8add06fe242257ac573084e0c9c05b81f102aa0a640148597103e1d54371827d0cae2bd421984d90afe18341ca4d2181b2107c3f98839130a2b1a68fc9ed1a3b2f5c652cadf17b12b4e5698ca4992f14bc1054ad193de2e8c589894b0252238c3fe8675160e2c9c3e94af3888627944f48a0714162bcc56885e704e202845a58196989b31342c14a37975a24ec51b854295d323c43318ae899bf337c64b8af49a3729b45d487d09a3329cc5378aa30b9e1d825edca0d15e62f6c1594d1783aa159268aca29184a05fa689ca6d1752226a688c06916421e9256acaad15522b2611d8ac917a62b52687cc410fcd343662586789a1711841a64d0997d61f6a683c78715c934162048b6f114d340e5d1878719e933de5d48b4319ed34063a785c101f533fe0068259022233ea67eca4d171626e4396850300721c1c3938b5b036533ee5e38a9f04ba02044974cf9978e2a7c12e88cb125d33de3fa8b390aa133d65b087db17d62bba679cce717da2bba678c84d0e3933be11d85e699db05ac3d388a899d7109c5678a81039d33a653685ab02421f42673ca6f14e207aa607c83f181d2e365c6841b15462052672c2c712f22a1a671c15b11b533865d48a6d0fa1319619a87d896070b8c63581f102aa0a640148597103e2c0c3718afb18c92b7e5528aab07b22b7c1594c3398661f6266fc9ed056532f60ac8cbc99bb2ea453684af0102097426e892f19b730c40064bd188762f442d74cd995fa25d2623c83116ba))) (q (ReplayFast.packedGroup 6 0x348e5368b811a992f4e5e382ec98ff274459e894a971b04d44378806980b28445398a6f180a2e3463f83e896ab11842c24adb976e2274215897e94cb2ea403082310aa134ae5e1873a95e32d745784ae995ba14e4574829f02fd2f8e5d2875695af185c5258aee981b2d845d1821318192bae0358b0915d52f9e5f387d898cf0cd43724be58906201c34d86cc95d72c4c4d08011160d307606d80e101f530f652b8a5915de33cc33c898b96a60d743b54d218ba20a1c20f8d211316261c61e4d21983a3482671c7090eea0e746714ae180520a6456ac15519d707c4635cc6b016e0c9c67582a515aa109c5708572988331043f34af9864e0fea6accd5915020bc457c83b7039d35666ac862f103535664628af8932b190c5efc08f16071454687c4c10bea328665083a91a1d2bd609b8a25944a2bd468e8b0295c334741714a25955e2bd257cc3590b520474321808f0a2a13042fa817f19420ea40d488a1017615544a486d108762be410a8a250fce31041ba83a8994300f435883751941309661286b10a5e28bc13e4c2582fe289c6124ca19a2a09f2569c66515a6110a512cc0904f928b65168ca1144928b6516827c944b05fc5128c24958f2b845634d25999a349429c4ccd999a2f7c4ca8987199533364c78d4f1211332e4a28aec9a9f353c66580c310ce0cea665cccb0fba1ebc0614ccb8002220c19d4d4f9a9e332c00085910675332e3ee83110185353e06181510675304e36d88e30ffa304a66fcbcb04d92b766048215145e28b4313892710ae2b744844ac9950a206c56482a519be136468a86b1007a17d42608515011e190c604821514b62ac42af82c71a9e0b8c16688971996110c2f38905128201643668229100e1ecc05183df03aa15946668d5915d61f9c39084e30802049c032858302fe0a7c5f2892718ce117c0ea85650fce1c842718401024e01942c1817f053e29545168a2f15ae16bc5f18b3510ea1b444a4855501761f5c19c837106562e2c6958a65179a26b45d481ff14ea29bc6a6889b16da2dbc5bf8b810bee2e0c5d3832d0e0e068405084db15b607dc584874f17760a4c3c081349a5707542b287e70e42138c200812700ca2cd443a86d11292155405d87d717521db419585070bfa2e2c49a8d4d11362cac5bf8b8117061c1c050832d171626e45388a6f145208b40d08d2b16b22d545248bad08ba1c9c0d98b5f026a2d2c14984b90c9e2f0c37685430942120a695cb8b137229c45378a4d0e4e06cc5af813516960a4c25c8bc30dba01c441f869695d7356468a86b1007a17d42608515011e190c52d8d4f05c60b3444b8ccb088633343418339123207fc3558a8510362b241528cdf09b224144a086cd100e1ecc05181d5109a15941ef80e9045201642f38ab10abe0b1c0c6839b06e20cdc283886d14aa28a46908aeb181208545178a2d0e3a34ac68a81d5109a1c742b28ccb088629545148d2115d6302410a8a2f145a2f4c2c483d90fce1c842718401024e05fc032843b18ce2b5c2c1810d0b5e0a7c6918be5124e117c5808bcd004633f2580cccb08862f4c2c483d916862c044fd8d529603332c2218bd30b120f6453a8a6f13f62c0450c83f1026a354462a80a117760e2459d84b90ea601c2695c6df0fce1c842718401024e05fc032843b18ce2b5c2c1810d0b5e0a7c6918be5124e117c69587e71a2a213438e8bcd02d233f2695cd2b167602843c98b3b1a7a0282695c437168626e434f87f51a561c1a56dc9d10c3604b43df839f087e2b6a59aca291a422bac21d817e94cb2e2c5958a650c6a028459a81a1045a3302532cb2b1716353267ec0a10e4e354469e8cfd17760b143ca870709061fd458587cf055933f65e0864b0962237c5d9870b040e184422a842113c6267c4384d3d8aca1c8436889490aaa02ec3eb8b2b166e34f459c8b2f16c206ec274870703420b145ad8d0506ee0f126a9cbbd01aa30ac5a78134999b33341ea4d5997162a1452d8ab10abe0b1c195881b1a2a1ac401e85f50982145404786431a9e0b8c16688971996110c56485e7054a337c26c890512821b3440387b30146075442687cd007235646a98cfd14ca2ef42b2822907aa0cdc52a8a291a422bac6048215145e28b46ad80a303aa15945148d2115d6302410a8a2f145a12ec5e9891911561b7c3f3872109c61004093817f00ca10ec6338ad70b0604342d7829f1a462f94493845f1aad356e2c483d914061b7c3f387a90e4207fc48c88ab0d06138c200812702fe019421d8c6715ae160c368810d0b5e0a7c4a48d2317ca155449380bb08be1f5c6ad8ba91a9a226c5c085f717061c1c0d080a101b6136c03f8d269ab71f9c5a28bbd0e3a0a246aa86111ab6276c6158b4f117604d26adc5650e421b444a4855501761f5c0308d3d16722cbc38381a10472341a6aac28913c60e644e78d549aaf172c6ab8d4d17022e0c38380a101b601fc1b44d578b96345405181d5109a1ac401e83df0e3a2d0c144843707320da4016869f13c62eec4348bb31a7a1844038862519e535365d485aa99fb33f428689571a9933f61ec858917a61b7c440830f1a9b1c740508b830b55354e6a98d591a2a1ac401e85f509821454047864314b6353c17182cd150a206c56482a519be1f3401c84d9120a250436688070f66028c0ea884d112e332c2f38ab10abe) (q (ReplayFast.packedGroup 6 0x3b3e4dc80dd1b613b364dc84251b6133e63bc8cf899db2d845d1848f19d9327e50885cf193d3b2e5278b9d02013b264e88ba3073d3b1e4e88ba30d493b164e88ba312953b0e4cc8b9907c131f64f58c7c9d832d0c5d4869e9d7f2d0c5d480609d7b2d0c5d483989d7727445d1894a9d7327445d185569d6f2d0c5d481f89d6b2d0c5d485509d672e843544eb19742147a5dacbb514f613ca757cba914da1372756cba914da226a755cba703e93aa65cc8a4309653a9e5b08ba30fb530be5d18c2e98532e8c5b08c289d4b2e8c5b0826e9d472e8c5b084e898172e6c6054baf94e62ebc53e86fc9d432ed44d389169d3f017c23888390c4e379a57ac7e703422bd42e3867a987f1f9c61f81a09a931f9c57a8d4898a70cb4629839d09692b8e1968ae30176155263dc17f18f616ba5e8cbd102fd338e671817e988305fc14f831a9ab305fc21d84cc99170acc1ec80a10dbe322c6ac80f5099d35663b28d58989331241594c1b85660c741604bdf85c6120c5ef890500b12b361718039159a0fea57cc2e3084e2be256ccad905c526564ca82cd05c5343e09a82071a1e21bc0744b03960608a409a4ceb826a33ac60d4ad595aa17741034cc7840e331c6874ae184fa01c457088870205325e13e871d192e3102634c27d18d2040a74ec0330b5d3a6e1ec80a10b121d22646cc8d07b1329e05086df194e1d22677ccef014131ae635854909053a6634d8482991f01c46478ca09993206c66481ce98eb31d440d4e979036012403d4e9590be073a567cacf039d3a4e01c84270cdd289601c87fb0f9932de5128cb693bb1aec2b089dc960f1aec2148b069d231aec3bb4b298ab60d445944e8f8ab6037c5834e8d8ab607f2745c55b0c793a262ad823e956304943bf8ab0950f049427b8a8694d704942228a6a9d0f04944c04e85824a21aa741c1250c613a0623081a5150d39fe23080f714d5264e23088bd13252d4e23086f916a539f623082f29cf7118430c4e7988c21a8a73bc46107d139d619a82b501fd39ce19a834b150d39c619a80af16a539be19a82249cdb0cd43e34e6b866a1c5a4dbc0b90f2e26da734c0b905222c1a733c0b91215399605c86149cc702e40f94a0f91ae1f8c5074e6191ae211c4ee4c2b91ae12046154e5f91ae184a72ec8d705a52dd627a820f16e9396e27a874b14d536fe27a868f1b7d396627a817716a5395e27a82469cab13d44444e5389ea24ca728c35d0abe2ac2727c35d08a603fa726c35d05de36fa725c35d0e52264a724c35d0189391e1ae846e9c8b0d741ee4e438bde08844db4e418bde20da71fc5ef098538f62f7870c9c7717bc2f24e398ac60d0c5074e378ac600645944e358ac608146154e338ac61ff45834e318ac61c4a717c5630c5538b63838249057938ae38383e508bd2b9e38388f115cd3486484861106fe04f269dc9090c2234ec6904e298e9a21145584e278e9a004c5434e258e9a22dc5ba4e238e9a14a45354e218e9a18245a94e1f8e9a103a70ec74d02f5386e3c18c2a9c3304cc6154e178d0630aa70ac0c7141d384e16c8b289c23080c4ee4e0f874a2772706c47b13b9382e43289b69c13053c4db4e07894626da702c733160d380e2848b069c0301ac5834b45885a2d126ffc12f156137f616e8ab09bf711f45584df98fd22a1a6fbc3ad16e937d64098a6a9be716945a94df18f8223da6f7c9310d7937b60da88969bd71ecc0514de987ca0432571c94915c52b1e2488ac69bcf215c563c3b5158d33ce5d68cf295a334dc5684c0f9782303a63fcba318fd31de5d68c7695b72d2c56d4d01973e3402613cb9b184d33565cf8cd499a32edc6684de59772111a6f1cbb7000937865e3892e9bbf2f1c3464ddd978e18b26edcbc7070537665e080629baf2ec421e4dd597621d126e9cb9f11cd37465dd82569b9f2e6c2704dcd9736227a6e5cb9b0b6137265cd87d49b8f2c443814dc5977608726e1cbbb028d37065d281049b7f26ec3c74dbd97361e726ddcbb9004136e65d285309b6f2e7c3a74db5979612e26d9cbb708fd36c65c581b29b5f2edc3c04dad976e04c26d5cbb705bd36a65e087a09b4f2e7c1e24da5973e02326d1cbc1096136865e089469b3f2ee44004d9d9772038a6cdcbad071936665d6893a9b2f2eb40f54d95975a014a6c9cb9f0bb536465d685429327264c20e4d8f979625326c6cbcd0781362e5e585b69b132f2c05f4d879776168a6c2cbc112bd360e5cf80fa9b032e7c1564d7f978206fa6becbc10a3135ee5e083689af32edc0cb4d7797960c126bacbcb0c9d35ce5d688d09ae32eb41114d6f97620faa6b6cbc10cb535ae5e0802c9ad32e6c1154d67975a15f26b2cbad0d91358e4f787d29ac32e6c4384d5f973612b26aecb9b0b01355e5cd81569ab72ec43774cc1975a1a5a69ecbc7008d35465cd8184968b284c4aa4a65968629926a6ca6d1a992bce5db8af299cf2eb46734ce9975233a2572cba315c931565db8c549a0b2f2c6824d3f973e34fa583cb13160d30ae5a28c2a9a232f2c6884d27973e349a50ccbb70fbe2c9c2764cbd970232f2649c9ed1925353e6a783969aa7354c50c8711106a13aa50cca190326233c2754a19881a039c3884d539aa6286420688030e2128660c9808909d5354e388811b09d533f65d683d103022342580cbb713ca27a41978b0f09d9) (ReplayFast.packedGroup 6 0x31e4673845d0c4a36445e18c7f18da3e747b84ce788f2339a58ec1d50aca33c459c8cf714ca3afc7ce81c3179a14347c78f65185a3c5c23c8a9f16fa2c727d3ccb513da2b647c78f6518a234b462a8deb102e075463c856519e232c459c8fa51f4e2f0c63f851118d93eae7c68a6918e62b645698d2d025a37ac0ea856519e232c47d58f6508f23eb40548c851f4e2f0c2888c6d13be31fa7d5cbbb14ea29bc39a8f8f18aa205c73b8bf69f532a145398a6f1f5232d463989ed15960d8c7d382c9180211e47d54fa99e12345459a8a7114ea29bc56c8f8f1a5a31546f5881703aa31e42b28cf11962277c63684791f513eb65398a6f1f572a7c3b04fa98c4a365a7d3ca7114de366c22e8d909f4b04b46998c830ee63afa58ecb9306c63dba7d1c99f184d35564d7899f13c62d0c6aa89af135a267c4f18b43139627340eb8ebd03ee048c1688e5f16263bbc4ee85df1f4535566b086450d3a250c7318e5f01263afc6aa8b1d1e97230c7a54fa3918635aa7d0cf8b19923c1c61c4c83897614341878c829f3f2a146398ad30d56278c6b44d1f9f3632d421b89cf1ad6181468f4f9d9f3632d445589191d7a10dc4e78d6b0c0a347a7cdccb50a1a0c3c68f4c3994b62a145698c73196232d42b28ad9187207527ccca7314de2a7c3bc8760981328bc6048a291dff34844c4898d131e3bfa7cbc0111e793e564cf89af135a1aac6af81d703ee3e4e5848ef29f232e342858c5c96eb31046588c4c9d0f2e0c40685d519be2f9c7ba4a6995063cda68bca5b15f60e546318a5515ba32d47c689ed1a2e3e2c6648c5114b62bec1ca8c6314aa2eec68a8a7514de31545348c4f1e3637ac4a9807f1a5a3c647438e9894d32eec5378a7518aa205c52d8add15b234b46f581d50aca32c46268c411c5623246478e7714e629bc54f812b0ec1345e7c780e11e3638ac56c8c411a5a31346f58d1719613e3e57d83951a2a2c0c5c68f319e622b62743cb9306e231bc07c8e87193a112c5c58a2f17063e3c151880d159215dc76d8a6916e93e3e5c18d9d19be2aec2bb8ac89f1b3e2c5418e9514493e2e68a8d2f132a34b47984ef389be38025bacb75162e3bca7c4cee512f6372273fcb611716292c3c38ee51d9a3c344bd8e7f0dae3722664cded15062a146644f879ba63a243b94f8584723a8a6ceca7514e236727c1c4ff0f4637627c0cf13136626c47818a551d393dfe4f68adf0ae53df668e85729ef704b42f98ee116423b227bcc94500be353c72c4f778c0a143470b4f75895e3aba5a9ca5914ae2d4a781ce2b1e053dce43c8ea29ee332dc6584f6f9b1230cc5e94f6d94aa2f427b5c5a71a793da62d38de09ecf084c42a8e2b1a753d966478d2d14b62b627b1cc6318b93d864ce896f184d3d7e65d8de31b8a101c17a8e3d1d41371665d8de3080e37127aecafd1d9d3d6e27f883f04f6365c62a8751190d30ee52a8bd09943328400884df18752c165828ca09eb3161c5c288551d4e326c6104f5798a231d27aacd2d198e03f46474f53969e3cd27a8c76903ce2e346474f4f8b9635ea7a6cb391b053d2e77780791a693d265268ee49e8f37ac7a38f3d17193d1e6f5801117193d165c38c289e8726244c689451d3d265652d89949e8324644fd86050926385c5908ebe9e7f2d447704f3d93422c3c7004f3b812e3732667c4bb199d3ce65ea8a0917b13cde5678e929e6b378c66884071d413cce60b8c449e6337ac6274f2f923212ec7338bd519de008c5a38e1a9e5b2d6c52a8f2b98423b2c78f4d9f8ea2367a6f7cf07141a282c5038def18ea306c5538aab19193c1e7838a0d18a13ca64d88f229e4f38ac52a8e9c9e4b27944f38d7f0d0e35f2791cae714aa31ea4fbc9eb13ca27dc24b4f21936229545e84c4f83aa328c2b28c4f1e113c7e5ad8d929e3b2b747134f159e2a2f7278dcf1313623a745738e2b18f62b74788cc4d18d23c4278cca0b140e3c5e6778caf1e2b2a945ec4a2b996e32c462689b117c2289e52a8c7a9a7734ec51386110c4e04f2513ca2714562bb2789cd4919c53c462b28cb09e1f372457f8c209e1b2d6c5268ae51a061a042b88ee49e172dfc7534ecb91d23b2a784c9b115d12f3e4da89b31a9e07dc5e74f079416281c25d8c829e0b3c144d88a5518f53c164d98be11e07296452b8c2319953c064d889b31a7631ec5f04c47975a2edc6234c95975a2d8464a4bff93722e2c5ff4ac780be11c441c89090c2209243af8685158d35565d48bc11aa931865e38bad18c12fbe5d48a6d17dd2f3e4a2805f179d33d65d18cf4980f2e6c5d18c069bcf017c238883912120dfc6f34eff80be11c441c861100822b1a681cb851a0533765e38cdc995b123c5d68cac9ac72c5435d800f1ac53bf64e986bb0b6a244277dcb170ab61a4c31b4c71942204944728c709df3274c05c818912213bde58a88d7068e358a77ac9d311ae228c4884db1937213d41468db09de70d741f780aa9de32c5c2f7804d0c6d3bbe4e985ef08062442776cb150ac619d46b14eeb962e158c1c386369dd328443a6844918e13b9e3a686f301553b964dc874d0ff236c2771cb15033e358a770cb150322358a76fcb1703ca18da76ec9d304d224426e3c9a31132371a76dca11055631c276cca11013a31c276bca110bd631c276ac59d01553b4e4dc85071b613b464dc87311b61)))) (q (q (ReplayFast.packedGroup 6 0x2f8468a856519e232c46268c4118f637a47de8c08a06740dc5c64fc995ba2f846208c7b1bd23f24604502994e229bc54f902894eb292456e8bbb00fe174c3ff8a75171a37ac64781d508f215946798cb105ca40ca82eccb3191d416e6f58a4918c62eec81b8b8d0a16410423c8c5ca0b32bf478f4a75949a29d453788bb204e112c62a4d2995ba23242858d291c55415e4ab88811949415650e8d6d17b2255c56f4d19972e34642e78e771dad414e54e9051971e3ba261ed0171102292452a8a85196a31cc56988ab15ba2f845148deb191e07542b28cb1189a310463d8f4f177601fc61e504f977a413c8138ed90ce62dbc6a64dafa02e27b45428cb518e63124569903515be2f644408a5511562abc57d83951f762b7450e8d6b00fe1ffc2e58ae91d3a31347158cb116b6348c2b2867303aa2fcc6f58daf171933fe30b8bf719fe40ea827cbbd0c0a3b945ee8b73153a3ba2694caf11719401e5de84631dca2d7c5c6504d996a2abc57d8395202e37ac8258a8518e62b4c45589ed1892413430b8deb1a5a292480b8cb5155e2bec1ca8c63150a31cc56988ab13da31248039037171a41046bf8bbf08320a0c74c8cb31b3a34a2826cacb206a2b7c5ec88810b9635aa825ca49177a118c5fb9049971a09345af8db09a5328745ec4d9d901a3674380808316aa34a281bcb5f1176410c81b50479f6e32ca822cc711da1410e6d8844aa00f37ac6969017196a2abc57d839518c62a146398ad311562b745dd8fe91afe317420c90071d32013c715504194922b74514850b01c2317461ecc3d1c5536be80b8cb5155e2bec1ca8c63150a31cc56988ab13da312453a8a6f15e22b2c81a8adf17ba2f645cb8daf177620c450e83d118b940fe5fd8ed0a07b293454f8a7114e629bc1818dd70ec21c0481dc3b3159140e674e8de8986b405c4f68a85196a31cc6248ad3206a2b7c5ec888117ba2a744558aaf15f60e547dd89631bd230d474e878d0a423d3c659807f0b4e38b46f08cdb1a4530d680b89ed150a32d46398c4915a640d456f8bd9110222ac5578afb072a3eec4b18a7514de37a474e85cb1fb235ac03f87ff177a38b45c68d23186a315281ac60513f6255c81a503794ea29bc5af8b931b5d40d65a38e16a06731348024ac195823122818cda318e220ea817c83b153a2e3c6384ac190c2232c7d44aff95fe2bba6d4cac11b5130f61728c3c97df2fbc6d1502d8e161da4815c2e519e53ede7db809702ba2fe46e65017a02e29a2812d025189140a61b18bd318be3642813ccb91b622db46a65025877a127c7d45023933e08dc6b4502198f2365a80fcadf07e2385a80eca4d0e4e3e6480dce771d9940661de849f1591405e808901590c2232c564501396fe3532808c727149a2a7c7cc824d0dd636c462d8b7319f231c4564500f99723532806cadd188238ac5ad8a4d0e4e36c41268faca017296c79850098102052417b8b1c9feb26bc4d68ff51a4e2c247ef5007935e26b40ff8feb1fde07da7d7cfaf1fa540166208e2a9e6318341ca8d15198e32cc7984ff195ba31047158b3915d23c248018fff1d7e3b046c289db086e272407585df0e7e331474486051fe230aa801c1231cbe177c6c28d6d0b9618146624fb794e229cc04b8fb6a0031e345428c7315a622ac6bd891918923d3c4e78bd91d82141456f8b211eed3ffe56e8c4115d238ac4e78b391d813f666c28d6d0b963f627b4ca9f1ed13ff62318cba9fef296c7fb4ffb93ce27946bf4fe78d5607fc7f34a2b9a2a2b746788a2b03aa37ac6968a5b15b13f467df8fd119613fe67dd8de91882296c52a8c4d1d3a3fde4d88fd29feb2cf46c14ff3967e3aea7f8cb271b013fa66968a85196a31cc56988ab13da31245578afb1fd13fbe5848fed93423bca7f5c17d1a4d3fa67f485cb08322f6474c8adf0c72181456589571ad93fa65428cb518e62b4c4558aaf15f60e544f68c491afe3614302846315be2e345ec854111022b2a7f3cd5d138e349a7f2c46905ee2f4a7f1c14917a53f265428c7315a61aac5578afb072a29c45398d5d1732115465983030b4e3f247d64fe183763e127efc17d03ed3f767b88c4c9fb729a47cd8a85196a31cc56988ab13da31247dd8d6d1b0a3f5c6048de91d3a172c7eccbd90c0a2b7a7ebcf9b150a32d46398ad3123227b462489e31d7a288c5ec8f4115bd3f5659d8a651d7e2f640118ade9fa72b646588fd19a5a15947e7cdeb03a93f3662e81d49f970a4c5654fc98c022ff46eb4fc7990a36427e2c9190d56278c4cf8dbd13963ee475a8f611f872c7c7004fc18d56267c6de8fb91ec23cf27dfcd1d155e2b627dec9e31f393eee6a48ce29f7326645178a29135a075c6f34fb78b4e375a6aecd5d13b2357a554cf8b19922a145698f0718e632c465a856503aa37ac6968ad915522ab46674fb587e23ece5a78e169f633afc4ef8cb118d93ebe5568aa919cf31247d4cfa917b92c766578cef1f53280c5ec4fa797b22f527d5cbbb1a2a2b7459a8a851e1231045748e2b1f563c2457d839518c62eec68a8a8501c2232403f8fa71f523d9462e8cb503aa31cc6788ad316723e6c48c88ab1a3e3b027d3cf8b1992345459a8a7514de3e9c59a8c451a2a2a14639866515a6246458e8a8518e62b4c0968afb072a318c59a8a7114ea29bc6f58c5d1a5a2e3456c8c55102e) (q (ReplayFast.packedGroup 6 0x406c5de83b311763e3c57484bb1e0e30e46418bd5189a27ec5a78c2b18f6177c6b5828315d53eae7ef8f071872320c7d54ff19fee31ea7d5cc4d1f563fc27efca5b20022efc7c78f8d208229545158fbb15ba07fc7ef8c4d1fee3a747158b39161603846c14bbf96be22ec80d4fdf9156185c5268a5514b6400456e8be118f63eac7ef8d7ea083296c8008bbd08c6406c5af8f8e9f572b746208e2b149a296c8008fab01c222ec7c74ae994b640045ad901b11763e3c30b8a550c1a0e546318fbb11562ba44558a5b20022d6c80d88bb1f1e0ecc5648bbd0c2e2a7c5268fb704ba3cc46f08283057e35fc5fc850b15ae0b9468a4ae995d23a746268cb10aca07546f58d2d15b23c945dd9040a037293480d8bf69aab40047fc8a2b181221dc4cf8f8b1992314452a8add17c235544f186ab1ad135567838c39190631346aa8c7a9a2b18341ca8c631a2a31746278f649fbf0a0c575cfb71e613cbe4fd8f2e98e340045158c711f8b295456e8be117b640047d78c4d18f62b4c7fc8fc518113c56624830f0a1a3c52638ca4915a62f6c8008faf0c2e2a7c6388a4914aa2b745f08c4d18f626bc4d68c41025a07fc52d9001057e14ec5fc8c0115ae2fdc45d8f8f1fb638ac59c8b0b15d63f7c6e94c719bc2097456483b317ee09343758db116e631c27ebc9df166e29927edcb3505ca1e1c7b28c6d13be2cdc2f98ebaa0931c9c5268bfea02f31240a480811f513ef61168d1aa0032a1465a8c7313da40047de90171f1633246288ad3029230f48044fc9989217542bb8fa8987b40d45ee505b829202045644fbd9f7a29248009017196a2abc57d839513da2a146398c4915a6416c5d9878d07a214847ec8acb206a2b7c5ec8c3d1f6e32ca82dd05b1f7b29548008bcd202e2a1465a8c7315a624644f68c491f763ef46268f711f9221dc6048de91d3a3f64565903516762b7c6ce8ec09f933ef46268cb51ee22934658856503aa37ac8008bcd202e2a146398ad311562abc57d83951f92412465a8a55202e2f047ed89ed1f763f5c5df90391811367621b8bd89fb31b0439b8ac89f7b405c6208de9181221dc7de81d51bd627b465a8a5515ba2f8463d9001179a2a146398ad3115631247ec8a4d155e2bec1ca8fc9177e41266b58bbd08c641247d64bbf9a5a2eec5578afb072a2a146398c4915a62efc15482830b963a646598bd91b3a2b7c81a8acaa00332d45429017153e31cc56989ed149a40048268cff1a9a2db45b78b83159640d45ee83b3208941368008a55196a2a1480b904d0f1a21dc5d98bc118e62b4c45589ed18922abc7dd8c091bd2310474e8c4d196240cc2b28acb03aa40d482b8deb15be30d45ec8bbb1e9d40065268cb5202e4134290887717662abc57d8395200237a46048fcf209a2ecc80b8521196a2a145268877200237a4604904707a21e345578afb072a27b46398c4915a63edc6598c8f1af6405c7cd8cb5150a41343c68bb318e62b4c455891920522eec3038ffe9af72b2c81a8c3d19493f3e6268cb11f6e15946598fce9fff3ffc6bd5047996a2abc57d83951a2a33c40ea90471bd540065268a55196a2a1480b904d153e0f445d98aaf15f60e5463189ed18e62b4c7dd8c411d3a31346588f710aca3e6c80081d5177637ac62e9029159640d43ff8bdd1a322e32826ccb513da41346268cb10aca07546f5905520b6405c5578afb072a2a146398617209636bc54f8b831a9a33743398ac90766414a6d7cdaf1595413682a905b14aa2a1465a8c7313da2b745f08c7b209a415482d9017150a32d46398ad311562abc57d839513da312482b8a751fb141365658b831a9a33fe0068e77149633fa82dd017150a32d46398ad3115624645578afb072a27b4624905b159640d482b8adf17b241346268cb11ee2159459d81d51d8237ac511904b1ad5416e52a8a4b202e2a1465a8c7315a622ac5578afb072a3eec8268c4d19623dc42b28f9b03aa37ac30b8fb7209632cc6b58d6d05063a7482d504d94aa2b745f08c7b1882292c80b8a85196a31cc56988ab12322cd46228d150c2e41340ea856519e232c47cd8d1f1f3a3b044ef8b2f167231b46168e2b0472340a82ad055153e405c5e08a85196a31cc56989ed155e29348198acb206a36bc8278bdca067293454f8b831a9a003473b9033170635344ba8c651cda319c0068e7d1cf639e46188cb90ce6293452a8a9f15062a14514812b060615c47548ee520a62dcc5b28b5f16b637f412e84af118e376c0dd8eb301e6337c5a28dc10bda3742819ccdd20763eb282acfc9153e405c5428cb518e62b4c4558aaf15f60e544f68c49149a3ef40ea8deb20aa3ef40ea8deb149a29547e49017178232d45578afb072a318c8198c4d1ee23f6c5dd9029206e3e42819cfbd03aa37ac52a8fc9202e2b745f08c7b206640a45dd8fe8a06731046f48c0914aa2b745f08c7b1f7a07546f58a4d196a2abc57d839518c62a146398ad30d56317481988bb1aba2e3482f8fb8a0ab2b2c81a8bdd1a322e343ff846320a9417e44e8f3c9f93405c5e08cb5155e2bec1ca8c6313da2a14639812b0ae2050452a8fbd206607545658deb18ba174c7e48fdb1fb940ce65a8aaf15f60e546318fbd03aa37ac62e8a55202e2f0465a8aaf15f60e547e48c4d1ee23f6c5dd850b20653ef652a9017150a32d46398ad315ba) (ReplayFast.packedGroup 6 0x38b68008fbb15ba2f847168ff9181233ec716901c99f733ec8008add08421cb45158f8d1f7e34b46f581d50aca32c46268c411c562d6c5c0900c99f73a7463d8e2b189a3f447c6849314562e045ad8a4d20b63534006867318623b942b883b319f62b2279ec0111e7940365269001084228ac82d8d4d001a19cc6188ee50ae20ecc67d8ac8a03b3eec56e901d0ef240347fb8c4ca03b3a7480e8e2a9c5b40047dd8add17c22a1465a89ed18e638b47ee89c11c593f7653484930e5a3a7463d8e2b189a3dc45ad8a4d202e348c006867318623b942b883b319f62b225ffcbc10ed22d6c5ff49c19f762b744e089ed150a32d46398ac11f3127064e08779200210847ee900c93833a74715901d96b64072716d0011f76258c6048de91c5a310474e8c4d135a26bc4e289c116b628bc5ad901c945f29a41448f71170232d44f68c091bd231046268cb10aca07546f58a4d155e2bec1ca8c63150a31cc56982710e1e40047dd8963145e28a480b8a9f1a9a00343398c311dca401c2b883b311762f4c6f08ac917ba2e345e2870113f640d45a78cb31f662b2c2908d6f1ab61edc1b186ff19763174587884b158d2d668008add17c2310463d8de90a06302272bcbd3178635ca7f9c89d0a1635ca807c7531cc727e4770500193da400268cca8518e62f7454f90171a31400e5c08cbd19b2335279fc9f91e7d3e7e62b8cd49fa7296c4da8fd2a00340047cf8cff2006400271ac605168e255c71a4f8b8be62b42539ca7314de0ecc5518760a0772bd47decb771f79406e81d901aa0073e7c82d8ead1a9a12bc5b68ac90766406a800d00120063e2c7fc88771811407e03f8d829f1729547c54fd59a9a33a40a48cce9f1740047fc90031f1633246288add17c22a147ea90011ff230247cf905b203d3f5625d8ad3155231cc6268c7b18123e7c8008b3514e229bc5148a9f20b63f5434e8e5d1cc63454095900f18da27847f98bd3057e20b465c8e57190a348c5ac8cc09d173b94340500f96fe14448078d4c9cc7398c049805b1d163a244a18e2f0c8a39044d78a4d14b63134620899f1782400468b805b1d12250c52d900115ba2d7c5ad8f8f205638aa68bcd17177a0ecc45d8bd51f1e27ec44e850b092e35c46bf810f18f9345e6268c411f3e2b7459a8ee50ce635346918b7f1c56345c7fa8c6c9fab3e7c82d8a5b166a3f546158c6d16fe39da7d6c12b0a222f4a80fd01f133e1aac6a490011f5a40f46a486ab1f3e2ba45268a5b200215c41818f31200231344d98d490d56267c7cf8d691aba27844cc882118a607dc5bf84df1a9a3f047004ae99cee2dfc62989e1204540f681e8e76a03f296c355900115ba2f8459a8c4118f63fdc7ea901f18d940f60958d149f5b3e7c5bf8c5313c235a273bca9f1f3e29346a68cdd001a2b2473b83b31f593f063398b111dc93fce59a8bc30a220d8c6368ff319dd2d562e988811b0926ce52d89b2a007295454290031f1a31cc5698b551f3e405c7e050039f3e40648014b5594aa40047fc8c091f3e2b745f08b35150a2d547cf893520052d567c68c731fa22b4c62686ab188231ec7ea8c6d202e2a146398ad3155e407a807ccdb17a53e5677282c89f83400456e8be11f8240047fc8f9518113f0663d8c4d1fa2400c7c64f959766400452d823701e234547988a4d20023fdc52d8a9f1f3e3e542d389e11bc23f0415f8f8f1176409a7cacf9f166a3e54636900f057d3e5654f8b3518da33ec2888fe31591407e7cf8b7f0d56400454f8c2b1a9a00346188bd3203e3e7c355900115ba3e547158d5d1a462e6422a800d1e6239dc5aa903ca03f144468a4fd593c23e8a807cb7f201d30ae80083031855329681f8d2298573cc422a8d5ca0073e7c7ccca4d0e4e409c1268f98a05726bc4d6889d16161cd47198feb03ed3ece5698fb317b93f7e77a8e609fc331145958b3b165e2cdc6778c2d1fc231b2820c9fb1c35367656b8d4117a53c2652f8f089873232c4308cce9e133c247e94fd9919621847d34fab94e229bc7d54faf97b63eba6aacbeb1d4d26ce4d98fd298e32a1463990111f193e7e7cf8c7120023fe443b8c091492296c2908f3117663eda638c9ed1f3e31c45e68a5514b640045158f8b19922b745f08c511aaa3f6461c8fd9200228ac6388f9f1aaa29245e08bcd14aa296c54288ab1b3a31cc8208617177e3f7c6b68f8f1776142c8154c3989763c1c61c8cef189a2cec8208bbf18f63e3c3ff8b4b1ada400c2ef8ebf1d82276c21b8c2b141d40ae8158d149b3b24648008add17c22f6c6248acb1f5e40d459d8c4d17ba3b0463d8aa51b393dde4fd8f769fb33f646384fc5950a31cc7ec8aca9aab35547cfcc71200228ac5e68a5514b6400456e8be1150a27b47cf8fc5202a06c42828f8d18e63f445698c49189a3f645df891918f62b2c7c78b3b16963b0470b843719493f164f68a851f8a31cc80a8f8c9f3f27b45e690011ff2295452d8add17c22a147cf8c09202a3e346398fd115a631246268fd9177e246463d8acb1f1e3f5459d8b4b13b63b0421b901f17b13e7e4cf90151f3e3e32638c9ed18e13c363c38f0c9f571da46cb4c7194b640045428c7118e629348088f8d1aaa185c7d585211f6e3cc27d5cf8b199231c48088a8518e63e346aa8c51200228ac7d58617149a295452d90011f16332456e8be116b6))) (q (q (ReplayFast.packedGroup 6 0x2ef445d8b0300222c3c6448adf13f62d3c79a8e0d1dea062a6fecb5b1bfa3aca655cb7b19553ace5c08ce89bfb293400686731a163b942b88aee9d53316c69e4e7f94aa34745578ad91a5a37ac6518c17188a356452689fd16b62e2c5e88a2d184a2f847a18ccb13422c4c5768d2517ae1aac73f8a4d16b634745578ad91a5a37ac5168c251e862bb46658bd71d5229345ad89a117ae1aac68e8aaf15b2278479e8c2716062ecc11b80f111763d945828f55027609ec6cb8db107ed3aa669d86b70e863e2445d8f3d160539fe8038b610b0e38bc60c8c970d02300c5a189c11c522a8c1d98df51cfe274c69d89e31c1a14146134e7b9b7a272c75a4e139776181c65d8b4b16393ce65028f389d0728e46104a639176298a655c62118412f5e5eb8a05195527f668e8aaf15b234b46f58c25145a27f45558ca3182e31146ac8be115ce3d0c6658c7315a63fbc7b28a551d0539e651e88c69d0707fc6968deb145a30946ac8be11e86332c5848aed194634945e88a4d1d06401c2c3848f1cf234ec3a184791aa235544bd801516562dfc5bc8c85192e30fc63b87f509b62eec6c049fd9a3a2abc56c8d2d1bd6328c60b8c451ab22b9c4fe8a551a3a2abc56c8d2d1bd628b46128ca3182e31146ac8be11e862bb46658d2517a229347098fef1eca3a0c8038587091e39e469d874308f2354400a8c030a2230ba4fecd1d155e2b646968deb145a30946518c17188a35645f08f4319960e148278a99152a2a4c62889fd140228145eb8fef1eca295473d4e79891e3fbc0ff86ab161226842818e011f822eac4b78c3f1fce357c5bc8bbb08aa3a9c6638f55186e12dc1fb8d969d071aac5268d2d1bd628b46128f4319962c244d08aed1946349479e8e01160622ec5af89d71a761d0c2b58f8893af27847b04e13999e28445eb4e7b9a5a37ac5168c251ab22f847a18aed19462f445c58a4d1cf6293409686ab1a5a37ac5168c251e86332c58489a116262bb46518d25167a384c79e8e0113ae2c0c7b08eb911762d7c69d8ba11da21d0c74183b89cf7401c5b08587091e388c340849d0ee240cc75386bf16f23aaa827c66518e5340e5bf8c2896e32dc47724d39933234e27cecf9d1bc13f665058a071fb141265ad90489f3b336c7574e679cce024a68fca9f07f234f253acb231c6536be39a8b00a097360c4598dd2994f28346538c1a981f2c3c60750558f3636927ffcc6d20532e142c38ea719321e6c78f4dab990e36aa6bdc3611c01411e5dd8d2d072a0c2c2858e99171a24845ae8da496cf29343938a62a03b161c7534cfb891232f466c8d3e94c72d6c82c8ece94c318341ca8c631d362b645308a6319963d0c6cf8c690ac9308e63485649e873d0c4c78c229d373c146268cb118d21592640cc8d1901329e25d8a0b140e329c5528e9a9b3f296c56c89b1196236fe6268a26995b296452b8f4315d940ce2c3903298ef123c63b8cad1e3940fe5848d1b207e19cc6078c8b93322e32607c32f16022976734806e9f9f37ac696839518c631747e7839518c631746f58d2d1776297474c8c0f037219cc75683bd093e322a7e7cdb712e63a642508a5d83a614d452e4a27944e2f8252eca5d1f9e36fc1cd88af0d8a36846cf84ff17693c064f28a5713323c045c6899d0e6a33ea65fc3cb1a3625d4633800d1cfa0cac3398f21188a37ac6968d2f1bde28947e78e99181e36dc5ce8973185a32fc80e8aa3093e106c5b38ee89f9f074c29a8e4c981f2eec5f98e1f1bd634b41ca8e99190e1eac5c684ff18b132fe1e58373060e393465f845b1c512d965268d1b12ea319c3398f21188a28345368d2f1bda37bc5128727107e3b945b88b6513823a5c60d8c0f177612846db8e99173a25cc80e8c2ca07f29346968d2f11921cd45128b8d0e4e33845af903e981f29345058a070e4e303c5f783bd191937c67938a5b15b1355652584790c4a35546a84b3396660ca46e9503396fe40ca725c94f1c952fb65f68d9697af2b4c25d838518e62f5c6f88aa7155628246464cab897632aa819d0331e1530d6753903385763a8a822ca9f1c453d6e1c48f5aa09b084c5bf8d08a07327cc75d4aeb967a27c475d4fc19666136c6e94999949a2d7c45d8ee49e631fd426d8f8796723e1c75a4ae99b2a1d445ef503d825a3aea73bcbd5004633ba615c47915dd3fd62898a3f1b2931f66518f339e662b9a815cd3f147e365a68bca331b4d26a64d48ca31789264e07e8233132539065c0822d0c42346c66c8c209c5f29345ad8b8114da2d842c38d6f0d02300c64c89c11dca25d41d98ce91bf53b9e58b8ee69f5b2a7c7d64bff949a1c9c41f8bfe958f2f84799cf331ab1356e42a858715c935be42a8ae4978b307c5e85007982e2b8a517c32f1c01270654c8a931c45379e4a28de69fbb2a7c1818bd2a01b05a4654501d860e2f8a640cc1b190133ee5878cfa9f332b4c1388c8919762d2c5654e4b855e392a67dc32f160e16f45a88cba98132a7c5e94fbb9d6a1a1c75b4ff98d6e2e146844f439e86308a69dcf431a753c9e60f8f209e273c4c4d88f2696b30ecc7724e2da00238b45ac8c4d1ff238b45ac8c4d196a40047dd8c09189a32d480087f501b63dc467d8a6898133a746f48c0910b215bc5348cfb1ee13fe67fc8fd1181221642b78f8d145640647cc4cfb950a27b463990251f31) (ReplayFast.packedGroup 6 0x41ce59c89df1d7141c64ef9068983b2c2460e8f910db541be52582d50e4e37344bd81a71dca2fec5b68d4d093e38a2836c1490c2e409c6e68ed912f641ae5b98ee4a0d33c9c60b8c4517a22ba47c58f64a0cf2a5454c8b610b0e270424e83b8a0c7161c10987431496185c6038c0b20c619e4617824119c941967ab8a249ebb2d6c4de87271eb933b65bf8ceca0c7300c00a90618e8635427f1ca8115ed34e60af8b7918692ba62b58b3d14922c2456c8479185625ec00a8999190a2c0c7c881290db63aec6808bc317761eac5744f3393723cca7cfcf9f0895380e747805a937b04ec3b48d3e94c728f451c821a9e673ccc6f58d2d14c23ccc6f58d2d1be218341ca8c63130e31a42b28d9f1a76298c4de89b11e4237bc6588b8b195a313463d8e0315ce2d6c5268d39149a15946588f211362313463d8ae716b62e2c4f589e5137a04ec5928c6d16c2161c5728681168a0ecc7724d3998ba34e44f08f8a9a7331b45b088550b0e2b943408b4507663b92531cf331bd634b452d8ad8964b04ec5268b5b134234b469789e11c7e0d24592813b149a34b46978b811ba2289443b8aeb14c52c966788b25176621dc0788505144a32cc3b4872701fa3b941648d9517862b42592c9e1069234b469789a11ad22bac2498b8d144a410c5b78dd095d726845878e8f125a27e424b4e3f93c2268458989870c8a1a744a18eef069238cc59189f91cc1417e6078b8c94c72e344188a629c0718341ca8c6318d215946588def1e4227ac4f289b113d226f44d08b091c06293458489871bd634b4306839518c631a42b28d9f195a2e2c6f8905f1c7e2c244d08d2d1a5e27847618859144a0d2441f89e1167a2c2458989871c663a3c58381291dba2bac2de8ebb1c222f0c5928de3171a09ec1c48d389c7f31b471f8b6120661a0419b8c3713820afc7f18e509c07317411b84df1d1e24b44fc84969c7f33c42b789e31d853f8e551851102563f8a761c9a1130a36f46b480f112de3b0c71f8e02a0bf2c244d08943069238ca7dcc30f0a1a3312669cdeb171a318c6698c5c9b8b140c5a189e3184e36f428289cb13ba33da799ca2d184a33847a18ccb130e34ec7998ce1145a30947a18ccb19463c9c5768a5b1c823d946e28e2f200e27847dc89e109be268434e89431cba38cc58f85f31d753ee66928bd1182e31126e2d037192d3fa60138df89fbf21dc6b04ced9a3600344ba8c9919da30a40138e72a06f40dc4f18b43046e268458989871ad21a7477a89f91cc13e2e26f89a113f23e2a720ca2d184a33847a18ccb1946296c7938ad9134239045b78b81192e410c5818011161e380c7938989130e3f7c2108e429c8328b46128ce11e862bb46658ca314b63aa464b90371fbd410e5268b5b1176410c60a4fdf93c62d0c79389a11626261c7ef8b4313422c4c4c386450d3a250c72f8eef1a6a27ec1458e33163e29944f68a0e9fbf35a46de896f0a0a27745828eb5163e3f7c7024b0593962f124eec12305a23bbc4ee4ea982762eb47938ad91d522c144d08b0f160e16f47c88633128604a4701813b175a2d6c7938b9f1312261c7178e41200e30fc4f08b311d763fa40d8887716a20ac46e24fe9984e390a582ca4d16093e464d08011161e38ca81bc42117a2305c6224dd18ed22d9a6e0c4211d692c165818b0514c53aa65c08a4d09be00447b28b03160a04ec5314ce199462b1a799c98719463ccc56f8d3b1946338460b8c4498ef2684589898705163d8434e8ef51cc13a9e26f8b0699c3328c71d8a2d184a2b7c7a18aed1e4e296c56c8b0913422f4480385030b0e33845b08a4d17162b6458489a11286016c7198e891756137c0088fc11eca2c0c61f848f11762d7c5bc8ea70d02387c5f989c11c522e5c73f4ce19f0e278c64b8b7f19c22d845268b8b15b22eac4b784df002235747b28b0308aa40cc45d8b5f198e1a0461b8c03096e387c5f989c107ee37fc63b8b971d513386583858f1f8230fc1168ce1045a2dfc5b08a4d171640cc3408c03138225d471481491d5d33867b282371aba2e6422a8cc719c239f42d388c699c300346704b458d02300c4e08dfe9f0f161c2818b09194626845898d251f4636f47b08f650a0a2e644e589c71c0a2c1c7c3858f192e3f046e99033187e2c6c19b822d1cc2312c79ac9d3043539fe6d68ea99b6615ec6434e3b978a275e4f08b3d1612268428189d70a06278459e8b09130a191434e805b1c7639747448ea91d71275e6de89d7138e2c1c2c78dd29d533f047584adf99462b1a4fec28b1c6534964cf8237184d2abe52a8d1d155e2b646968deb145a30946518c17188a35645f08f4315da34944fe8a4d15be401c7548d1d155e2b646968deb1cfe328c56f9007182e31146ac8bd117ae24643558a2d184a2f847a18ccb13422bb44fe85871c5e306464b83370842278c6258f55198e08cc3e588c7174e191c75a8b2f187d3aa67fc8d3a9eab03c422a8d6095bf34745578ad91a5a37ac73f8ca3182e31146ac8a4d13fa2d6c5eb8271145a30945f08f43199626845898aed1a4a2b7c60b8c4517a22f5c09686ab1a3a2abc56c8d2d1bd628b46128d5917c23d0c66589a115da27844eb8f3d184e38045818bb3046e03c458f8f65160a331c7aa8ebb027609ec3e58d97178602cc54f8ea895bf34ec35b8dfd192e2d0c4ef87431f12)) (q (ReplayFast.packedGroup 6 0x38ee5308d2d1f0e323c26f8deb145a30947998adf1e862bb465189a11312261c4d48b091d4e38cc4a18e3b200e408c2c3858f046e3c9c2578b7f1c123c9c55685031f82357c61f8b9908aa271c6638d270f960d6c4638bdf0f22026440e8c671b71408e64b89e30ade408a7c3cd2d1bd626a47c38e4118f93e1e6968deb19463e1c60b8c449f0f2f445308b091a5a37ac5168c251e662b7c7a18aed19463c9c4d089d7200e3e1c2c38503095e40cc5bf8e61066e300c5cc8a390466335c4ba8cc71d5e2adc0788db91abe30fc02d8e891f813e1e64b8b4313c631dc7018f869cc3161c257903316fe0cdc6018c4b12ea231c55c8eae93fb2684589898713f9400e5a189a11626261c584900313fb191434e89431dde27f47304e1f90ee124c6b44d979c7e27ac4f28deb1a5a34bc4dd8c631d86124c51289bd1f1631724dec489027626f46cb879b02a632cc63c8e1f17e603c47ad8b8d00222baa801cb090ade3b0a65eccbd12ea2bf45c08489134204ec8018cfb18422e345dd8b110022297265fc77917a5297e5848a5f1bd634b456c8d2f137618341ca8c631c7e41b47618859144a32fc59e8b0914be37ac6968ad90c1a0e546318c690aca2dc45064cbf9f163172506c83f175a05641e58f21188a28345058a0714be32fc5c18b771f9e30b2512c9a1144a3c1c1a48e0094bb297450c4fe39fc64192512cfe318ea2892832c9ed20c93cce52a8f3299c3307c6ac4da1961238026cbc48902161e8c09d8769137a03f43cd8c5718f211d46cb82e91b413cce7998a6194c234b46f58a2d184a332c6708f429837268460d4c8d93f2383283fcbc319813cce306839518c631a42b289871e6641fc6f88d9f194632346158d3b14b6292c4c38d9f195a1adc6f589a104e218341ca8c6315b227a44f28b5b0e8637247c480150ae20ba445d8afd190a2e340088b0f14323bcc5dd902b18b930ae646907f1be2328c6f589870c1a0e546318c690aca367c65689a11e6603046158855170a2d6453c8a7d0b0e2b9419b8c9917fa1e6c6ea8f330c1a0e546318c690aca41fc6f88ca3191a30ac4c38d9f195a2d6442a8a7b14ee2e1479e8f9e9bab317411b84df1de62c447ac8d93124228e451f8bbb1d3235c41048cb3060637525acc85516c22e2c5ad8a4d0b0e2d645724c2b930e367c656860d185637ac1ca8c631e4232c463689e11e7a2e348218f8b18b930ae52d8ad8a08726640a9813b20862dbc66a4c8da0fe32347995081930e367c656860d072a42045258deb18c63c6c7f78c5d0ad630ac79e8c8b12f5420652d8ad8a0ef11e483b4c8d8c1a0e545a28a5b15b12d166318f1b16e32c244d083491c013aa64ad88851c4d3e7e5d68deb171a3e7c6694c8193ca27a45dd883114322e3283fcd2d1bd628b46128adf1e862bb452d907f18fa2d6c6408a490d6e1d0c6e48f890cf2005468583b31896391c57e8cab1d522d6c5b84ea99d5630746fd4c819a5a37ac4d48ca320fe31f45ad8b8b145a309456f8f4315da296c4c38f331a7629346408f2714b62e04717900713c23aa47c58f649903325c640900716c2161c6b78b598d022d645a24c819342278c48c86ab190210845e88c171889306e11b8d6899032cdc6de8b051d6941fe6968deb19463c9c5168c2515be3d0c57689871e663fbc7b2907f1a7629242b584790e8635444bd89991e7a2c0a83fcb091a5a37ac5168c2515be3d0c5768ca313421aac7cb8b031c0238ec4b78999200e1a048198c970ade278c6b44f339e6629846968deb145a309467090719e86332a799c60d072a318c6348565130e3ccc8388deb1a5a34bc6cf8ded1be232b44f68a4b20fe26c45038a0b190232c474b8c4d183631ec3a18c8d076642045058a071bd634b46978c811bda3a5c60d8c8d07662a8c3a18a4b1ff60b546e6897b17f23b945b988611db13fee5848a0b140e37ac6968d2f190237b474b8c1b191a37bc6318a251ff62c243a18f211416281c4f289e7149626846318ba9209a31b44fb83b3149615ac6158f89034e2db45fd81491a9927de62e84df1d4e23241e88e69053605341c7868b1afa35cc4fb86dd1b193fee6788b39027e3fec83e8c5d1d4e2324609508195ce1adc5ad8f88a0ff41c46f58d2d14b62b6283ecc810e86292c2b58d510cf225ec6e9cb39161241b46e98b9d1c9627bc78e507b9e862bb283ccc9b208d41de6a88fe9802a2fe46018c2f02d63fa2753cb0913423a9a836cb091342163c1a48b06990328345058a071bda2a045538c809ff72c244d08bb308f2317426f88c91cd2024c7fd4c138b1e360a838cf33145a30946708f4315da41c435b8a4b14b62d6c3a18f891b920ecc33c80151896391c57e8cab16e23aac7288c1d95322a5403e4b7198962e046108a3d1ca241be54c8a95077141c663e8f33145a30946708f4315da328c52d8aaf20e227b4525874317163c9c56c899520de2dc406d8bd1182e31125b8cb71149641348038b3d0e862c2460e8b0316be266445d8f890ce615ac7de8f65187e304c7e04b7197a2305c622506fa0de3f8c16a87271b9a25ec5b889c0a0df41bc5259065199e2a8c1d9906ca0e3325c7998a2d184a33847a18aed19461d0c5c58a4b14b641c4803821320ce34246e48b6d0cf23e241d98e50a0eb1d0c5258b610426161c10d849d1896388c33c885b1aa1) (ReplayFast.packedGroup 6 0x2f3473b902f1b453ed64fd8fb49cef12ec73b8cef154a4032530ccef16962f5473b83f120812d3e5a790409a1b343410d4f5f97263dba62ccbbb01c231626e5c5e31b9532266448f5e955b1cdc667500396621efc75c4fc392321aac4f18b43134231dc7e18e7b93c6108473d4dbd93c62d0c4d08b13130e2cdc71f8c271b7a14144e589dd1d6937165a18b0913422c4c4c389e313fa37148014f338c1a0e546318f33155a2aac5308ad9136a31a42b28d9f196231346568e791d2e34ec21c8a4b00ba3934306839518c63ccc5568a6115b23a6c5848c690aca367c4da8e971a7632c47908e7900ba292c65684391be2328c4d08ac30c1a0e546318f33155a298456c8e9b161231a42b28d9f136a3a5c69d8a4b19623c846568e79087237c46518deb13ca27a46978aab155e15ac6e78f1b0cf225ec00a8d1318da39245f98c8519e2277c6f78b8d1eb6289409f8dd29587317426f8e330252097430b8dcd0cf2344c6258cf1118e2e842c3907318d9393679484890d6e372433c81a71896393456188c7129e27bc5434dcf949611e46e74e979e6639e45568a6115b218341ca8c631d3631a42b28cb11e4201744da8d9f189a32b41e58df1194626c46978aaf1d2e3ccc73c8aad14c22b64306839518c63a6c634856519623c844da8d9f189a32b46f88ca31bd627944f48ded18da278452f8f29197a3e2c62e4e9799e2278c8018f2909123a5c4f18deb1342318c71f8d971c3e2c3c5c68ced09120f2c4f589e5027620c44de8d3f10da392c57b4ced9f16317274bcc6d0b0e35bc19b8c4b1c9a2b0c4634a5f9e662ab45308ad90c1a0e546318e9b18d2159473c89b51b3e32b46f88ca3155e278452f4ded9cf23ccc5568a6115b226d4306839518c63a6c63485651b3e32c46268cad1be2328c6f589a1155634bc6f68e970f3e33b45bf8c5d19d208dc006867312ea326457e8c2917863aa47c98f29091221546108d3f16ba2eec82f4f9389be26845848f931c66329c17e83bb1ae541de555825d1a7a1ec43708e269e371d0c2c38fe91b9139e6530860d072a318c7998aad15b23a6c6348565136a367c6588cad1be2328c6f589a11e4227944f48e790e863c6c73c8f33155a298456c860d072a318c74d8c690aca32c479089b51b3e32b43a18a491be2328c6f58aab20ee2e7c5568ad90aca26d46cf8cad0e8629246f589e513d237c4306839521023a9c58489a1155634bc6f68e9713ca27a41ca8a35171a004458385bd1432378c5dd87ab05262cb474c8e87194d3a9e67889df1bde2e344cc897b0c2e373283bcc6d0426161c6e4907712f631744cc8ea7171a16f46d74f1b9e361adc5ad8dfd1c763e246788c6d1176277c59b8b8d00222c3c7c88b07025216f48144def967a2c244d080111f222c1c09485bd20533aec4f98de29cf32984306839518c63ccc5568ad91d3631a42b289b51b3e32c46568df1194637ac4d08f211a7639e478d90290aca32c479089a113d6279409d9043171a00445878f3d160e37bc2de8b2519023ffa814cc5d205227847c5502998da21542c390291ade2eec3408c0f191541e683c8d6e9cf32984799860d072a318c5568ad91d3631a42b28d9f136a34ec4d88df11cf23ccc5568a6115b218341ca8c631d3631a42b28cb11e42367c4da8d3b195a37c46518deb13422abc257903f0aca32c42578a4d16122e7c6268deb136226ac697839518c6278471f8b3d20da3b0c42c8b45144a0ef43938ead0ce63c047728c5d16da2d9281fcc6d16fe40fc2578aab19d940fe62e8f931bde40fa73cccf113c6400a530ca5514c1344e02e83cb0cf2069c6258bfb1a262aec55c8e791c992c0e66d8de095d3305c5714ce199c22b9a71dca491ff12f160e18bc499572bf46554f5387e23d4a530ca611e6634b46f58ca315be261c71d8d3b149228b46128f4315da3c9c4d08aab15d23cf45818b5f11761d0c7c48c7d1f263d942b58f87200e161c83b4f8994921adc7c44ae994c23ccc6968deb19462b7c4c38e3b1a7629245168c251e862bb45558aaf15d23ccc6968deb14c22b7c4c38e3b1a7628b46128f4315da3e1c6478adb14c234b47c38c8f09be3ccc6f58adf130e38ec69d8ca3145a30947a18aed135226844c48aad16123a9c747858f1c16277c8344e0b967a34b46f58ca31e4e325c51a8b030e6a34047054adb98fa1adc6fe8c9713be3e2a574d00715d234b45248deb145a309456f8f4315da328c3a182130b0e41dc647904d192e12ec793899516123a9c2c785bd1a1237245b68b8712f63b944cc8bbd0e4e2c0c56d873519de3f8c7a64ae99ff231f27f1c13f1fc54136524904c946b12bc3a18a4916be22ec4cc8f89093a19cc51a88c715723ab27c3cf331a5a37ac5308adf130e38ec69d8a2d184a3d0c576874314922aac2b584791aa225ec00a8bf9190a3e1c7998d2d1bd6298456f89871c7634ec6518a2d184a3d0c5768f27155a2cf4574856b0e86292423c8d51034e2fec00a8c850cf2312c4bd84af19d226647568b6d16062ae47728f91118e0ba40948ba1148241fc7644ae9992e277c60b8c4515d22f427c3cc7d16b637f47729043192e0ba458189df166e3e440948ebb1786330415789ef1bf138ee5308f331a5a37ac6518e3b18fa3e1c6478a2d184a2b7c7a18aed204640dc64b5023955a38bc80389e11f15))))) (q (q (q (ReplayFast.packedGroup 6 0x37827d4cc490e6e1b047d44dcf93f2373a558cafb17f62ac456b4afb834e29245774ab198b629b4542897b20b635347568b6b095e2ac45248a9d189e058c7114f5b94922bba59acb3518da314c7e68f70a00b40147ad82e515f60e546318b35150a2efc6368c531fe227b46208cb517ae31cc65880c10aca07546f58c5d1a5a30146948cb517ae03042e9875319f934a65658b891f9a3dc4691867312ea0cac5f98c651a522bc45c683d1113a3cf47f98d711a3a2f0c2428e99009e34146c4880d1f95301657d839518c63d6c1728b35177e31b44f68ff1196a32c42b281d518ba2a146398bd7180a2efc7f88a691eb627b48028b89058a3efc5428cb518e62f0c6d44fbf95f60e5459a8c6d1fe232d4658856503aa37ac7ad900514d23efc5c68f3f17ad3016565875316923a7a7e5cb8f1ca13fce1e88ff29f9b40047cd8adc9f7f0b145788bf30d4203546d14da998923dbc5ee8a0317b236a412e8ddc9b5320b46188c650aa636a46824f6f971e2a747b74bbfa00a3d6c1728afb072a318c5428bbf13da32d46398fbf18ba07547e68a691f960ac456582c520913f2e56e8ac717ae04b48278fcb19e13f3665a8afb072a318c7df8c5d03aa2b745638bd7025a3f347e58cf09f7f32d45eb80c1150a31cc4f685f31f7e3bcc74f818113f234745968b4d1ef62f744cb8c051aca0f445344fbf996a31345eb812d209e3dc467f8d229a3b34747df81f6977f3d6c1728d15200a2efc52d8bdb15b234b46f581d50aca32c4569812d1fb628ac67f8d22977f27b46288bbf155231347e58a2b20022b747cd8c7095f3296c4f68af9159e2a046738cc89a5f296c6644af795ee34ba566ca5b13620a245664f8f94b63e3a783ca5b0c1a2b347be8e9298eb3c1c63a4e9d99c63a72629cd4918a52ac652d8ab09bf7296c6fd4dff94b637fa728ca5b1ca138a652d8e2897bf296c5ef4f0994b62be2628cc5118e9406652d8ad895f7296c57d4fcb99fe348a5dfcbbf0be604b475d8b211d3d2efe4ef8a2b19fe348a7dfcadd135a289a68ecadd135e289a827cb3713be3aea802cf5b05ca2a14802904f1a3a2f5c639812d1f663efc52d8a8515ba2b1c5eb812d18e62bec1ca8c6313da2b045348fcd19e207546f58c5d14b62f5c0608afb072a3f1436e83d11fe62efc5c64fbf94563efc6968deb03aa15946588fda9f9b296c57d839518c6400456e8b3713be0a2475d8a27189a32c42f98fcd0ac93ece6a48add20022cd46368c531fe227b47b88ac114d23e6e1448a26a09f31d48028bcd1eb60b948008add13da32d46288ff11456345459b89df0be63aec0968d3315521dcc6268eb71386289a802cc751eb60b948028a85209e405c639500593da32d46288ff11a2a17cc804900514263ce45a48e9ea00b31d44f6900918a240142f98b491d3d40160408ca89e730524667500998ea40246285017a02e05240408f38a0af415c8024d1995ba2dd47155057a0022b7406d8a269eb7352459a8add150a3d6c4f68cb518e6312482b8c6d18a632c462085651c56075480d8deb1ee2405c67f8fbd1a9a3ab457a8b6f16562e0c2578acb1a322f6280dd00115ba1fd451350579eb6415c5428f5b196a31cc4f6901719fe35347568b6d095e406a82bd0571b7e29a465a89ed150a31cc5609010a0af296c5428cb5153e2b745eb812d18e627b457d839518c638ac6208c4d19623dc42b28b3713be075475d8bc3056217cc4f88acb18ba415c52d8cb513da2b747158c41189a32c42b281d51bd6292c5428c7315f60e545388a6f0a7620b46008c8517ee36445de84650a8229a45c68f9b14e63eca82bcfc517a536fe56e9001027e036c7b88dbe9a33296c5428cb518e627b480b8a4b18922f5c19c8afb072a280c47a8bdd1a3230145c68a6905262d2c82b8d749eb72b745428ff11eb62f5c7df8c7303fe34b46f581d50aca32c46268c411c56295459e8cb1189a2b745f08c7b14b640043fa8a2b20b62efc67f8f8f1a9a27b45858b831f9634027add00115ba2f847ad8c411c56295463d80db0fea3e34515901920213fc66a48add17c22cd46368c531e123fc27adcc7513da31346288f5b14aa31d46718a5b13da3ebc6288aa903fe400456e8ff71fa626cc5df8e9d1f1e38ac5858f3d03ee40ec69790011506416c80a8a2b027e2bda81dcc71013e04fc6db8a2b065233fc81d4f5b96562cfc59b8a2b201233fc6a64f3f92ee3cfa6f7c87d1c45344e4f1899d0d5636844b78d68997f2a7c65f501f8ef23a4a5a0cb4110b2407a78dc22d1d5d373e5a482b106923b82779c9a11de62c9c74f4b9197222a6c7b74aaf96123802561c46319d537c61a48b0f08c62d4465d4e4d970a3a927fecb0f00222d2c3ff8ffc9d2f30a46364a8b9b9a28c45774cdf99be2a2c6c44e9f8302398a4c7c2130b0e30ba627ca9d1bc131567358c9d190e315269dcccd1a7526565f08c23188a3562664caf918e615ca6a9ca2d184a2bb47a18ca3158d413e8278c751aa6314263ac38518ea2a046978cc91e663a546614c759a5e33247998c751985338e6a48ce29a5f34bc6968deb132a3c9e6278f26931b26344c48945131e3a7a806ca9f0b4e4032838ca2d184a41c27abc9ed1ead39e64d78f119e22289a611cc1718d233c26cfcc231b3d366e6cd88491b29367e63d8cb1189940368048f9ca05f) (q (ReplayFast.packedGroup 6 0x25146a98deb171a1a547eb4edf8252268c748858f1c6e3f0476f498d95ee04b45d78ad318ea2b5c697839518c63a443fa88c11c123c444c649a39346269471b4e45935a3912817cb4302522ce48178fa5025a2ebc63a8e5d107a2c5471b89a31c8627244c88f33025a2b5c5698a5b13da31d441e8cc51c363a4c6288ca91d22163c6ec8e7713fe2eec7f549ff825a2b4c3bc8a9f15ae3e6c6394dd995ee3ccc0968ad313da26144a28d531bd620f46288ad714b631d46628e1b1d2632a469783951d22163c7328b4f171a349c57b8bbb15a627b44c289451aa637ac63a8ad71a5e314425d8c390ef213fc7eb8cef03722f940ed8dd916a6154a4c8c58b132140be0968baf18ea3a4441e89a51dbe070c7214fa596262c2471b4e1b93f604b44f68c511cca320c3028e1a9faf1de454f8ad715a631cc7cdc3db1d952946528894520022bdc799812d15a627b463a8ad71a5e0e546318c690aca32c46268b3713be296c6288f9b15ee04b45698ad718ea34bc1ca8c6318d215946588c4d1fad3e6e7498f9b1f4933e610f8b8f17120b1466f4fd795ee04b4528894513da314469987731882289c52c8a571ce220b47eb8af714b229444a28a571316332c4d68de90fea10847818d2116b629243938ed29faf3f5c67c8ca8975f2bdc5698c7515ae34bc1ca8c631cf2333256bc9ed18a22a9c5558cce9c8b289c4c64a5193be27444f68d331686261c76e89a11c220a2c5288989130e277c4e8812d15a634cc63a8e91025220f45a18edd134238444fd8e45198a2b5c553839514b631446318baf1e662bdc59b89df1a661dcc532812d0fea10dc1448eb71d2639dc3bc841b205e11941628c5d18f92ebe7048b0d1c65291e5528ca918a129464ef8f8a9dd72cfc03f8d009dab30446174a07940e40d45698d2e995b27944f584969a9f2be4505ca0714163e9a5e3c3f9129e39d27abcbbb0ffe28dc13d8cea952f27841588b3f1d7541862b5906098032a740a48bd29c3b38746008a970ec139fe40b82771cfd330e6618a811eae27b45658f191a5d377e18180b51bbd36ae6828d8908822db46d54f5395020fe47148a9d0292376a81ccb2120712fbe4dc8bee940b28145038f52a0932f048244d09842634226a1cb9b178e350a70fc9e3133e387a7b4c3031ed13d064f1850d1e81403e5a48181201d379e6a78de6936b26d46564b17962e3b5277dc9a51df528065008eea9dbf280476f4ef1934a3bc25daca5315ee2ed2773ca511dcd2a5e54b8a47175d3a864f489ff1d4131ce6618c731d29296e63985729fc332c47f0500d86064032623cb9f188d32565d18c949edf1b047b74ff586ca3fd26a5c5591a9531860338c609b3b185c6ce4f8996b63e227aeca4d1eb93d564cf8f549c5f296c7174f3183863cc27f3c5031fcd344e2b78d12969f0fc45a74ef38be63bca80bd0170cc936864ce8da0a0a71b048294f039e0640144c65001999a32b255fcaf70c0e1cdc5558abf153609746ee853b105a389c6329000957f2bdc5c486070e6e2aac7658abf17223392800c5231a092afe39b81df031a377c55f8d049d971cdc48085231bbe30cc6824be38be63a7a527ca4f14a22f8a7a4cb5b07663d2257fcf090ae62b3c5ee8a8118e5391625d8bd518a12b5e25d8c75192533fe1ca8b8c9987330c799caf71e6528a62888e4c9c5b0a2409f8e2d1c55401671589ad1c5b295474e4f8596f23e1257bca5515ee38b45259005145233fc5c2878715ae33d433c80151c8a2bf411c8b5b15fe3b2c6104cff99fe400456e8a8520363134541901520212a0e5418dbf05123a747154a8599fe2a147b88a2b189a27b465a905714e631ca67fd0051c5a33fc82d901295ef185c7164a8395062bdc5348fd09c5b29547164ed9a04e3b6282bd05715b939364928e4c991b2c546464a7394d22b048084aff949240145c2878715fe3c7a802d00514e5417654f8bd31fba04ac82e4a7394aa38b2802c61715ba40145398fb31fe22fdc5258a731f663fc44ef8b37200a2a0c53f8aef12f600547378d1515de00546428a7114de40b46798cc1177620c449c8bc31f1e3edc8058f25189a3f347c68f3f17ad345668a8bdf1a2a277c59b8fcd189a3e8409685f31d752f7e5ef8b5b202a41647728d2b050a2cd45644bf7a03631345fb8f1313da3144554812d166e277c81e900114e229bc3fa8e9d18fe2f0c66083f717f2372a789cf13203234b46f581d50aca34625fbd01b189a3f448008add150638ac09f8af7202a404280dcadd1882406c715503d9a2a27b462885f3207a2aa25efcf8d17ae04b42f98eba9e4b400454189ed1fa2314457b8aa90d0e118c29088ab1e4a35f43f58bde9f672a1465a8c7317ae27b48028fb315823ea45348acb14962b5c4bd8c0117ee2ad461e4fb394e63ecc80289ed150a32d46398f5b14062f7454e8bd7025a2bec62d8bd31786413a7adc9ed150a32d46398c4917ae04b45ec8b351786413a59acafb04ba316c6ee4d9d953e36727d9ca85196a31cc5398ba9200a2b745418a7f18a63ecc59a8c41203629a4715905915f63d6c7428c5b0cf200546428fab1a562f4c6ee8a9d04ba394282ccb89058a3d6c82c801494e740145399005156129ce5158a4915de25ec0d38c0118b629245428cb518e62f5c4f68a9f17ee29cc3938ac917ba29a412e90351f8a) (ReplayFast.packedGroup 6 0x39967998c391cca2d245698a090ea627b46288ad70ef2368c50d8b2b1a6e3f540068c311802313c5448c729a6f1d4c5a48a1b1cca34dc5024da39412106c3bc8aa3177610ac4ea839513da31446d184750d4232e480d8ee9171a2dbc6f58fd5192d39965a48ad314122a8c3a98ad714b627b46288b3b14362eec2e98c731e6630e43bc841b1b46154c6188e6494570c4c5e94dbf99e23382808cc37057e405269bc94509be26843a989f91a6d405612083f91bb53a4e4fc8e92940b27541ca8c631846281250dcdb5143635da541c9a109be38ca80dcb970fde3ba2749cb4903023bb27f4caf71fd139e657b8e78932b2bdc4ca4c2395ee308a6cfcaf71b3d418e57b906295bf2bdc56f4e9b95ee3a6a63ecaf718f93de657b8f7896a72bdc5a94e5995ee3962738caf71ce1262e57b898a9e673a4c7994c6995ee31a26fccaf71bf1339657b8ce49c4f2bdc7134a8795ee2a1a6f9caf71be52b8657b8ae09c432bdc7104ca395ee328a64bcaf7192d28166228a04950b2a8c7744add82b23ab2773cc17188a30ea712cee71c492e462f98bb8a00b1adc69d4e9595ae2b4c3708c7296cf119409d8b8916cd27fe3ff8d749bb32f8469d87431bb13a363b98e8d16762d246da4dd997c22b9c7c48d3a9d172d6c7458d6e9323292c7fc4b15842609046058beb97d6263a72ec48f185d2ab64f68aad18a1315657b89d5072a318c634856519622f8456f8d5918ba17cc6364bb9a05e2cdc75d4ccf843e414255fcaf71c6227b44ea839518c631a42b28cb118a22b9c76f8607157e3dbc6674dc382562b4c56b8c311a3e31ca788c6171a3d336e12e8f7519b6376a7d2cf731822376a820c12b1a3d3cae52a8b8116b63ef47954e1b834e316c23c8ad315ae347c639501f95ee407a502cd5917c240025a7c24118e53f5e2918ccea03f296452b8e58955b1b045564e9793da31440408f389b8f1cb461d49bfa05e413a4eacad715a631d46974ef1907a04a47778d349e07310478150319c564002739c9ad1f713cde79b8f3294a32bdc6344bdb959e2f6c7844e3d95ee328c5639070941328245098d8f999e3142740caf70ef22a7c553886108363b5c6188e811ccb2f4c5448c4e9f73289c800498d8e5e25bc6b54e919412280c5538bdc9dbb251451390009c233b74708502f9e6604b456989ed18a240bc5098ccf154631d456b8a5b107a3a444c68bcd1f7239dc7498b8f08361de4774853b17a5263609689ed18a212ec4c68f331d223994817812d15ae2b4c52d8d8f1d2638f45958af7025a27b46288a13199e1b045c78aa315ae29442b890531db614ec27389ef1bb6362c5468e7294a304b44f68c511426333c3608b8f1a661cfc5e98f6f0a762eec7748bbd1e9e26e47a14e3da05e399469987731d8210dc4dc8f42931b33bc732902f1a661dcc59d8ec1086e26e47a14d8f825a27b4628902f1426333c3608e911546106c3bc90530a762f4a748ce65025a27b4628902f1d222104699877309762f0c7188e7719de2cec7608a211692363a732cf33025a2b4c4f68c51205e284c6678aa315ae296c74888411a661dcc25d8e65025220f45a1898d1c7a3a4c20d8a511786218471887791cee33bc59d9031144223d475b8ef113b627545a48ee31c6e0d244bb89bf1b8d40c66c78d11165a2eec8184a519e662bdc0968ad313da31445288c7515ae34bc1ca8c6318d21594658902f1426333c4c68a5b1c7a3a4c20d8aa310c21de45e982bf0a7630dc7748b6f1e923a5a71ec289042e3d0a68bcaf716b62d4c68b8f1e9d2f31346208e2b15ce356474b90009c632b5c56983db18e529867158d3a9e872bdc0968ad318ea2b5c697839518c631a42b28cb1189a2ebc41e8e451c8540be799902f025a2b4c4f68c75107a33146288a4715ae34bc1ca8a5b097639944fd8f431bd6298457b8f331e8637ac817812d15a627b463a883d198a2b5c697839518c631a42b28cb1189a310452d81291c6238f480f8fd7169e3ee474984650d2a31745c6889d140a2c3c7814b4f95ee3ccc0968ad313da31d441e8cc51e8637ac80f8fd7177640bc56b8d2f072a318c63485651962313452d8d330e7e39945a78b8d0d2a15044318e9318ba2f941e886051afa10647914a619cee33bc5308b3b168e2e3470d90411d262ef43978fa51e2212947714f119e6604b45698c7515ae34bc1ca8deb171a296c7498fa51e22318c7488841009631746e1883f04f62ee42f48c551b1e20b45e1812d13da314454f8c3917a53e96788812d15a631d456b8d2f072a318c4f68c511d2221046da8c7317861d4c62e812b04f62a7c61c8bd3105a26966428c5508a23642788c12d15a631d456b8d2f072a318c748884117760e246da875318b93f5e799812d15ae2b4c52d8c751a5e0e544f68c511cca0b1408c8e93171a320c5a74d53928a400280fcf33025a2b4c4f68c75107a33146288ca915ae296c54f8b4d18e6386c80f8f9a9dbf2e245c389a395ce31b46ac4f4395ee04b44f68c75107a33144fd8d33175e3b748178a51168628b46128ca3158e338457490711e862c4c4d08aed1c22278c71d8d3aa05f04b44f68c75107a33144c68b4d13723ccc57b812d15a634cc3b98b3913da314463a883d198a32a456b8a5b175e34bc1ca81291686386c749902f1d6a3b044ea8e771346390c76f8b0b1612))) (q (q (ReplayFast.packedGroup 6 0x3a5c65c8adc98fb2eb463e8e951d2e2a7c0958bd303be2ff415f8bf9186e14ec4a28b0913aa0e546318c690aca32c4526903320c231b46ac8be11a762f442819027176203c47ee8a4d134227541ca8f911c662e345d588bb1c393f7622a89431ab9409e65980fd0466169c6eb8423204d31f674b8ba9153e27541ca8c6315ae31f462e8fdd1d2a04ac5d88bd3057e14ec6188cb91c1e293470e83b314e637ea7eece9713aa0e546318c690aca32c46f58c5d19663a5409580fd1fba0afc4168c851c1e28dc660875d091e268a63eca0518f9399e4eb89b91e8535ae1e58159118d390e5718e5d8b0e3972707ca4d1d2e0ba48134e09851239167228baf18ea320c70488c30a0a26e47078e430b9610dc6b58e671d7938266418b4313422c4c5d789dd1d7a10dc4dc8e089c1f048c0758d6b14463af2704c9a1162639145d78c751c86382477e8e0ea0d70ecc5268d4d1db241ac3394dc39d2a370a76ccaa3149a0ecc76c4a0994122a8c0068fb714263ce27dbcd4d16de0ecc76b4fbd96a600347de4f0b89762d1c677500b96fe2d84805858718963c2c5bf8b8b16c21a0464c800d1eea3edc7148a4d13813c2e7858f451462256c442906f19c9402e19b8f45110a402c5c58a9915262934621500b865631cc7e48d4c9f6f326400685771a993dd62ea8f74939324640ff87f51d8227246c04beb97d64182752cb691d4937d65b085110c4a37d461786d71aa13fd62818c3a9f2b32e46a64dc193c63702517cb0f133a28ba7f8cff11a753d7609d8a4d16b637447ae87271f2a3fd27c7cb811e3d33ce5c08d4c9eb335645f08b5b1eb24002809c6732025332e4a28a571dfe2964665502d9676278c4e18fb89df7308c6224bd5954e2aac5ec8bd4950b0ba45424ccf9e0e3c646678afe96532a945ee4cf7953e185c5e949ed93da2ce45a189dd1c2233dc59481c31df53e9e7d38c5095e72bcc6284a0b941631426a7cd4f18a1291e4f68a469f5327b47d44e779cee314279ccf3918a140264f690089fb33f646284e139c26314278ac9ed1e292c7658e8c509fc33f846284fd59faa314261ccc3918a13f264f68fc8a04b27b48124c8399063142560c9ed15812f764f68bdc995f32bc6284bd597aa3142507c9ed141d31264f68c48995332a46284e1593da3852662c9ed198938e64f68e389e2f3c5c6284cef99de3142565c9ed15953dde7bb8c9694df2e3c551841b1dad27fe5a589fe94e32cec4f18ebe9e9f172c7a7878d1b0940e61dd8db4998729347114da39b46376a74ec945131227547008b09200a314c7b38a551d39401651390051e453c666288f1919862b3c7844cff96c237d2644cf07191233fa67ac47919e92bfe4f68afe9c6f31444d08b13130e246425d8bd513f62772628c9ed18a13ac679b8a811c51363e4f68d8e930b26844c28eb111ba0d247194a01967a2c245898989130a2d0c81789df20e63ac446e8a01207238da7efc99f1fbd41ee4cf88771ad1309645d8ecc945b28b46128adf20f5345643b8d5c9937326c78f49c393863afa77acef51c0d39be5c481191b1129fe1fc8dda9387270c75b4bf79a422bb25f8c3b3150936b66c48bf11b593fc64f088771f453ece6ac8be120013f462e78a849eb318847ac4a69933e1cb47ef505b8a460a546824e838d6e2d6c5248d4d001a25d46858afd1d0637227d3c08102923e9a539c4af1d59415e3d88bd297df1c9c5268bee9dd7367469d4cb597b631ca579caf3161e2c2c7c0507993aa27b48078cc3159e314478c8f08989f1de454f8b8703762f4c15f8c371ee6313a650c593189f2f6c4f68c5118e62a9c5558d4e9b832cbc0e18dc09d1729343938e8a9a4f349c7998f211e120e5452a894517a235644ce8fc31e7a313c6508ae706923682650c727149a318c6348ee51d9a054c5028deb171a079c68b8b85170233c45744d279e423c241ca89451ab229545e8899d1f863cf46278d27117632845c68da11bd628145734d2794aa25145e8872d0d5621dc6ae89cd149a3f0c7908f091ab222ac6938bcd131a36146d08bbb15ce41e45c08ee51d9a054c68b5079872a318c63490789a4f25144ce8f211e1229545e8872d0d563f0c43b8d5d138e0e546938a4d128a3c84784839518c631a46ac8cb516123baa65ac94506923802693ca4d18c631a46ac81ff1a4e2b9c6528cf115d2161c6b78ee50d01281664b8ca31c5e2ba2627cb1116be32847004eeb95ce329483ccc9719e237ac62e8ae90b0e2e1442a90789c3730ec5268d5917c240041d98d531736185c6ec8a8b16120d244d089ed148e27541ca8c6318a212ec4bd80151c36414c6018cef1cca31746518c1718022b8c7758e330db5300654e898e9c373a5470d4d37869225126dfc9d5072a318c6348b8516fe36fa54ecad715a62d3a71ac9fb1c692fa65bf8f7517d23dca808ca9d20213e961fc8fa49b4730c476b4eed98ba2b8c6518c16938b35b44e28d7c9e5f27b46288c75148e3cbc71c4e93a036139a722c9d5072a318c6348565196231347224fd795ae2b4c63982c513da314467c8fd71a09358e35b87431492372270ccb871ee541263bc90489773277c5dc4b47897627b46288e65148e2f545a389fb0ea6255c3028d631c3139963a98e651d261a9a732cad315ae296c4f68c511cca2d243a985d313f2060477682fd19f9) (ReplayFast.packedGroup 6 0x32b67188cac9b8f1b0439b8dfa953b2b5c5638ce11b4234ea722c33915ad2ae64558ad6995316e456b4e6584e22b5a718c40b15ad2d1e0608ad69d2f246456b4cef8c362b5a556c12d15ad3a560ff8ad698731aac56b4c8388f24182569cd591f662f845458d3a95af2b5c5698a5b09762a7c64182bf18723ccc74a8aad19de3a5c5a38e311cca34f455c8ca8968f27541ca8c63168e328c7228c5c968f3a5c56b8ad3168e320c15f8ae9153a347c6394e9789763a545568cef1d2e2f3456b8ad314b630e479989d5072a318c09586171b8e185c09584bb1d2a2ab46778e97179a2b5c5698a5b18723ccc4ea839518c631a42b28cb1189a31046f48ca319e2317478587530ba6137c7468945205a332a6e3cac7182e34ec6228dc71aa62c4c7a58e95155a2b5c5698a5b18723ccc26f8f0a9e97317464b8b431676278c7a58ebe9d2b3a547978ad715a6296c61c8f33168e27541ca8c63153a38c47764b4795ae2b4c52d8b471e6630e63bc8c3919060afc54f8ad715a637841fc8c72968f320c15f8a9f13aa0e546318b471d2a3cbc7188c5d194638f460b8617188a378470d825d1b1d38f671e8ca315be305c69d8c451c7d38c671881811e153cbe64182bf153e2b5c5698ddb07f231ca71fc9e11b8e38fa74acc83057e2a7c74a812b17a538fe71f907a968f12ec5568cef1d2e27541ca8c631c8a2d1c25d8aad19de0ac44df4b47992e265462e8d5309be2d1a722cc83057e2b5c5698e950256347c6394f4b88e63d2c7228f2e9e9711cc0918baf1e95320e80f8c3713aa0e546318c690aca32c46268c4119062c1c8178c0113aa0e546318c69205e320c5fc8c371aa231d44ea839518c631a42b28cb11c2131d66ac8be11a7631d454e8b85185131d65748ca318ba31d46788e971f1530065738ce11c5635646518c6d18ba300454e8c291a7636fc63ac94513422c4c5d78c75168629d44f18c1b0c8a1a744a189fd1dde397c58f8d3514ca27ec71c502f960e320c4a28bf9205e2c7c5868b0f1b6235445dc8e971f152ee65d189d5072a318c5dc89d5072a318c4f08e3f172231742f98d251e863aea5c8ce3f13c227541ca8ad715a6296c64b8b911c3e3ccc61c8f5120912ee669d899518aa2ee26d8c945161e2c444ea839519c2328c5268deb171a22ec6d8502f960e320c4a28cb917f227541ca8c6318d215946588c4d188240bc74b8f8b1c563f5430b8c7c9fab27541ca8c631faa328c62e85f3150604a47634fd599c22e047ea502f928a40bc4d089d5072a318c6348c9719e2265462e8ce109be17cc71981291aa23b1a7c5ccb91a453b1e69d89e11d763b1c59889849aa3185c35b8d50960f320c4a28bf913aa0e546318b09160e40bc7c584bb128a0d244d08b091c0a2c1c73489f905622d2477b4e6999de32e45c18fd49f17325c4ca8c5d1f16278469d8a4b0c2e2a2a583c945186e320c58489a106922c1c2c78e6915ae2b4c6398cb91ca627541ca8c6318d2159465884bb1dc6320c4a28c3713aa0e546318dc51ad625146e289d5072a318c6348565196230dc58489a106922c1c4208bf91cee38c47a28c6d1ab22f8469d8a4b0c2e2a2a73bcb39097633bc73b8b490ea640e26b5cc5d19462b7c69d8c0115d13b8e7718e971ad62dfc54e8c289ad731b45718c1707f2253c6518d6b18ba2f446a68b2b170634041dd8cee9dc727541ca8c63128a0d244fc84bb192e308c62e8ae3153a3d146778b490ea63b8a63ecbf914962a2a641c12b13aa0e546318c690aca32c46418be11ab23a5454f8c45128a2fe463e8bff1c862c2461b8e5d18da40bc6118e9717a620b464281df167a370c40b827715be2eb44d08e5315ae2b4c52d89ef0692339458383f9129e163c6b58d9f1a022eec5f78a371e660ba413d8bb518b140be4d08b13175e2d0c81789df209e27c41a48e8ea0c3292c8304c8397f231f40958d3b14964182500ca0113be3cc2721c12b13aa0e546318c690aca32c46268c411c5634ec525906097ff31f4095894519722fe461b89d5072a318c63485651962313456b8ad314b604ec5ff8f331aa234ec5f08d59188a356c5138e4313aa0e546318c690aca32c463684bb1686320c7f089df051238247d88a471c6d390e6118e971a45354652587431aa131f663e812b1d2a25144d08b13186e27541ca8c6318d215946588baf0976390c6e1867f1d2a251456b8ad314b638fc4f08d691df63ccc5e389451c7e3bec4f089a1025234cc8178e671de220ac61389291a6e2c347194bc7978e27541ca8c6318d22b5c5698a5b09762cfc59b8b3d19de308c6788aad188a33846e38fd71e6535a64a289e11c7e26845898ad715a6296c5d78d6920f625bc2828f331de22f1c58d8b1f1d1d390e7218c23168637144f18a751cba31b46ac8abf19de39dc53889f913b92ffe61c8bfe94eb25146e289d5072a318c6348565196231342108f23187638466ad8c6c9df727541ca8c631b8e387c77d4e8f9d1e38425e3ce95187232fc4168dc315ae2b4c25d8ebb18e60ac41578bc719de29bc2918dfa9de314144b789a116262ebc0948a751de131f60958e9519722a7c74b8bd3186231f46a689e109762cac5c18cef05623aec006812d18ea28240968ad715a6296c25d8129107a32a46628a730baa0ef46778e351e6531f661b8e951c86305c6518deb18fa)) (q (ReplayFast.packedGroup 6 0x285c66849b5954a26d256fca9504ba37fa651cc6315aa0e542908f06945b28147b1852107a22b5462e4f6395ae28147998f07195e0e548078f62962b1d0c58a4d41825641046a09060992f39945908b1f197541d66788ae894d330e45344a019bd628165028a4b14023a5c5028a4b20ea2e9c64b8a2d19462b7c3a18eb5174a41c46518a2d192e28145d4821315d2277c60f8f30975328145259075192e28b465187431752372433c81a71c8e316c56289bb1eda305c6224ac59d562af45628d0d19c23e2402185711bc13ad675a89df15d234245b4906720c541d656b8a05192e41c45168ca315be41d44e98b43134230345338ae913be3232533ca671ff234346704c0d992e41c45028a2d19462b7c83a89d3181a2a647938b1313be418c5744b139d2e2b5c4d08b131312261c5a18e0d14ca3afc75a8a150386283c4dc8e06981b281464b8a2d19462b7c83a8a6714032ab48388a05192e28b46518a01187e1d0c6e48015180630345168cab140930366708b09181a2ba44c29072981b2de46064d0d8fea30ec60b8c44a0eb41d45028a2d0e86328c6868f3317420b5468d4ba1955a325c5168ca31742161c57489df1d71346e5cd821b1496312c33c8c1f15a534365028a2d0e86292c30b8d0d129e2b3a686c21b189619e46e64f7597aa3dd452d4f318d6e33847b68b091e61280655682130d6e2ba4670907316122612655c6b71ac62d6c6558014a0eb328c5168c97140a41d459c8b3719c226445745075940a325c8388ca3145a2e2c3a1907515d2277c7dd8c17188a30ec50081c319c230fc6b183071a192b7e59c8b3719c238ec5744fbb9d2e3eea500cb0920ea28045744c97992e2b5c50290711342328c56f8ce106922aba76cc00d1a9a29cc5b78ed91bf52b7e6fe8c1718892816502907115be34ec68d8ca31b7a3a5c61c8ad71a3641c456f8d3b13c62d0c4ce8ca3145a2c4c5638b611ab61a0452a8b8b149a411461c9071145a2b1c6ad8ca315be34ec4ce8d1b13c6306c3408a5517162d8452689c10b0e3a2c61b82bf16762f145828d611fbe03c47838f33072a296c6578fa9037641725e2cc391d2e2b5c7328b3b163e2c848388a2d158e356c64c8b1319462b7c69d899d1a36278c60d8681178a2eec5c58b61149a27042c38e8b170a2d0c4c38b9f1e4e3af468786070232323c60b8c45187631dc77c8c391cca2ae428288c31ac232244e68d7e9df338344e98ef91c463ccc6448aa314b6285c5ee50459d6a2c146b085051c1a274c8224dbd95d236f47734a05940a325a5e2ca2d158e356c64c879b10aa2e1456f8d3b13c6346c52a8e97194628b45ad8da50c4230fc5978bc51d69343e74b8eb51d7a2cec6578f33061e143478b4a97a02e2f4a5a7cb4f17a5346e56f8d3b1946281464b84211876305c6224a05945a2b1c5d48a0515ae30e4556907115be34ec4ce8ca3145a2b1c4f08f3d182e346c62284af045a056461f8bd116622d6c5268d0b184e349475d8395152e3b3c5d980f120122f0c5c68d0f1f16329464780fd07ee0ba409d8cc09a3730e456b8b811a36003473e8d3b13c226745898b2316362c7c5988e01187e25bc14583071aae38345cc8f3496472ab469d89e1133a3ae45d08ad71702346c4ba8afd001a39f41a48e0116462c4464689d314c6086c5188c20958f41c46518349153941c68388ca3158d32be5658caf159628447bb8b1c995f32bc5538a5a992339946688cbb16963c5a552c9b1144d324e56089131bb92ede2b28cb119a730ec6268c6d144e34ec3a18c9b162a32d264dcaa71556353a80ec855170a326c80e4ef590ee25144ce8ef519a627e46564ef59cca2b5c4a28bcd1dea40d47fe8b171e122bfc7bf8ab515662edc64989e117b205245528f711922399455c89451ffa21dc3968f4f0b962d545dd86551bee31a45708c6319d604ec095827b182a31ac40b8751204137de6788df715d1324661d8c4518da305c6118d5b19e233ac3408c9115c12a967328ab9176e27844f18ab3156a2a945538bcd128a21dc0a486c11ee23c646268ffd16823c8c7948ce115ce1cb46978cf11ab231246348c6d17b233ac7a785cb16aa2d7c570812b04f639fc2888c791ead3bd68078ad696833a545848b40976f334c56b8bb7128a26e443b899d1312261c7008b2313f232346568ef499a70d244a24bb7987221dc4a2899d184d2c5e74b849314e137de6438b8510aa2d845ad8a5717161e6c6fb8da50c422c5a643cc991ab5342e7908af91e122a9c52d8b81202e41aa6fecfb30d6e37f45c08e83173635645ad8b9f1ac61d0c6ec8679002a342c55a8c4b15fa37ec6108a3d20dd3dde5558a5a9d9f30945c0899902a6345c0f381191d9e2b5c7908f191e0e40d457f8b971eed3b3e1ca8ecf133219cc5c090091a993b3e56b8a4d16be22ec7678e6b170230944cc81531a2e052c6438b53128a32745d48bb71b9e403c6698a049eef2b5c7848f191e0e2b3c81a8a8115fe34bc80b8ed89d632ae46ac8ae716b62f8461d8b83149a3534652906b001a19cc4ba8bbd0e4e15c46858afd1516345c6a78eb11a762eec027872d10ee35fc20c8be4984b29345af8c2499872a7c6614f99961e3e627bacc4916532ca45ec4ef995ae00344e98ef91c462a8c6fd8a131eea3ddc70a4dc795020fe454f8dc71bb53c2e52c8a571c41) (ReplayFast.packedGroup 6 0x1cdc55e8ab71576361c46388e9148236ea5fec9d71f66358c4bd8b9f173635646ec83b3195619e462587431c8e3aac71481a718b6005457e8bfd0ae20ba402184230d6e292469f8a3f147a09744638de11bae2af47148aa3156a38726c0cc2315c541de7d9847917362e7c6ac87431ac63764655867912f6069c1d980431896391c62d8eab20ee38a2830c0111975275e5e88d5917c231a42b28fb3128a2b9c4eb8b0920c22b8c6118b390fea3fbc3a18ba50ad611e4641867912f6069c6258c5b1b0231a44eb8d5917c22b9c5e88fb3128a3fbc5d28c83002a321433c8e47189625ec3a189c91f66320c0d38c5b002a321433c8c4b12f61d0c6ac8be1060e41bc67285c320823c724e4c9c91f6615ac3a18e4b1f6628fc5ce894520ae3cc45dd89a11fde2abc5d28bab17d9415e7d98945161231a42b28ae3184630b43fa8fc093933aac78e85c319c936066c089c9173a136c5e68e4b185a0c1c8378f1d1542415a755caab1d563072672cbbb08f23ecc2b58bed1b320abc3d88e26a0c331a44eb8fb3128a35645738b0917a22cf46808fb3128a3fbc5d28fb308f225144d08aaf17562eec3a18bed20c229041578679002a312c642906f146e1ec467249d79ab22b9c5e88be11f66251469d89d71f8641d25f6c56b08f22fb46414f3196122cf46db4e9f967e2cec83a4d479d0639445058c9b196a38645f48681186e0afc7a94e8399363a0c6298d471e0a34bc5ed8a9f20f22ea45c18a0b07f2376c15f8cb91a99351e6a38b83201e3c626a3d079153e351c5dd8cdf9752326c65a8a0b07f2336c6ed8d4f105a2e3c6328cde9a8f41e47e48e8318da32c42b28c6916432a7c5d48c9b196a282c1fc8cdb1bb6353c29d8c3120a229bc2e78e659e0e39946754f9d845a169c7ce4e839de63a0c5908be29d07326c65a85f31d0632c42b28c691416351c83c8f3f1d3e06045c18ceb165a3cc478383d119fa35945dd899719be3de40034e83941631346208de91d063bcc4a28f051ce63c245818f03167a403c78c8ba9159e17cc75d89e117ee3c447ca82be96072c0c59085f31d3d2c0e5058c4d188237a477989451ce63c147848acf0be63aec4f08bf7153e0fe430b8b0319e53a0e5c1900f1e312fde52c8a5717ed26ee5c9869519bd3f2664d8f211a5e403c78c8fc91ab23ecc4a28fef15ce2e0454f84df13422f845d48f8b057e2a5c5d989bb19363c846978f191f922e047418fb2937734ec61d8c2713c226ec60c8a0515ae2d1c4a28d5915ce3cf409d8b5b149a33a46528f8b001a25d445d80430ae20afc57e8ceb1a2e31745dd8e5698333ecc5e59009170629346ac8ae71a9a2d6c652800d12ea010c2b88c9915fa308451e8c191bd6337475849bb9d622802569cd5917c234ec5258ad2958b2b842b24cd1961e3342530ca2f1fde298260fc56519623132668c3f119a13b2e3bc8a9f0f262ea47658d051a9e139c20d90529e63326c65a8779153e1e4c5d48b930d2a337c76584e72036353a5d4cc9b07b632d2599c6c10e6e353a6bccc9b1726046466f8cb499830f6c54f8bd31bb615c448090531c51317e07e8f6b18be33025a5cb0f169635e2728cc9b1ca12bde64d86e11969282e64d9017029202045058d2e9be30d247314e51848232d2681c149010238a2593cc9b02d632d2764ca651ee9290e4a2848f15c215946588c4d10aa084c54e8a43091e2e946318395193625141098ae10aca32c462688551d9234bc80b8cb5128a2a044d08e01164e398c5e18d03066e2fa48088e50948733c44d08f67928a310442a89891c022c7c5848f671cf63c8a522ca4514860ee270bcc9b196a30c4820c6e1208127fe54f812b19422f4a7f8c5f318a5370664d8cb514de148c6a74ea384823a8a764cf29154a368469d4aad955a265c76449c993922b5a74bce971b8128be5178ad6987330e47f84f4f95723d3a4e2cab9138929c674b8a7093873a5c4e14e459c8a27fa4eac9d51c2e2f340118cdb19e13f7e61c8fde9af735ec56b4a1b9c8a286a68acc391a2941ee61c907a97cb2f945004be397c62b5a4c6cab9131932366468ad69f6b3ed456b4aaf955e2b5a732ce651be13ff67328ffc9de73bcc56b4e639cc62b5a6e7cdcf15ad3cfe79f8ad6a01f403c56b5003955a400a83bcaf720ed3a7e74f8ad69cf73a5c61c8e7a9a27344c56b4fc39f862b5a709ce651c253a5674a8b329eab30e47aa4d25987234926d0cda115ad412e74a904a9f833a547e04fed9fda2b5a7f7cfef15ad3d8661c8f609f4730e47d14fb19d2e3ec281ad03515ad3fae74a8fea9fcf3f9c56b4f979f2e2b5a700ce0115ad41c679e8ad69dc33b8456b4f419e822b5a5c6cb8d1401299674b8a6499fb2d1c67e4cb3996628025d2cc5d1409340674a8d009d6b385c56b4f47940a3d1c56b4c279872309a668ce6519a1287655c8a1c9a8f2ab47644ec5955a3b12760ce971d813afe74b8ebe9d7b3a5c75e4ebb955a3aea6dbce951b6d36d67228db49d6f3a5c75b4e319c62125a677ccef1a8d34c66778d309a2339146884cbb9cca32ea6c2cab91b09360e74a8d829b033a546c04d7f957235fa6becab91af935e67328d789433399450c4d779c8a35da6bace451ae935ce5a38d729adb2ae46b64d67968e359a6b2cb471ac9357661c8d5c960339946348ae119d62c04587832f15fe)))) (q (q (ReplayFast.packedGroup 6 0x3ecc35b89d718c60e547688f071ac63fb45708c9b1e4234bc5748dc919e225ec78a8eb51e922bfa786cf0d1f6529a64eb8c63072a3c847848acf1da23c1c6b18fed15c23ecc4a28d5917c234ec61d8a69187233c45748dc7178622146e28cae9b8f356c61b82bf1932318c1ca8a9f1b8e405477a8cae9b931d0c6e44ed19e42275c63183951e123ecc4a28ed1169a2e246e28cae969b3b444eb8c63072a326c7908d2f1e122b047d98945159e0d247318f3f16922d346758caf15fe26ec5518e929da3275c63183951e422f0c64d8d2f15822d6c5268727197e316c7684d7986922f0c1ed8e63169232ba7f6c9d718c60e5483c8c9b1e4234bc5ed8a9f1f6625147d48fed17522e246bc867f186229fa7f6cceb161e3fb26b1c9d71ab22f846b18d3b1f66318c1ca8c9b196a0abc7908f09128a35641a48da115ce04ec6f88caf0b26181c6cd83f718ae364a6f8cdf11f6635644a283491b422b9c09d82af1e42318c1ca8f09193632146ca8c65190a3ecc09d82af1e423c244a287691aaa32bc2c98cf920b62be26cacf07025636544c88cae9be320b47d98d59128a0d246d08ae71e42318c1ca8c9b1a5e2d246f88bc3193e0fe46494c9f98c60e5464d8fb3128a3c847838a071ffa3bd464f4d958b26181c6ca4d55969237c45e189131b293ad64fc8b4d0c0a3ad271dcc9b140e01fc7ba88811e9d358e7d9894513ae318c1ca8c9b196a0d246ac8d6315ce26845574e6598c60e545dd84650a8239926b1cfb31ac6069c62d904093233bd45038ffd193f2bfc64f8cea9b272d6c5c486071b2537165a48df093af275c6e28d5913222b9c71d8d5913ae37144c88ae717c23ecc4a28d551a760d246d04e3b9c762e924c8cf211e120e545d18d5917c23ecc4c88d3b1a4e2e947d98d5b1eb21a02623c27b0256311a693cfb3175a349c56b4dc593ae35646e28a9d1f6625144c689d71f66123c6e2883f128a2c246348d5917c23fd44eb8fb3091e371441f8b9b15a633d43d38ace99eb292c67a8b691fd13fd669d8d131fea368461d8cf1175625bc7f38fc1177630fc2c3851116f232524c6cfef17492a765738fb30b0e3a2a71dcfb31fde25126aac7431aa92f4656f8dda9b8b37144eb8fb3128a35645e88e3b0e8635545738fef17492f464eb8fb30b0e29545e8894518d235645f08d3b10ee29a46788a9d1f66356c61b898d179a0afc54f9015159d26367d98a5516b621dc5e8872d128a268468a8fb31ab632643cd833710aa2e143968587128a271c4e589cd131a36147008bbb16322c7c6d28a3f0c4230fc6988bc9159e09041fc8e4e953b2b9c54e8fef16823f9c5d58ba5195e2eec2478b87100a04ac64a4a698e5a278c7a08a691eea272c1878ebc9e1b084c5268b8516b63c3451e8a3b1e1d35562c38a4b1aaa2da410985871fd2320a6e2c9d718d237146788d5917c229545f58c87174a34ec5e88fb3128a161c6b78f07072a3ecc4a286811f2e26645c64d6f9ade34e45738c3f1612140c7e04f5996b62e145268b8b16c23ecc4a28f59208640747728e25171a2eec5de8b2d161e4182709ce1314263242643cbeb1e0e0e547d989451ab22f8469d8a2f171a3fbc5738c8718492fae7d989451ab238ec5738beb0b0e29241098b8b1fd2320a5f5cfef17493fa65b0897b13823fa26e2c9d71ab22f847d98dc517762fac5dd8f6d1a1e3d8a5f5cd3b1c763db26e2cdc5203a3eca6e2cd5917c23ecc4a28ae71b8a3fbc69d8ba5149611e42888bea9a1f108461d4f6397763ecc4a28f07072a3d8c5c6801119a235645f08c3b1c7634ec4f18a2f174a3dd430384371a1d3db66ac8ae716723ecc4a28b091a023db24ebca5513ad3d8e41881191ec5275e4eb8fb317a235645f090771a7636046928ba50276299463485651eba3d846ac8be120ee34ec6c08bd118d229c44eb8fb317a235645f090771a7625146c08d25174a04ec4ce860716ce2b8c61c8c271e0e2b3c0788395153e31846594ae393ae2f446ac8be120ee34ec7d98d811a4a2e943038b89027629945ad8c690aca2b8c61184211d2e3d546168621060e264a538ccaf1d3e29c467882b115d13d767ae8ae31846108474b8f55185a2dec31083071ba241527aecfb3128a35645f08d3b133a30e46138f3317663d727b0c9d71f662f446ac8be120ee34ec4a28d811a4a2e9409d8f6114ca2d6c634856515a22b8c61184211d2e3d546168b7b0c420c1c6e88a871ab22f8483b8d3b1b022f446348bcb1d762a847994a87a0aa32bc30389939b4a1e6c1808c79132627bc6cd8cb3055e0e5464d8a86a0ab275c7d98bd11ab22f8483b8d3b1b0234945d2813b16b63c847848f33072a2a84659860713264152532cd5917c241dc69d8d8117a229944eb8d5917c22f4483b8d3b1b022f0c7d989451ec22b445718c690aca308c74b8c2d16f604ec1b18dd115423ccc75d8cae94cb34945d24ad19f6625146ac8be11a7626744fc8ad09b03278c4f08d809d773a7c6ac8be11a763aec538c42114e229940118f74954335645f090771a762f4461c872d15c6308c4f18d0f139629a275dccf11d762ba25b1cb63154229aa6eccc9b1a5d2e7e5d48fa91b3941de7d989d720ee1d0c5cf8b9b1ab2376439388bb008615c46b18679189631bc00a8e6d034e316c7248bb512f60ecc6558e471d5638a45fe825d1bc2) (q (ReplayFast.packedGroup 6 0x1cb47dc4e7393c241ea6bcce8315c22bdc64d8dd91f523c647ec8f071e1235e471d8a271f7234ec6a08cb49af33a0c570812b188237a457b8c691bb2326c7d48f191fb23c1c5038aff1e123dd46608ab515662a8c5e68d791ce637f45fb82e5182a33ac23187ff1afa1c946a58ad4982b09ec60a883117ea36626bcce8315c22bdc6348c9b1bb23ea478c8fd91e0e281c57f8ab515663c244a28ffd19d635e440b8c151c5634ec6a08cb49af304ac6188d7899832a8c7d48f191fb23c1c5058bcd176614846608f211e0e148478c8e83057e30dc282896f1ed63c644b78505057e30dc6188f0710ee2ecc7418d11189a32c47b8856516762b845608af71a762d2477082b118a628a47c28e2d15ea14747604d119e4225bc2828c371d0634446208de91e0e21dc5d98ac11dbe3c1c4a28ffd184a33aa688cc69174a159457b8cb116923b841588c6d1cba407a7b5cad518d22e942b28af719622d2477082b118da397480f4cc199823dac6228f211d06305c5e18e5115ee2b842b28cf11d3e32c47d88c6d098e277c6888a211f75330664d8e8315aa2e9457b8d1f19693b7e7398bf695832fe45258f3a9fb33f645608dd89d073a0c1e88f071dbe3f646604edf9dbe2ea46a34edf9dbe32c42b28c691d06071456a8bb31936356454f8c310aa614ec61d8edf196215946348e83038a2b541e88f071936406c6fd88251f061a5483c4d599bba02d465a4c3b9d060f447838413193630ec76f8cb10aca31a46758d59153e351c5e58a6f1426280c57c8b010a7620b46678c65177a32d45a88f3f17c633e42188c5320e22f82580cedf196215946348ceb1ab2326c6a38ba919822a7c74181c515aa376c05a8cb494df3b7c658856518d233ac6ac8a6f1e122c047ba4a6f9dbe32c42b28c6919d6356476f8cb10aca31a46758fb51d06071456a83d11e0e326c54f8cc11a8e2bfc5d48a6f1862377c65a4d599d06104c4f489e51ab228644d08b0f1af53a0e76f8c3b1d063dc4658856518d232b47848bad170e3dd456b8a1d195a351c5c38aff171e2b5c7848f75175a326c5d48cc1153e3b7c61d8e831ee232c42b28c6918c639bc27385cf1dd139be73785cf20a63b6c29d8e6b193a32d40c08ddf1b562b545dd88630e4a31ac6c28209051204fc7918ff11acd2876675889d0a16118c64b8a19143a35f44e289a7042e288c0688eb71d42276c4ec84e51c62266c4db4b87975a2e1c76f8cb10aca31a45d68fb519d632b45088af91936351c5d48cc1153e1a5465a890120b630cc6ed4b879d6a3c1a5d6ccad1bb23b7c61d8e831ee23c5456b8a1117592c065088bad95f2376476f8c3b1d063dc478a8f071a8e2ea46608a9f1e1232c42b28bad159e24046ed82bf105a319482d8bbb16012b5e7838cad15fe27bc6a38b8f1d01351e8078f18998337647d4900f1e3132b66ac89a109be27e46564d599dbe30ec7418f711e0a35646294c3ba0f2326c65a8b33187641e464d8cb5110a30dc70c4c3b857e30ec66086809877221470c4edf9e42311476f8c4d188237a44a28e73135e379c7828dd91876351c4fc818115ae30ec5c38a9f1f492b5e63685f317c6356456b8f3f165a308c65b87bf19d630b45198b7d1b4d2b5e7bd8ad69b4f3ea44eb4feb988237a44a28e73135e3fac6f34a3397763b7c6268c411bd2251473989af1bce30ec34a81191e0e3c0c7f5cedd01b63faa76fcf21153e30ec7798c6d1fde3b7c7d2ce51193632d45998fa49877403c78c4dfd988240c24d7c9af1db92c0634a8b01128a407a5f0ccbb16163c0a5e8c681186e300c82982bf17a135662f989be945f2c3c0d18b5119753ece8388cea94d331a42b28cb1189a31024ebcba91936362433f84e71862330465a4f4991023dd2622cc451e433c847a489d714d22e047d98a2f1ab22f846fe8d3b16b630ec3968a331b4e2eec43b8d15139a35fa790cfb31bfa28bc6ac8be114d2275c5c08d3b18763d245ad8f211f1e30845dd892110ee35fc2e5828308322f9464d8f091a163dd42578a0718d632cc8068c509aff29a44eb8a2f1ab22f846fe8d3b149a2d6c61d872d1b0a35fc5e68bbd19493d2653489d717023ecc4a28a2f1e42054c1808bfb1a9a3acc8048f4913322be41ca8ffd171937f64eb8dfd14d128be4eb8a69145e069c5cf8bfb19e528be5178a8b1f6528be53489d717023ecc4a28f21145e0e5464d8d2f1e123f2478390251a4633640068975174a2bf468b8bbb03ce33ac7c58cd11efd3e2e5348fc919363c8469789d719b22e948128d23001a2e044ba8afd1a2e079c6758f8b057e19cc65a8f3f17863d4a517cc6313ae35645f08d3b14d23ecc4a28a2f14d2275c5c08ed119aa0c046818bfb1e1a353266aca691f66275c09d8945170233547a34a2f974a28bc7678b8c99a300446684ed194d23ecc4eb813b170225140a98cd51e8d384e5dd8e129a0729a44eb8b8106022fec6a68ed11a05358e6758ba493af35644eb8ae69517292c30b8a8a973f25ec53489351a063b465408f369e1b24d45344e3b81b638ea4ebcfb3128a2c244d083491c0133667d9813b14d240943b48d2319b23e3a534cd591f6625145348ae7161226844eb8e009af3326c65a8d791a3d275e7d98349128929a65348fb30d6e25144eb8c63072a3c847848c9b1a5e3c347688dcf173e32ba768ca691496) (ReplayFast.packedGroup 6 0x3532650cb83141632846c480071972282c6a64d63988a358c57c8c171d06326c7658ae119e22e0c65a8a9f17521de47cd8f6f1a9d3b2e6508d63193632d45058a9f1d95358e79089ad1d062eec162879508ca358c73c8ac5174a2b84631856518d632c46268c6d188237a47818e8320e2358a781cf031bce2cf458586711b6d2be657c8fbb058a37027ddcfbb13be274475f89af15f23a0c4df89f913e627d46e08bbb1ac628bc83880791e063b7458589ec9b832be464d8ba9153e282c65a8ecb9d9637045468c311bb5358e34a84651ac53eee7908af9135a3a0c7dd8c6c9d7f2be47418c4d1f7732c42b28ae108ca2a4257ccc9b175226b47418f0715f231346298cb113be2cdc2b28fbb18d22b845d3812b1d7e32d41fc8d1f057e394c57a8a911cca400c7bc4e539ca639545be8651149e351472c4ebf928a3a0c57c8c4d196215945708c691cca2a4257ccf0719362ea45058e8315f2251475f8f150d0e37645978aa519ee350c35b8d9c9a8720b47948c6516121d0c6a1856b1b06412c5d28bbb18c63414635844119692a967838ebf1e2a376455286871a76278c83d4ebf95f23c1c5d48a0b1d7e3c1c4d88acd1e12284c75a8f749d7f2cbc75f8493027e289c8028eea9d7f3c8464d8ba9135a3a0c75f8fb113c615945708a271a8232d2597cf2119362ea450589ad1d062cdc5978c6d15ea32c42b28ae1060e27fc65a882d07f20abc3a38e749a83350469d4af99e0e26d46ec8f091e2a3ee45668a131d6a3dd2509cdd91e2a282c50984371e9e2be47608bbb171e2cac4eb49ad941626b46278c4517d2305c7418b2715c233c42b28e51141626b465f82bf186e32c47c28c2d165e313464d89ef17e632d44fa887917c23dcc6178b6f14863a044da8dfd15fe008c7dc87f517cd2fce7418b271ca2282c4d68cbf0a762fcc15f8e53186e2e9464d89f916923cfc6e28cb51dc233ac4a288791ee60fe45d584ff16da2dbc5228db314a63882627cc4f1e312c9e4d68b27141632fc6088b57164e326c617887919692d5e312848f141624947858b56934b20fc1c484ff134926b67288a0b135a30dc15f8fad188a3c1c5f48c171d062b846788b4f1746124c6228e8315c215946588c4d17d2305c6788ba51e0e26b461b82bf1766326433f8a0b1746278c58b8fdf1d7a3afc78c89cb16562ce46c48f23177604645618d6c969f26b461b82bf14163c1c64d842f1e2a2a7c5a78f190ae22f425d1cba3135a30dc15f8a0b19ed2e8e2b28cb1189a2fa478389ad0d02282c5d18d3b154a37647848eb517ba3dd41d98aa320a22eda4d6cc451e0e2fa45d18c171d063e144d68b9b131e3024570856519e232c46168c4d1ce62cbc4da8dd91f723c545f349ad9d06326c4d68c4d196215945708e5d1c9a40445058f0b16ad40466178879196926b66228f851e0e2fa460b8e83135a3c1c72e9011136a37647848d7d1e3238645ed49ad95c215946788c2d165e26b44a28587134230bc1a48f66935b31046f489ad17ee26d44f184931e823b247844be783863b02604cc9b0c4a30bc43c8cb49767282c5d98c0896af23bc29d8fad16ad2fa664d8cb51ca22fa26c4cc9b196a34146c48523171e353a808ce4d1cba37f25f4ca0b17d22dfc6a790111ee52f865c28f72945f2d445178be09b4715045dd8e6519d63c0c5a88da312ee2c2c65d4f1b97061d1c78d8be71b15368e5d48a0b177a27943b38aff15462e3c6d14a91993632d46508a0b153e04ac7cd8d4f171e2a44095867f09ce30c463c8a851bba2a3c6c84a919a0a2a445468ddd0a7620b45428fc695372a6c1898c99186e300c15f8ddb14562b7c5ca85711dad2b164c38c63072a3a0c5628988930f26246348564931326b46588c4c935b26b44c48edc9cf339e42b28ccd18c60e547418ae09cf326bc6588c4c999b39e466649af930e26ba505cbcd14163f645038b331e323bd46228f071d3a2bdc4f289e9193632d45a58b4919623dc42b28b3b18d233ac3ff8a1913ea36d25a5cc4d1e0a26d45528b4b19d6308c58b8d411a752d2e3ff8b4a9d3b27944f48e83174a2b8467585650ffe2d2c6588c4d1e093bd67418ef5196215945708c691fb23c1c5e68a0b1ee22c5c50389eb13ca26c464d8a9f025609ec65a8e312082407c15f4e31928a268457b89f90692373c7188e9d18be328a77aca0713623f647838c4d1e0a26d477a8dcf19a5281e6ec8c9b1f523c647ec8f07140e2bfc7848f7519822ad45598a0b179a3a7c6268cb11ee2159459d8c69143e33ac7418c4d1962159470b8ae09d3f3a7c7288ba31bb2326c7d48f191fb23c1c5038aff1e123dd455a8a0b179a3a0c5db8c6915c235e477a8c1519363c1c5038f751f7238ec7a78dfd0ffe311a6bece3b1f71287e23187ff1c8a287c6be4c4799d624947268b85188d2ede6228f19182e15946788cb116762c5c7398ec1086e2edc7dc4e738512334c7dc4e9f9e42311464d8dd91f523c647ec8f07140e2bfc55a8a0b179a305c74f8c9b1bb23ea478c8fd91e0e281c57f8ab515663c247ba8a0b179a3a0c6348ae11ce631346298f71167e277c7dd8a211c8a385c6754e739e4237647d48f191fb23c1c5058bcd1af23bd458b8f7118da30547394e9f8aca33c474f8cb1162e3ec46268289027e289c7918fb91a761d0c7c44e1784f62d7c70b8e7e982b))) (q (q (ReplayFast.packedGroup 6 0x36146b689cf0c0a3b0459d8f1696873f0c6368d5b128a1a044d08b8b16862d8466189d3191930de61b82bf202a2a6c6fc4ed5949a2a7c76a8511025630bc54a8c3713de37e27e1cc45128a31a42b28b75196231346368fc3188a25146348565196231348388af91a263fbc5848d3b174a289c3fa8fc1185a34e44cc86809f8738ac7918fc31a752d0e5a18c4594ae296462290011f7a2e045ad8f0b12f62d4c006879b0b2a39c452a8f2b1d662e0c6a68bcd149a30944c38ecd15f20b941d985710e4e3ed46ff8b1d1e762f745ea8b3f145a287c79b498794ae29646228b53001a40047de8b811a9a2f345c18eb316b639c452a8a4d184a3b3457c83b30e4e3ed46ff8b1d17ba2f5459f8f37143e29a443b8de9130d3ef67de8a691bd13ef66228b532002309457c8fbd20d633346fe8c690aca2c2c52a8b3d170631148008b53196230b46268e9506523ee406d8db7202e0a4c5538ed8970731145a9800d20022e0c8048d4ca0d731145a99071184a2be2622cc4514aa25148358ef3174940265e59008a0d725148358c83161e2f2c8048b5e961f2c3c4a28dcf20e22be413d8c690aca2dd46578cb1189a2abc82086e11c563c8c4168c39134a3cca5afd06b0b262e0c4a2907115f222ec5af827b0a822e4c6d6506b928a41ac0958a9f18e62e0c17b83630a823d7a639cdcf18e541ae8388af8961f04ec8218af9161e004483590091ffa405a835cb8116b629346a6906b0ce625d47728afd177a384c78f4c83928a320c5fd897b2012405c4cc8bf697f72e2c5268c8317f625ec0d38b6b13812fee641897b034e2fec6a68a7316de2fc47144a5594aa2a048008b7f1e161a047518a5714b239c46f9901f16c62a644f78df8a00326548004b6b97f62dac6a64a55988a29544a28c690aca33fc7179033174a3fbc5738c7b128a26848198ba509be4134634856516ea38bc7f78e2b1a76380458f8b1914c22be4805900f202608dc5bf872d1aba272c22a89cd138e32cc7b485d3206a35cc55c8b549ae735cc6c28fa7153e0c0c7ce843f1a6230b27b4cb7f20123da46088ea2a027405c4cc9012a01f403c6394c7b98f632c46265033971629345b090330d0230dc4e082bf208227bc7134c73954e2b2c6394cff98d215946588c6c96c72e2c5268b6319fe2a4c6fc4f9995962ef445d8af908560cbc7cc4a9596c22a6454a8d3d057e30dc7528e5a9dab144443c8ed520812ca6011816916512c561098b15180e308c6055017926a405c79b4b2996523122611ce2712f53a8e43c8ea297ef3ff457c4c638d821cdc7144aaf93420d245574feb9fde23247f54a6998c629a24c3c98717ed29466318a50932b318c4ca4c4598c6308c6224e839d06411c5004af995f22e32690c9871a4131a66318c6898db31b47904cb395f232ca5d2cc631749333666689871bcd30b66168c449503318c7908c690aca32c46364f379e6e3ccc5408a5a954f2a9c5558b1c9bfb318c63485651bfa32c46264e9198922aac7488bd8930f318c4c34ccd999a318e6318af9872a3a0e7418af91e3236d457085651962313478489ad1b8a3c124d6cc451e423c247418db515c215946588af91e3226b46368b3f182e2d2467889df1d893c2679089ad1d0636d45708565196231b457c82b11e312d265a48f211d0636d45708565196226b46368f09153e31346208de915f23c6459f8ac514163b144f08bf71496185c65c8bd31bc22a245674b4995f23c646e289449b6b36d479089ad169231b4658856518d2326c65a8bbb15ee04ac51b80b318b6410251bc945146e09ec7d94db5a03e0afc6da4cb9857e32e45fc853b14da35345b58dcd1bde3ab26dacc9b208232d25a4caf91e32326c65a9041057e373c4a2901e977727bc7908bbb15ee04ac57c8f19135a326c65a8b491b6a31b46298cb12082159415f8c691972318c7838f21135a36d46368cb10aca31a46318c5317762be478c903519d63c8457c8f19206a26b46da8c6d196215946348c9b196a410429d8c53141609ec4188aff178204ac54f8af91e3226c44f289eb1e0a26d47948b411c612bfe5cb8afe99d733ac2318ffd12ee325c7828a2f1e1224e47a48e451ee93c1e78384a10ed20e246358ceb12ee2bcc5178dd91e120fc45958f751efa180c7b881691ae92e5e5cb8fd09b6b2be478c8b4917762cfc1588dcf1b6a3cfc4f38c4515f23c645a482b11cc61cbc79f8b3f177636d450d8d771b9e27e457b8a9f182e12841c48ceb171a31a474d8c6b0aca376478486ed18923dd46168bd9004627545bb8c2293cf3c1c7a48f0913ce27a474d8bcf18c633ac55688310af63e046358671195237927becc9b14b62cac7be8af91e322d245058af514162ddc6a64af595ea1bb46bb8d7513ea28bc50b8aff1d022dbc6a64b2b9e422a7c57c8a0b1e3226b45958b3b167e31b47b88a97057e32e46a64f4995f23c644ab8f489c8b39143018c6a95f3311464d8cb515f232847b88c4d1d06305c6788ae11846358c7838a9107f2181c6d14ca19e4231144d68e831936282c5c18ca11cf22b145d28ae10aca32c46268c6d188237a454f8ba919b632d466f8d4f07f22eec5c78ddb16423c6c15f853b105a379c6168cb920a2319459887bf1d5e2ef42e78d8b174e33ac5e48cef16a225dc58c8cba994332845c18a0b153e04ac7f282bf1972) (ReplayFast.packedGroup 4 0x31a66348945151625ec4cc907115f131a67e1894518d215946588c4d134241c457c8ef320862e924d0cb37188a2684634856516ea2abc7918e2b1cf634ea4efcfc313be311259bcfc3166e31127e1cfc315023f0c6348565162a32c46364a81950231145c28dfd16723c2c29d901f183e1fd452b8c451d22312454f86171d8231145e68b2919ee06ec5654ec19d8210dc5ec825d1a7a0c4c1208df894af296452b8b8b16a6262c785897b170a37f460f8c250d0239c45248c690aca32c46268f371fd62e9423c8a9f1be930966228b3914920b543938c2515de3b4c57c86251622340439a8ba4970b3c2c3408b530f3616545c28d070f0e08e47964b1597161d0c524906716293f0e7e18a8114b2311463485651bd22bb45348a51196240c44f18c4d16723ee47d187f71cf537a652c8a57188a31a42b28b851e161a045768a69196237a46268eff1f72278c74b8c2d047230d45d282371f45307e6348c1f1f71294652b8a511a4215945ba8de89f873f0c6348565196231b42c388551daa3f0c6348565196231b46ad8c9917162d845268681138225145ad8a9f186e3ea47cc8ee49dab3b545d24c99971631147e18c6d1ab632643cd8b61149a1a044e085871d1621545c28c4d1e6e0f447418b4313c62a7c69d8a27051230dc5e68c631e9e)) (q (ReplayFast.packedGroup 1 0x267c6228b371cf5307e6348c1e95db29445764f0b9e1633da4e1cc45166e277c4e14fc39f86277c59b8ec49e173c2c29d4aed98d229645764f0b9e16) (ReplayFast.packedGroup 0 0xaed183e270c5e68fc317863c2a576cc1f15da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180052000000000000460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180052000000000000460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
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
  exact peel_all [8,34,46,58,66,77,101,102,106,157,160,162,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b78,b80,b81,b87,b88,b93,b102,b120,b121]) rfl
