import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55630449)) (leaf 132505178546321)) (.fork (leaf 47834058006599) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4309321)) (leaf 85218258313243)) (.fork (leaf 458543538941) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 68727732084829)) (leaf 131407277777123)) (.fork (leaf 35737416622125) (leaf 139104127590573))) (.fork (.fork (leaf 122) (leaf 136905641074869)) (.fork (leaf 123709622493385) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 445120127705)) (leaf 846815667870933741150711365654)) (.fork (leaf 99509896388629) (leaf 55990941))) (.fork (.fork (.fork (leaf 4407727) (leaf 841863304062557166928214392852)) (leaf 732911280207620468745741565960)) (.fork (leaf 4276533) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 69827109511223)) (leaf 4456927)) (.fork (leaf 4358441) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 53017886822) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 114912724066501)) (leaf 4522397)) (.fork (leaf 444985893593) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4358521) (leaf 106115288703129)) (leaf 1084509830362490931463398277174)) (.fork (leaf 55073325) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 106115557138605)) (leaf 445254361817)) (.fork (leaf 53823291506) (leaf 41743278143))) (.fork (.fork (leaf 112706183635021) (leaf 172)) (.fork (leaf 55401045) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 577)) (leaf 53332555767885)) (.fork (leaf 140204578660475) (leaf 55530236715013))) (.fork (.fork (leaf 106115288719541) (leaf 141304224751809)) (.fork (leaf 871577492225609516479488393248) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 70927023824991)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1228113899115946189564484649072) (leaf 66528440148023))) (.fork (.fork (leaf 56548065) (leaf 55777923)) (.fork (leaf 1183547452611514839355532492894) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 119311307448473)) (leaf 124808194449539)) (.fork (leaf 4227437) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4243787) (leaf 931005867666333557036501762104)) (leaf 140204444672231)) (.fork (leaf 101716972740661) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4505991)) (leaf 4456879)) (.fork (leaf 136905775308983) (leaf 58384657))) (.fork (.fork (leaf 4506083) (leaf 1109271653573446052925511303232)) (.fork (leaf 54532587) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4342041)) (leaf 4407783)) (.fork (leaf 990414902064898750246514917392) (leaf 39192829977))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 41877512257)) (.fork (leaf 1163737994057491022556762914902) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 47380054034)) (leaf 131407143362735)) (.fork (leaf 70927023825015) (leaf 132506789404873))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 66528440295513)) (.fork (leaf 135804250415255) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 469148033815)) (leaf 4260193)) (.fork (leaf 4276505) (leaf 478410187567))) (.fork (.fork (.fork (leaf 55450203) (leaf 112705378295877)) (leaf 1129071441495734758279361364040)) (.fork (leaf 140204713140347) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4211031)) (leaf 140204578889919)) (.fork (leaf 136904298930329) (leaf 26941055115281))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 5021748)) (.fork (leaf 66526426767385) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 46734412161093)) (leaf 4588001)) (.fork (leaf 53332689936415) (leaf 70925010083873))) (.fork (.fork (leaf 59930162520133) (leaf 96218610196615)) (.fork (leaf 52883652708) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4292941)) (leaf 599)) (.fork (leaf 931005867408065628105368862776) (leaf 59930430972003))) (.fork (.fork (leaf 4276601) (leaf 4473289)) (.fork (leaf 99509627953173) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1138976170440675999679115264076)) (leaf 98)) (.fork (leaf 92918464454791) (leaf 42414448713))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4260113)) (leaf 136901614280857)) (.fork (leaf 53959077) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 117110136348821)) (leaf 110512261111943)) (.fork (leaf 45636067449) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571585) (leaf 1168690358751333830316596461656)) (.fork (leaf 86322065793051) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 53332287348821)) (leaf 693292364427837485998026178568)) (.fork (leaf 464852542219) (leaf 35738221977645))) (.fork (.fork (leaf 4456857) (leaf 4268551)) (.fork (leaf 121506572230797) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 18144022454287)) (leaf 861672762837928402911926845468)) (.fork (leaf 58384693) (leaf 4260121))) (.fork (.fork (leaf 42682916941) (leaf 1010224360840251973481186525208)) (.fork (leaf 99517413531813) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 625)) (leaf 66526426865737)) (.fork (leaf 4334095) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4325757) (leaf 4243805)) (leaf 4456945)) (.fork (leaf 4424105) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53331750412305)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 4334095))) (.fork (.fork (leaf 70926889525313) (leaf 125907840344261)) (.fork (leaf 767577834835439090877182820374) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4407755)) (leaf 45631544647683)) (.fork (leaf 117111747322053) (leaf 139105066262651))) (.fork (.fork (leaf 139104664330421) (leaf 5218911)) (.fork (leaf 473846227747) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 633)) (leaf 4596271)) (.fork (leaf 76425118900227) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 68725987057741)) (.fork (leaf 827006209981051255601953816590) (leaf 57730333745221))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 123709085556937)) (leaf 40669405231)) (.fork (leaf 673482905652448238364382035976) (leaf 4276553))) (.fork (.fork (.fork (leaf 4563499) (leaf 1262776220732490710621275799678)) (leaf 139105067180253)) (.fork (leaf 56908557) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 128107668906183)) (leaf 4473241)) (.fork (leaf 4211071) (leaf 4440549))) (.fork (.fork (leaf 40132468775) (leaf 55024167)) (.fork (leaf 940910596906454227163330347068) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 649)) (leaf 114912455172233)) (.fork (leaf 1049843277800734667185862017064) (leaf 70926084186217))) (.fork (.fork (leaf 70927023808577) (leaf 35736342700049)) (.fork (leaf 136905372803273) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 137997098901595)) (leaf 42336097181701)) (.fork (leaf 110511187435657) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 123709622493337) (leaf 693292364427729395758477246472)) (.fork (leaf 136905372803303) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4424089)) (leaf 70926621139049)) (.fork (leaf 55528894341157) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 55531042086981)) (leaf 125909315919971)) (.fork (leaf 55530505150469) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 643)) (leaf 55958169)) (.fork (leaf 464449839883) (leaf 56335047))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 53002939)) (.fork (leaf 812149115899509316028228730888) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1049843277800703140339202981928)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 470624609051))) (.fork (.fork (leaf 450892194535) (leaf 44535120453701)) (.fork (leaf 123710025162959) (leaf 4260151)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 119311441666201)) (leaf 4424093)) (.fork (leaf 96218744217647) (leaf 4211027))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4358465)) (.fork (leaf 464718308107) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140202833862863)) (leaf 1247920940039705215139034103928)) (.fork (leaf 42334217707533) (leaf 4440517))) (.fork (.fork (.fork (leaf 4506097) (leaf 87421711769627)) (leaf 119309428007063)) (.fork (leaf 655) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 125908377215173)) (leaf 629)) (.fork (leaf 56187573) (leaf 4342033))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 38655893521)) (.fork (leaf 4391241) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 127005338443943)) (leaf 61026049810447)) (.fork (leaf 1134023806189555049689116655690) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4473257)) (leaf 4301323)) (.fork (leaf 4342047) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 99509896421429)) (leaf 53942691)) (.fork (leaf 4309329) (leaf 141304358985967))) (.fork (.fork (leaf 135805190037703) (leaf 4456919)) (.fork (leaf 53331750395977) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 454113813233)) (leaf 4309253)) (.fork (leaf 100617059377319) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4489723) (leaf 657)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 46173003905)) (leaf 931005867666333555936184696888)) (.fork (leaf 641) (leaf 84122371432583))) (.fork (.fork (leaf 57056031) (leaf 742796666782183246296282071052)) (.fork (leaf 4522421) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4563499)) (leaf 136904298930377)) (.fork (leaf 4522451) (leaf 4424081))) (.fork (.fork (leaf 4407775) (leaf 119311441764553)) (.fork (leaf 35738356211759) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 135805726941411)) (leaf 841863303177095435342177665044)) (.fork (leaf 4227417) (leaf 4440499))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4538849)) (leaf 98416693764227)) (.fork (leaf 1010214688548219814063071363096) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 7129)) (leaf 74225826193411)) (.fork (leaf 83022322917507) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 141304358904033)) (leaf 123709622509769)) (.fork (leaf 4235779) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 134702591025205) (leaf 127008828055651)) (.fork (leaf 831958574674898568059919368208) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 457335431929)) (leaf 639)) (.fork (leaf 4243795) (leaf 91818415939715))) (.fork (.fork (leaf 476933612333) (leaf 110510650499207)) (.fork (leaf 4358505) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 54843921)) (leaf 30238650343447)) (.fork (leaf 95117218521101) (leaf 4473271))) (.fork (.fork (leaf 67626206978075) (leaf 4522493)) (.fork (leaf 127008023044231) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 141304224686305)) (leaf 443509318355)) (.fork (leaf 457201197817) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4489665)) (leaf 139104127393965)) (.fork (leaf 4555201) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 693292363247137775041065943048)) (leaf 85214231765019)) (.fork (leaf 4456905) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 35738356211743) (leaf 139103053717709)) (.fork (leaf 35737416605737) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 55040553)) (leaf 114912724066449)) (.fork (leaf 53330676293663) (leaf 64328208916533))) (.fork (.fork (leaf 55530505183301) (leaf 96218744414255)) (.fork (leaf 635) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 141303419248833)) (leaf 91819355463811)) (.fork (leaf 100617059360903) (leaf 54893079))) (.fork (.fork (leaf 58384665) (leaf 46732801155093)) (.fork (leaf 4587977) (leaf 1143928535577249675704961974350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 67626072694811)) (leaf 4440531)) (.fork (leaf 851768033450251791294590943256) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 54499815)) (leaf 1143928535577245169356555534414)) (.fork (leaf 99517816021045) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 5021876)) (leaf 822024830477183337389646970892)) (.fork (leaf 443643552467) (leaf 4260217))) (.fork (.fork (leaf 49796268086) (leaf 114912858317003)) (.fork (leaf 4309265) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 96211495673871)) (leaf 62129454227497)) (.fork (leaf 64328477483107) (leaf 57826173))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4506085)) (.fork (leaf 48934106505241) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 140203907735783)) (leaf 4596271)) (.fork (leaf 4588027) (leaf 54628696190))) (.fork (.fork (leaf 140202833862871) (leaf 4342113)) (.fork (leaf 4301323) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 92919001325703)) (leaf 57730333810761)) (.fork (leaf 96214716899367) (leaf 4522487))) (.fork (.fork (.fork (leaf 51809779796) (leaf 138003542139035)) (leaf 4358451)) (.fork (leaf 130) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58039191)) (leaf 105015105904687)) (.fork (leaf 4588017) (leaf 57252663))) (.fork (.fork (leaf 136905372803241) (leaf 452771472107)) (.fork (leaf 4571527) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1109271653573455062323789299776)) (leaf 46843117578)) (.fork (leaf 99516339658901) (leaf 4456873))) (.fork (.fork (leaf 4440523) (leaf 4506063)) (.fork (leaf 61026049810471) (leaf 4292945)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 437468783299)) (leaf 4571537)) (.fork (leaf 4538777) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 54663675) (leaf 136903761928345)) (.fork (leaf 4407731) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4358445)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 56498907))) (.fork (.fork (.fork (leaf 4260137) (leaf 136904835899561)) (leaf 69827243728959)) (.fork (leaf 48856629288) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 812149115899509319876720754696)) (leaf 140200686117039)) (.fork (leaf 127007083520135) (leaf 4555189))) (.fork (.fork (leaf 138003407790235) (leaf 1247920940039705221737177612408)) (.fork (leaf 1119166712108040132263515553860) (leaf 57729796874311))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 139104664461493)) (leaf 1138976170883411369896697167948)) (.fork (leaf 44) (leaf 4456897))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 57269049)) (.fork (leaf 458812007165) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 58384705)) (leaf 55056939)) (.fork (leaf 121509793800269) (leaf 29140078338053))) (.fork (.fork (leaf 130307497500845) (leaf 4211015)) (.fork (leaf 4456887) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 673482905652448238364382052364)) (leaf 58006419)) (.fork (leaf 136905641205941) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4456849)) (leaf 4522465)) (.fork (leaf 4506001) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53762445)) (leaf 53332287299617)) (.fork (leaf 4243811) (leaf 54319569))) (.fork (.fork (leaf 4440533) (leaf 467805692693)) (.fork (leaf 139100905971885) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 72018481422339)) (leaf 4358525)) (.fork (leaf 66526426865689) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 55827081)) (.fork (leaf 1228113899115955198964373258352) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 51129505521691)) (leaf 53332287332425)) (.fork (leaf 70927023611969) (leaf 58384719))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 132505178579089)) (.fork (leaf 4391267) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 66524279136309)) (leaf 48934106603603)) (.fork (leaf 453979579121) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 132507057823917)) (leaf 132506789159081)) (.fork (leaf 136901614297269) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 48934106112023)) (leaf 454248047345)) (.fork (leaf 4407767) (leaf 463107498759))) (.fork (.fork (leaf 4571561) (leaf 4522419)) (.fork (leaf 1129071441495703231432567619656) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53331750395921)) (leaf 4440573)) (.fork (leaf 4530727) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4555257)) (leaf 132505178595473)) (.fork (leaf 138003407855771) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 57629541)) (leaf 111610833232003)) (.fork (leaf 123709085556881) (leaf 125906229502117))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 26941189365777)) (.fork (leaf 4407759) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4555237)) (leaf 57088803)) (.fork (leaf 44535388905489) (leaf 133))) (.fork (.fork (.fork (leaf 58384681) (leaf 871577492225609516479219892256)) (leaf 31339772813337)) (.fork (leaf 141303419248849) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4366867)) (leaf 114912858317001)) (.fork (leaf 4473319) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4325717)) (.fork (leaf 24740152582149) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 141303956119769)) (leaf 99509896388659)) (.fork (leaf 95115071037453) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 43756789853) (leaf 35737416605713)) (.fork (leaf 665) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4473285)) (leaf 250)) (.fork (leaf 4506031) (leaf 139104933028021))) (.fork (.fork (leaf 4374801) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 14844950634499)) (leaf 134705812644067)) (.fork (leaf 812149115309177476872504115208) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 127005338427527)) (leaf 473980461859)) (.fork (leaf 4522457) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53332287234073)) (leaf 141304224555201)) (.fork (leaf 58022805) (leaf 4243757))) (.fork (.fork (leaf 4538769) (leaf 57731139264581)) (.fork (leaf 114912858284177) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 136904835915945)) (leaf 1084509830362490931464203714614)) (.fork (leaf 137997233119323) (leaf 134702322065461))) (.fork (.fork (leaf 100616656707719) (leaf 767577834835439091427274276886)) (.fork (leaf 85214231748619) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4374849)) (leaf 56892171)) (.fork (leaf 52212482138) (leaf 55810695))) (.fork (.fork (leaf 4424177) (leaf 475322802985)) (.fork (leaf 4227353) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 851768033450251791294591041560)) (leaf 45501833335)) (.fork (leaf 132506789404841) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 42145980485) (leaf 56924943)) (leaf 44535523156043)) (.fork (leaf 4243835) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4555261)) (leaf 135804116164759)) (.fork (leaf 4432411) (leaf 4587991))) (.fork (.fork (leaf 44964896879) (leaf 65424633258007)) (.fork (leaf 141304358772929) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 990414902064898750246649167888)) (leaf 4276521)) (.fork (leaf 139103322218653) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 48453926946) (leaf 476799378221)) (.fork (leaf 455456154355) (leaf 130307497500869)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1228113899115955198962762645616)) (leaf 123709890928845)) (.fork (leaf 4473335) (leaf 47782756376))) (.fork (.fork (leaf 136905775554777) (leaf 56711925)) (.fork (leaf 52229017165851) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4489713)) (leaf 95111849811981)) (.fork (leaf 469013799703) (leaf 4325687))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1105924)) (leaf 671)) (.fork (leaf 4211023) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440501)) (leaf 53330676293649)) (.fork (leaf 69823216672815) (leaf 132506252353743))) (.fork (.fork (leaf 4391269) (leaf 52228882915351)) (.fork (leaf 56531679) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 140204578889967)) (leaf 127008023060679)) (.fork (leaf 99515801968661) (leaf 112711552966797))) (.fork (.fork (leaf 56367819) (leaf 1119161876109595754168954421316)) (.fork (leaf 105015105871919) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 4506057)) (leaf 99513654485013)) (.fork (leaf 130303739076653) (leaf 66527500509225))) (.fork (.fork (leaf 31339772813353) (leaf 460288582399)) (.fork (leaf 58186665) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 767577834835439091427274276902)) (leaf 70926620958785)) (.fork (leaf 141304358985951) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 585)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140204310323383)) (leaf 4399639)) (.fork (leaf 123709890896077) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 57729796874309) (leaf 117110136316053)) (.fork (leaf 139103053652125) (leaf 99517816152117))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 56875785)) (leaf 4407743)) (.fork (leaf 50601672770) (leaf 4522489))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 54335955)) (.fork (leaf 1059748007188411278803332268172) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 110512261243017)) (leaf 4555235)) (.fork (leaf 4260169) (leaf 17044242358287))) (.fork (.fork (leaf 4489697) (leaf 99513654485043)) (.fork (leaf 57645927) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4440571)) (leaf 139103322218701)) (.fork (leaf 106115691372719) (leaf 4571545))) (.fork (.fork (.fork (leaf 54696447) (leaf 70926889590881)) (leaf 4473301)) (.fork (leaf 4424129) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 68726792429613)) (leaf 461765157637)) (.fork (leaf 693292364427837485998026178580) (leaf 55417431))) (.fork (.fork (leaf 4325685) (leaf 4276563)) (.fork (leaf 4210967) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 30239724216359)) (leaf 439079592649)) (.fork (leaf 58384725) (leaf 466194883345))) (.fork (.fork (leaf 4374809) (leaf 121510062301261)) (.fork (leaf 101715094462601) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 836910939368709853920291733522)) (leaf 990414901474535384244131266576)) (.fork (leaf 437334549187) (leaf 4538761))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 57731139051561)) (.fork (leaf 457066963705) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 461630923525)) (leaf 136905775440087)) (.fork (leaf 4587981) (leaf 4407751))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4407779)) (leaf 792339655980340863884071403552)) (.fork (leaf 4473315) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 66524279119897)) (leaf 101717107974313)) (.fork (leaf 29138736029701) (leaf 5014111))) (.fork (.fork (leaf 96210421899303) (leaf 121510062301381)) (.fork (leaf 1010224360840251973481320841240) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 58384737)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4374789) (leaf 136904298930389))) (.fork (.fork (leaf 4424185) (leaf 136904835915977)) (.fork (leaf 68727329169461) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 89619258433539)) (leaf 4227333)) (.fork (leaf 140204578824383) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4243837) (leaf 4374825)) (.fork (leaf 46732801122309) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 438945358537)) (leaf 58384717)) (.fork (leaf 623) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 470893077275) (leaf 56515293)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4243781)) (leaf 4210999)) (.fork (leaf 4325729) (leaf 4456929))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 99513654550581)) (.fork (leaf 132507057627309) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 58219437)) (leaf 4587989)) (.fork (leaf 140203907735727) (leaf 44025258081))) (.fork (.fork (leaf 119310502109321) (leaf 4407803)) (.fork (leaf 130305886871749) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4465183)) (leaf 134705544077493)) (.fork (leaf 136905641238745) (leaf 96210421866511))) (.fork (.fork (leaf 55614063) (leaf 950815326183454877938036244544)) (.fork (leaf 135805189939383) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 42334217674757)) (leaf 105015105675311)) (.fork (leaf 58203051) (leaf 54483429))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 473711993635)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4497955) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 69823216607263)) (leaf 4407799)) (.fork (leaf 31339638497305) (leaf 53188935))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 18144022437911)) (.fork (leaf 615) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 34636696870927)) (leaf 4292939)) (.fork (leaf 70926889607261) (leaf 451160662759))) (.fork (.fork (leaf 53926305) (leaf 56351433)) (.fork (leaf 4555253) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 118207768879239)) (leaf 1153833264669796396540917596242)) (.fork (leaf 141303956250817) (leaf 99513654517813))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53746059)) (.fork (leaf 4506061) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4227369)) (leaf 53332690001951)) (.fork (leaf 461496689413) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4227393) (leaf 53332287348761)) (leaf 4440493)) (.fork (leaf 4210975) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 86322064891931)) (leaf 4358529)) (.fork (leaf 135804653084887) (leaf 51272843340))) (.fork (.fork (leaf 4342109) (leaf 990414902064898750246649135120)) (.fork (leaf 72019286728707) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4571575)) (leaf 35737953542169)) (.fork (leaf 1247920940039705221736103870584) (leaf 4587979))) (.fork (.fork (leaf 140204578889951) (leaf 435857973953)) (.fork (leaf 48933703852101) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 132506252353737)) (leaf 1109271653573455062324326301760)) (.fork (leaf 631) (leaf 43354087511))) (.fork (.fork (leaf 4325683) (leaf 4235779)) (.fork (leaf 54494462076) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 128107668906181)) (leaf 1143928535060736335292688089166)) (.fork (leaf 647) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 4276581)) (leaf 463241732871)) (.fork (leaf 4358501) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 118211393151111)) (leaf 136905372803301)) (.fork (leaf 4342091) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 44535523156041) (leaf 4473223)) (.fork (leaf 68726792233005) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1247920940039705221737177874552)) (leaf 58384685)) (.fork (leaf 4571549) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4325657)) (.fork (leaf 35737953558581) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 99517815234611)) (leaf 18144022437905)) (.fork (leaf 58399683) (leaf 132506252353681))) (.fork (.fork (leaf 130303739125805) (leaf 47245819920)) (.fork (leaf 132507192058031) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4374835)) (leaf 70926889607285)) (.fork (leaf 141304224751841) (leaf 4243789))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 732911281978543932467369508872)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 121510330736797)) (leaf 469282267927)) (.fork (leaf 44535523123217) (leaf 831958574674831012416107118608))) (.fork (.fork (leaf 55531042021381) (leaf 132507191861423)) (.fork (leaf 792339658304644129070137081888) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 70927023808609)) (leaf 44535523123271)) (.fork (leaf 127008828317795) (leaf 134702322573365))) (.fork (.fork (leaf 4587983) (leaf 55433817)) (.fork (leaf 4432411) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 464584073995)) (leaf 52231030431771)) (.fork (leaf 1158785629363652716749034520660) (leaf 4342087))) (.fork (.fork (leaf 53565813) (leaf 681)) (.fork (leaf 141304358985975) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 822053844696854088489839919116)) (leaf 56171187)) (.fork (leaf 4391295) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4588005) (leaf 109410601984131)) (leaf 136903762026697)) (.fork (leaf 4555177) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4268551)) (leaf 66526426882133)) (.fork (leaf 99509359501333) (leaf 141304224751857))) (.fork (.fork (leaf 136901614280873) (leaf 69825498701855)) (.fork (leaf 822053845287203943693542785036) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 64328745918563)) (leaf 4260161)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384765))) (.fork (.fork (leaf 140203773452463) (leaf 1242968575382764907674482425974)) (.fork (leaf 4538821) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 66528305913909)) (leaf 452368769771)) (.fork (leaf 132505178595533) (leaf 140203907735759))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 18144022454295)) (.fork (leaf 68725718556749) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4292989)) (leaf 35736342749201)) (.fork (leaf 113811198697607) (leaf 4227345))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 458677773053)) (leaf 455590388467)) (.fork (leaf 46734143692805) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 1010224360840251973481320742936)) (leaf 1188499817268446144018875940960)) (.fork (leaf 66527500738601) (leaf 69825364353055))) (.fork (.fork (leaf 109411004637315) (leaf 58384727)) (.fork (leaf 4309317) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 861672762837914890463374573596)) (leaf 4530727)) (.fork (leaf 4276565) (leaf 4243813))) (.fork (.fork (leaf 128108608430249) (leaf 1064700371882249584611865968782)) (.fork (leaf 101716973658265) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 1158785629363652716749034913876)) (leaf 4456953)) (.fork (leaf 68727597867061) (leaf 4538829))) (.fork (.fork (leaf 120407060602907) (leaf 4506087)) (.fork (leaf 645) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 140200686117047)) (leaf 4555181)) (.fork (leaf 57662313) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 57285435) (leaf 140204577906811)) (leaf 54680061)) (.fork (leaf 101716973494325) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4440525)) (leaf 653)) (.fork (leaf 4325697) (leaf 4456911))) (.fork (.fork (leaf 4587973) (leaf 66526963769417)) (.fork (leaf 5014110) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4342101)) (leaf 51944013910)) (.fork (leaf 141304358969569) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 58384741) (leaf 43488321625)) (.fork (leaf 4243763) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 42817151055) (leaf 1129071441495734758279226654792)) (leaf 70926889394241)) (.fork (leaf 132506789388457) (leaf 226))) (.fork (.fork (leaf 51407077454) (leaf 58384695)) (.fork (leaf 54876693) (leaf 118209782145159))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d861eb82a114b22d7e149836896bb2d543664b5b844e0a4c1b483eb0a561ff25acc43d0ae60f5a5abc1c7014a1e843f686b9120e233c269855d14f2108c18c83f90716159c21786410da603ec1354b55922a18c252cca5902a9296e52d809894e3201c5384b53812222925a8c5cf05112d3e3988432969b03943f74b4b8a1606ca5a4c36300612d1e4928646968b0c143d24b43897e058a5a0c8590afd2cfe11b86d6967b0f7c0554b3b9172178a59cc2a50e9d2cde22a80fe966b0dd40224b3391d21822598c2d70eed2cbe2428132965b20a42a84b2b840e1a82594c3a700f52c9e06a87d4964b13c40cc4b2392561942590c30f0f592c7e4308584963b131c5324b1b82d2299258cc85d14c92c5e2c08a64962b08f45324b138dc62992588c6230a952c3e31181fc961b188c34a4b0b8c460e72584ca65077a1682583ca65011a1682503ca0714c92c162848a64960706bc5324b0186be299257fc02d14c92bf64908a6495f7190c5324af98606299257bc7a314c92bd625d8a6495e705845324af184de2992577ca650e22299a576ca6501a6299a575ca65032a299a574ca65067e299a573ca65002a299a572ca650c9e299a571ca65061a299a570ca650f56299a56fca650d86168256eca650792168256dc88914c92b662d58a6495af09b45324ad58c46011a569c67514cd2b461bd8a66959f01245334acd91de299a565c60d14cd2b2616f8a66958f299c019825c958b299c324825c958722ec5334ac18bca299a55fc2a714cd2af63a88a669577115c5334ab98202299a55bc80314cd2ad62918a669567072c5334ab186ee299a557ca650ca6299a556ca650622299a555c7af14cd2aa653384cb14c92a9e533858714c92a96533824114c92a8e53386e714c92a8653283f114cd2a7e53380af14c92a7653388c514c92a6e53385eb14c92a6653382af14c92a5e533846314c92a5653388f714c92a4e533823904b92a4653386dd04b925f64be8a66951f299c1258a64951b0fec5334a8b8bea299a544c2bb14cd2a1e31181a6950b22e42f180c29507178425c85070d72085c3f6812d0f4220441ed807695031d241354a7d864e126252eca5d0a260a82531c4c5117a14944768a6294ff1ff42f984d314f214ac1f58a7f14ba286c53b82d307f20a8418c8513084608fc0838a7c94ff0a4c1b482a094fb123c0e04a798fc2286c53c4a7b943a1f8453cc831038129de52c8915136626c411381550c62297a53ac8610b0a0942539c5e7039e29c65388a731292242a539c9c9139611b446885b905b61a9a538c94b121529be149836907d529b652e83f9063229ac083823f0a260a82534c7e10aba20c438e8a6894d704fc21185bd091e29a61b88a19038129964468a6494cf16c4532c6bb077d298e4b089f311a129861eb89af0d99297e1eb8a3b0d9929764568a5b908e296648a82f694af18dc2714a5585f6138a529c4b109c529460ab84e2949f212c2714a4d8456138a525c6c509c529261e784e2948f14642714a45806e138a521c60109c529060fc84e2947f138c1308180947b138c3e681809477138c1988180947314d42d04a3783ba168251ac6810b4128ce1c385a09463015c2d04a2f92061682516c1c50dfd28ae02086fe9453239437f4a278eea1bfa512c4810dfd288e38586fe9443104c37f4a1f8cc61bfa50ec6ff0b2a102250dc6ff049e102250cc6ff0ec6102250bc4e3033a032250ac4e306860322509c4e300320322508c4e3125a0322507c6ff0e0e0cb2506c6ff08220cb2505c6ff019a0cb2504c6ff0f9e0cb2503c8a10b4128161b585a09407168401a825c94031684165825c93ff16840fb825c93fb1684037825c93f70cb404b86fe93f30d2406449f78192077c3e449f581920e243e449f3819201643e449f1819224143e449ef81921c3419649ed8192105419649eb8c9616824f4c3070b41279e3d385a093cb0cb426180c893c7036419649e18fb60cb24efc4f5065927760cf832c93b7006c19649d9925e0cb24ebc6550659275618a832c93a71ecc19649d1865a043c00049cf865a014c00049cd865a23ec00049cb865a185c00049c9865a0ba400049c78a3a06024e2c8e10301270e1688180938322040c049bf84ce06024dec705030126ee20781809373060449f84e2936f060433484e2936b0c940c049b38302094c27149b18302236427149af83021dac27149ad876e09724d5c08504b926a644d825c934f05c420449a590de10224d1c593081126861268408933f1bc4204499d881214e437f499b83ce10224ccc18102121f224cbc181101a1f224cac18103aa1f224c9c56304b92646358825c931f0ed412e498d8b8609724c5c28104b92626393825c930f097403985a0930b169412e498384ba098c2d0498184ba102c2d0497f84ba02fc2d0497d87ca09724bdc4cf0f9125e643387c892ef162c3e449758dd61f224b9c3f30f9125c605887c892df23243e4496d8bde1f224b5c8fd0f9125a63e480830191259e3e48897019125963e485010191258e3e48353019125863e480270191257e3e484b5019125763e484690001256e3e48113000125663e488130001255e12e82d50b412556413825c92a7081412e4951874609724a7c01f0001253600085150659252e000839706592526000806d0659251e000887d0659) (q (ReplayFast.packedGroup 6 0x7ba5eccbd905412eee28f8907014a1ae45dd4c9b88922a842ec4a798aba108c18c80b703c2052c142802b0afa20043a486d304d6190453c842f09a6159c2f9838a99332d443bf843b190d2d6e5ad8a6f16b9325e354838c992b147c1014c93933a2c9c548890f023a22bc3f1865f150e2aa43df4bcb979615aa5aacb3311fe27642984b5f940e2cb43de4a7794ee2d7c1504a6180ce2a8c3c64a3d947e28f452cc22714b22d545304c91963e03f438c8784991f2f043e84c8d88be0cf2645cb0712ce00fc38a83b303462f0c24f8adb165e051c5864c8996d21f1a643c40515d621da4bdcb2d158a25cc4bd853a98ff2cb45628c7e990b1d042d380f299072d345198247010223ca640cb4d1466091c44a88f298ff1f7455d853a98fb2b743e38b6914e92e0619a8b8114e931ee412870898f3089c2e94c7782be1e4c43c4c75940e164408a87bc98e7206461a4c71846a215432080fb085e09ac2b38a7f071531be584841b14721fda636c2b31276287a635cb2d140e24d440584d70e4223ca634cb2d140e1ef25f1c3270f8930f648f835d187a10ba540c2d317d607840a58285005615f44008a810da629fc5f14a6f94760f5c53782a098cf25245ff4c65871a1aa415f4bb397661f125c5cbf90f052f9e5f4865b07f22f9c5d6c423184a2eb261bcb2d140e23d45c58c3698c72cb4503849d0102091c26b88f318c32ec40054c5f94fa24d262eca3307ee013261acb2d140e124c20d8c3498b7151412f4c2d82be30b2507c7fd0a56283c1f54bef87fe2fbc18e4c598da603ea62bc34f0151283e51f8a0e98ab2b6440885c8941f283c4d786cd05422d54629c369044e0a4a607c7e10d5a1ff41508c0f0cf131465688940989f10f41e585730f2a2982626c6790415312e35c80e29893080c28f89cf04d529a653484d2988f0a5400489b4988b1f842694c2380ca308a5dac5a91769287650e8423184a0702621cb3d128131062668188987f120c3844c3d8ace1b4c1c580fb14fe09aa611cadd0b1e140c611804c97cf2f9c1354c3b969e1b0261cc5670e5a07fa5facbf50ff930de47a849e986b127c5c5cb8b0b212f7e2688bde98671f4438784dc986302841eb8a590ba52ed658a863f176930be34e8af097bf1fec3688bdf00a930b614e8054985729ec2694c29887a1b343ca83ca984f12a4113829306d20a82609c42318261572608cb5b0aba108c18c85f307f2134c16987e118221ab25e1c45d1406040a5e0c4ef17812efe0bc8bbe97d32fa400e4b6384422d8a535cbc314d52fae5f5824894bb29742de4c259786123a611cb8d04b130862f8832703d5307e461892705412e5e5cb869b0a3e273c1354c1d84d6147c34d4c1b864e146a60ccb010b921f1c60bc783182b117c00149c5968e19144e281b098270a843fe836917e9304651e83d705421ff42b98679087a303e49388c297cf0e2c5f34c0d8f420f6a605c49b0e59302608c832e980f2b6458e8089059e239c4f7cb3b13dd2e5e5cb8b62980b10642b481c898070c9c2f84c01919e0b4a52fc43d079615cc3ca8a5e976b2b7c5da4bff966a19fa5ccc88517312d6e5ad82a097fb04b403b849b046a10bc3204a0f941e0a825fdc49b085d2e6656f8b1d0f3e2ed25edc64117b52e8e5b18ba314e22e643794bf98486232a5fbc6790d592fd61f5852a972b2e5443a4bf396121fda5cccb8717320c725c3cadd170d2fc61a7828297df046c031884094cf2ca45334a65919e241a533c3a90d46299c0858a6497db2cfc0dc4beb92662fa613c8a5d827e2f0e5e18a5d047d2f5605287a117aa1fb25f3c56701f610bc5f2c6410da52f8e320838b17c3159c2174bdf809a2f765d985f097b708d403b4bd986d2296c0504bd790ca1d525eac567107610bc096864117a208d4134807697a7133430d4bd191be2bbc3014bcf8dea1d925e6c8bd098a10d442080630fa2046c38784dd07fd2f2e1ff811b00c52f261a78140941f28f41eb8a6f8ffa2964537852a972f2e5c11049ef93de283c50a8186978f1af405e853f12192f1638e84d29787041c3fe4bb580f223fc5da8698978316645dfc8d503da189c1e08b62977b04b403b883b07b62eee3f687a097732d0438a888f0b112ede2668182976b1cec15a4bb3864e202a5d8c45f02092e0e4f48b82975f2b740be4bad943607025d5c21b17531f440c6870f0f852e9e4db8398974b13844eb825892df05344b7821897232bec5c8898906392e8e45e84c5086a2e8635e87d1121a034429f887501792dde5968a07127a0cf446382430a2e002c5bb4b9f92921f440688875017a14fc48686bd086a298c2ab8b9d8b722e6e4e4846c973308845cbc90d0a7e02f443a8b9581a21f425c7c735041215c44f48adf05fe17f45c7817c96d32da44a24b93967a09a44088ad9024d2e465488aad15f62bcc18e818d10b615025c7c32f170205da5c6cb7f10152e2e19a811910292e265a688350b1e23ca5c3cb010f8d2e162b887c6970717f40bb4b8190ca064a5bfc32712892df639d88be96f7068c3ef88c70d0e127a5bcc34f07852dde3de84ad14092dd6432833496e713342764b718e7606f25b7c1bd0e76137a5b6c687102a231c43287df066a068c574859096d717c45b4c32700252d9e4a28b65864e24d2539c8bd0a492d8e5b187f302ce29ca5b1c9cd02e5) (ReplayFast.packedGroup 6 0x33a46758c850f2e09f43918cfb1966237467b89650246339c6698123173e334c5f483f90716159c21786411522196c6098bad14b61f440508b971782312411a855500ed2e5e3848aff0aaa01dc1ed82350f42247c28f8b970fda1a5c34d86b901a21a0c4ea820913ae2efc23f831d199226240c6890f14d6086c148844d0a421b5451985fd14f52e7e46789070d721fb43d083db0aaa01da673cce7173e1a6c667817319a22e6c53184350d7a243429f80bd173e155c5f483f90716159c21786411522252c05282350f42247c03b87ed0d2e1ae44838683119e11fc5f3865b0a9e2094609870914b61f44050870f15fe272c4ea89d709121f0c46888ed0a4a2f3418e8cc913122eac0c6890f14d60a4422685210daa28cc08f8a7a99a3147c6684cb393ee0b4a67dc9f7173633845f58a8903ea32145a088dd19ee33ec6738a63007e2e7c4e68173086a1af4486853f017a1a6c2ab896502462a444a582d3139e09ac28f80a5196633845f58cd5173e1a6c135851f014a298c0b9843502462a4468180fb187a01dc36986970c82206421785670fa20e2c29b83f908fe2d5c18c829314b6108c0508c2518ba206457f86131a01317638484830e1e13741ff811b00c62104244831d1312243c5a48a6b0382113464c8bb318b932ce2a788250e12272c46888ed0a4a2f346598b9b02e6155c4a589cb11a223b42928bcd173e1a6c135851f014a1e843f686b9120e233c2698c0f14c610d435e890d0a7e02f45c88b9b02e6155c4a589cb11a223b42928bcd173e1a6c135851f014a1e843f686b914c610d435e890d0a7e02f45488aff0c2631cc3098aff140e2b543098aff08e21a1c274873b0312110c634849d14b226dc5898c6e95ab275c38a8cc3093e0cd400588190232117c36d800303222b5456e8b2709c2214c48e8a1e98e70a4c609831907f20e2c341856708fe10bc320823500ee2064244831d199226245d5890f18d22d2419a800b126a046422f8327016606443e28b55190e16a421d8a1e9723028452d85d318261f4418c870f07f21f0c1c586831722159c23f842f0c8208d403b881918e634041d98a5899671a5c1ae891f046a10bc03b856709120e2c29b831d07f211fc664898906322eac4878a6b0846304c5a48c2514b607040508cb319322d946344ccf999e28745dd4c019466202253dc2e7064e31aa50ec75d0f72287453d865b141e30025b2cb650f8934065038d0094db287418c85f307f2134c1698a0f14f52e7e5cf89cd02e533ee5e08ce3007e048c4fb87d119f625944fb82d30fa200fc583895f14da2cb401f89e7160e27dc58f82c30e2a33b46778cf10a4e28e4645873b127a19743438873093e109c1d987bd15d2068c38d81190ede2902645c03f05861c5467689e719e2149c51c877314122cb458389f70fbe181440d8a4107662db46454cef85861c546768b2d13ce2c1c4fa89f7163e040c3398a0d166a28e4677873b0fbe05b440d81a30dda2ba40498873067a117c0058c75148129b634b8a6d19c2334c5f5835d07b608d448f842f0ace0e2c29b8a7f07f211fc13583190a3e304c34d8a5b172e03440508bbf13aa08244eb8aff0c260c746618cc9126a0634193821b05221b542904a6d8aaa01da67dc709189233ec53689890aaa01dc638882501a221d405e853f121a2d8c104831c94db2f046718ce118921f444b289f705a6279c58f8a910aaa01dc11a8c710c820d74412842f0d2e03442b38875071602f41fc853f0632243421187fd16c630944e9820910e60c740c98a6d0382243c08c844d16921d5462e4d0399c631c40e34d01986a330c52c8335039a046440a878899ff24d467ec3270da933ee6708459058601dc34b8cf986ba08d267bc7f1131631fa67ac715178533ce23f87ed0d061ae2678ca0913ce2c1c4fa89f7163e2cd41a38cef0e761f7c0b681a30dda2ba4576809316ee21ca677cb35141a2cb44f38b0713ea27dc58f893d0cba21cc21380930f7a1bb45748657034613a413b4ced965a279c5838b1f117e08ec39d84e9127a197413b88730346109c57487bc99d72a444aa800f150d33a606d80e101e5339e0fa8a890bee13dc45a89750d2217dc4a8898d0f09339659b80e8973716e45cd894912152eb65d6826a99c700ac670c28519af052c51ec1e117d72fac05b831918260a4c51e842319ae15725e0cbc10fa1337e18c83f899bb187466dc08b19b3141c540c4b9191f1784669ccd30742323a53cc13119ab335453c8b5b1501335e5ad82d299ab283c53c4cd386e6273c1354cd1939e09aa531c96314c5333e4e8826a999b2ca4145882a999715dc114876719932624593897d10b62acc2a04cc796a2095a662cacd04fa1292661cb2d0b21330659b850c997f1cd42b88c89964e2b7458f8c890f8132f62d6832096b726cc4d88b5a99772ca44154cb996460852654c99d15222a8c6544cb7958a039c4c581e89747273c135851f0d362c8c4e68173172e2e8c416831c996b03445df4cb395fe2bec050829f06392d5e3fe8b570a560fac1b482a0996327a451985fd02ee0b84657cbd7032532b635b8ae9113d32ae476855699531efc550818b150e12ac13d4b9d915e1a4c4c24a6394c6155c5ce4ca788e60f343b081e912e2017a652c54508e5328e23985450ec132865948552993f1ae43f64c9d92fa))) (q (q (ReplayFast.packedGroup 6 0x25f4593890e9c6b25f459385409c672b1459681e8942b2b14596853a96772cec50a84e69c632cb450384d69c5f2cb4503886c9c5b2cac0f24a13968a284c1f04e2b95ba2c9c3e34baf964e2eba714cadd164e21e25d2cb2715ba2e9250bcb2715ba096259acb2715ba13825c1cb1f170528465a18a11026d28365068b35142e1bb2504ca0d166a285c122495d9676257446d4a8592ba2a12586cb2f14122c32588cb2f14122c42585cb2f14122c2a587cb2f14122c3a633c99918cd389e4c382110d69298e4ce81191046298a712c99d08be15345314e23933a1cec34c8a629c4326740978a6294f31f440c68a790b5a199a65ac7d1196a063265ec7d114f232f25e7c31d179e0e442504b63863a2d8c05e853e9c3f05cc1468308978305cc21a84c498a7314c1504cdf86e200fc38e87b894bb0dc41698a5d19bd31661b8803f14ba196a5e2cbc506e1336e169847f19b6233c02d4be985a600fc5f483f895030b4c2118cde94cb29941694cdd99ba0ae41694c0b825a07fc51e8c0a99b3336410b812c97f704b451e8bfa99af335c2e581fe989707fc6258a8099c309ac34b8ce106ba3162671c26b00ee338c42a80fa992b09ac3848c9517812f961358be501f531e663c80a097d72fac29b847e9c3b1a0c23f4cf98d2e01dc6708cf89c371a5c03b8cd3123e0f6a70cc697123e0292647cc8f06021a5a606c077181a334a626c7fd189a07025fbcbf70ff9385e41881c0984b30940e04e15807e108c32d4c3f807e1f843dc4cd599aa30fa543c6a9084a2a1a709c6a905893846354839e9c1f1aa40254e0d8d522402705c6a90ecd2aae2a28341155538262a280df150d381e2a281f09c0b15142cd4e038a8a1862700c5450461290608c876f1481287e08c84eb143d30be08c8c2e940b046421f8a049bff04644a14dfd88be177c07c4dfb88be064450f4df988be03bc502494d88be22444a64df788be1eda6fac45f007937ce22f82e29be3117c1f34def864e0a8c07c4ded864e0cec50f4deb864e16dc4a64de9864e0bca6f3c3270f61379619387029bc70c9c4714de181761f5c5554ddf8176234a6eec0bb0bf5376e05d815a9bb302ec0f1499b914602e44cd4985914620744c24ba7914611f45d34dd79146125a6eac8a306a9374e45181209ba3228c2fc4dcf91460b026e6c4e9075a25326e5c4e910ad29ae1a7802314d537261a785471481371e1a7845101f137161a787171299370e1a784a69b830d3c0b24dbf869e21a26dec34f0c7536ee1a7846a97cf175c14c8be69b73175c3af899a92d3175c18b89689b6f175c4584db58bae0c2a6d9c5d70bb936c62eb839a9b5f175c37c4dad8bae121a4dac549066626d26d5c549057a266a6d4c549002e2aaa6d3c54903f62e9a6d2c5490fc62a1a6d1c549125136862a487009b3f152412a4d9d8a92183a6cdc549022136662a4888697371bcc1f1845a94e31bcc45e8a70995723442fb8cab1735365e39d881b1481365639d8011143d2bc639d888b15e1364e39d85171409364639d877a9b1f1cec2064d8d8e7605b26c5c73b0c0936261178be69b0f1dc45d34d85903e2e9a6c1c129174d36063378ba69aff0ff44cd4d7d83362aaa6bdc2c9155535e623b89849aef0d144b44d758e3e2a1a6b9c4fb150d35c60358a869adf04945204d6d859a29026b5c479148135a605180f89acf1f4c50f4d65874a2bc26b1c1a510d535863d080a496c724345b14c939952324a611cb27184530d65a38c3498d72d346354b9f959a2e7a5dacb33133a28dc5da4c8596463212662cb51198925be58f896e98ab2c8c62a4c51967a314259fcb3f0881357e59e80049abb2d043744d5b969a23ca6accb4d0ced355e5a686109aab2d341be4d53968e018259bcb37086d354659b87f49a9f2c8c45a4d4d963e136a6a5cb1f10e5352658f85969a8f2c7c3e04d45967201a26a1cb39072935065a088329a7f2d041064d3d963e1e1269dcb290a4134e65a884a49a6f2cf423d4d35960e068a699cb510df534c659e81269a5f2cf41674d2d968e1892695cb470f1134a659183ba9a4f2c8c0444d25968e127a691cb3f0fcd348659f83509a3f2ccc1c14d1d966623fa68dcb3303b5346659980549a2f2c8c2e44d15966614c24a6c94d0839344e5a8891093f727ec0564d11965204d2687cb530b8d34365a4879a9a172d442ce4d0996a20312683cb410b1134165a3892298e32c8c0794c8b96460a6a678cb47036133be5a3836099db2cf40c24bbb96a20bc250ecb510c5531be599808694b32ccc1dc4ad596662272639cb3304252e4655787a8981f2cdc1f44d01968e191262ecb47005d2d5e58f8218987b26743df4d03963e20f24b4c9690f692f3658f814c97cf26e439f4a6395be01e2668cb330cf9333e5a6804c94f72c7c0bb4a6b93722462673cac519cd330e5038cc2977f284c5a286d8996f2cb465b4c9d964e327263acb2d18e92e1e5938b8697a32cf45e84c8796a2321a656cb2319592a1e5488a86974f2b1c5d34a6196a2298264dcb2319352aa659e87cb15521392624cb3d132a265c18f8a8d09c92e5e5038afd1985296e5a682e0975b04b441d87ec9827117c2b64b9f967a21c4214894099cf2cb402f821d0a7532ce594874c99f717f44f48a7499d72ca42294b8595ba2c9c1048b8499d325940fa806b1512) (ReplayFast.packedGroup 6 0x2e065cb82d917013dc62f48ac91236369a554caa9040225727b7c8a712d13db64c48c938bb6324a7a0caf31e813dae6a48caf1aad3da656086cb1c6d3d9e6618c750286313a7b2ce610cd93d8e08f850314b53d861d98f5f8926313a7aecc6114b53d6e73082b49eb32b0463c4a9f953e2a746bc4f57856231e27aacb8d14b53be65e38aad157a2ac455c8c7917523be45f74d87935a361a67dccfb195e296a7a9c895106a313a7a8c895106a3b927a7cb5d18f13d360d48799188d3d2e3b08e0119153d264d68e909d07314c17e84ff1d053d1e38a89eb16f53d16629814301023ba27a1cae91cc13d0610d8b5e9e7f314c2e085611dd13cf63148d4a9e771c4c5ae4f39991a351a79bca7d1d153cd65188f3396263992702ce0508cd3cc656d8bac9e5f34d42234f2d96ea394a795c74b1a053c9e2f489ad12363c9a794c271181d3c967928c529e4f2b246c04f2584fe083c7744f1f9e3e314a791c03b1636396a787cf0f17513c8640a8a3116262fca78fc835112a3ba278eca511a552db65b68d249e372b6c06b8b7a9e2f3c5c6294f19988234d45748cc29e2f0ecc2498ee89e2b28544268d3c9e27254c1118b569e232bec6614f0f99922fba786c98d1e1703f469e4f098eb23a2a783c08102860b9c7754f05822e37442e68d051a0216bc2f48c469e07262c55d8e3a9e0328cc7634eff88c2310a67fccff1a753bf65448efb92aa286a77cc1ad1d013bde6018d149deb349c5778d089de7320470c4ef187de2b446c04eef9c76263c6198bee9ddb314c774cee916c13bae6188c791dd326bc5ae4ee793161fc471c4ee596ba2d62771c123194a297c3b08e3a94bf12a427f82fd14bd3b8626f8d089db3387c6198bca9933170476a4c67931a03f46814a1b89b235c24fdca9513f53136730893d1a8d358e6b18a1b189929b66a78edd9c021d82740c22516693b7e51b80751c49354e279878b1aa529fe50c8bc494df29bc2ae4ed796b6157276dcb0316693b464aa8a810aba3b4452e898717ea309c0ba8edb159e397c62989af16ba3094466874517b214442ed8b491dae280c53f8edf168617a45f4827f1ae22a3c5448e811606211476e8ed3065227646e34e819d02321c69a80069dbf2a042ae8bf51dbe25545408ed114ba05d476b8c250aba2fd4613859f080e2374629898714fe29b44d78acf16ba360472f8b5316921d1407b8bd90a2228cc46686ab075e14cc6338b39078a10b43ce82b708ce355c5f48d711bae38144058aa11512343c54287f117c6262c50a8c87193225ec4b682b10cf62cfc5388beb17823a8c76c8bc69dbf28c45b04e8194da0ac433d8a7117f62f045f28e8117dd3b765818a17176e2dfc0038d0b15de394276dcbf514622d8276ccc1d17293b5e540855d17ea309c4388e9912153b5624e8e309da7211459a4ed194323092767c3651c653b3666a8c329d9734245d98a5a9d93163c6674ec78b1e356a762c209105a2e6c6554ec3981a327c4fb8a64977b2544498896e9a7f310c6af8d3f08060b946d7895c9a7f310c6af84031a7d2ff653e8e50947b28f40c7866117f9334e669800f09b22ef2541ca8319a53b0664a890b12a2107c3f880fd1c720afc64b8d3c9d7f15c4580882d1c56305c65c4ebd957238d275dcc1f17ed3ae664f8c4b01ea303275bce350d8e34f275acad11d293ace20b8cee9d631d640ec8bad18193abe2d78cee9d5b2aec6384eab9a7a1b1c754cab91c693a9e4f58e609d472f846b08e191d463a645d64ea591ba048c55c8e33013a38d2751cbe11ac238640078bac9d432c0c5d24e9f96062e1274ec94b121533764fb8cdc9d372b4c72f4e9992aa2a346b84a6d8be629b45ad8c2a989f12a46274e97984a385274acd5f18a2100c4ae4e93972a2f1a748c8dd0952377c5ac8c79004a2b246c34d238e86348a747cbf71cf339e460f4e8d963a01d42798d309d172b5c68b4e89939e27346ca4e839d062d82743c9b313623a1663c8c311d0728ec5ae4cab939632aa740c54f186539fe57d8e2a9cfb04f44c1882e9cf72bec112821b1c562d9c5af4e79936626c42548a5e980f2cf45918c0696f7259c5838b7a97bf2d345998bde98332c9c56e8c1896db2cb45038b6c9cef156458f899318fe31943c24c7d964e31f2611cb4d184530de5a38c36973326745178b98971f2c7c5938b8e9ceb2b1459683650a75318e5a68c62985b12245998c2c971328c45c44c3d95261aa40068c3c9ce72a4c2a2893718792fce4db811911662fca5c8c11906ce2e42738ca950176203c30a4e6f9526228c19b8c3c9cdb2a54451852d0c2934d64b384e904ee34d24fdc34f07da27ea735ca950bae014430a4e699526152432f8c3c9ccf2a542a4837f0c2939964db873b08862fca731c73b0dca27ea730c9670e761f7c69a4e5f952605fc61e4e5d952a075c30a4e5b936e026c5f94e59936e17545f94e578b0627ea72ac96709f234d2729c9670e3634d2728c96701ba34d2727c967084234d2662cac3198932063b48c8099330f643c08c9898ef2b74593848918ed39365a7856e9c972d3c0a84a0b9662282c0ae4e4992fa2c9c3444e4792fa2c9c4874e45965e033a5ffc99917fd390e4ca8b43099139064ca8b4302d538fe4ca8b4310bd38f659881c292b32c844ac80ca9c772b14596805e9c732b14596838e9c6f)) (q (ReplayFast.packedGroup 6 0x312c6428e5307a615dc3648b431b5e38346d08aa918e53f7639a890b1f0a27ac4fb8d4700262dfc7ee8a8913d61cd46a3819316ea3d0465a8cc91b9e214455f896514ca24f47e28cd91f8632147e58475157e27ac39a8d470026300c49e896512e225b45768ae915e6398465a885b1992205c08e8dcf1b5a36bc6d088511a22321454d8fc095db25b44b88475157e27ac39a8d4703262dd40098c030cca259463a8b5f043632d442d8cc9102e04746e78dad1b5e36844288d11190a2a6c7e08c4d15da2ddc51c8dc89f971c8c7614fdd9f4615c473f4fc99d3a3f2464a8951131a2a247c289f709ee3c34342890900ba373c6d28e0115123f3465a8af305ea086c4f5896514ca3d0432e893506363f1467e8cd9063e3b0c7ee848913aa3e8c6968d3b157e2b8c6428d4f1cc2220c1d58cdb012a37227eecfcd196a3f745978965157e3f0c71b8c851a9e32d45a487e91682220c7a08ec319b6002c3a18fca9fbb39ec7d14fdb84122bec65f4fd99c6e26846d54fcf8ce63f3c0e84fd79f8a2c343394fd596e22bcc6988ae5163632cc6cb8c571b96025418d86b31a4229347184fd3957e38dc3f48c849fa32ce42518fac9f9f128c5064fcd956a13546a74fcb97f2347a7e4c9511f8f03f43f88e769427284c24e8a4d1c5d3f164f58adb111e39827e1cabf199213546e788511a9d3f065a08a651686223c66c879719b625743a18d5f165e346a7dfc7dd09aa29b27d8c4750e8629ec6f5801292e731344478cd89dbb2aec67b8edd19093eb66078c4a94db2aec5368a149d7b262c55d87dd19ee0afc3b08e0b1c0238dc6a78c7116921eec5a08d190e86336a4e4c9eb0e6a351c332893d160e27244f587351a8e199462b8a8915c23a524e4cd93146e28e45e4873518da3724489816f0abd3ab676e8eac9d2b2aec3ee8cf71f7a1d8465a8e0105ea32cc5908d4e970f27c47dc8b87139a30747c28e9515fa27dc4e489651f56299456b89eb1d3a242c35287351f3a3ebc6268d471f4632d45a18715111e199449e80130326216c5598cd91b7e2de46e08b7d14fa2dd45eb8a8d1972345c5af8c751642239c4f08b4116561c845df8ebd1d860c7c7d64e95983a3e1464a89f712ca3eac5328ad713d63a7448586a50e6a3e246268d471f462d0c447801319b229f474a888f19b22a3455c8b4312ca262c4b98af7196a0d9442d8cc9102e04746e78ca51b5a36843b08f911c6619c44b68d1114ce2a6c7d8894f18861cdc69f4fb1911e33645468fb11ae925ce4478cd9151a2d0c56b8cb912e6181c65a8cc91f62205a7ddcfbb1a8d3ef655c89891992328c73a4fbb991a2bf40058b5e9f2f2d640128c789e733ce40054ebd88ea35445198ccf106e28344044f95902209a45aa4a63946e16a45314b3f8a0a278468c4e95951a2ae44b2898b158a0c7c4b98af7196a0d9442d8cc9102e04746528dad1b5e36843b08ca71f2225b46888a671536270c74a8c4692e72ae456b8e8b19722d045908607196a0d9442d8fad9992205c08e8dad1b42344454d8c429f7330744e68e939d2629c25c3c9f1183a2e1c7c28afd131a27dc4e4896514ca2b5c4f5890b12a23e747d18fb91f3a3e8c4a88ad712ca299457e898d1f5a25cc4b8896d167e3e747d1895113d62b5c57e898d1cc2223c66c8a8d1f2a04744848cc912de32d410d860705ea2d7c0058935176233f469d8ebd14923e5a59fc1490cba2d7c10d8cb51992216c5598817023a373c6d68daf1b6e1a14688896f15323e546d28cd9150a0d5c2bc8b3f19b605144738d289f5b25444f58fad1cc219745af821b196a33246e786851e193ee676181391f5e32d4664885b1566205c08e8dcf1b5a1a14786897112da25bc6888b39153236945978fb11cc234d40a4865d0d7e130432b823b1972345c5af8c751786239c4ed89e10eb21c845068bbf1aa13ede4ea8d28929b03d410f894c9f6b181c6964fb3951a3e527d8c88f19b2063c6dc4faf95fa086c3038b5f18be32e27d6c951111e33645468f9512123c327cec9eb15ae2bf42b88fa50cda2dfc60a8e61126a0eac63a8d6a970f2e1c60e8c9515ae242c4a889651d8604e44c6841f1d563e747d18685160215c46e88fa51f22305465a87830c0e32e27cec90b12a23c32731ca951cc53d8e5198f629f0327ac38a88191f01302607a821f1b892e1e4fb8f8512ca299464a8c1d170e242c4a8841f1d552e1e7d1882d0ae22e1c60a857116021e0c4f5882d170e302456b890b12a2394c7458b43111e2d0466c8a8d063e2a1c6ba85a31f3a310a7d5ca731d273a4c5e04fa9905a3e9e2b88b869f4b20b45c34fa3972a2d8a7d0ca8d1f3f0c7c6b84f9d95a6266a7cdc8eb1cfd3e6656c81d91a2d3e5e0a18d969f2b0c7c6d24ebd96720a3c7808c4a9f071d2c7c14eab931a3aac426809d1a7a3af4652805c9f2705646144f91956239d2696c2f5196534760918d711c6e2cbc5a48d1c9d57254455c898d142a0afc7058c971d5534ae69582ab1a5930fe61f855d1c2e286466f4f8f853a37127c6ca151f1719c47194f898d4a2c0465f4f878bb636e274ece9d19553e166478c9f13ee25945324f83851e2f3274cc00f1d313e065a3875915ae2dea7bfc98d16721a2c7becc391ef71d2c5e64f798e8a3dde4d58e5e9eeb26b41f783ae9ee725f40918d79037638d274dc9ab1d35) (ReplayFast.packedGroup 6 0x2d5c57289091ada3ecc66c810d028a01f472589ef14322c3a6b2cfa315ba20b42b88e7b1c5619b45bf8c151cc624d46b28b97148635aa5c5cafd131a337434289091b9e3ecc6d28cc919b22a8465a8e370c0e3d042ed893514fa34a438c81d9187d3ae657e898d15ae255459981391f5e32d4559885b1992205c6e78dad0d0a1ccc4b6896f1a222ce40758a991d7235d4597800f19b22a0c62a8d1b9716346a587cb0f1a6d3fe66648dcf0d0a3c2a7d6c66d1f5a3fc275ec7591d793fde20f8f0a9e9f26343f88fdf883e28527f5cab9131a1fc420f8a1518ca3c2a7facc1d1f553a4e60e8e931fda3a744fb8c1d12ca2a245c3895516b6272427b8fc71212017464a8da51c0213647e68ec3196a37547d184891cf5343626c8a869fe32dfc6b74cdb9a6234dc2b289ee9bab2bcc10d82f514ca255454489c9121236940078cd915b613647618339165e017470086851baa373c27b898d19ba2afc71b8c851656353c5a08cdb16421d0c7f8807f169a34327f8cc3f01ae31a47ea865c9fdb30747d54a0f97f22d525adcb5b141e299464f8d611fda3fc47e48ff5024617fc46e8c1d13ce1cd43528f891a8e3e8c0098193131229f45ba8fe9192a1fc455c8e33142a2fd44b68feb160a2bdc65a885b1552299c21c8bd89fe33fb45ad8a0f14ca327c6b08fc9024617fc46e8ff5183a279c39a86a51f12351c7d18013131229f47f88c950fe22ae47198a1512da3fac5828af7196a3f7c42d8aa914ce10e44e18f4e9fd72b5c65c8607199232d27f8cad71f5e332465a4ff591ba048c7f68b5b141e299464f8d61170e3ee460e89e712161cd477e8cf71d8632542aa8fdb1a8e3e8c0c98cc916ea3d0465a4fed96b6283c5328c9f1ac23fb47fa8fc911ba30747d58e9d15ae26347f88fa31d7e15c43038ba3196a2dfc49a8fe91fd53fd67e488dd1fda2d6c5078a65193e35844e58c1d1f563a745838ad7131a3fc47d18add160215c45d1866d16fe24d475f8607196a398c5788d9714862e5c7f5cfeb19293fce4a9822312dd3fc65ad8a0f14ca327c6b08c1d131a2e1c4a9890b15ae048c348896f1e163324111841f196a3b0c64a8fef82723eba7f6cfc90d222d6c5078a65193e35847dc8c1d1f563a744e4890a9fd7107c7c84fe395ee3f8a7f4cafd18e93f9e5eb8cce92f334f44bc8a149dd72d042f68c43159a3baa6a6c6a515ae393c7308c8d029235344edc9db19713f96447810d1e6d3f8e3038cb89fc3107c6334fdf8c9a2fd25bbcafb17492bb65768d5a95532acc5544fc18a52296a7a8c9b313623d427a3cad71e8d2bb66308e309f9726346b08b39179a1d2c1778c389553216c64e4e0d98aa2eb2509ca3307ee333a7c1c98d1f0534860c78da49efb263459c84a31ef9332e3428909130a2a846d28661133526163428dcf12122a4471a8e370376266c4cf89a3130a2a946d24b87970e35846258c9e9ebb3d747184fad9472364a595cc711106353a7c5c93514fa33f46948ae31f693ade4c6811d12123ada73ac3651f1639d2651cfbd0ce226241b28cc9194638ca4b9c9ef1a5d3a564738ad91a4d3af64f587151e6d36f62b88e2a9e6f2b5c79b8e5098af315c69d82911b79282e4c48e369ed326247b44dbd9b7a315c6e28d3b145a282a7d8c55513d21ffc7d84c4b93ee25945324f879512262455f8c7107a621446e78f871c6d3cf62b88e7e9fa72a24342890900ba373c6d28e011fa53c564c5869111ba3c526eccdd9011d303e4f587151cc2393c7288e53092237c46fb871513d627d467a867313fe28dc51c8a0d1bda290410f891309a212742af4bd596822dc46c78d61193e0e2c70e89ef0f2e2eb42798bd492eb1c546348adb1e5927264c6895101fa13dc69e4f0b931a25447854d2d95d22bac49e8b711a6129b64c58abb14da353c04e88511b9e38d273fcafb1cfd399e7338da89f1f244c7c74fdd96d6346a7e4cc2717e92e1e60e89cd170d3d0e38a8f429cff3f2473f4f859c563f261548b349e8729d463e8f4312792e1e4f88b871f56242c7e4890b1f0a25944fb8fdd0e6a242c5448f851a5a1cd44858f8512ca27dc4e485551d862a244b28a6513162aec4f587dd19ee1fc476e8117057e29b43918db51c1625d44bb8cd91d5238dc56d888f045a10b431e8e61181e24f479e8c4a93931cd45448f8513d62c1c4fb896514ca351c49e89c91f0a27ac39a8d470026300c54489f712ca11d475e49c99d86272456f8a371b2612b476e8e950e462ba44b94e9593d61cd46a3866518ae3a5476e8ae30e4625ca4e4c9651d861cd45448f8513d629944e48ae9189a223c66c87231db927264b28ec31f0a27ac39a8d47151227242ba86650026262c4b287dd0fe229b459087bb18da37ac1ea8cda93933e144f587351a8e004c544896513920d2c595898b157629943ee8cf714da045c15f8761164225d44bb87bb1b6a382c7008deb19b63aa471b8c71166222dc116842d1f5934b67d185710412262c4f58c8915ea32d41b28fbe9fbb32547ee82090aaa27644ea8fa31d862afc4f58735151225945328d2d157e2a244f58a6510b6332466584d50e66205c6428dad16821c8c1a68a6719b2336c5a78fc5127a19742e284c11a9634841618629142534b665a821b15e63d04005865d126a2dd46468fc519fa352c66c8d2d167218a4391831f15c6)))) (q (q (ReplayFast.packedGroup 6 0x39145fc80e116aa206462c4fd3993e35847dc8c1d1fa6327c6b08c1d192a2ccc55f89891f563a7427b80fd1216251c4a88f0b15123adc30f868500ba3f0c6d28db31b6a373c7008cb5165e38dc71a8c851a9e2cac7a08b49045a2d044bb8e3d00163f445074fd3981a3fe44c48fab1d3a242c4a88fd31e153fe67d584f71d393ae64d18e4501c2316662c8e151e5f2864612501395ee32d2790cb531f263c846924ef1935a3bc266fcd79037632727c9c4a91f2e31e451d8f92950731e45668b591f2e0fbc6c34ec395a2361a79dc50f10f62d4c79d8f06a00b0bac56a4fbd995e356a6d5cb171d953cee7938d051e762d627a1c9e71e853b3e5588ece961f2ec46ad4a658e4a313a51fcabd19ce38ec0128c469bab27346ea4c198eb22c8c4758c189edf16bc7b749799326107c4bc4f9b95fa3e6c4758c150f0631527fac247199e1e7c3688d949ceb2ac473a4dd59baa3fd451f896514c92ff657d8b5a970f28cc08f8503174a2edc1568f631496333a5adcb9516c52e865d08a709bab327c6b08c1d1fda375474e8b5b1f46242c5c3895517fa3ee45448b0f057e11bc54383391b55328e4f38f88961f3f6c67b8c9496b73fd464f8d6112163fb46ea8e9d0e6a30744f38b8716b62c3c6518c9f1ac2242c7f68dd51d3a2c3c4c48c1d170e2afc7de8a8913ce401479c8c0d202232d27decc95158a399c67b4ca39f722b5c6b98d470026064c53e8b751fc63fa465a8c9506ca216c559896519ba25542ae8ca31f7a332440b811d1b5a2e2c4b68cd91a22035c54c9011201a3b0c541833908022e6466f4b0f931235844858b870d4a15547dc8c0d15122c3a67fcf4115e633fa80aca7d1fc53c4e1f78eb49ae7279c3528c4c9fb7279c7ed4b0f89b225545878d729bab327c6b0890b170e3754606898d1e2632543f8841f09b2255480a8685121237448098da49e27327c6ea8c0d1ac23fd44858c1d170e3c4c4c68b87193e3754606890b1fe62634587861e9e273e8c2b88f131f723fa45b38fa49e27263454484f71e25375664f8d611fea242c60e8b871baa3ee409c8f2f1216327c6b08c1d1baa3ee456b8139170e3fac64a8eb91f5e3fe465a4f2f9f462c047978d37192a1e0c6f44dd5983a37547d18ff512162e1c4aa8fc7192a12747254dd592162a247fa8c1d12ca2e1c4aa8a3f16b613dc7e38fc3192a375465a4f2f96023cbc7f4502f95de32e268dc13912aa1a4474c8f7b1efa2eb461c881104d2315407a8d1aa05b316c4784d6592aa187c4848d651b4940ae58c8e22a0531da452d4ba197422f02813ca891ae13c4e4aa8f12a04b26b44df83aea02b255480a50179b1e27843a189ef202d408e4d58d789f23262c7c8502189fa310a5c9cfc5029204e45c98aeb18a9407e5908f8ea03b24744298d94a037262455c87f1142940665d48bc69ffb0fd42aa84010a063ff40958cd0a02f2dc42b887350aaa37147c78d95163a00a44428e2317a2280c3958a7aa02b088c5ab501395422852795c98d01d63caa7facff5121540464aa84d920192ed62f68bb5195a359c4f0857b1a31403e5888e22a01b312c6644ff59fea358464f896513ee2992800c4d9151225544c48b0f1ae53fee0098b7316fe2ebc0af8ffa9a1b2a244aa8d0c9ccf0afc7058cc91ccd400e544895507a615dc6b28a869f0f224c7c3500b95de39825c7c57104121cd44f485fd171e2e0c8058665175e08cc6364ff59fea400c60e89f712ca29945c389e70d4a1cd46a38f8920023e8a5fec9e71f113ffe56b8fff0e2a2ff2800cad70cca24f40098e6114fa3f8c65a8cc9023a2e2c66c807d1b91392e57d8e4a987f029c1388968a0172dfc00990098e6a29ea801cfb9200627dc60e8b871fea2d6c80489e72016279c544896514ca33744aa8989157e401476184d91926369408e86c9199232d457980db190a30fc3919000a0173f6c7d150098fba32526a4c7351a91401e0a98af51f0940162aa89e71512255479c8cb5199204746d283391b55400e54489f7183a25945328cdd170e25547fa8b5b13ce400c76184d91b4a11bc67b8c95200a2a244aa84d91b4a1b2408e8989157e324c6648c71196a224c3918af3200230fa802cfdb1f45400666c80d715b6394c5ba88f51985400e60e8a89170e255480189e71fb640047d15003992a33dc08b82bf150e0ce46dc4e6795122a444a582bf08de382c7ec8e66a00315544f38a891f8632d479cc7351e723d02789c4d91e263826704805c998303d46604fff82721d646564c4b9b4a04727facff51ac2312c64f4d65867236e2749c2fd09fe311a7fac9cb1fea242c7498c1d13ee3a745ad8b871aca30145c34d659aca32544b28a651fd63e8c580882d0ae238ac60a87831bd23b0c7fb84d912aa1a144848dd11b4a2a847a74ffd87ea34646168ffb8052359a681c8431a0534de60a8c77174a00a46fd4b0f992636e2725cb5f1e5f002c49a8c1518ee2e940148dec992713644aa89ab19252e4e4f58ad7111e3cbc5c94de99fee24245c58c5519b12e2e4aa800f151a36926fac139181220e465c4f7b931a03ac7bd4d6595fa2b5c5838d65131a2b5c4b28a6512aa37d475c8ec309b22e2c7f94df595fa263456b896514ca25547fc8cb50c0e0bd47d7821b1e8204e4005865d126a31047618df51b1e2dc453e8cfd1bd2088c6948fb51a76) (q (ReplayFast.packedGroup 6 0x39e466e4cbd997a2f3a520c9f7148135ae4fb8d6a9adf27dc6b74d6d93ee35b26e4c9f71b9134464fb8d96950327dc5404c1f983e337250dc955143525d655c898f1c6d3a3626c83ae9a57050c6274f0799ba3c1c60f4e9b92723a6a67ac5a91c453b7e58e8ede9837305460d4f29814e3ca2814ca33205130de57e8c36934f086c718494f95960a7c19c8e5e9347268c4d3894e9553262455449f5962a28bc7654c358e7215ec643494f9312253a690ca891ae1253e54881231c6e39245518a9d0376397c4a78d789c8b1c847184b3b86722a342308ad31885403e6c5900e9d6f2da453d4db38aaa1cd468c8b6b14f5285e5808a169dff2a340078efe9fa73bf45ed4eff959a1f9477f4c77960631da7eacba517dd327e6a589d314e9331e6638a271a11283e33081231312176c71b8aa315422cae72f89831ae1353e718834b1669326671887211aa93eb625b8b051a113c0e09d8f0294d308242b88baea00f1a946a44c9b9c4a1fe24f7c989053e2aa25e8ca311ab5306e3358d089bcb379460d89ef17a1348e5398fcf178e2f02615ca8117ea1572655c961178229cc7ed8caa97ef3f34544890a9ac72bec730865d18e9337666e8d631baa2fdc6224cdd92ca33724e8cbf513a230ac6ea4fc994a22efa7d1c90b1f463a747e58be11baa2a244a889c90d2224247e48da51a463a7427b89c900ba38044a889090d223f24254898d15123f346d2855d17c237544fb8a811936401c57d8add13d627dc5038a91188a2a745618a69134e385c5ce897f17ee307c63c88531d422dfc7d689351931401e803821b0ae227dc5978a891baa31146a78c8516562c845a08a0f181a327c70e8a69031e385c5d683d515b6223c7ea5007996a30745ed866114d1326e5448da517c237545ad8c1d17b619845344d23992a2f6c3308a68941f37543308a689f47242c74e84f71f962f846ea8a8912a227245f28691121201747e48da51c023f347d18e9d151213dc4e4805d1c023f346ea8a0f1ac2254454489c9121236943488fc90aba017470084a909ee27dc54089f7193e2a244af8c451a46385c5348c851936063c75d8aad15861eec5d68c791c3a3f142bd843b162e14bc26f8d329f4731ec64a8fa3196a3584803866d1f8a2eb40c78a68941f30747d18cb5091239ea7e5cbe11f962f845078be11fa636cc6b08eb7178e2cec7e74a0f9f7235845f28ba10a9e31ec76c8b9b1d3a29c45e08bc717c22f942a78dd5141e242c4b6871912a239140918817023a373c7e48dad0d0a15747be8d211c2939164f589f7188a33245d58ba915e63d0417a800b0cba24d46208b751f8a33f42388bad1c8a2b0461a8a8d1bee37cc6f889510d2235c47be8b2f031e27ac4fa8c590e2a33d43398a0d13fe28dc10f855f178a13446124c3589523f242ae8e1510321c547298ae319d630d42328c791d7530d661a8d97076629446954e459e8219747e28bad151a002c5fc82f512a227dc4c48c451c6e36d45a48e451efa27544f08cd11a322cbc6b884a91f9215745348e15053e11945fb8c79183d3f2e7e58be11e6229cc746890b14e62f846ea8fed17822f946b08bdb178e153c4ba4e8d9f9e2f1c5e04fcb9f722f6c5f28ba10a9e31ec76c8b9b1d3a29c45e08bc717c22f942a78d611312375448589511f96048c40b811d1b9e3f246d686850aba3c2c4b78c911c2a25b459c8d209f9725446b08cc917562ea45798fcb1e8219747e28e8c9f9726244a88c451f92157470b8a690bb6198475d8ccb1c6e32a46488fcb130e38541fb8f5315d93a367d08bac92eb2a2455f89eb12ea048c40b811d1b9e3f246d688510aba32145a0872311262eb470a8adb111e39447308c1b0cba3a347a08bc51752176c33084d510b634448068a9b130639a24bac9eb15122afc4c4897d1c6e33246cc85db17562ea46428af30e46224c5d6897518b13cb67968c689e633a746bacabf121625446da89c89a431c546ea8a691a4219747a08ba910b635d44fb8b2f031e3cc46074d759566344454c8d749a4327ac7e28e61175a2a3c6904a0f931203f448589511a7a1a4434289091f92373c6da8a9d154236945348fd1931225f44d189a71c9206ec5ce4db5931226127e7cb9517ca31ea59dc90b157e37545448b3b0246373c2548fc910a2257c64289f71a452cee55f8989199238dc71a8b25169237544be8abf151236645f08be50a9e32145d58ba913ee2d047a0800b17f239144ea8b3a9a4727ac4fa8b410aba31145fb8c1f1a462eb456d8269111e3f147298e4f1ca219746f88df718363f3c6988a3915d631d45204d2393d62d04070827d1c2a31e440c87150c262db259dc9e117e3347c4108d189c8b3d0449a8cfd13d619745798cb315c639841d58d97023e28cc6314fd595e60f1c7ea83dd1a7536664a581f507a615dc3648fc914d226844d18e6b150e26046d44d118e66344275bcabf166626246ea89f7178229cc74e84f713ea27cc4f5890b12a23c2c5448eb70d0a01746cc8da51b9e38045978e371a9e31c45958b4913462c845a08e45167a038462c881916aa0ad43ad8d8d16fa363c5f88b3b0e2a20645e18673146e283452e8e1d06f2348a6d9cdd5183a32545998abf13123fe47d58e9d121625447858a891d6e1a1402e8fc31b3236946e78e01196a2cbc71b8c711e822d244d18b410016) (ReplayFast.packedGroup 6 0x410470a82b11a863a744f386a51e6d3bce3358c869a8730cc5398bc1178e2fbc5d480ed190e001c5e9882d1d1526ee4e78dd50246309c66e8e7907162f845f2854f1866274481a8f97147e377460f8c2919b21c947ab89bb04ea107c70a90410562091c5fa8511190e19ac60a8bb11da6355c5f786f71a8526ee6ea89cf024628fc7ab8c27183e30a43928ca50ec2337440b8c4713161fc44dd89d1206a3e5c73c838b17c22f942a78c331bba336408e8da11f223b9c50a8e931542385477989cf1baa048c6138cd9102e337465287611dce3a4c70a898b0fe2285451f8c1f1852274481a8f971cf20e2c5f08be50a9e30cc5c782b117ea273c7ab8725184e337473c838b17c22f942a78c1f13a212a428888cd190e19ac60a8bb11aae1bdc77c8bc114e625b44854ef39de6273c6ea8123184e336440b8cdd194a1d847738e931c2a262c3f88a15147e3d5c60f8c290e4a274473c838b17c22f942a7805d09520ac41238bf50a22321c3358c1517623be46ab8bc116721bdc5398c671d393bce538890b1f722f046b08bc717de2ea45d280ed182a2edc33582ad1a16321c7798b17168211946698f4c9a872f045398e9ca0832f2c70f8b9b14e23a745e089e7197e2fba7a6cc43175925b64a88e9c971f273c5e58e1f173629c44858fb9178225444aa8e1917de2e3c74e4f57984e0f645fa4b8997363a7280cd019178126ee55189bb1c6528fe4c5812319ba205c60f8ca50ec212a47c98c79157a28fc4b88e329bcb300c6f2844b1a2937765828b0312f729c45f78bc09f2f32943b08cf69e432a445448da8994f0f6481d5035a06a242a771c20f16262c141588cc69b6f309c50c8bf4a06b37544e790350246309c4e88ca500ba33742548c7f183e30a46db8e7919b20e2c5f08ee31c2a329c7a98f211f2e0ac45fa88cd0a220f64643897b0cd62f6c5d88fed1bba355a790cab9131e32943b087f11c6529fe66c8a7f17e937765f08c0d0d161da437b8c391bba386a4bdc8d71ab13b8e55c898f04ea3b8a653c9cf024640d463f84a9184e307c5fa8ca71f2e0f644e88cdd1cf20e2c5f08be50a9e30cc5e58e1f1b6e32943b08feb19ee3ee45cd8bdb1d3a0a7423288d713ce36ca653cab9194d31fe51d8c29183d40d66ea8ab9131e32943b0812319ba309c2548817135e2a6c0738cb71b6e40d463f8e930716307c5ac8c7919b238544bd8dd5024612a465287611536309c4d78c1f18f2205c66e8ab9196e2d645fa83d91d26336470a8b13206a0e2c5a98db7160a3c841588d0917662e22790c7690952106c60f8f571e4125ee4e78123184e27445f0811d174230746b08bdb08ca235c79087d908362eb45c58e1898ff32943b08c7e9713273c5188be10246309c4e88ca500ba296c5c488d70dee386c5ed8c0d1fda30e46eecf7b1d3936de55c898f1c16013c652805d0ec2205c6db8daf024633746ee811d1fee33dc4bd87f1203638cc13a896d1e9a41046a18d7f0bb6324c52c9043130639a45698acf150a2fb46a050439c16013c40b8db71b5e048c66e811d1f663db45428d4113522fb63a38bed1386311a6a1cddd0cc235fa52ccddd070a32943b68ad514b2113c6a1504199ba00940ac8c46a07f324474e49f5971a2eba4d8c9b11e4e309c73c4d97932a266424649b398563b964d889b31dc9385e1fb89131bdd25764c8829f158238da804c55520113a1e518814314b53aee6c68b7d141a1d4a66dc7f904ca336a818d0311d762f647438e7894bb375450c8bc514ba29dc66c4a0987ee344451881431aa927b6489829d1bf9329e4c58b2d194d395e5518fd89e0b25947824b6d92ce2db2789c9b11e2533fe10d8cfe9ccf262455f8e669e8f2d1c7a34ce9964633a275ac9b11d6932fe1048cbe99632c7c5a68cb09e030bbc7804eab92a23aaa7bccacb02ea3de273ac98b1ce92a5654a8e5692b7256c7354e6393da398a4f2c9e5141128364f28a0c932f265c4ae4a85932e2a125fad03117ea385a66ccbf50ab9387670e8cd898af2be462b4ef998663be27b9c9891ee52dee5a38b7a9e4711c47914f1d84fe3c72765c6af1d952cfe1ad8b3e9e372d1c78d4c4d93ce31325efc06517bd33ee2fe8cfa9e870b0c7a14fad962a3eb26b9cad71ae53ffe4f58ffe93ef27dc6cb4d4d93ce35327dacaf71f693e764fb8f9c9f7f06d47df4f6d8cc23db2648c98d19212e665998b989ef7254c7bd4f2b92a63caa752c98f1d492e263458b889d9f262c7674ec387de3b0a813c951204d3cd63578f349d53263c7544d59939e17b43928d59145e091c6ab8529101636545f1903c9ab3273c58285ed0e4a40ec6ac89f518d940f62888c869ab31c940e9817b1ab2293c643503b8e4a23342888d591766321a81ccf1d1aad3a9e56b83ab1d4d3cbe5408f2f14b940de540855d16c22fd281ac4a919ba3042819c38b175940c66228dd5939e37526f4c5031dd9303e49a8be31a112a6e55e8159196d3c666838cac9d032bd47404f238fb23c8c6924f5f9e2231d663a8f5e9cb73c6472d4bcf957a38ca776c8eb142d408e549902299f728cc67d4ee998a61c943578ee8929f26ac4a74f1d90162ec45f1853d1e3a321a765cb1314623b2a653cac5194d30ae4fb8eed185539e64fb8c2a9fe327dc7f84ed193ee3b444854be993ee17cc5f48ed71c2929764fb8a5c99bb))) (q (q (ReplayFast.packedGroup 6 0x2f32638ca731d3a1cd46b94b0f983e12a483f8f3198f23f4651990809c7f337471f8eaf188d376e3b08e07157a34e45658f4ca0f7273c4b6838b17c22f942a78c3317de41ec83b4d7394e629c46b98e9c9d6b11bc6d081171b5e1d5c75a502192da0e2c60f84a916860eac4478b59175a2b4418f8a8d20412a1660f8a5f0d0a374482250939baa25b41c58be11c3235844858c2719b227447d5909317b62a1474e89511bb61c544478fd11c29376e6ed8dd5121625b41c58be121262f6c61389d11f562a1474e80fd12a2263470c89eb1ac2336460f8f3119962e846488bcd1f062b5c70a8b3918721c54519858f1ea62c3c7274ddb96b615c44b6838b17c238645428fc71f4a305456b89eb1c9d3f465d68c911f6624227e3c9cf1216309c4e88fab1d3a25444b6838b19ba2e847e38fa29f0f2b5c7b28fa4950b37544b6838b17c2309c70c89eb19b22a144b6838b17c2386439a909317b6309c4e8890b1f0e35844b6838b17c2386439a8fd121262f6c61389d113d6242c60f84a916860eac4478b59175a2b4418f84fd18a221fc2d180711bb631c4485906f150e260c7378f4c98e32d6c6518cbf17422ab406d8c709f0f35cc5d080db1f0e2d6c5b48bf4950b38541618c9f03262f5c54250939b6e309c4b6838b17c238645fa8913212637546138bf5053a33645e289d11f5625b41c58be11c3227ac6b0890b183e12a484a89cf184e27444b6838b17c238646b0890b19ba2c7c7f58fcb176a2a345c98bac976b273c6ea8c2712da0e2c5f08e1919ba27444858feb163e3f2c4a88d6119b22a746488e1517263ffc5d68607031e403465a50959d3a1cd42aa847514f624f47e89095139e375423a89eb0aaa29ec0098c0314fa2dcc49e8c2719b22f14485896d0716307c4e884a91ae62e4c7538bb516861c545d68b5918f238540c78ad31352246c14f8e731b0942565d08abf1f8a2eb40c78ad3212a260c84b8dd5152221446e78e6f1992366284bcc85168209f46d9857b18f142566ea890b157e1cd46138bf5122633645e2896d07162f8470c8d61031e40346d28cb50d923ec4642879719e5424e5ad904f09122ebc5bf811f2085424659c90429fa3242c4b6838b184e27445448a8d17422eb44478d72953b242c4a889890d0a24244c28dcf1b4a2a747e8508f9baa242c4b6838b184e33645fa8bc5013e198461c8da512123e0a846c9e91f112da6104823317062da4534508b89122eba844c8851c45421e4e7896d07162f845f2854f184e274455d8ab120334064538502b947216a48155085823e28cc1238ccea10737546138cd9183e2d4c52f8e1511ae091c6ab4a35946a388a840ca6520b62c0c5d28bb7055a309c6aa83f717e929965328c1ea0ff1d147a64ead91263ab4781507d8dee352283dc9cf12da0e2c5f08be50a9e30cc5e38bef172a41bc5ed8c1ca0f319847a650779f2e2ae471b5075841e3cca6acc9cf1eae309c4b6838b17c22f942a78c33183e27445388ddd0bda3564839cecb189d41c608f8c271762284c5fa506f8bb63d32836c5fd142541ae60f84a91e9a41a47ab8c78a0d301fc4278acb1a71419e55f89891c6d41965198a5918c1418e5a48c1f095228cc52c8c6115fe31e4830c29f1e99417e5068808a0bb307c2e08561189d33d651b8b1519e9416e613885317e931861238ed518c235525c6ced3171a355282ccbb71ad1415e6fb8df103a219cc2c68a0ca0ab047c5095053889a3d32828c19317ae11d46138a1317e9413e613815f17e941361198bf4a0972fd4824c511189d411e6ea8c2719b2307c5a98a5f1f26385451987691eae296a822c2751dcd35064ad8da897db307c2548b491eae31e469c8acb1e992a1637b8c27183e3d4c4b6838b17c238645198d5b07ee2fd2821c80b184e284c5fa4a658d5e299252ccc1f010234aa5f9ca21144628cc60f8bf3189e320c24e82ad188238ba5f9c9eb07562fcc36f86729aff3e5c4ba4f2f94ee3cba53fca7f1ba929de6ea8a7714fd3d366ea8c271b6e33645e2496d984e337473c4e938aaa279c1398d250a7a323453a4e979d2e375265bcc2514ee2a02652c657029e279459b50359372313c60f4c2f939e1da45198835083639645d88dfb14b628945e84b0995be19940c98dc916122c646174f97939e37540918c27183e3e5c4dc8c4f13a2337473c838b17c22f942a78c33206a336465287610952205c54d8c79196e3a4c70a8cf71bba25b420f8273147d25b66ea89cf0246309c4e890350952307c7cb8ca50ec22a6c63c8cdd1cf20e2c5f08be50a9e30cc67b8ddd196e3d5c66c88171d2638545a989b9189e2c4c02e896d1baa048c6138c1f1f2e26e46278cb71462336440b8cdd1d2638545a984a9194a1d8454d8c791626137c1398e6492db34241589041171f28c45c7827318ce3ccc59c8fc09e6f2f2c70f8b9b14e23a745e086f717de3d567aa8ba4996f37544c58f9701ce32943b08e39196e2aec5568123184e307c4dc8c4f09522a6c63c903519b209d420f8e1504e628fa4ddcad71f6e3a2a7eaca711faa2f0251fc9cf041e2c4c6138cdd1cf20e2c5f08be50a9e30cc4e88f5720823cd41588ee09f2f273c6ea8123184e337473c838b17c22f942a78c33206a336460f89d1194a1d8440b8c29188e3e5c51f8ddd13762d0c4df8ecf0e4a3d5c7738275083e) (ReplayFast.packedGroup 6 0x2bec56e8a07183e3ee456b8b971fd220b47f18c4f1cc6290c578504f939e309c4e88b95178e35645ad8cab212615c457d890b183e12a45d18b35209e3ee482d8a89139231e402e8ac307623ab2827c9cf16b635646138fdb212615c44e88fab165a25b41c58be119ba2e8c79e8fb91f46386a756ce01190935664e78dd5121625b41c58be1184e336460f8d59183a32544c58ead209e3b047f58a5f1f262d6c70a905b16063a845db82ad208e386c46b8465210641ca827c9cf1ab232547cb8c2713a2242c7f68c1d1d3a1cd44f3904f151e2a247dc8ca30d4a2d6c6a38cc90026405465a504f9baa273c61389d11ab23fb474e89e70e6a3ab460e8b95178e2f0464a87f11f2e336460f904f16b6414c4e78d59192a30748278b5b15723e5c562890b15221a944ba8cc91f723d3467b89a11a81414e82989cf184e356460e89d112163fb474e8c95209e2d6c55c89e70e6a1fc44c58f97158a2a446a3819317ae3b748238e331992045c237876112b6395c5554edd939e309c4e88d591fda3a7439a8c1d172a2f1c75b896d07162f844f38d47002629f43328c95209e2d6c55c8ead17821fc44c58f971c36323c0608bad1dba273c6138d59192a1f74536901f17e93b767dc8c7115ae3f8c4fc8cb516922aa2829ce1514be09d48228117057e377c6d68e13011e414c4e78dd51ab232546138c1f19b2385452f904508de0afc08b8ead1f2e242c76e8e11157e262471b8cc91512252c4be8eb9150e26047358fd91b51414e7dc8c7115ae2d0c6a3801314fa3f8c65a885b1552414c59e8c1f09522d047458cad160a2c8463c85d114cd2cf66808cef04e22ce434749f9939e064c5eb893d184e307c4e884a9168609cc6278b5921062b44719846f1b4e261c7fa4eb795b6035c626504f9baa309c4b6838b17c2279c39a8ead19b215c4104904f139e35646518fb9041225b41c589e70e6a3ab460f84a91d6e01fc0708c791d3e2dfc0098a7b13f22eb44e78d59183a32546518fb919ee1d8470087dd15762b745838c1f09522cf456d8f89139e356464a8ca31f7233dc2378117157608244b689e70e6a2b144858a91183e12a45948af512b62e146d48c1516fe2abc335801314f62ce44e0807f18f2416c7e349c1939e356464a8c1f14be33dc6ef808f08de368c08b87dd12ce38fc4e08d009f1332d426a8c8b00fe31e45818e9f162e420433649f9981a11d46474eb7939e356464a8c1f14be30746518fb919ee377c04787611c021f7455d820913ce1cd464584d512ee32d46828af516723adc5c2504f9c2a3d0c6a38e1b0026413c5bf8a68a103398c5784fc79682245c699829119e53ab66ea89cf184e27446ac8c1d192a262c4858fed19b2307c5878b5b1d5a273c6ac8c1d121632544c58b0f16b6309c4e88fed12da0e2c7e38c8f2102035c4fc8bad151a3e244e7890b151a0c7c6ac8c9512a238247fb4f899d3a3e2465f8fb915ea3efc65a5081939e3f1c6478d59183a32544c58b0f16b615c461389d1172a2f1c5e08fed12da0e2c60f908112162a2467b8edd057e1c8c64b8bad13922b6c74e873504123132840cfb918e23e1c7608a0321023e4a756ce1514be09d47608e9d19463ab47dc4fc7939e356460e8c9513162c3c5ad857113d61c547c38fc71c0f08247a14b0fa0de41da6acc9cf1baa25b41c58be117ca309c66c8d611c32424c63d8d59139e37546138c1f14be25b41c58be113a22c3c13a8ee70ec2381c5e090951c3227ac6b08be50a9e3364254811f14663aac485896d0716307c25483ab111e2d645d68a8d1d6a063c7a64eab9d5625b41c58be11c3228cc08f89eb1ac2242c6138cd9183e26dc627824720863754519811f151a3ad4597818f0ce62f1436f879f1fcd410e5d682690ce61b7c5eb90850da22fd2755cb591d562eb482189cf1466307c52f896d07162f845f2854f095208ec36f8bb717ae3be45428c270fca2fb45098bf4950b31e47ab8a6514b5410e33985a917ea2f1414e86d115a6284c8218e170a522dfc5a78f351df22a1463c4d599c2a35646ea8c2719b2385452890709ab336dc6138c1f17ea1c544f58a331ea61da41fb8d5b0a52362c5be86731f8a2c32528cc270da22fd2838cdd510321c5456289eb12162a444b6838b184e336460f84a914663d4c838904314b618b429481d31b1a2df45bc86730a4e16a41348a0d17ea2f145d6821f01ea163c70b8a8d15a635445288379189e30a47998c791c9a2af454d8b291a83045c6a0846e950b1f9450e4eab93d62b6c1348b1b20ae336a587c9cf212a309c60f896d07162f8470c89eb1ac227445398b0f1d562a144e4890a9d57122c4858eab12a22a146138c1f095229c46338b391ab231e45ef891317e92f7e4b6838b115230e407a821f184e28cc09c8bdf183e297c2458ee71ba203f43f884170c6a35dc6ed8b21169237ac8484bdf99e623e45ef8bf4961f3a7439a8475201224f40c98bd7161e307c52f8abb1e061d8470389cf03262f5c49e896d07162f8470c8475184e307c4e88a3320a23fd45a4906b18512c3e6b983ab189e28cc7fa509592da0e2c5f08e191ac22f6c5428c27183e297c4c5890b13a209d4773846f1b42408484a8c1f09522c3c7e885bf1e613f4660f8a5f0952376c7e88c78a12b41ec5e08bcd18e23ab65448eac979b242c4a880fd0f1e)) (q (ReplayFast.packedGroup 6 0x16bc6824d5992da0e2c5f08aff16063f3c5b14c778cd630546138c7717e931665cb800b182a2e927fdc9cf1ff5375662c8dd49a47273c6914fcf939e3f3a7e5c9cf1f9540764e7901c9ffb273c7fe4fed939e3fb2725c9cf1c9534de4e78d369f73273c7dc4ce1939e338270ace151ba92f964e78be49acf273c6b34c6d939e31b26cac9cf1b2937ee4e78dfa9bdb273c6f64a1f939e287a5e2cbc51ba9338e4e78ce29cfb273c4cc89951cfa338260ec9cf183932564e78c94a1273d844b6838b0bda04346694c9b9baa3d846138cd9165e0ce46988c9b1789418e51c8e649ec3273c7b08b3920c6309c84989891ab2242c4e8896d07162f846658dd5139e3d848318d59184e336463a8e1521262cb44b6838b13a233741558fcb13d63cb2665ce19183a3fb474e895112de332c6da8e1b157e2acc7dc8cb515ae3fba7b0cdd5139e418c6ac8c2719b231d470a9093165a25b41c589d119ba3d847e589eb0e2a3cb27b0cdd512da0e2c5f08e191ab2309c66c8c751c2a3d8460f898500162ec46098a511f79304e6ea89cf12da0e2c5f08e19130a002c6fb89e5126a29f46098bb1184e336463a8e151ab2274460e890b20c63fb474e89512126323c7b089891aea386c5d08ccb15fa26ec7c181d918722eb410f8ec70b1e2cdc5468a2f211d26166ea89cf1216418c61389d11fda3a744a890931ab2336463a8e151ec2262460f8f67172e2ab47dc898513913ef66ab8e87048e313a831cdd5184e336463a8e1513ce418c37b8c9ea0c737544f38c2719b231d470a8d591ec2307c49e819316ea330c7178ae9093a39841398c4e98eb273c4b6838b17c231d44f390931ab2242c8318b4920de29646b98c1d1f7a386c2aa840117023ce47dc8cb51512036c7e15063a12625b41c58be1184e27448318e0b0aee2fdc08e8da112da0e2c5f08c7513ce358470c85fd17e615545ed8c9f18ea17f45198d5914b2279c4858665127a064c6df8b7d17ae408454e852697e725b41c58be11c3231d42fe8a331ab229646b089e70e6a242c6588b8314a224f45ed8d8b16fa40845f98fd69ae71cd470c8bdb0aaa32c2831d0671552418c70c8d7317822f1c4e79093155225b41c58be118ea279c4c48d5917ca153c60f84a917562ea479c89d520ba3d6471b4d7398ea279c39a8b1f1ab2307c5388d730d4a0eac7dd849d189d418e4e78c751ab230747dc8cb50d4a2b5c7d74bf7939e356463a8c1d12da0e2c5f089e70e6a424c52c8fbd17ee273c4859063001632346a386a51f722a2455f8d2aa0c7273c5cb8cc31f722ab45448d2a97ef386c2aa840117023ce47dc8cb501b62fda695c89319093ef66ac8a5918ea309c4f38735146617f45fa8d4b07ee3ef254ecf01141931d64e78c75212626246ac8c2712da0e2c5f08c1f13a22a745398fed1782386456b89eb178e34ac005865d17623a9c7308c4f20c632ac71b896d07162f8470c8d591ac2242c08e8da11906047c8108bda953b3a746ea890b12a2424c6138cd90e323c346da8aa1153932ae4e790931ab225b41c58be117ca153c60f84a915822acc63c8ba905ea181c0768cfe953b36dc54e8bc498eb273c84989891ab22cb4485896d07162f8461389d119ba3f2c70c8fed1f723a7455f8951130a40fa82ec2f51ab22bcc613905d1c6224d467e8d3b0e722fd27b0cf61183d424e4e78dd51ab2309c4b6838b17c22f942a78c3319b2307c4e89093183a386463a8dd5139e25b41c58be12126307470c8d611ab2242c4a58c2713a22f942a78c331796387c66c8c1f09522bec2b88cab182a2ec459a8e2b1e7a2d2482d8bdb18f23e8c4858cdd0b7e2f345448ac312ce32141e988510d9238046e98da30e5e331448d884f188d331606d8ac3198a34e45648e3e979b273c2df890b1296309c4e8896d07162f845f2854f18662f2c70f8ec5131a1e3c5e6805d1c0641e456a4fa39c2a3e8c6ea8c2719b23854485896d07162a241d88ac312ce3d7c642865d10a21b247e28dd31b42368c5d6831f159a33147208c429f473b147af89510cba3f145d68fb312123e0c61c88f51e0132ae6ac8a5900163c446ac4c7597de2d8c5e08a7318ea385465589cf12da0e2c5f08e1913d635846ac8b2d12162f942a78c27183e274466e84a916462a247d180db0e6a41944b6838b17c238644f5800b191a17f464f50659e8241945d48ae9155a2bfc26a873318f201fc64583d30d9238046d78c3f1b421cbc61c86291a9624f47e28e61175a2d0c1d58acd19da2d644cb891b1d6541966ac8f67183d32ae5388afd1a5619747538c4f1956273c4b6838b17c23864695800b1ab22bf449a8a7d13762d044f58ad70cba39842548c1f1d4e2d646278d611f8a2eb46f38bb117ca153c63c891b20ca2adc5d482f50c0e3f8c67f8139012a2ee2832cad112da0e2c5f08e191ab2242c8328c83169229442fe8d3917b63a7434689511f6532ae7ab90649a57356460f8b971fd234aa63ac9cf14e627ac6ac8b2d184e25b41c58c1f13a2337438a8f2d14e23e8c39a82c31a9624f40c98e6116ea2ba463a8cc29e5b356460f8afd15ae3cb4730849d0cba313c2498cc29c8326fc7204f5f9ab22bec7af8c1ea12735644858c2713a22e545ad8bc715f6424c7ed8cab209e19b460a878300163ab47fc89c900ba38045fb8cb5043631a2756c9cf1ab2) (ReplayFast.packedGroup 6 0x369c5d6867b1a1219ac0038c1517a626ec7ea4e719a1a358479b8fed1f72313c7388e9ca0333d84632898b161e309c7ab8a6512da0e2c5f08be50a9e30cc4e88ecf19ee406483990409e6f309c4e8896d07162f845f2854f186637747ab8a6514623cdc82484df04e63cca632c7f11316254c111841f1fc2319471c495f9eae29946138d090cd62ec46ab88cd17e930a67b08c2913563d32614cec7057e377c2548c27183e31e466c8e151ec230a44af8c8f1b4626bc7cb8db71c86242c6478b8b1ec136de5a68db7195240d43f882bf1c26325c08b8dad157a309c66c8e15191e36746cd898b158a3d844b18bf5178a2a4c565890b12aa0ce45ce8e69169230843ee89c91e42256c46084d514ce00e44b4869f17fe35142464c219462309c60f8f5312da0e2c5f08be50a9e30cc4e88c21183e3d4c4b6838b17c21e4c8418bdb1f7226145d14c2197de2d6c1398bc1183a29c45ed87590272235c14e8d2518423462614cc7f18523a44541890b1c162d0c4b6838b185a25b41c58be11ac22f6c5d68381207130b66168c2713a230745ca8bc717823fb415f8c97183e3d4c52888d7048e355c1568bb716e629d47f589c916b63bb45384a759d3a279c2aa8a74985b30345d68c2713a230745ca8bc717823fb415f8c97158a3fdc74e8c710e6a399c75b820916b535d66ba8bdd185940e646b8a51183e3d4c6ba8bb10a7a34926bac2471aad3e5e55e898b1f2e3d3414f8e36a107235c24489f514b5423e4428e249d8f262c3f88ec69e47421c6d3c96d0716307c7b084a9155e2c5c5898bad16b20fbc6d350879606421c2328c771a11421e60f827f041e313a824cc2720922fd2647cc8f14ca3d5c3f8908715722c9c791846f13162cb46138cd9183e3b1c7198a5f1c2a33dc8479019210641ec5fa90491aea001a647c46f13161fc4763507b92da0e2c5f0907aa03325b41c58be117ca153c61389d1160a2be480c508f92da0e2c5f082b108ca41ee83d8bdb1f71350e60f8ecb14b63c746275083984e336460f8a5f1c2a119446b8ecb189e3c74841508788de33dc3f890871a86309c66c908f191e3854484846f131628547638aad147f0ac47b08953183e319c59c8a3f0562091c81c4a3f9d96313a843cd43184e33648478c8f1c2a2424237898b13a225b41c58be117ca153c6198c1f1ec229c45d087f11e9e3fcc5e08c1d1d8e421c5ed8bef171e119463b8c4f01da321a6a1cc2719b2423c6478e151e4625b41c58be117ca153c619846f131627443f88a151d8e2ab482090738562309c4b6838b17c22f942a78c1f13a241cc74e8d43189e09cc51f50738562307c37b8e7120e5323e2378c1f14be4112847c46f184e336460f908f083e309c237898b168e1fc47638c8f17e9423e70a8a5f20893b1e60f84a918f23e4c5e74f239f2e3324613846f1cea307c7678f9315623c8c5fa8f4f191d35d65e989ba991f309c4e8896d07162f845f2854f1866377466c8e1520820ac4824800717a626ea791c46f19ed41261588c1f1dc641246434e7185623d5c61386f71e3a355c4668bf4999b333468b4de19b0e39c46f04ccd97a6001a70ec6a50e6a279c6a34fbd96063b4a7d3caff1da925ce6c78b7112e53fbe3b48f469c173d8426c84a9183e32a463f8b59159226b483f8c3d1e9932a681a8a3119523d327b6cc7b174132a681a907f1ec2309c4b6838b17c22f942a78c3319b2307c4e889ab159605d47348bf508de1de454d890b195225547b68b410b7e0ec421480211c2a3d4c7058c27183e33642df8e151ea60ec45a0896d07162f845f2854f186627441198fef1f4e26345d08fbd1e6d382e7058bef16c638745e08b951f9e26345398c1d199a3a746b08f670dee2eb46208f229f7b2bec63d4c13966a26165db82ad2021382e613896d07162f845f2854f186627445608ab717de2d8c5e08b95175229c460e8e0b1ac132a663f907f19523d8483f868d1e5a3d32654cca913862b2c7a64ca99ec2242c26c895520fe3d344d58ca8a02308cc1fb8d549e5b26ac7964c4b8e4235524e1cd3913862eea5cfca8d173d38767f78c27183e33642df8e151ea6008421483b1168228c463f8e1d20f6312c7b0896d07162f845f2890b20223d8454d846f1e5a3d32808cfcf18f62d8c65a8aa910b6404414588c1102e2a646d68cba9fdf309c60f8cd90b7e38547a9842907622d045188c7f13a225b41c58be117ca153c6198bcb1c3e3e9c5388b9b174230746b08bad0fb22acc32e8687184e27445e08bc7183e33642df8e151ea62d047b0896d07162f847888d251f9e1bdc54d8e9d057e325c7f94fa7960220b47458783182a3e9a625c96d1c16358460e8c9520ee2d6a705caf707162eb46798ab315b2010c0a48d28a0f72ccc613896d07162f845f289d114e22e845e0907b18f538766138c1f19b216fc70a8f53004210a41d88b41146231fc4b6838b17c22f942a78c3313a2387457e8db5199a29c43058bc11c162aa45f74e1d9ec2309c4b6838b13a2330c32e893514fa2acc5d68e1d1ac230744858b5b1742255426c88e71a5238dc5478c4a95672c6c3ec8e64999b3d84613896d07162f845f2854f1866274457e8db514e2242c4608bc117de404442d8a99199936d64b6838b17c22f942a78c2713a22bf457990189e5b2b2c0ba8e6898eb2b2c19c8e689997))))) (q (q (q (ReplayFast.packedGroup 6 0x25b41c58be118262f6c46b8f551d0e0ab46208f66936b3d844da89ab1e99401e37b900692f72ec472c4c999c4a388c0058529193126d64da8f61121631d47a6506992162a245288a3119373d844aa896d07162e2c6d28bad0fb20e0464d49b5984e31fc5f3896d07162f845f28cd913a2047434689b51c2a41a44bd8db51f9e31ec5d08af7160232d45548b6292f7309c63f868d19b226d470a9069121204746548c4b13122b0471b4db5984e25b41c58be117ca153c61989d11b6a2bec57e8aa912f536ce14e8db29897309c5f3896d07162f845f289d1182635845ed8c4b14b2291463d8d231742420c8098d4d1d39312e6138a5114622f9c4e8896d07162f845f2854f18662f2c70f8c4b14e6348c5cd8bc11dda2fba625ca5118263584518896d07163d848338c4b1ea9404e7b0890b12aa2634421871916ad420e4b6838b18963d82833ca51182635844b6838b183e3d847b3800b17623a1c625c40100ca3a7461c87191e553bb67768c15176e002c1568c4b1c61316661389d116b631645d05069958641a47a64c13984e28c45f38c1d192a296460949b5823a309c5188c1f1ea626d460e9067182604744c48ac11c6d304e5ad8bf50f2608cc6095067984e30745ca8be7192a274457d8afd16c6419c5d049b58d1a04746138c7f19522f9c4b6838b17c22f944e88d6117b626d48419067155236d463d9013174126d663f8ca912da0e2c5f08bdb11ae294460f8f53146226d47aa8e87055a3104763508391ae294460f8f5314622f9c4b6838b17c2420c5568c27183e3d4c5188c7f12da0e2c5f08be50a9e30cc4e88e8715f62bf42948bef15662f045d68a7104fa2b344e150839f9e2d8c2b890829d8f3d9c60f4f5597ce25b41c58be11f9e3d545b149b5823a26245608e3699bb3d9c60f4c8f91ae2ec45fc8d551456346252fcc1d16b62e9460a800b1e2130a60038c7718823e9a63bc96d07162f847e78c7716c53c1606d88931a0931362aa8adb0e6a31326efcbdb16c630745ca4d339a1229246994be797ce377c7828c1f1852297c6478f6119ba26d461482750fe2023c7828ec714ca3d5c60f8a5f206a3abc2d78a311682317459c8d8912c6323c6cd8c291ec2143c5ff8b391d8e40d47828a651eae36745a58d571e9a14a44d58f351216255419c83ab0d5536266c48b4f190e19ac5d88a5a936b26d46c38acf1e992f9e60f8c2914be4112782cec714ca3d5c60f8c2914be323c7b08cdd09522d0c2f4877d16b226d45188f3501ce16bc82282751e0a14a426f81171682321c5a78be716963552763cc1f1852297c647898b158a3d8466e84a918f23b1c55e81171b5a36c43f882751216251c54889551c023d242f4877d136a3c142d786351cd13d266148c1f14be12a463c8ec7157a09d47008f6112aa2a444a387f11bbe023c08b8db11b5a323c4c58ac51e923abc2d786351cd33d344d58acb067239a45ce8da50ba22a645f3836d088a32ec4ac8f6e9e93307c7b08cdd1e9138066ef808f0ec238047b08a8900fe322c78289770efa33ba7a4cc7f1e9226d27c9cab309bd30a66138cd91c2a262c4b6838b17c22f942a78c33183e27447b08c2916a63e4c80c890b01fa3d844a98f570fe2309c4b6838b17c22f942a78c3313a23fac73b8ddd1f720ac4824800717a626ea7dccc2713a2323c7f5896d07162f845f2854f18661fc47b0895301fa39dc6ee8f571f7229c46b08bc117de2e9460a866b1ce2342433d8f4b1f662eb280cd01912163cdc7a58b0f208233dc68682bea08337748204f379216307c7c990191eae2d4c2548f371ec2242c6138c1f1f2640647ab8b5313a225b41c58be117ca153c6198bcb1c3e26dc4d689bf189e3efc7618b9b1d3a1bdc78e82471aad3efe80c8c8f184e25b41c58be117ca153c61989d11f7e309c4e88b031a862c0c7b089551eae36744b6838b17c23584738908712be2f6c59c87691d19350e7f68d431d393efe5f78bc114e629c474e8cf71a862be47df4f3796b228c45898f3713162cb461389d112da0e2c5f08be50a9e30cc5e58e1f164e3b0c5cd907b1d3a235c7494f379e6e319467b8af916063efa632cd0909be09cc7994c29991e1fc46138cd91c2a262c4b6838b17c22f942a78c33183e27447b084a9185229947ab890b12aa31947338feb083e38e415f8c971fc2272459c8ddd147e3d2c7dc8b8f1ac2313c5ac895f135a369a733c96d18ca309c80c8f4b12163d5c53287f113162cb44e8838b17c22f942a78c331796387c7338ae9155a2be45818e331f7e3ee483d8b9b1ac2235c74e89e71e36327c5bd89f91759399e61390191eae29946478ac513a225b41c58be117ca153c6198bcb1c3e350c74e8a7317363fb45e08cf71cce35845ed8bef11ae3c8a761cac51cce33da738cd9f1b4225b41c58c1f1ec212a458b8b13175a2d64789c00f151a3c4a7dfc98b158a25b41c58be117ca153c7338a8916c63efc5d44f4b87162f845a084650cf61e045ed8c0d175a33cc7dc8a8b0f762aec67b87dd1e95350e7ab8a65184e307c37b8ecb17ea313c4668f1d1aad3c8e79189871a8540667ab8a65160a0ac4824800717a626ea632c90b184e2994647898b183e27447b08b0f18ca406415f8e711eae2994613896d07162f845f2854f1866307c4e88f6109520afc6ef8d0d1bba3cdc5ac89ad1d86) (q (ReplayFast.packedGroup 6 0xe2c5f08c2719b23d8459c8d011c2a235c5ed907f09b20ec456a4d019ec217a448d807f01b634026c1cd611ee224247b0890b12aa12a46138c1f18f232a45ac8ac9135a2f9c4e8896d07162f845f2854f18662f2c70f8cd91b06358472e8c2717ce25b41c58be117ca153c61989d119ba2fbc5b18c3712163d8400784a9184e307c63c8ca916b20fbc66e8f53159226b46278be712da0e2c5f08be50a9e30cc66c89d117de2d8c5e08fcf14e629c45cb800b1762418461388cd17e941868308a19178a3dfc6ab8b4914a239bc5ed887f173d41866138bf4986f2f047e78bad14e629c40ec8f7f01ae30da6c1ce150bd2246c6c18d851c1e316c77f8bad20c22ce47058bdb14a2047c2008065075e30e459783391ef62f1474e8a2f163a348c5cd8a5915fa3262830ce5d184e307c2548c791952313c5f3896d07162f845f2854f186627448308bc1178e2fbc7e78ddf1eda29645d28c15176e002c1568e3114aa355a830ca7114e639747b88909184e2f9c4b089d112da0e2c5f08be50a9e30cc5e58e1f20c229647e7901316c63b1474e8ddf142e2dfc0098d48a0c329c453984a9184e307c63c8f6119522d642f489ad1592246c6c18e5d1ee224246278be712c227444b6838b17c22f942a78c331796387c8308afd1216309c66c8b9700162ec461e8bc5145e318a830cfcf20262d8c7628e9d1bbe3db450b8f5516fe280c0098c9e987b3d84613833917ea30f44668b491aad39767b8811d0952307c72e8c789eff35847b889091ec2242c4aa896d07163dfa66ecc27183e12a463c8ca9189e2f9c7b68cdd119a2fd266ecc271bbe307c7a98d611ee224247b0890b12aa2f9c4b6838b17c227445d28c15176e002c1568cdd1aae348c7bf4f6d92da0e2c5f08be5184e27445808afb1ed93dfe37b8f7f1d39377e613904c9ee33d842548c27183e31e46548b59189e2f9c4b6838b17c22f942a78c3319b227447b88e151ea6377c8308c7520c23d842548c27183e31e46548b591216367c66c8f711c2a25b41c58be1151242246d28f610952309c60f8c7919522d644858d9f19b23dc470a8f53189e25b41c58be11f8235845d68bdb14a2235c1c08d7517e93f068308c27183e33647b084a918f232a45ac8f711c2a3d4c5f38c9515f6413452f4da596c62e5460e8d6117b62eb46d28b1d1f8136967b0890b12aa309c66c8bc50672369263aca7117422f0463d8bef184e2fd41198b66a1132a244aa84d91b493f065178c1f1ea6294446b90891f8141862548c1f18f23d846548b59135a242c8308c751e99367e6cf8da11e25377e4858f610952307c63c8ca916b226b46ef906118ea3d326efcc2719b23d842548c1f18f232a45ac8f711c2a242c5f3896d07162f846ef8a8d136a35845d681d91732309c66c8f610952307c63c8ca916b23dc470a890b1bbe2a344b6838b136a35845d681d9105a2c04758907f1e5a2f1417f8a170cda30546c78b710f06035c6034b9996c63f3c57e8cdd126a29f44dd49b59646309c60f8f5317ce307464a8b5b15fa413462c4ddf9ec2242c4aa896d07162f845c58da509b23ac409c882d1bbd3ac66138c1f19b23d842548c7919522d647b88e151ea6242c4d68c4f17ce25b41c58be11d6226d44b6838b1d622c8c60f8f5317ce2e6460e8c9515fa2d6c17f8c58936b2fd45e28c75169226d460f8f5312da0e2c5f08afd19ba297c49a8d6117b629f470649b59f9e32545b18bdb11ae35d25cccbe11ac22f6c5d688d717313dc64d68f709cbb418456089891c6d35f672e8d7c96cf2bec76a8b671da532a663f8ca912da0e2c5f089b520c22ff45ed8c2717ea26d48308bfd1ac236d44848b4914622f9c4b6838b17c2336460f89d11d2a25b41c589b520c2309c66c8bf51b6a24245a48a3117c22f942a78c33183e274452c8ccb136a2d2451d8afb174a19b45db82ad1411332e5f7890b178229cc6658a73121604e42aa8a7113923a72665cccb1d3a405c5388afd20ce3d9c70a800b0eb2323a74acfcf1a462d8c2448793175e2edc4c282ad1ea6385484183f7199d332e2008e87055a2dcc6a45017921227224c2ca3113092ff65f38c1d192a2ff46094db5936a41845a48c2718fe32a45f3896d07162f8466c89d11ec236846da8e15109e405c6098d6117b6332c6138bf514b2405c4da8b491462307c1fb8d55055a31047b34ccb9f9e348c4858bc716c63bfc5e08ba51a6e12245d68bb70f062fd414e8ffd1d3a332c5a0863500fe33cc74a8a70971b0fdc5c65017984e33646da8e151b4226d48308b49146225b41c58f6115d6405c52c8afb16c62e544858c1d1dfe35845d68bf507ee3554294807d1cc9405e6138c7f19b236d470a884f1b4226d48308b4919522f9c4b6838b17c227447b08fcf1a4632544858bc716c635845ed8eff17822c045d68a7100fe332c74e8401202d332e7b087191086404c6ec8ccaa02f12245188c2713a2405c2448c2713a22dcc7fd89e31ff9405e2b88baf0cda0ca45db82ad1ffa296c52289cf202d36d64da90611692309c63f8ca917ce25b41c58be113a236d45748aeb20d22bac5748a31184e25b41c58be117ca153c61989d115f62bf45b18bef172a242c5e08c1d14e235845ed8a89193541a67e78c95178e2d8c6b08bdb17822c048348a709b6b307c7a989b520c22d2463f8ca91462) (ReplayFast.packedGroup 6 0x39746b08bad03b226ec5808afd18f62d6a7abc90b12a21a446484e5d992a30747ce8b5a984f309c60f8e5d1eae29948378bb117fa313c5188d5507ee2fd25fecc2717fa2f9c4668bf497cf2f9c5a6890b192a41bc5d88d591312309c72e8a651eae25b41c58be119b23d846aa8a2f17ea2f144f68c9317b52d368378bb11ab226245a68c271cba29947ab896d0716336460f89d11ec212a457f8e871672412472e8aff183e304c0038c411ecd304e72e8aff184e29947ab8cd9183e304c6278bfd1a162c545e29093209635644c48e5d12da0e2c5f08f6108ca2f6c649890aa127309c72e8aff20de2ec45328f5714762ff46858b1717ea23346aa8a0314663e9c32e8b751b2228445778e52a09330744858ba112aa3d9c49a8be32096304c8248b41212617b40868c4f16b238545fe89ad0bd2342c58a8bf5178a23346498d55181a28cc5d683af205a2cea609cc1320dd3a1e8378bb11cba29947ab8c1f1aae3a1c1238c4ea0df397460f800b0cd641bc57f8f66a0df35645a68c271cba29947ab8be712da0e2c5f08be519b227447b08c7b192a242c5d08d61160a41248258e151682424c2f6810d17b62eb483783c5171640126accc271cba3d5c5f389d112da0e2c5f08be50a9e30cc60f8d591eaa312c5398d2317822fbc5d2800b1ecd312e72e8be71ab2309c532896d07162f8462589dd183e304c0058f6693bb3f3c4ee8b63130a2fd2625ce5d17ce356460f8c4f18963d842548c27183e2d644d6900d16722d3472e8be712da0e2c5f08be519b227445a08ad1183e27fc6274ad198f632544858ba11ac22f6c4aa84d90562043470a8bad0bd22b446cf8a8d12123144809887f0b463a745d38e0f0bfa4092625d04b0cd630544ff89dc9eab39747ab8c1f1eaa30545d889dd1d0e27fc6274f559cba29947ab8c1f00163d546278c4b183e002c72e8be71ab23d9a625c9dd176e0ab46254ba5982a2e92625c2471aad3d5672e8be71ab229947ab8c1f14623d9c7aa4c13984e39745188a651eae2ec46aa83f717e931fe5148d0a93bb39745f38d591eae25b41c58be11f9e2e945b149ff984e39745f38d5914ca3d5c1238fa718c21274005893513fe37cc5fa8bfd1c2e244c4ee855ea01b2ce472e8be71ab22d346138a6512da0e2c5f08be50a9e30cc66c8c1f13a2100446b8e9d1c2a40345998e5d17ce35645a68a651eae25b41c58be117ca31fc5188b131826312c6b08c970e320a1c62c8c7b138a38c46848bb1000e35546208e4498b339745f38d59169a309c5328f5713a22e8462c85ed18ee3422806cc4f201a39745328be71851403682585ed14e22e845e08c7b17de3e9c69b800a938b25b41c58f61168214bc4e2846117592d366138e5d14ca3d5c5f3896d07162f845f28b4d18f640347128c27200639745328f57201a28c452d8be7169a242c544896d07162f844e88d231ee2358466c8f6120022f6c6b2908311ae3852712cd5916b62e944c28bf4a01b12a46138c1f16b2313c5f38b4d12162a247b0895512da0e2c5f08be518f63dc46b08e5d14ca3d5c66c900317fa40347128c27183e313c5fe900d09522d64563890b15123d844aa8a911ee2358472e896112da0e2c5f08cd9157e40045ed8ef3155e2c5c58a8e71175a2f1408e893919922a1c6be4ef397fa309c72e8a651eae342c3358bf5119a27b2712cb5b174a30543358c871a162d045578b17162a2eb45fa8bc507de24e462188cd2022168c6ab8a331c1e2ce47ba500d97ce2d344858a891ec225544b6838b17c22f9463d8f711ac2309c72e8a651eae33645758af91ab232d4800900d17b62cbc0078339175a2f142978a2f1c4a3bca801cbe7169a242c5448f6112aa25b41c58be117ca31ec6138e5d1eae3364294900315d62be46ac8cb5201a2cbc19c8bc5145e388a801c80b17c60ab45db8be7169a242c544896d07162f845f28c7b1cba3d5c7b08ba520962d6c5a08abf200632125a6ce5d183e2bfc7b38e5d15fe309c5328f57001624d45d88be3169a28c45898d551a1628a45fa4b4d9cba2bfc49a8be320962d040058bb10636309c5a68f711ac229947ab8b5117ce25b41c58cd9183e3d842548c4f206a2d644d68bfd1a162abc58b8b15175a2fd45e283ef1516233449c8d5718862ce443f8c5b1bae2e9c397849d1a1e29ac06d8b4519e12ff66138e5d0a222fd2825cc271cba29947ab904b183d3dc66138e5d14ca3d5c5f38c1f192a2bfc7b88e5d17ce325457f8c1d14ca3d5c60f8abf156a2ff45ad8cb5189e2e9441f8a589ee33dc45a08c79126a2f8c8254c799cba2bfc7b38c1e9ee3242c5448f6120063212825cd09190e2c4c8254e319cba2bfc5328f57183e002c3358e311a12321c5898a53189d296660a800b1c6139765f38e5d14b23dc4364868d12162a442548c1f18f232a45ac8ac91ec226b456389611b062b0c5448d010bd2246c03f8d85143a378455580db0b66322a680cc2719b2340470a4a59983a325452c8b5b1bbe2bec52f4d01984e12a460f8c7919522d644858f7105d610c46c18d011cba2424627896d07162f845f2854f186627447a9827d076229445ed84890aaa2fbc5e08a7313923a727a9cc1f095231e47b88d8315861b244858a89190929464b6838b17c22f6c5288c27183e3d4c6b08bad07022fd4466829d1aae2f7468c4d0192da))) (q (q (ReplayFast.packedGroup 6 0x2f946718bfb18922a3418f9037137e314276dc51120b23b6a4ccd013133226544e24c1b90a63ef4581867b18352bbe3c1866b1a2e2bbc6634e0593fe2af44c58970932f27345178d9497ff2f8466b838b0a1e2fa2553c2091a912da639a8b689657309c5658a890cc21d1459549a595462a9c4d24d5f87ee2bb24a4ce0f20262a344aa894915a624e44d5846116761aac6af8c1110922ffc70289969577383c5518aa1188533d631f8cf4974331ec5ad4c1d939a15ec31f8a1e92a7348c4a94d619ac23fb264aca3314b631b41564fed9fda325460e8abb17412e1657a8b849743307464a8ba11fda307467b89a119462d6a5d0c9cd189e2e824d0d00d192a262c42d8e34a05f2bac8174c7798ee336267bc9ff139a325460e8cb51fda33dc5d090158d4a387456b901500252696613900d134a268466f4abb939a2aec55c8ba119462d6a7c6c9ff1f1932568068fed183a32544f38fdb16b6420c80689cd1fb62d6c4f38a070d4a15544eb89d519922e8465a8abf15e6086c7a08cff1416002c32e8935063631045a48c8d176233f464f8cb30bfa2b845728ae31cc239ec6b38a2f201e37e403e86331b9202046aa50839e72332465a4e7b915628227f6cc1d1fda39ec5ad4fed939a348c8068c2712163fb474e898d210625446b28b571a7a2ce4363873d1c6a41bc7248ea9153e2d2464a89871e0e31b41568a5a9cf7420c60e8d651cf632d47c889f3192938e64ff8a151c722af47b88e1505fa13fc7424e7b9aca3ea460a8783105a2b5c7f15083939a3fb460e8d65210632545038afd1cf6348c4e6890b1fda3a744c6895112de40344e68d6512163fb460e8e9d2106325457e8cc9196a3e2c4a88ef305ea181c67f8f410016197410d8df3126a29f467e8fb515c63f8c4e98a2718262b945d8831b184e26344a88d7d169225fc4c38b39169239c4825497f92fe3dcc7978a7f1baa2a94563838b03b23c5c6b88b6117c2334c51c81ab1c3539ee5ad8add1f5220b43368c1516fe39ec0058e6315ae3fa46618af1148635ba513c9cd176226746fd88ab144e28224bfcc27139a2a7c550897f1ae2157c5978a4f1452372451a8d949afb40345058ac114fe37541588bd89ce33d1452d504ba09623d452d4ef39a463242841c41f1d39359660e8b95178e3d82800ce151ee32f6466c50039c1e31446218acd1d09389678f88d71aad3ff67228ce09b7b383c4e6903117ca08cc3c9890b04122ebc5db82ad1b7a3bfc4b68bfb19c60a747fe4dbda0da338260bc82d1602305c6de4c299e8a402a743c9eb15b63a1a7e9cc271fa6386269fca331a7d31de6298b5d9b2e2d72722c3f71466355435787251ad533ae39c8cea9c632c4c1078d08938b255419c86aa98b327346138fab1742409c74e4c978656309a812c87b184d383e12d8c26974f1bf46135013880e309a6cfc0c7184d27fe46e8c2695a317fc613500d8246309a4eec1f5184d348e3488c269cb711d472d4ed5939a2f045398c9f1d3931b66208b969cb727a4804508b8ae2422a805c3ab13d6330c51c900b0cb928e651c89eb0756396a785cc270d223c2a5d2cafb174a27346368afb0cda30540058ed51a463442636cea1123a214c6364ba586523a84429831b17ea3cfc6614d23982a002c2b08cc29dab170476a4c8b958601fc06d8c8a9eb715c47a14fcd9512036c7e64e7f982a39fa7efc9931fbd3e7e54689511f3d35666ac8e9c9fff04e44f58ad71d7a3ffc38a8f5b167d312e57e8e8a9eab0bd467f500595fa330a681cad71a0539464f58e50971703d4816c58f194930365f2854f1e1d34de4e68afb1a6e2d660058cc2a097336470a4dc585f215d46e2506385ba418a608cc11075d3a3e61388dd18a62f6454d8b5c982314cc355507597d240c483a90369b2f28ec5b04c1f946617f452d4ee59dca307a4d9c9b3183d31166229037080e365a622c5f3188a12a47478c109e77307c04081431e753d467a88c1e9dd73bac60f4c319862307a742ce85183d39665898a3908363962682caf3134d38ee55e89931c753abe2d78eaf0efa341269fc9eb1b2525ee4bd8d549a673e9c57f893517c634ca7b0cc270d22242c4e68bc114e63d84538503397d234fc8195093984e25546908e9913462eb4797838a9ecf2fa46794c1382723f8a824c7351a8d3a1e4478e4e982f305c7454e29905a1e4c714497192e238ea4e8cb05021a3422649c3f71aa925c64b88e329ec3272474e4d318756418a5b7cd0916de34c26acc9510e323c325a6cad70d4a345a681c6071d7d254e4a987191a052f9e288827f190d3e2e303821b1f163d024edc6a515ae279c661800b126a323453e89db1a8d313e61388dd19ed2ff66138123131238d2787cbc7184e048c6198f0ea0df309c0918989158238d2588caf901da342a7d6cfad0bda04345884a65893a38ba5b6c71513d62db24fbcce318f527ee65b8bf492db25b47978f792061251e4a3890a9f5f33842a74e5d8af632dc5fa4f91984e23747c84fdf956206d47ef4fa193d61c547c34f57939a242c5e0896512a21a44540838b1eae38544c689c91fee25bc5388fa1192a30744f98b5a9f432b5c5f0890b12a22f6c1118e191f4239724f9cafd15ae27cc5838add0ae220b47d28faf0cda0ca460a89fb00162bc46618fe9148627da72ec71513d62f845f28e610292) (ReplayFast.packedGroup 6 0x2d046594ae19e5e27ec330908313b62fbc619854f17ca3b9467083f714662b8484189db17de30cc2a78ce11e5e19847728acb0e8a397c4d48f41168216fc5f4876916d92b868188d6d18c235544d9852910162c4c7998be3168616d46848bfb16822b4c5468c42996735b44fd8ee507ee31846aa89b310162c4c5f18cc699fb25b46b689ab13f63b944cc83f71da235541568c41198533fe4b6908313b62fbc619854f17ca28cc6b689fb1dca0fdc6308d55136614a45d88f331cb216d459dcbe916762fea7a0c9c318ee25945404c3b8f22137c6848d0b0e5230ea576c21b0b1e2bb24edc90b141e3cba4ebcb170cf6331a66fcbef0a9e30ca79fce9b17f5420e4b28e79210640c479f8bc11216337c77e8a711da225545398d6d18da0ab47388b3913ae259473c90311e7e2bf44ed49d79d3a26344b7508399be3de47974cdf92ca39e45e08cdf14e22bf47a2908299bf337c818890b16563cba841ccdf2062242c6788bc114e6242c5388c6d1986276c15689351d3a29f44a88f9f12e626ec7c181d918162fec7808e1899e32a245618f058762321266fcbc114e6259473c8aff1e7e337c4b28e791e7e2bfc5918f611986279c005865d191a327c59c86f70a8617f45f48e191126036c66b82711e0a33c45a189bf1e6a40da66fca711986276c49a8e9d14fa25cc15889ba93432a341f78c50a0771da4519877f1ada40ec64389b309be106c79a4f2993f61da4519877f1ada2c5c33d8cc72076137c55989b29adb0f644fd4e31982a19ac5db8e311ada2f9c4fd4ff5955a3d3c57f8af916062c1458f8cd51e1e3d8264bc6af0e4a26ca7d6c9651f5940364b28fad9cf23a0c8224e2192162fa4421895118cd28be00381bf162a12dc5178fad1c413c4658b810d198e27ea697c3d91466296c6aa855b119a3cd46884d338b8234ca4b9cbe9121625446484b7194ba2dc45f28ce112920fdc79389ab067226645fd8dc7138a40dc56c881116862c6c4b98d27096634ba72ac6d113f53b967a2814301023b9473c502d86723dda785cac114160a7c7974a8f92ba3cba729c23313f5274e0a180811a21319e38c8c669f5740c455e8f4e9d8b057c4fd494b92161224671854f18662f2c70f820912963b1474e8fab189e31ea6b1c90b0912338c2a78c331796387c4168209129631646b1848917b62f841c5890b19c6153c6198bcb12ca39e470f89d313b2252c72989551ae22a245478ec51e163dec4c6871912de335c5f48b391e2e39548164e5389122f6c5f0838b1216338c2a78c331796259473c8e1f129633e45478d7112ae25447628ba520622b0c6428ce900fe2fec5f48adb111e3c5c7298b751e21358e63d897912a2313c76249799216387c4a58d7115422a244bc8ec49cab31047884a8f95f6242c2448ce30a9e2f6c5f0838b18662f2c70f894b151e2a345448bfb1d8a3c2c4f5888f0e3239546b18be91b92124c805502598b2409463d4f6789123e3a60dcb171835415636890549c1f40c4819ce8f004a365a608c9fb1cb214444d94b3584662cd2812c98b204a3a746088aa112e1409670f8c4f173530464a88d709ab33b347678a7893ff0a7c5608a0a9fdb2b2c330874512ca397c4d490369fa73f4c7f649dd891230543c18b011d15322e4ee8c8a9f9b27747e64fdf93fe3f7a7cfcf9f184d348e6918d58a027404c6084eafa04a3aba71dc9ff1c7535866b08e0f2065424e8498d6092e327fc4b84f05a04a3c127f0cd231fc12f3e4ff8bce975b35845d680e10f2e3d9a5d6cbad07162fac48b8be89c6f403471b4a0ba01a282a4e1cc9713853b3e4ff8ece985f27346174cf399e6358281fcd23207d37764e68ddc953727fc54d504593fe41124aed00d12b9408e8118c269ae735cc7f64ef19de2309a690cd21184d2cee7078b3a9dff383c77f4a0f941e309a7bbcf77184d253e4a78c269d373a6c6134f799ef2309a7fdc9cd1ff527be80689ee9347268c61349cf939a273c7fa4ed9939a3b625d3cba71e5125e64ff8d2312f13eae4e68faaa03b273480e4eeb9c1e3baa73ac9ff1ce93da68068f689c9727347254bd597aa3fb250dca1b184d3d3e4ff8f4e9fef348c7fb49c99a4627227f9cd231fe53e0e6918f829ef7348c7bd4f7d9ac2348c7be5027a04e309a68dcd611a36309a795cd231e55406e4ff901a9e2b3c546134cc9a01a332268ecd1d184d3dd68098f749ee73dcc6134efb9df6309a77ecefd184d2ef66918bbc9e1b348c7864eef93fe3bba773c9ff1dcd319e6918c669e4f3c9c6134ea9a01a3aa267bd00d199135c66b88c269d333a646134e5f9cbe309a51eca3d1fd9302e6058d6094cf2eb46b04ea59d4a309a673c9ff19cd386670c8fec99f333e47f64ce999d2309a6b3c9cd1acd36564e68d949bf727346fd4ded939a37b250fc9cd143d30e661c8d6097b72f6c7f64bc1939a2f0270fc9cd1c3d32164ee8c849cfb404c73e4d7b9af6309a6c0cd81184d35e66bc8c269d473fb47518c269923348c648496f9a4625ba64ed00d193931467078c5095a32b445334e47a01a391a637d00d1c6d38d68068e349a73325c69c4e3393fe38ca50ac9ff142932865688ca094c3325c5304d13992e344a621ce0f188533c68128cf09777325c5dd4a1d992e28726cfcd9f18dd31ce6cf8c72938b404c1d75059939a273c3c34c499c1e)) (q (ReplayFast.packedGroup 6 0x33fe4f88cfea06740cc7b849cb813a3e3267fcbe50a9e2f045398cff15ae272c74e899312a6242c5e08a7313963a744a88cff15ae2f947bd8c6f19fe346c40c8ffe9a3733fc09c8d1b178229cc4e58e9d1326242c4a88be50a9e25cc1c58f7d18f6107c7a78fdf1fd63f843f88ee7155a2e845b18e3916a62a545d485ed0f060bb430382f5129a37fc61c8c3511523a5a7bec9eb12162f045398e9d12a22b5c5ad8cf71efa32d457b860705ea2e4c6098df514ce1e0c5468df11bee35c45068b2f18013dee5ed8f9f1fee324463d8b5b19ee283c65a8dd51e5e2bdc38a8e51071629f453381d91375254e70c8ff317b6254c5e08a731d3a242c7bd8ff718f53dee3ac813912162f045398e9d12a22b5c5ad8cf71d3225bc7bd8cb516722bdc30382f51fc637d45e98c39181611c41c580d71a4a2a3c3bf903092a725cc1c589530272242c4a8841f1fbe3fac7f08f2b16c62ce461c8ba9043e03d42c7860705ea3734652495398f62d6c67b8f7b196a30e457b860705ea37d268dcc6f178229cc4e58e9d1326242c4a88cff17ca3fcc5ed8d1b178229cc4e58e9d132603f44a98cff12163fcc5ed8139177a31bc4a88b2317ca25947a78fe115462ab45508ba11672068475e8a951ac21e0c5fc8f949a3731ec5ad8cf712de32d459c8af71a363ffc4b9838a9327264c4c88e869c77107c71d8ce7004a31da637cbe513962d246378aad174233fc5e08a731d3a2a846be8bdb152a05245f289cb169231bc5d08aad178229cc74e8cff13d6242c4a88ad71cc23a9c7e287151a2225cc1c58a671f3e2f6c09c8c1d12a217b47b88c911c29307668b878305da2ec460e8f711c2a319c59c8a33139d35f64c6890b12a235c47fb8c9112de198463d8b3916b635f453f8dd51e8e3c945ec4a95978229cc4e58e9d1216254467f81391d7a3a2c2f68f71207e3852693c6070bda349a637cbc114e63a744c68f4f18f631bc5ad49cb99fe2b5c5918b0713962f0458f89e70d4a1cd470e8c71202a199449e8013032632345a18a951b7e2de46c58b7d14fa379c5eb8fb119fe38740098be314fa24f46c886651b762f244e58c8d202a2a545918b1f178231c439a86a515ae2c1c6028b25160a32e45a689df021a0ac45088a3b162629147168b0915e23a244fe855f144a31fa592cc0519fe38745918b1f178231c45a18b730e6a2f94592894707162f545f28cff0e6a2c8c58f8bc118e2301459289470716242c4aa8e1d16862dcc5318f7913560ce45ed901308022e2c61c4a639216375477f8f2714ce01f45b08a7e97ab3dc45ec8e1514fe242c4aa89ab067227148098b39078a30e45c58bda9f6338641d58715111e3ec45ea8dc914c629346e489b91f622de46df8bc90e6a1a9448584751caa0e2c5338a8d1b8a27844ef88e719e62e444f08adf0b5228847ee850521012e465c8900116fa141441b8af113fa28042af880914ae2eb2800cfdd165e400c25788492001293651985fd1ab629345868809141a354445b89e11e31298e5918b1f178231c41d58e1d0cca2c1c56b89e70d4a1cd480a893d1792004c53e8dc917aa064c7d8888f14c62ccc58389e71c3a199449e819316462c7c5e08c7107563ec4447871517ae004c6f38a7d0d4a2b5c8368bd71b2a28dc8178a3711ce341c68b8aeb1c4616ec667502fa05e388c2dd8cce94c72f6c23a8a63180627844ef8b3f19a216a45c88e89210237bc4fe8a530abd298e7c7902f14c63652586ca2316192eb66a88a0c9b8b3e3c6568d951132371468e4bd5960e279c70e8665127a064c5918b1f178231c41d58fb1002629f46dd8bc916e6405439a86a515ae2c1465c8b4d13c2277c5ea89fd21020b1c58a81f31ad23a225eacb070abe38b45298d1d1d120f646f74fb18c6637240b78d951a3b2b7c51b8a04928f242c8188be9201a31ec5ad894f1e5d2c9670e8c0503262f5c5918b1f178231c44b280d704e61bdc592838b1cf230ac78f82471aae356c72a8ed117b52c96751890a99f735b47748cfa9d0f3f3c5b14cff978229c467f8b63189e3f3a67fcbe51ec2279c4858bc114e22a2455f8c85189e31ec6648cb519fe2d247438b3312162afc5fe8b2513122a246428b41128e08b468e873516662d044b284751cb63ec46d9893d002630946018a8116aa2f541348bac9a3b38644aa8d2106723cbc1c58d1d16720e4c0608c391baa245c5d3899b0d9e38f268ec555121640245b58d1c9d0f279c4858bdb1fa6283c39188931e5e37541c582c31d0e299a67fcc4f18f633fc5ad4e87993e32347434cff957e282a7eec55508ea3f7472d4ba195822af45d04cfd93b6394c77289fb196732cc7de498393b62bec7298ee513f63b4c659cb670cda2b865db82ad1411276e485908313b62fbc619854f17ca2b845518aa119663cbc33089831e5e420c4ed8bef15c232cc5568cff19f9260e6708983146627ec1fb8aad1dca35b46308d55136614a47998b430b6a2aec5fd4983a0621d1472f89831ae132ce5a08aa1155a30cc2a78efb19c228cc6598a3313f62ab47728ab70b7e29e45f4821b0ed2357a659ccb320612b8684189db17de30cc2a78ae115d62bfc8188b6d19c23fb42df8be91e5e26745714fed95c22bfc8188f2f1fda2b2c3a289b71e812b8e6178fec96db2b8457f90311ef23cba570cf2f15c225b467e8a3319fe) (ReplayFast.packedGroup 6 0x403463d8ca316b53dde67f8be107163b8c5e08a7312e63a72771cdc312ca33fc5f0838b1502242c7718f77160a3dc45c28f2e9eef3b8c67f8be10716259473c8a811b863c7c4858c251e5e0ce47bb8e9b15962b3c5fd8f71206e275c5188f929dc7259467f8be107162a047718f711b86242c5e08a73200e3a7450c8efb19c633fc74c8bfb03b2305c5474ee399fe2f841c58dc3178229cc8038e9d1216255479783391dc626446b88aa51542408c0dd8e349dc733fc5f0838b05622d244b28a81178229cc8038e9d184a3b8c1768b051c6238a450c8efb19c6153c5ad8b6318f6107c7c88ba915ae181c69450079b86259467f8be107162a0473c890b1e3e1bdc803819317ae423465b8c931e21423667f8be11e5e0e2a649c33916920f647bb8acb1ee13c461fb8d569df7370c67f8be1071625b44b28e79196e3b444858ee91df635b45828f110cd62ec46494efb97f62a3477d4dc3943233fc5e08a731216370c67c8ce1211a405474e89511646283c3308b5b1ae231ec550841f1e292c8e67f8be11e5e0e2a80aca191b8633e467f9015163e1cd43528b2312ca2f841c58a8112162f0470e8c711d6e004c5a1827317f629f481b8a8d063e31445a08429169a2c147b8501599fe370c50c8cf9211a33845f0838b17d23eb480a8c7b16b633dc65a508d978229cc7d48b01105a30543c1908d19463a72846cbe10716242c7cf89731f322fea6e1ccff17c20e2c5e08a731b8615c48468e9d1f4225ca6e1ca1919fe370c671896517c20e2c5408bc114e62b5c4f58f8f0e2a39447308a7d127a387474e8a8f1ee20ac47fa89ba9f1f286467f8dc319c62f841c58bc114e62fa44b9900d1d3a31ec80a8b5b19ee32d2547c98d12ca33fc5f0838b15022a3c5d08f8f16b5370e591896517c20e2c5408e79178229cc4858dc313d62b5c4b28be1071639e45e08a7312161c5469a8e61055a24f470e8e9d12a23e0c66b8f1f1e01370e4b98e9d18e21a9467d8b43111e3dc45fd8429159a2a3418f8c429433259467f8be107162a045e08a7314323cbc6e18e9d204e25cc4c68f6102721d6468f8f7112ba2b2c56b8cad19fe2f841c58a191b862f045398e9d204e3d844b98ad70f0629f460a8fa915de29046704cad995a3a2c60988e7155a2c045f58e3b16c62bbc66a8ba919c21b8440c8f471ffe2d4c5a48d1294831c547284aef978229cc6e18e9d19fe2f841c58a191e5e25945408f611a3e3dc44ae8b5b131a2e847c7ce3b18f5347e5f0838b12e6259473c8f251fea11944fd857b053a04e468f502797c20e2c4b98bc112162f841c58f2f0672409c5388965150227ec7c78f710bda2c142bd8139053a39e47928d1f9a3e17b4582857b02720a745f88bf915dd347e77182ed06de02cc68f8c5516153b8e6ff8be71dc629027c7cf8f1782242c19c902714e22f841c5897317c6300c09c829d12ca2a0448587591a323dc42bd8ee317ce30aa7c7c80b121625945f0838b1cf22b2c8168b491f1e0fdc7124f8f97c225cc1c54d19959640b45a488d71a31351e4d58acf0bd23602757c9b100fe31dc4278eae96772f841c58b4108ca14bc59d4dc393ce155467f8be10716242c5e089fb1b8629c44b28a811cf21cd46a3866503263e3c5eb8b211c9a3dc42bd84011dd20fdc6ab4e4d93ce351c0c98bd715122f841c58c8b17d239541fb8e249b8715545f0838b0e6a387480a86650026064c6e18f8f14fa2f5c4738d1708020a7472a83f71c2e355c5248e4c9a2f2b5c58285ed1a2d28664b28cff17c20e2c5408a19184933fe5e08a7319fe3f347038e191eae2f6c24489dd14e2254c74e87351ff6279c6a34f0d963a221466d4ffb891215c47fd4b85959640b24eecbc114e6277470a8b8519463a727abcb27178229cc4858efd14e23d5c6518e9c9c0f33fc7e68bc11c0e38547868a711a9233fc7e68e071e1a29ec7b04d4997b635244f4890b11262a246428aad197d3c3670a890b178229cc8468e9d12a232427abcb331eae309a703ccff0ae23e847038f609f9b33fc5e08fcd1e1a41f47868fcd19fe15c46a482091e8541f653885711f4135265918f609e1b3f3467f8bc114e6242c2b88f0d1d3a08246a48bc114e63c3474e82091f522dfc009907c9a9329c47e980c11ff63522786ce19178226344a98a7113ba3fcc5ed49dd8eb227747d449539392242a7e6cfcd178229cc4a98e19170a3a7439a8cff1e1a12242b889e71ff6351a5c2c90b12aa210c6334f0d921638644aa8bc114e62f6c7e983c514e2328c6338e9c9f9b33fc4a98be512162f047e68bc114e6328c74e87191e193f3653889931ec231ec10487351f9a32d45c28b7f00262e0a53dc2090ae23fec72d495399fe2f944a98c7b14f638ac5ed8fa51ec22c047d4866d1d4e2e1c7f84f0d9216254478649b99dd626e48014fa592162f045398e9d12a22fa470c8571131a3d847d28ad713ba23e42f68cf31ee2340c75f8cb516421ccc55b86e119422b4454b81bb20463752715cbc114e629ec74e8e2b17d20e2c4858bc114e63a747cf8a6715b627ac44785711ec23d947d24e2b9c3226347f94a7b92162f0410489e7194629c454485710e6a29ec39a857113ce08247fd8d4694f72f6c7e985fd14f6004c5bf8e2b1d3e2ab47828f7092a733fc5e08a731216264c6518ff71d39264e5e08c4f14e1)))) (q (q (ReplayFast.packedGroup 6 0x25c2571cf6917dd2eee3a289891582391a4c1cbc71d7a276c797874516a22e542a78c7b174230cc4c58bef193a259404e8e791c1e2f3a667cbc71e5e1d1456589fb199e2dfc7408ed313063b6c5758bbb15c62eec5a88e0f12ca39e2571cd391d9e2b8c7d78ba897772f1c79789fb108a333c5bf8baf1da62bac74089831db61d1456583f7172a31ec6708ae317762d3c4ec8dee95c726742df890b15c62fa2667cf2f13f621143a28acb07ee202c6aa8ccf16a62ce41918be90b7e34e45308aad169e2cd41948dc71662367a76dcbc7157a2adc66a8ba89ffb3af479789fb141e2fbc4298fbd182a2edc1568ffd1db62d0c4fd88531f7a2c0c79790051c6231cc5a08dc2a00b2d0c7978be91c3a2f1c5f489fb10a63ef460a866b160633f45ca8b17200a27ec4298fbd176e0ab460a8e44a00b33842a78c7b1cea2ea439c8c971a153b6e7228e189ffb3af44fd8f2f141e2fbc4298fbd176e0ab460a8b031ffa153c6198eda9c3b2fec27e8a7298e719ec7184edb9d7a3cbc50789fb07b22fbc7698c971e5e19844fd866d182a2edc79a866b055a26cc28888cd190e355c5a08b39108a3b6c5988c7294e326647684dc397f629ce546818f15a6310a7c2cafb108a3e125e0c84f18ed2886005865d210228846fd4bc7978e3af64858ebd178229cc6e18e9d12a232426e1cdc31c3a29c26e1ca711b86199449e819316ea40147f48ad713ce39845228dc89d7b29c46e18ebd032628145ba90049d7b3af470e8a709d7b370c5388afd1216259475e838b1cf22a048418be91e2e2e5c6368c5f126a0ab45ed8a7d13762d040ec8bfb185229bc4d08c8119f130a66e1908312ca39e45388c5f17b63c5c5cb8afd126a29f44dd81d917f631b4156865d185630a467c8f2f13f63a6c5a48a089d7b2f045398e9d1b8629c457e8be11d7a2f845e08a731d3a2d7c64289d3189a370c538813912162bf462a8ea296bf2f6c4c68ff29d7b386475e89f117c238644c68dc3121625445388afd1f3e3e0c533896f18723f1459c821f0292197435f84c113763fa45af814503b23a5c5df8721013e354275ecbdb02722e4c75e8a671466047c6318bd116860eac688890b151a29c409c8dc30292312c775818f1ba92f466e18a7115fa04e475e89eb15ae398429490551d2d268600789a0990b370c5388139189a2bf4485814918aa3a8a626ca7112162e4c74c8a6693732d044dc49d39b8629c457e82ed16ea274c6614e2f97f62f6a4e4c9e90bfa327a502c93d13a6370a538cbc114e229cc502890b178227245384a059d3a28147178c4d1b863d1466c4c4d989a242c5448ac3190938be4858a0519e2259471784010bfa1bdc5ed8cf917c20e2c5408eaf17d138be4f38dc3193e24f40c98b7517ae38bc532872117a23442757c0db1d5d31364b28a8107162f844858cf117b609f403f8a671c2a035c6264a0593ce370c7838a051b863c1c4f3890b15d22bfc818838b17c2291c4f3893d140e3982523cc9f080217f47e94a059986002c6468dc3193e242c54484010bfa3f4c5f0838b210633e44aa8d7106723cba573c49307663442503c19316ea24f44f38dc3140e330c7178a6515ce12b46888a471409317e09c8dc31e2e1d645cb8c5f1895286659c8b430ab627126e1cdc3143233fc5f0838b1216264c58f8ce318f631645ad8c5919fe2f841c5897317d2259473c8a8116563dc47928a1912163cbc4fd8c1b14792d6e5ad89a31e5d31666e1899314322c7c6718c7b18b23d6c5ad4c5999fe2f841c5897317d22f046e18a7112162594540899314322c7c6718c7b18b22cac7b88e7919922afc6908cb512aa2be467c8f2919f633a45fd4b2b965633fc5f0838b1e5e370c4c98a19163e338c63d8f5b13fe2d6a595ccff17c20e2c7978bc11b8629c4595827d17f62d044c98a19163e338c63d897317d2242c5978339134633e45ad85711ec20b0c4f484f304122a9c6968c7c96572f046e18a711586242c5448c849eb733fc5f0838b1b86264c50c8b1f19c631ec4b98be912162f045388a8918b235c46b189551eb633e258fccff17c20e2c4b28a811b86242c5e08a71163e3dc45958f2e963f370c7b08cff17c20e2c4b98be91782370c538890b163e33fc5f0838b12ca39e47928a891e5e27ec3308d7112ae1bdc6b683f71daa32bc6ab497392ca33fc5f0838b1502370c4c98cd5178229c450c8e7914e62d1c4b98e9d1df61cd465f8c7b19c633844498cb70bfa28cc5b48ab515863dc46b68ee91962276455f8a5b13f62d8c4058e170e722ea265fccff17c20e2c65f8bc114e633fc5f0838b168e25cc74e8efb0e6a370c5388a1912ca2a0473c890b19922afc6128f2f196a282c4898a0f053e2d2467c8f711dd20fdc83687391962074c4ec8dc6997f2d6c65f8f2e96d3242c5448c84996f33fc5f0838b1e5e32fe77d8bc114e633fc5f0838b168e25cc74e890b1b8629c45448a1912ca2a0465f8cff17c20e2c4b28e79196e2f045398b4712e62da474e4cbf99f22cac3308f711ae22c0c4ab8cbe9df733fc5f0838b1b862f04538890b12aa348419c8f2e9b8728644b28cff17c20e2c5408e791216370c77d8ce31dc62fa46128f2f1eee1a94806890b12ca2f841c58a8116922e141ec8f70a01b40345f0838b129e3dc45828cfb1dd225245fd8ad9162e043466689d0a01b) (q (ReplayFast.packedGroup 6 0x2cec48549ed9d7a27b44fd83f71bfa2fa46b68f511796242c65989fb1ea214bc58b903d10162f8c6638aff19bd40f65e38ebd1dee27ec4f6890b1e5e3d446b6852f207a2fbc4d18bf9162e2f2c1fb8dfd17d22e546aa8d57146210044d989651a6640dc63d84ff204932ce6598bcb1c3e27ec1fb8f2f1ada25ec5a080e11736348c4f384011b6532ce5fd8e191966255470f8f5121262e6c81f87351ed532ce5f78cb319bd32365ed8ce319f2153c4d58ed9121625244aa833913322fec73c8adb191a2f1c58b8f2f1ada3d445ca8b0513a204340038bb318da365c63d84ff1a8d32367d68c7b15fe34845cd8d2313ce1cd4661800b0cba32347308a191a953dae20085551ed525ee5398d6d1ea22d0c4ca8757206e28c4589897a99bf2f1c66f8dfd1f5a2fa266fcef71e5e2e5463d8fcf19c22fe459d890a9def26747974dfd9bfa3bdc4ce8f2e9def3af46b68f511dee2fe481e8cde9bfb37f44ce8f2e9bfb3bdc75e8b271ada3d444fd83f717f2153c7878af90e7218bc5d98c870c4219ac0038dfd1b96278469d4bf9999e338c5fc8ce09def333c2328cf917b619ec5fd8e99121527b672a85ed160a2ecc2f68e551ea2091c4fd8511190e27b43354bb39ea227ec4d983f714622c4c6aa8bb31a112fe672e8f5113f60fdc5fc8ebd13f63bdc1fb8ee51cba3d445188b131aaa14a44058d8b1e6a300c5f18d09190e30d45568aff145a38d446b8be919fa2fbc4c48f0f17fa272c66a4e359d7a345458587d91e1e2fa466a8cfd13162fbc4e58e3497f326cc2888c8713da19aa77bc9fb1cba3d44519811f194e26cc5898ef7023e19ac26f8bb117f2418c6ab8a2b1a293bde6438a2d1452355c294880b20c63bda772ce5d1ea240f64fd8b03171a3b4c5188c15136619ac81e4cfd99fa3b327a8c9651ea1327614f8c9c9ea32f1c75e8f5117d23b945a98ccf172a39e47749031136238148228ecd18f6338c6708e55023e09a46158bc71d7a333c7728b9516a63d445f48e791dd226c4702904518f6338c6708269023e39547669031149629246cb9085159214a40e98d8d16fa3cbc4fd89a913fe36045f78b43108a2f0c6e387fb141930ae6158a43148a3cbc4fd8a13055a2ec45db8cdb15d23b4c5f78ac1053e282a702cebd16a63b947a88be91cf23ba44d88e0520622a046678bff17ca338c5fd8e55208a3b345668ac11db62fbc7408bb7055a41544fd4acd9d7a1f94566811f1caa34e47978c25053e284c5f782ad176e422a5ffcbc7172a411463d4e05978e2e54670904518f526c65e38e791dd240c45408f5117d23b945ca89b1206e31dc7028bff180a2a6c7668c7b1796333c6718e5320622fa4485908b091215c44aa866d065230543c189fb1d5e388414e8b0116e12ffe73c8ee920623d445f489b1150231dc7728dbd9d7a2a6c7238ecd17dd388670f8be9173638846de8e9c9d5f2a047578be89c8f2b044c48f2f053e391a702ca311dd240c47a88be91dca2d4c59c850f1c0a40c46028bfe9c0b38147648bc71d7a333c5ca8b491ca63954671854f18f62e846198eef17de12f44c78a61138e3e32702cbc72062335c7028fce97ff2f1c2948d8d1672333c5ca89e515363f3c63d8bff19c6163c07a8b3783a62de410f8b369ea33d4478f8e78999f333c4e283c517d23ff47a88efc9ffb3ff46b68fbc9ffb3ff4619854f17ca333c4e281b719ae2ce45728bb120ea28cc5188ce51ad541d65d8853d0a5241d47fe8c330a9e2f9466789c5036e335c1e28be9156635ac4028ce51aa619ec4b64ae59aae02d44fd4ce59ffa30cc2a78be5199e27140db8cd7078a2fa440286ef03a62de42948d8d1672279410f8ce4a0eb333c7fe8c330a9e2f945fd8e99121527164e2907515ca3ff464b89db208a3b324e2cae5199e27147fe8c330a9e2f945728ccf1de22fec4b289b718563ef46b68efd1da219ec4fd88cd17ce2ecc6aa49c597d2351c7974ae592ca39e47fe8c9713b63b347419075136e30ac73c8ffd192e276c7668e8317d23ef46b68efd199e3b445408c330a9e2ccc61288cd1aaa202c5f18be716822b9283acbe912ca3ef46b68b511dfa333c7688a81206e3cbc61289ab02ea41d44ce8fbd162630ba83ac3f71aaa14a483a8b43138a25544854fbd999e40c47bc8f2e9dfb39e46678ee920623de47974c97999e25b458189fb10a63cbc0ba8ffd1866153c64b8efd199e25b44fd8853176e3ef277ec2ad1dfa19b44c28d2f136623345c68ed11aae2ce473e4efd90a63ef27fec90b1d7a3ff46678efd162237745f78e5913f6333c52e8b8d135629c272ccebd14663ff45888bef199e3bf46ee8b8d9ca627ec64b8b8c9623283c7974ffd999e40c47bc8f2e99fb39d453c4ccf9e5e27ec59983f7199e40c467e8d6d192e3ff4619854f17ca33845198d55055a14a44058bb11b962f8c4858b111cb23ccc5f48b430b6a3872588cc330a9e3b344fd89b30a222c446438a791ab22d0473a8c490cf62fa2572c67b1892242a588c62f16222be43108ae519d53ff666790311ffa242a667cbc713f62e546678a33146233844d989831ca62eec63d8ee516cd333e4fd8ccf0466276c5718ecd17772af44c58b5112ca39e4707897095c73af47b48bee999f3af46678ae31d7a333c4ed8f2f16a22eec5f78ecd1c1e259473c4ae395c6276c766898b157a) (ReplayFast.packedGroup 6 0x417e82f8d149e5f2bd48188f2f053e2b045054be997d226747974be9968239546de811f17d23af479789fb16822bd47a890311ca636f482a82ad18822f0457a90311e5e2b2c560829f1a72270c48d8c7712ca2a025e0cbef12ca2a045e08abd156e2e525e0cbc11866153c5f28be116822bd48188acb1ea234e450e899f1b022bd47a89031153623045ca4d8198ee36043ab8bfb0aca3eb45f58ecd0dc235b25f4cbe9092a0e047388965150139c66de8a331ea233647388ed715ea40c47978acb053e270c69c8c77137a397c4d1890a9daf3b5c0058bb114b53b5e75e8cd91ce22bd47298bef1866153c5f28be117f62fac76b8ecd1316383c4b84ed799b239c476b8af520623cbc5658dbd1ea229e47a88af3198529e653c86e1143a342c4df9037185e2bac6614e719d7a36f45198af51ea240c47298aad157a2b045f78ecd1ce20ab46208cc2972b3b346b6cd0514f12f0657a903112362f0257acf51178e2bd46b68f2f13f6333c5ca8c7b19c63f3c5d58be91b7a39742978bfb1f4e2d0c4ca8757206e28c4799852920a939765e389fb199e2bd45ca8d6d18f6338c72e8cd51b7a41544058be31eba3b4a7d3cb4114e6242a6b6cebd1b7a28cc7a88aff1ada31847298ccf1f4e338c2a789fb13662c4c5b28f0ea0772c5461d4fa79b7a27ec7a88aff20aa0ab46208cc2a0bf1fec82f4c3b8cba2bfc6828fa718752eae5e38bab15ea36f45ca8ccf2076338c63d8aff13f628cc6b68769194e3b2c4d9503b9cba2eac6de89fb1ea228cc81d4f5d9d7a394c57c8f0e97573af45e3886308ca2bd45ca8ccf19c631ec57f8e530a9e30cc5f78dbd19ee2eac6b68f5c93d327a41618c9e9ebb28cc3b48f5c95eb3af47298ccf15ea2d1c6088b4108ca38bc4b08ce30a9e30cc5f78ec516523cbc55c898b142a2b4c55c897d13162b14754890b151a29cc74c8d7b12d602747368e33032e390250aca2914293b1675e8e531e1d28a604e8ea898232bd46b68dbd14663d444fd903ba07630445148bb11aa938be33d84651c5d2bd67d68be89ca72f1c6de8e531ea22bd481482ad176e333c7628ce3130a2e5463d85711d422ebc7d5894aa11720641c084f31bc93b16762908b176e0ab47b14af5999e2bd46718e5321162edc1568f639b7a3d447b14af5978e2fa44c28dbd172a153c63d8e7517522bd45ff903114662e325ffcbc717d226145ca8c7b08562ffa4c2c9fb1ca626125c2c4d10ff6371a769c9fb190e34242888b13136536f66de899d1e5d36f66de890a930b3d445b38afb136626147694dbd93f636f45c283f71ea2333c51d8be919f22f1c51d8be913f636f44228b851e5e2a4c1fb8dfd1ea22e5466789ab12aa0ce44cc8e791af2358c5d78bb7130a0ab44d98e2516ce27da67cccf911ae355c1568bb72115358e6678d62947736f47978a9313f637f48188f51199e28ec5e58c330a9e338c67089ab12aa3c9c4cc90371cf226147c24a3b94762f1c5a38dbd1e7e2e1479789fb1bfa40c47a88b9513563eb479389991d5e40dc710898516ee31ea51dc965178e33846de8b8513f637f48188f51172a39e451d89b3206e2d9c48d904518f53e166bc8f851d9928ee5e38ce1199e33e46de8b8513f60fdc6fe8f51172a28ec5188e8f1aaa31ec1568bb71f0936f675e8dbd170a27ec1fb8f2f1bfa40c47a88ccf17de30cc2a78be519c633844d58b1b12163af44fd83f7170a3d446678dbd17de30cc2a78ce311ae355c1568c411e5e33844d58a931bfa25544cc8e791af23b345328ebd1b7a2fbc619854f19c227ec1fb8b851ea2333c67188d71aae14a45f289b314622acc74c8bfa96372fa4793890b1292255419c899917f640dc58d8a311aaa14a46c68e6513ca2d0c50c901319ae1fec59b4d79a0622b144c58e0f1af203c45e74dbd9bfa3c2c8184f3f9d7a2e144fd83f71e5e37f48188f511e7e2fa46de8ce10a9e30cc64e8bc71b7a33847238b851e7e2fa44fd83f71ea22e546f48bb7055a355451889b316ce3eb463d4c9d97de242c5e3854f15962e544c48ac1193a27bc14f89a3013a2ea472f8f8d15ee261c63d89a71aa936f65c28f3f17d227ec1fb8f2f1bfa40c47a88f27135636f479789ab170a3cfc5f48dfd20623c9c72389fb1ea237a44c290371332242a6dec90b13322a0481b8c77146236f46aa8c6d0559391e75e8b851e7e2fa44fd8dfd20623d446678ce319f2153c7938c331c8e2fbc622898512ca40da5c2cf2f13f637f48188ccf16921b4467c8b8512153cfe79f89fb07ee3d4458588d71aae2ec429e81d901ae3492585cebd1e7e27ec7978dfd2062333c6718cf90a9e30cc7238bef188a30543c1890b06722c046b18f989e7f3af479789fb1bfa40c47a88ccf1e7e2c2c3ac8bdb19c633e45fd854f1d3630cc14f8bef188a2edc4c282ad1eea26ca585cccf13f63cbc79f83f71ea22c2c4fd8ccf1b163dd2585c9b31462362c6aa4f3f96921b445ed8f3f19f1362e156852910162edc6c58c03161631146468c330a9e338c46b8b54991b3af46fe90311e162fba622cb011da53dd64fd83f71e5e3d446678d551aae261c59c88d717b633e45fd89391eea25544854f7594763dd46224d0b94e6242a4d3c2ad1882269a5b2caff0e72269c5b28d0a9bfb2f1c7a88b95199e37f45f48f2f191a3bdc79789ed1866153c5f28ce117f2))) (q (q (ReplayFast.packedGroup 6 0x2dfc8268a6894832b5c5204fa1960e3f3c7d0890b1e122f6c26c8955180a3fdc56b8be50a9e30cc5e58bef12f22b742b88fa9160219b460a8bb70f0638547cc8e8b1fc6299c5a082b11752420454689a11d9e2abc5a98c4316863e1c50190111b2e3a3a808c2ad202230c47bc8a7e986330c458c8d669c2b3f3c3f88c150cd62edc336890b131638547e787f11316411413a84ff16a60bf471c8c77203a28bc4e88bc51292299a70accd91c2a40cc66c8c150cd619b480e8ee913a23a8a819cbd920662f3a784cff702722f942a78c3317de3ea45808c150f0619ac7848fcf13162c0468b8cd91f9e1fc409c898b17ca153c73a904504ea2ea45a98e390c0e3bd268bcfcf02722b5c5f2854f1a2d315e6298bd89f4338647fb8be50a9e30cc5f78b071f9e3ea45db82ad182a1e0c56e866d065215c47d0882d15ae2f942a78c570ae220b44fa4c5798ae28cc69f86331e023f3c5a98c531aaa40745ec4f019d9e3f8c5d44c57960e3f3c3f8898b17ca153c66c8e75208a09d469f8ba916a638e425682f90c0e3c0462b4d179a2e2af45588bd91a4e2ea268bcfcf12e2314c68b8bd893eb27d42818baf0cda0ca45db8d67055a40ac8428dc89fef242c74ecfcf17ca153c76c8c4f17363fdc74e4c4f989e3f3a562cac51f9f3f3c4858d93146e2bf45ed8a1b15423a645338aa5141e25545f2854f1ed233dc7b98f07175236f44c389ad14fe341458b8b610cba01f47324a37946e364c4858b3317b6283c7b48dbd164e3af439c8a771c3227ac7aa89d50c0e3ce46674afd92163c1c4858afd16a22f942a78b271d463c3c682800b0cba24d418d8bb117ea253c5ae9059053a39ec70b505996ba41644cb8b1d211d2fd617a8bf5053a0fdc3688e7b1b8d3c1e783894f16692d4657e890b16a23c1c57f857b184a2d2431f898917892bfe57f8be50a9e2c9c5488ea31e1e2c5c6078d0495fb242c57e8e5b17262d447838ada97272e4c4f8829d122627ac4858e9914ce223c1348f71129e2d74519811f20aa0fdc294880b03a6371c75d8de521162de46e0821f1aa20a5c7e44f719d32299c1348be50a9e3b647b88dbd1a4241543688b9b1016348c8458e1495b72bf42bd8aff12163a64533888f15b609a42978b1716dd2bf64858afd023e28cc612888f15b63b7c57f82e706b214bc6d54edf97ea253c5e28b5d1dbd2bf674c8a66972704e45c98a67151a003c57e8f071dfe3d1257ecafd15ae27ac661900b0cba24d47308a7d168626e47454e5b9216396c5ba893d1e0e3d147e28e269dbf3b7c7864b33946e364c59989651e0e2b0414f8a0a92cb28dc70c8b7512ca31b4156905492cb38646c98965199d2dd672d893d03262dd46618a6515d634c46884b33966638646c98a77023e1b4459a8d72946f38644858d93184a28dc6c98b151c32047c5198aff05ce0d64635903b1bd92c565fa8ac1162a0a7c5054b159c32047c5998d9314ee2cd45ae8d72946f2f6c5078f69178a36f451b8b1515fe2cd425b8c3b1a6231846884d739ae632546674d939f9e364c4858f9d180a3f4c6028f3d0cda36344f283290912242c4aa85711fb62f942a78ed9174a057c5738c0918722d9c74b8eff0a1e299c6338e9d15123e6c5cd4e979e8a3a5a5d2cf3d182a19b4244890b12aa15c47ed8ba515f62f942a78ed9184a2fd460c8997184630e45ac850f1512319c5c44b599e8a2d627e9cbdb1fa627cc4c68ff293e73f6c5f2854f1db23a744f98b9a9f3b364c7ed8afb121638647ce8d9517b63e0c5b38be50a9e3b646788b9b1d3a25447cf8c9114ce3d147e2865d19853e0e6c98d9517b638647ce8fdb174a242c5fa8b0714662bec56e8be50a9e3b646788b9b1d3a26344a88f9f1f0625bc6488a6718722ce47a28adb15da3f146a78a21198530264f88dc116f2087c2688c09170a330431c8fc895132f942a78a8900fe036c6458e7f1e76309a73fc4d51cfe2ea260ccad718323e6c7138e1496cf3c1c5b34bf597b22fd26cace191b2a2b9c0af8489053a3cf45db83f517e2305418983290cda3e742b88ba51c963f1439084271aba35a41e88f6695cf3cf43368ae71a6d364e5f2854f18662fba6cacb071e7a19b456e8e1913d6365451b8d93095a392a5aec6d10f3e41624fac503108a27d482a4c53804a05646294f4591ea3d1466c4c5396ba314a74bcb671d2d2cd67a28a7e96cf2bec1198b67166a2b846a74b35908a2cd26a7cafb0cda19746a74e7f9a0a089473f800a9c4f3bfc533499f96660d646b949bd95723a744a88d7f1ee626f44cf86591b72389a7c1c9511f053bd658285ed0fd63bd2690c9550672348275ecebd17c230327e9cbe11fa53c3e7878ebc9ae72f846b94fcf97c23f3c5e34ccf999e27347e54a67999e299a70ccbe11c312f965f08be497df2fbc75e4c39999e30e25edcbe117b52ea65d48bc69d47333c7514cd999b2385281dccf52075274658b89d09a1334246438b13162a34442888dfa9523333c2978ea2931326244aa8a91134a40b26decbd914fd2f865f08ccf87163af46678dbd19c6153c6198af52062394c7858bee9b7b36f46028ebd1ca63cbc5f78c330a9e2f9465e8e1f13f62fa472a8dbd023e28cc57a903120aa0ab4294880b16e636345be8c0313d6402482f890b053a2cbc1348bf117f604e45468d7112a23a745cd8ac319d1) (ReplayFast.packedGroup 3 0x336438a8a411fde3e047308e4f1bc607642949057161a40a2593ca0f1ba93a967528fcf164e2b1455c8fa11c32242c4aa8a7f17ca153c5a98e8318a62f646bf8f0f1d463dcc5a48af9162e261c4d689ab16c23754559867b1dc129fe4858e1912aa29fa7dbcad7160a0ac46ff8fb7209137fe55c898f1f421e0c0a482ed1bfe34245a48e369d4b3f3c7528fa09d7b2c9c56b8fe31d7929fe5628ab91f423dcc4d58a7ea0932c9c56b8fe31d79263e7d0898f1f9d2ae67d08ab91f9d2c9e5938fa19f422f942a7904918662fba824d0491f9e262c10485710e6a279c6448fcf155a2c0c62b8970a09308244f390490026)) (q (ReplayFast.packedGroup 2 0x2c1409c8b2717b52c167db8b0515ae3a944f5890b1d7a3f940a48dff14ce39845a08b4314e6375255cc98f15723f3c7198fcf1f4202747544b07960e2d4c7528a3313d6242c56285fd1392064c5eb8d5b0c660fdc68e8a1e958b2b147d08fcf180a2d4c51989eb17ca153c76c8c4f137a2e6c80d827515ae) (ReplayFast.packedGroup 1 0x263c7e78fa115722c1c6298bd91d062d4c752890b180a3a744cf8bdb20ee283c5a48dd5183e32bc4f44e9d9f422d4c4858e9d1f6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000000000040180012000008000040440000000040400800480000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000000000040180012000008000040440000000040400800480000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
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
  exact peel_all [8,31,34,47,58,66,102,106,114,135,157,160,175,176,186,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b15,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b117,b120,b121]) rfl
