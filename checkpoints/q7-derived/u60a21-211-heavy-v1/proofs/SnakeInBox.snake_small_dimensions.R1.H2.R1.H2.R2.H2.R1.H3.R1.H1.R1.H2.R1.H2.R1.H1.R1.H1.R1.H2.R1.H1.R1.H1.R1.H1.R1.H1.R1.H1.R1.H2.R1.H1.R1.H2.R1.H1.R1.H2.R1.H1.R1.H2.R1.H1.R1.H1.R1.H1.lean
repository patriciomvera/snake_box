import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4309321)) (leaf 4522491)) (.fork (leaf 96214716899367) (leaf 54628696190))) (.fork (.fork (leaf 69826438094895) (leaf 55024167)) (.fork (leaf 4325725) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 4456945)) (.fork (leaf 4522497) (leaf 4489729))) (.fork (.fork (leaf 4538769) (leaf 70926889590897)) (.fork (leaf 4407703) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4456849)) (leaf 56892171)) (.fork (leaf 50601672770) (leaf 4407687))) (.fork (.fork (leaf 140204578889951) (leaf 4424141)) (.fork (leaf 4309265) (leaf 4342039)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 119311441764553)) (.fork (leaf 136901614297269) (leaf 51132727140421))) (.fork (.fork (leaf 56548065) (leaf 1129071441200555326253214793800)) (.fork (leaf 57088803) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 33538661785629)) (leaf 58383297)) (.fork (leaf 140203907735727) (leaf 4505987))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 88521357615255)) (.fork (leaf 100615985488007) (leaf 4489713)))) (.fork (.fork (.fork (leaf 4489677) (leaf 831958574674898568059919368264)) (.fork (leaf 1228113899115946189564484649072) (leaf 4522393))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4456897)) (.fork (leaf 464718308107) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 85218258313243)) (.fork (leaf 44535523123217) (leaf 475188568873))) (.fork (.fork (leaf 55530505183301) (leaf 53401953)) (.fork (leaf 66526426767385) (leaf 58219437)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 43488321625)) (.fork (leaf 4424129) (leaf 50064736314))) (.fork (.fork (leaf 4358513) (leaf 4334095)) (.fork (leaf 639) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 931005867666333557036501762104)) (leaf 110512261111943)) (.fork (leaf 4587981) (leaf 4538829))) (.fork (.fork (leaf 4489723) (leaf 452771472107)) (.fork (leaf 85214231748619) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 139104127393965)) (.fork (leaf 58384693) (leaf 54712833))) (.fork (.fork (leaf 57729796874309) (leaf 1030033819615609698666218192928)) (.fork (leaf 827006209981051255601953816590) (leaf 48934106112023))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 95115071070253)) (.fork (leaf 4374789) (leaf 460154348287))) (.fork (.fork (leaf 94018647187587) (leaf 132505178579089)) (.fork (leaf 24740152582149) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 476799378221)) (.fork (leaf 861672762837928402911926845516) (leaf 4473337))) (.fork (.fork (leaf 4276503) (leaf 51272843340)) (.fork (leaf 136905775440087) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 109410601984131)) (leaf 111610833232003)) (.fork (leaf 1049843277800734667185862017064) (leaf 226))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4235779)) (.fork (leaf 1267728283084202655529647472768) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 41877512257)) (.fork (leaf 4473335) (leaf 101717107974297))) (.fork (.fork (leaf 132503030849709) (leaf 58384765)) (.fork (leaf 4440531) (leaf 140204310323383))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4440493)) (.fork (leaf 1005271995260933923337441165334) (leaf 43433863553039))) (.fork (.fork (leaf 95111044505613) (leaf 140200551833775)) (.fork (leaf 4407759) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 38655893521)) (.fork (leaf 130) (leaf 4243717))) (.fork (.fork (leaf 70927023349823) (leaf 5014111)) (.fork (leaf 120407194820635) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4260113)) (leaf 131407277777123)) (.fork (leaf 4522423) (leaf 43354087511))) (.fork (.fork (leaf 4260137) (leaf 742796666782183246296282071052)) (.fork (leaf 105015105871919) (leaf 4489645)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 67626341195803)) (.fork (leaf 464449839883) (leaf 56695539))) (.fork (.fork (leaf 112706183635021) (leaf 35738221977645)) (.fork (leaf 4505993) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 55056939)) (.fork (leaf 4456839) (leaf 48933972287513))) (.fork (.fork (leaf 128108608430249) (leaf 4473289)) (.fork (leaf 72019286728707) (leaf 625)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 673482905652448238364382052360)) (.fork (leaf 4211023) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 58384665) (leaf 732911281978507899821858521096)) (.fork (leaf 45501833335) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4243805)) (leaf 85214231765019)) (.fork (leaf 64328477483107) (leaf 59930430972003))) (.fork (.fork (leaf 62125695672337) (leaf 698225385127853240133640929290)) (.fork (leaf 437603017411) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 4268551)) (.fork (leaf 4538777) (leaf 48934106603545))) (.fork (.fork (leaf 31339772813353) (leaf 4424081)) (.fork (leaf 1247920940039705215139034103928) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 1143928535577245169356555534414)) (.fork (leaf 96214716899371) (leaf 118210990497927))) (.fork (.fork (leaf 58384741) (leaf 80823165411331)) (.fork (leaf 139100905971885) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 136905641074869)) (.fork (leaf 935920755438411884356153589818) (leaf 109411541508227))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4587991)) (.fork (leaf 4530727) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 85218258296859)) (leaf 985462536780692576485103419406)) (.fork (leaf 575) (leaf 4440499))) (.fork (.fork (leaf 42334217805837) (leaf 139103053717709)) (.fork (leaf 665) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4407735) (leaf 54680061)) (.fork (leaf 128108608643271) (leaf 42280214599))) (.fork (.fork (leaf 4588021) (leaf 91818415939715)) (.fork (leaf 4497955) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 452368769771)) (.fork (leaf 68727060930605) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4440523) (leaf 128108608643239)) (.fork (leaf 35736342732817) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4325657)) (.fork (leaf 4210975) (leaf 139105067032699))) (.fork (.fork (leaf 42334217707533) (leaf 69825364353055)) (.fork (leaf 693292364427837485998026178568) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 47832447000599)) (leaf 103915996995637)) (.fork (leaf 95115071037453) (leaf 128108474425541))) (.fork (.fork (leaf 62127843418129) (leaf 55777923)) (.fork (leaf 69826572574767) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 57269049)) (.fork (leaf 85214097530891) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1228113899115955198964373520496)) (.fork (leaf 965653078595662189055595044870) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 31339772813337)) (.fork (leaf 4588017) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4391269) (leaf 127005875364007)) (.fork (leaf 141304358985975) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 114912858317003)) (.fork (leaf 4555201) (leaf 136904835670185))) (.fork (.fork (leaf 44535388905489) (leaf 125906229502117)) (.fork (leaf 114912724066449) (leaf 4276569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 87421711769627)) (leaf 4358525)) (.fork (leaf 132506789404841) (leaf 55810695))) (.fork (.fork (leaf 4563499) (leaf 172)) (.fork (leaf 4276533) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 470758843163)) (.fork (leaf 4456905) (leaf 4342045))) (.fork (.fork (leaf 40132468775) (leaf 55990941)) (.fork (leaf 4456887) (leaf 64328745918563))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 841863304062557166928214392852)) (leaf 1109271653573455062324326301760)) (.fork (leaf 99516339658901) (leaf 112706183602245))) (.fork (.fork (leaf 70927023808577) (leaf 136903761928345)) (.fork (leaf 54532587) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 812149115899509319876720771140)) (.fork (leaf 112711552868493) (leaf 466060649233))) (.fork (.fork (leaf 54663675) (leaf 463107498759)) (.fork (leaf 105015105675311) (leaf 4456841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1030033818471898054197563752480)) (leaf 105015105904687)) (.fork (leaf 464852542219) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407727) (leaf 26941189365777)) (.fork (leaf 635) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 4407803)) (.fork (leaf 76425118900227) (leaf 127004935774343))) (.fork (.fork (leaf 55614063) (leaf 55530236715013)) (.fork (leaf 54876693) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 56138415)) (.fork (leaf 58022805) (leaf 96210421899279))) (.fork (.fork (leaf 450892194535) (leaf 1228113899115955196763739390064)) (.fork (leaf 4538839) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 440690401997)) (.fork (leaf 46734143692805) (leaf 85222151577731))) (.fork (.fork (leaf 62125695672361) (leaf 141304224751857)) (.fork (leaf 439079592649) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 7129)) (leaf 851768033450251791294591041608)) (.fork (leaf 106113677861009) (leaf 139104933028021))) (.fork (.fork (leaf 51809779796) (leaf 5021748)) (.fork (leaf 136905372803273) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 55794309) (leaf 125909315919971)) (.fork (leaf 1158785629363652716749034520660) (leaf 137997233135739))) (.fork (.fork (leaf 136901614280873) (leaf 39192829977)) (.fork (leaf 68725718556749) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4555235)) (.fork (leaf 35737416622125) (leaf 34638307647519))) (.fork (.fork (leaf 139104664330421) (leaf 1158778375661147563935220793428)) (.fork (leaf 615) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 141304358985919)) (.fork (leaf 101716972740661) (leaf 58384753))) (.fork (.fork (leaf 47834058006599) (leaf 55417431)) (.fork (leaf 58006419) (leaf 4506057))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 112705378295877)) (leaf 134705544077493)) (.fork (leaf 44) (leaf 124808731320451))) (.fork (.fork (leaf 54352341) (leaf 57731139051561)) (.fork (leaf 80823433846787) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 4399639) (leaf 435857973953)) (.fork (leaf 58399683) (leaf 95118293082253))) (.fork (.fork (leaf 107211712913411) (leaf 64328208916533)) (.fork (leaf 98416693764227) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 455590388467)) (.fork (leaf 31339638497305) (leaf 42951385169))) (.fork (.fork (leaf 4292987) (leaf 54483429)) (.fork (leaf 99517413531813) (leaf 4571571)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4538755)) (.fork (leaf 140204713140347) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 444985893593) (leaf 54319569)) (.fork (leaf 4260161) (leaf 1228113899115955198962762645616))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54499815)) (leaf 454248047345)) (.fork (leaf 4571529) (leaf 440556167885))) (.fork (.fork (leaf 4358521) (leaf 125907840344261)) (.fork (leaf 4432411) (leaf 4522453)))) (.fork (.fork (.fork (leaf 96211495673895) (leaf 136903762026697)) (.fork (leaf 4325697) (leaf 4292929))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 442032743119)) (.fork (leaf 29140078370853) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1049843277800734667185996464168)) (.fork (leaf 911196409186092210184164016208) (leaf 26941189365801))) (.fork (.fork (leaf 43756789853) (leaf 47245819920)) (.fork (leaf 4210967) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 54335955)) (.fork (leaf 473577759523) (leaf 451026428647))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243757)) (.fork (leaf 443509318355) (leaf 4588033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4227381)) (leaf 101717107974313)) (.fork (leaf 127008828317795) (leaf 54893079))) (.fork (.fork (leaf 4456857) (leaf 681)) (.fork (leaf 57449295) (leaf 4243741)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 55433817)) (.fork (leaf 132505178595533) (leaf 85214097530899))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4522489)) (.fork (leaf 98) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 473980461859)) (.fork (leaf 66527500738601) (leaf 53689057392))) (.fork (.fork (leaf 4571561) (leaf 56498907)) (.fork (leaf 96217938911367) (leaf 4571575)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4522419)) (.fork (leaf 4424105) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 120406925860891)) (.fork (leaf 955748349207967563039883952259) (leaf 633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 458677773053)) (leaf 931005867666333555936184696888)) (.fork (leaf 4530727) (leaf 38521659407))) (.fork (.fork (leaf 110511187370119) (leaf 53002939)) (.fork (leaf 473846227747) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 4473225) (leaf 132505178595473)) (.fork (leaf 631) (leaf 92919001391241))) (.fork (.fork (leaf 4440533) (leaf 121506840682651)) (.fork (leaf 132507192058031) (leaf 130306155323589))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 18144022437905)) (.fork (leaf 45636067449) (leaf 136905775440055))) (.fork (.fork (leaf 59930162520133) (leaf 42414448713)) (.fork (leaf 822053845287203943693542785036) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 55827081)) (.fork (leaf 88521223397517) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 92918464454791) (leaf 84122371432583)) (.fork (leaf 4407783) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 55531042086981)) (leaf 4596271)) (.fork (leaf 70926889607261) (leaf 452637237995))) (.fork (.fork (leaf 100616656707719) (leaf 66524279119913)) (.fork (leaf 86322065793051) (leaf 4440571)))) (.fork (.fork (.fork (leaf 58384713) (leaf 141304224751809)) (.fork (leaf 132506789388457) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 130307497500845) (leaf 97318524526737)) (.fork (leaf 35736342749201) (leaf 66528037642313))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53582199)) (.fork (leaf 57613155) (leaf 4555249))) (.fork (.fork (leaf 55531042021381) (leaf 131403384971311)) (.fork (leaf 127008023044231) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57731139264581)) (.fork (leaf 4473315) (leaf 45099130993))) (.fork (.fork (leaf 58203051) (leaf 96210421866511)) (.fork (leaf 58384685) (leaf 119311441666201))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 132507057823917)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4276505) (leaf 132506789404873))) (.fork (.fork (leaf 28039358603267) (leaf 1247920940039705221737177612408)) (.fork (leaf 593) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 689) (leaf 106113677910169)) (.fork (leaf 4432411) (leaf 4407683))) (.fork (.fork (leaf 134702591025205) (leaf 4407751)) (.fork (leaf 457066963705) (leaf 56875785))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 140204577906811)) (leaf 30238650343447)) (.fork (leaf 134706081079523) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 96214717030447) (leaf 106113677893785)) (.fork (leaf 792339658304644129070137081888) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4260225)) (.fork (leaf 655) (leaf 88521223397525))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 62129856700463)) (.fork (leaf 4309253) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 53975463)) (leaf 4399639)) (.fork (leaf 4440475) (leaf 17044242358287))) (.fork (.fork (leaf 57285435) (leaf 141304358969537)) (.fork (leaf 455456154355) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 58384669)) (.fork (leaf 141303956250817) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 135805190037703) (leaf 4243813)) (.fork (leaf 46732801122309) (leaf 4473303))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 132506789159081)) (.fork (leaf 136905775308983) (leaf 4465183))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 66528306044981)) (.fork (leaf 35737416605737) (leaf 105015105904783)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 85221614641283)) (.fork (leaf 48856629288) (leaf 4588003))) (.fork (.fork (leaf 469013799703) (leaf 57252663)) (.fork (leaf 35737953542169) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 127005338427527)) (leaf 469282267927)) (.fork (leaf 136905641205941) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4424117)) (.fork (leaf 48933703852101) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 135804115935383) (leaf 87421577486363)) (.fork (leaf 4588027) (leaf 4309289))) (.fork (.fork (leaf 136905372803241) (leaf 134702322573365)) (.fork (leaf 57645927) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4596271)) (.fork (leaf 66526426865689) (leaf 679))) (.fork (.fork (leaf 53926305) (leaf 141304224768245)) (.fork (leaf 4522421) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 673) (leaf 96218744414255)) (.fork (leaf 583) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 51407077454) (leaf 4440469)) (.fork (leaf 4538785) (leaf 18144022454287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4292895)) (leaf 53942691)) (.fork (leaf 58384725) (leaf 70926889607277))) (.fork (.fork (leaf 106115691307167) (leaf 693292364427729395758477246472)) (.fork (leaf 4243763) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 110510650499207)) (.fork (leaf 100617059360903) (leaf 43891023967))) (.fork (.fork (leaf 67626206978075) (leaf 1138976170883411369896294056012)) (.fork (leaf 124808194449539) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4473301)) (.fork (leaf 641) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 133)) (.fork (leaf 135805189939383) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 4506097) (leaf 99513654550581)) (.fork (leaf 4555177) (leaf 131403384938543))) (.fork (.fork (leaf 113811198697607) (leaf 113810124955783)) (.fork (leaf 46843117578) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4407695)) (leaf 87421443301511)) (.fork (leaf 647) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 132505178579145) (leaf 18144022437911)) (.fork (leaf 48934106505241) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4588029) (leaf 4358451)) (.fork (leaf 29138736029701) (leaf 29139004497941))) (.fork (.fork (leaf 57056031) (leaf 112711552966797)) (.fork (leaf 53778831) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4456953)) (.fork (leaf 53008689) (leaf 141304358969585))) (.fork (.fork (leaf 106115288719541) (leaf 56711925)) (.fork (leaf 940910596906454227163330347068) (leaf 1178586625400023222798062420060)))) (.fork (.fork (.fork (leaf 4276485) (leaf 5218911)) (.fork (leaf 1030033819615609698666218127392) (leaf 55531042054213))) (.fork (.fork (leaf 130303739125805) (leaf 58384657)) (.fork (leaf 87420906365063) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 585)) (leaf 55958169)) (.fork (leaf 48051224604) (leaf 47782756376))) (.fork (.fork (leaf 4325659) (leaf 62129722466349)) (.fork (leaf 1228113899115955198964373258352) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4325655)) (.fork (leaf 105015642808479) (leaf 70927023743041))) (.fork (.fork (leaf 53565813) (leaf 139105066262651)) (.fork (leaf 58384717) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 140204444672231)) (.fork (leaf 127007083520135) (leaf 66527500738633))) (.fork (.fork (leaf 122) (leaf 4276553)) (.fork (leaf 5014110) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 472369652513)) (.fork (leaf 4497955) (leaf 35736342749209))) (.fork (.fork (leaf 461496689413) (leaf 950815326183454880137596502112)) (.fork (leaf 4456961) (leaf 70927023824991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 136904835899561)) (leaf 114912858317001)) (.fork (leaf 99509896388629) (leaf 51132995575837))) (.fork (.fork (leaf 42145980485) (leaf 4473223)) (.fork (leaf 35738356211759) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 732911280207620468745741565960)) (.fork (leaf 95117218521101) (leaf 4440541))) (.fork (.fork (leaf 96210421899303) (leaf 4587979)) (.fork (leaf 4587977) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 599)) (.fork (leaf 56187573) (leaf 62127843434569))) (.fork (.fork (leaf 4538779) (leaf 100615582834823)) (.fork (leaf 4309361) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4522401) (leaf 136904835915977)) (.fork (leaf 59928820162629) (leaf 4358523))) (.fork (.fork (leaf 623) (leaf 41743278143)) (.fork (leaf 62129454227497) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4489665)) (leaf 99513654485013)) (.fork (leaf 4522451) (leaf 116008879808643))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 43085619283)) (.fork (leaf 132507057627309) (leaf 58384671)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1064700371882249584611865968782)) (.fork (leaf 70926621089897) (leaf 39058595863))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 470624609051)) (.fork (leaf 52822711) (leaf 118211393151111))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 970605442699177659059233914888)) (.fork (leaf 88521223381137) (leaf 61029271330887))) (.fork (.fork (leaf 49796268086) (leaf 478410187567)) (.fork (leaf 4227353) (leaf 4563499)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 132507191861423)) (.fork (leaf 55530505150469) (leaf 56154801))) (.fork (.fork (leaf 100617059377319) (leaf 141304358985967)) (.fork (leaf 4260177) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 56515293)) (leaf 51944013910)) (.fork (leaf 457201197817) (leaf 4473271))) (.fork (.fork (leaf 54696447) (leaf 4325717)) (.fork (leaf 138003407855771) (leaf 4489633)))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 106114751766697)) (.fork (leaf 120406926319643) (leaf 4424137))) (.fork (.fork (leaf 138003407790235) (leaf 106115288703145)) (.fork (leaf 645) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4473257)) (leaf 42336097181701)) (.fork (leaf 1079557465668652625655670014100) (leaf 4342021))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4440451)) (.fork (leaf 114912858284177) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 601) (leaf 56351433)) (.fork (leaf 53959077) (leaf 47830836387863))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4342033)) (.fork (leaf 56171187) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 473711993635)) (leaf 96214716899343)) (.fork (leaf 99515801968661) (leaf 4407707))) (.fork (.fork (leaf 141304224686273) (leaf 4456919)) (.fork (leaf 35737953558581) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4309293)) (.fork (leaf 4260169) (leaf 478275953455))) (.fork (.fork (leaf 42682916941) (leaf 1193447346517305449837751713954)) (.fork (leaf 132505178546321) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136901614280857)) (.fork (leaf 4235779) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 757673105447744466510940487698)) (.fork (leaf 68726792233005) (leaf 4342041)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 827006209390692394298373619726)) (.fork (leaf 55073325) (leaf 40266702889))) (.fork (.fork (leaf 4210971) (leaf 26941055115281)) (.fork (leaf 1138976170883411369896697167948) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1262776220732490710621275799678)) (leaf 140200686117039)) (.fork (leaf 57662313) (leaf 472235418401))) (.fork (.fork (leaf 55450203) (leaf 65424633258007)) (.fork (leaf 101716973658265) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 792339655980340863884071403552)) (.fork (leaf 52212482138) (leaf 135805324288227))) (.fork (.fork (leaf 35738356211743) (leaf 134702322065461)) (.fork (leaf 99509627953173) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4571537)) (.fork (leaf 4407767) (leaf 96216999387271))) (.fork (.fork (leaf 4571523) (leaf 70927023825007)) (.fork (leaf 4571527) (leaf 4292891)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 70927023808625)) (.fork (leaf 83022322917507) (leaf 26))) (.fork (.fork (leaf 453979579121) (leaf 24740957921293)) (.fork (leaf 4440573) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 56924943)) (leaf 1030033819615609697566438064160)) (.fork (leaf 140204578660475) (leaf 50467438656))) (.fork (.fork (leaf 4587983) (leaf 4211015)) (.fork (leaf 1129071441495703231432567619656) (leaf 4227369)))) (.fork (.fork (.fork (leaf 54860307) (leaf 35736342700049)) (.fork (leaf 96218744217647) (leaf 441898509007))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4391245)) (.fork (leaf 40669405231) (leaf 135804250415303))))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1084509830362490931463398277174)) (.fork (leaf 128106594902153) (leaf 66524816023605))) (.fork (.fork (leaf 4571585) (leaf 114912858316945)) (.fork (leaf 58186665) (leaf 577)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 52228882915351)) (.fork (leaf 4243835) (leaf 57730333745221))) (.fork (.fork (leaf 4489679) (leaf 62127843418185)) (.fork (leaf 4276521) (leaf 57432909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 732911281978543932467369508872)) (leaf 629)) (.fork (leaf 55528894341157) (leaf 29140078338053))) (.fork (.fork (leaf 58384681) (leaf 117110136316053)) (.fork (leaf 1163737994057491022556762914902) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1129071441495734758279361364040)) (.fork (leaf 4358441) (leaf 127008962797667))) (.fork (.fork (leaf 70926889525313) (leaf 4260175)) (.fork (leaf 4506061) (leaf 68727732084829))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 250)) (.fork (leaf 57105189) (leaf 62129722662957))) (.fork (.fork (leaf 4407775) (leaf 4358465)) (.fork (leaf 55401045) (leaf 822053844696854088489839919116)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 96218610196615)) (.fork (leaf 99517816021045) (leaf 51133264076869))) (.fork (.fork (leaf 4292909) (leaf 4260119)) (.fork (leaf 1143928535060736335292688089166) (leaf 99509896421429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 138003542139035)) (leaf 653)) (.fork (leaf 137997233119323) (leaf 58384719))) (.fork (.fork (leaf 56367819) (leaf 475322802985)) (.fork (leaf 106114751783085) (leaf 4211019)))) (.fork (.fork (.fork (leaf 4538825) (leaf 24740957888517)) (.fork (leaf 62127843385361) (leaf 55974555))) (.fork (.fork (leaf 88521357598865) (leaf 4456873)) (.fork (leaf 95111849811981) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 74225826193411)) (.fork (leaf 53823291506) (leaf 455858856691))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4227345)) (.fork (leaf 54303183) (leaf 649)))) (.fork (.fork (.fork (leaf 53598585) (leaf 68725718491165)) (.fork (leaf 58384761) (leaf 57072417))) (.fork (.fork (leaf 106115691372719) (leaf 56335047)) (.fork (leaf 4325661) (leaf 110512261243017))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 106115288703129)) (leaf 4407799)) (.fork (leaf 1134023806189555049689116655690) (leaf 99513654517813))) (.fork (.fork (leaf 435992208065) (leaf 18143888220177)) (.fork (leaf 1059748007188411278803332268172) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 4301323)) (.fork (leaf 437334549187) (leaf 53385567))) (.fork (.fork (leaf 53017886822) (leaf 466194883345)) (.fork (leaf 1015176725534081272640691126410) (leaf 88521357615247))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 911196409186092209084383756336)) (.fork (leaf 443643552467) (leaf 4571553))) (.fork (.fork (leaf 48453926946) (leaf 110512261177481)) (.fork (leaf 122606352326811) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4555191)) (.fork (leaf 56908557) (leaf 124807791796355))) (.fork (.fork (leaf 53205321) (leaf 53188935)) (.fork (leaf 1084509830362490931464203714614) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 3 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4407779)) (leaf 131407143362735)) (.fork (leaf 117111747322053) (leaf 134702322327605))) (.fork (.fork (leaf 476933612333) (leaf 53746059)) (.fork (leaf 56531679) (leaf 4358445)))) (.fork (.fork (.fork (leaf 154) (leaf 35737416605713)) (.fork (leaf 458543538941) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 120407060602907) (leaf 4276531)) (.fork (leaf 911196408632676376074215096368) (leaf 4260167))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1138976170883411369896696709196)) (.fork (leaf 132503030833297) (leaf 132504104607917))) (.fork (.fork (leaf 4506083) (leaf 135804653068439)) (.fork (leaf 54494462076) (leaf 4407755)))) (.fork (.fork (.fork (leaf 4292893) (leaf 48185458718)) (.fork (leaf 4506001) (leaf 35738356146207))) (.fork (.fork (leaf 141304358985951) (leaf 4260121)) (.fork (leaf 130304007577645) (leaf 1129071441495734758279226654792))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269251cc467134928de0ca89a4946b0c5c4d24a33804e2692518c81f134928be2c389a4945b0b044d24a2b8d622692514c42d1349289e0a589a4944b091c4d249a7934a18fc4d34a23934a060c4d34a21934a164c4d34a1f934a0b3c4d34a1d934a10e44d34a1b934a17e42824a19934a0dd42824a178ae6019a50ac7931349284e28789a4942309144d24a0f8ae61c6a506c57308f5282e2b983ed05e128262da89a6940f00ec4d34a058fe6269a501c563134d28064d3802b046922ae45589a693ff269c2c4823493fb1f0c4d349fb8a7a269a4fcc275134d27de33b89a693eb0f8c4d349f381da269a4f8c479134d27be0d489a693db0c9c4d349eb934a165c4d349e9934a0b544d349e78d7a269a4f2c9a7087626924f1c9a70ef226924f0c9a709e626924efc9a7043626924eec9a70c3e26924edc9a5072e269a4ecc9a7015226924ebc9a70f9e26924eac9a70ff626924e9c9a7041e08d24e8c9a70c1e08d2443c887134d273e4d38227134927361d189a6939702cc4d349c98fb6269a4e3c28b134d271634589a6938715cc0c649bf8a7210ac23285ef03d61bec08a86af0e520e0c03249a98cde09024cec99d08da09ba4e0c7130a9611044dc8485072627044ce896313520a5c1d0826f05be11b41e0821701ee26fa4e0c265063a09ba4dfc413033d26e63778963137126f637789b98ea2067a4d4c999102a234446781fd027e15ec4cf49bb936221cc438886b137621c443589a90456244448a89b909fd26ee3ee8913123208ac27f858d013d26e64d1858d03be26de3e3886f88fa1fc24d4c9b1058e027c306858d08fa13fc3f8891b03be268e424884b0e6a0fcc03783ba90d326cc4d8886908661f1c23e86b7013e268c3f881df00de26a41f98865122a08aa4d4c53f08661f1c23e809f0d6e26a2434c9b113661adc219809f10d221bc4dac22b122213fa4d9c53f136306ac4d7c84d109626bc12585df0d3e0a7c0ef87dd00de23b41f949af8776212439a88e711d20fcc3ee851d053e177a4d6c265063a0e4a4d5c4ff10ca08aa4d4c4ff1346246c3f883f303be01ba4d2c7971349269e28a89a58be20daa4d1c9a310ca21b411589130fb9268e27f8911123208ac43387dc93430dfc4668600933f0dfc4c18600933b1ecc4cdc7611333205415a49978282113a4cac4d5089d264e0ff844e932317ec227498f86f2113a4c6c7e7089d262e2a9844e931307342274987889e08dc0b54985889e1b640b54983889e0bd40b54981892214124bfc1bd0a0925f619d850492f701242824979900614124bbc7150c6125d60d1863092e700d431849718ab218c24b7c2990c6125b634b863092d710243184969848618c24b3c6390c6125962d3863092c718c411683ac92c318c43ef83ac92bf18c434783ac92bb113c0c380be92b7113c18380be92b3113c00a80be92af113c41780be92ab18c431a82f092a718c41d982f092a318c406082f0929f18c436f82f0929b1ea4282494b84fe14124a4c67f0a09251e07c8504928b1c8c2824943890e14124a0c1b10a0924fe2de8504927b0cbc282493b807e141249cc31f0a0924de282802f046924d628283ff046924ce28281cb046924c61af80be925f01c405f492d8f3e02fa495c521017d24a62ce80be924f0b7405f49258d8602fa491c39f017d248605f87d70dad247e05f82870dad247605f83f10dad246e05f87310dad246605f84930dad245e05f81bf0dad245605f833d0dad244e05f804b0dad244605f88050dad243e05f863b05e1243605f83b505e1242e05f80c305e1242605f86e505e1241e2c58504920b0b1428249038d6a1412480c2f1086202fa47fc2f102a202fa47ec2f10ee202fa47dc2f109c602fa47cc6e905e123de41882f091eb166417848f385ae0bc2478c2f10e560002477c2f1036a0002476c2f1066a0002475c2f1008a0002474c2f10ad20002473c2f1054a0002472c03102d5238e3f5816a91c3155c0b548df80c205aa46ec78f02d5236e11e816a91b318cc0b548d782d6210c22748d582d616ac22748d385d205aa468c16b045e113a467c16b0fc6113a466c16b0d2a113a465c3670469232603d8234918f1e9c11a48c58a5608d2461c259046923063278234917f05741d648bd8f0a0eb245dc4fd075922e611483ac916f18a41d648b5875a125431848b382d603ec36b48b182d61c9436b48af82d6122436b48ad82d606cc36b48ab904208d2454c1290469229e3a98234914b12fc11a48a383ca08d2450c5e70469227e1b18234913b1e8411a489b8a4a08d244cc2550469225e3268234912b08d402f85049127142411a4891846a08e4282488f846a0ebc282488d846a1144282488b846a05c42824889846a02e42824887871a08d2442c77d0dad220e27b86d69103188c36b487f815a1b5a43ec7d30dad21ee36b85ed017d21e636b8079017d21de36b87a5017d21d629486d690e71b5c06780be90e31b5c23080be90df1b5c18880be90db1b5c00f80be90d71b5c40c80be90d31b5c15c80be90cf1b5c35680be90cb1b5c21480be90c71b5c081800090c31b5c399800090bf08d414d850490bb046411a485b8e8e08d242cc4af0469215e0ec823490ab175c11a485386a208d2428c0190001213e000846f05e12136000834905e1212e000805d05e12126000878d05e1) (ReplayFast.packedGroup 6 0x247448b83cd151629f44d54b8f913227fc35583390c86070c5a9cb5306b52b660628ad8971b24144be894b0aa2058c1508af503012e2e43b81b697131fc425a4b878d92276c0bc89c3084609425c2c7b50b9a224a5c1c49f07ed2e061fb849f0d192dfe344880696fb17bc37d4b6f910e071a4cdc99b04dd2b5e04a85ef15ad26ee2a5833f098e0f1c2c28605130e213c12080e702be12b456385d508ea025435786fb0bde201c3ec829713762dbc3704b7b87b2276c2994b6394a62d8a4dcc4b907820b7c05881c1025e096c01284dd0e3219bc30282410b0a26e41e38441098e152c19f4b798776212439a4a8395062dde4d68a8496eb17841a04b7388ea075a5b8c8b514a6274440781090f6a1bc42d189c313ca1b225b7c63d04be1124575caeb09992db652f87ff11ee123a4dac2c70f8e18342c689b496d70694256486f91d62b1c0af49b7923e247448b82c7136e08ac426860d10de1f72572c0c515c92da656d86e096cf0fa417f4b65936210cc1e6815e96c71a745564a238752288c3c44b5f94b227fc5af4b618cce142c06f4b5f8dd627d424b4b5d8e8a18da5adc1fd0a5d2d660a486a50f152d5e4a7895103712bee141883f12c9270609a87ae93530bac3684b01852e2c040e0812f04b6009426e8719135218144e08afa935b260c1bf89ad04dd2d561a08b538bc20a32569cad30da12d465688008969f0f3453e84fe969b008428687fe965705245954ae78e2612145738392960b0e9458282e294ff0c3404c4ae7930e2b9c466860104de29fc5a5c31d03fa09924d0c3d506ee134435389a0969329840dd4b478b76078a5a2c5ef01a12d0e11084ba9683099c00388d2967f1bbc2204b2d89f60ab45964b3d951e0e4c2428712967729a44224b39904e029259bc43d02ed2cd62068636965b253c4a8895315122cb41e74b3393721102598c4c70ca2074a586cb0d0e252cbe370863d08912666048837f133214ba596ca9f0a812bce26383c70b0a081c0328095103a174435786fb0eb22bcc08a8473047e0e640508a88965709ac0234b2987aa1804593c6a706ed2a3e21081fd04ca0c741374a8987ce24dc0784adb88b22b6a56cc16515b12bfe57f8016933b267427549b383ea26ca580cb0104492b86570841295df1f2c413826e956b06942568ab515de175423e847504822a9c5448a8e964b0904591c4750ba92c861758472963f0fa40014b1d8d5e0e0a58dc0af121f04141794a6794ce243a55acab513652c661db84cb034d2c5e1758548933f0f541bb84d10d4e267a58ac2eb0f452a0e541826e9627185c3364ab784be1632573cae704dd2bde2c28af6957f26cc55f89af156e18aa588c21d0fa92c3e2dd85e2961b0e4c2424ab395661e1a585ca3d0e152ade5568ab705c52ab650c8aac96130c3412b4b0784be041c02a84cc960b041c02a875c96071f644034b01906e2bfe127812315c32b844ce821695e702543578af30df52bf62c2860495db2bb42664afb8b0a0cfc57cc4c7078d26f64de86c500652bde103806493370c744cd809095eb1dec33e4af3898e1d641e381150b0a2bc4103823f00c92bc63f489a70aa92bbe3e38433079a1d74576c0550dc2041c31e844907492bae1d2810700a92ba6186812495cf26141bf89ad8e2626644d68484956b2ad40fa490f921e25544ad817295cb1e1c571c5f5016e12644064ae181ee1c4a56fc125061a0b8256eca75077d2b6e2808ad98fc207142ba836f13652b5e37d86ae95ab10f40b64a9b927e24144ae895715352b4e175872095a30fa40794aa9920a2aa2567caa109012a6e2a8847f1536058a566ca1902cd2b2e0f78ac98dc205ec31e86cc958f212439a83bb10d20f342fa880d093202dc3c380c50dc12b1646a834a911b1bb4446824c92c3286c4b082e10b420a0c3e8868308e2282c47d88ff127123d622688f504612b0e4298a49055e21f6098887d03d92b0654487dc957f1f1c21983cd157b17d4370880d018a12643c380b69577239c1f94ab988fa18341154ab783ea2ad64068499016e1e1c559c0c50dc12ac632b81dd099e241450d82bd0aa22a940b34a939526211a552c2f3154a058a557caa30e412ab651a86d29557133c3694aa98aa2058a553c8eb11de268a552c77b03012a8e17588469543198c3e44a9f861a0dc254ec77b05f12a6e3e4866310812a6621e8456952f198c0ce4a95833a198c2254a9385d6003a548c84705d620ea547c8f1109a1f724dbc86510ce13fc3ee858d136d2a363e3847c951726c421983cd02bd2a263f881de9367057c380815313652a1e1bf826f1332099418e4a8594fe1802541c1fd04ca0c741c984850e252a061ea84d106fd29fe40a857a9333266409f499b9336022253ec6b7136526c604f89b0935f1c744d74a7b81061eb253cc52d04b929de32983c894eb034c37e4a73863200a2538c2c30d6529be217814c94db1dbc2704a6b84161822534c3870135299e3e0853a94cb09cc33a4a6387c203aa530c3250071297e3f6855c94bb0a7434c4a5b881e046a52cc7490961295e0ed85da94ab0d540354a53818e1b9a528c45b0309293e1818010949b20ac2ca4a4b85a61aea524c77709e1291e10c861c934b10d44d24a4582aa2692521c4e91349290610989a4947f18544d24a3d934a0da42824a3b934a0204282494d929a)) (q (ReplayFast.packedGroup 6 0x337652e81a090c3292c43086dc99b727fc52c805299b327fc52c834299af221c529880e99ab221c529849a99a727fc52c81c299a327fc52c8496999f29644a68444999b291c47e84189997286452986d2959b294c56648f594a6286447a4cc994a6286411849b994a628642264aa9929629245544a6192a629844ae8624942f254c530895d043d273e4e786630ba6285a56cc6e115b205ea5cac6e113722e524d9c2e3136602dc24c4ab782be2adc27f4b4f969e057a4e0c9c102bd331e0af825f058d33160af83cd0865330e115862b09ca0f924d7c22b0c5618344d74adb845613940774b3984de2ce43364b4b969609ba580c26f059a09f25d1c297080e2e8c3ec804c95ff0a5c0198aff07412e9e14b83c1174d2c0e5818296974b2e94144829697432e840f58114968b074c5a28b0096e7090431b8b7315b52bf61208afd01cd330601684fe997f0dfc04884d10cc12c9e0488601164e19825adcb5b012132f62e284069977174440e809496d32da415f85d0963b019458e8b22968f1c4c5a3819e933b1c4c336899d09092c3e587871299731c4c01e8072996f1d440cf4ae195c2067a65ac0330782167a5cfc0330dde1b1259acb9f1669224e2f084a71125270e2f083c3138532ce2f088009963178434949e7893e0c144f34caf893e032c4e14cad893e1fe2655c49f0ad532a624f8202994f127c0e84965820a11544b24ca5820a137a651c3e902fe2592505c3e90c42282a650c3e90711327e1f4838e993b0bac17e8964909f0bac28d884e99370bac0558a0a99330bac1584c9785d6027264ac0b504a2270a469c7ab0db6234a649c7ab0e7e224a562c7ab080a2b12648c7ab03c1323e3d5810c991b1eac2a74c8b8f560a3a644c45306ae213a643c45302ae282a642c4530cbd320e229820c9903114c3b648d7861a006c46b4989861a12944c44c7f861a0f740724923861a189c4914c7d861a19044274c7b861a107a63cc30d029d31de186877e98eb0c342c14c73861a0e02638c30d10152ef629882d9177921d629881e710e931be29882c898db14c43974c6b8a6214da634c5310699319e25482f711a53196254801313cd2e2e254872d1715318e25486f113853186254882898bf18ac1c583e498bb18ac3e389ae97131f742a68329023d2de63ee854d17122de262dc6630e7a262262cc663001a2592512c6630f2a289249cc66308e224e262bc6630446248a62ac6630a8e282a629c6630d35314633183b0989f198c0ac4c4d8b622b12625c17511a5312641689e6988f0a444f34c45839e224a621c3fd112531064198bbc987f1cec5de4c3d81fe2e2a61dc3ef171530e63428b8a986f128c5c54c358eae21d2619c12b10e930c632389c2985f016c4e14c2d82222622615c293131130a62008988984f1b8c4b24c258a262892611c353144930863848938983f056c4914c1d8f02248a60dc06d109d3066124884e982f13d45054c158fee178a609c18b0f052cb63578094970f0e2c07749b3901a26ca5b8cb8716e12d3652f8b4c96c329345b0487d949221f2531ca631659304653a87f4981f29d42dc4c0d94ea1592605ca75065530265318658980f29343dc4c05949e1642601ca6509413006536841497ff29243514bfd949e10da52aca5508ed2fee53c841c94d329a42014bf994d2044a5fbca6905292fd6526807c97e729ac37a4bf194d60c3a5f7ca6b01992fb652f833697d7297c0dc4be994be011a5f3ca5f091d213e42783b897cb29e44084be394f2140a5f0ca7901752f7e527882497bb293c1654bdb949a037a5ecca6902dd2f5e52f81e897ab27ac35c4bd394c60e425e8ca7501912f3e53a845e979b29ec1984bcb94f601025e4ca7b0e4d2f1e52481ec978b297c2624bc394ea190a5e0c8b50d912efe524875a977b21e435f4bbb949213225dcca4902612ede53184e6976b298c3094bb394be17025d8ca4902c5235e46b8816960f27fc58348a992ae29bc3a54a7192b229c43054abf94b22afa5c5c8ab17152dbe5298b6e96af297c5ab4aad94a62ab2578ca6915e1288e53c8a22942f242450b49c393a2270a562ca0115892dee5268b7a911b29d44464ac391522b0a5b1c94516c52ebe53a82a0975b04543ac86fa960f296402981f1092d26d65cc847d136a097c0af49b794aa19ca5ceca5507bd2b9657285d50dc2069423a84ad173a18f40ef8449136e0e94583815e9557286452981dd15552eae175860697531bfc44c8b5e9577101c37d85c50bdd2de628e824b10962aec5bc49c18c5a1a441a289c095b72b6c3704ba785be0e82572c6e115ca2a2a5d2c56d174701fc5d0c465160310ac5b4c53916472c8c1a78b689373045c5cfcb9f13722e4c5804b9f95ce26e2591c0370baa0c8c5914ac7958e175423a88f104812b1e0af88e9158d2c8e4378240973b2a9c12048ef91de2c8c5ce48ef91de09025cec15f11ce2b1a5cdc89714a6221c3b989ef09352e6655381df11e21fc442687dc90d323ac5bc8869079a057a5cbca6308d12e5628882e6972723444678a8297232134425856f04ce079c43a49ab94f617aa4d8c9b1045529f647e88ff09752e1e45a89d113ba2e1a55fc9ff01aa22640e14ab591d6090423a85d5149a057c55a8abf0e9a0b8a5b2cb6502be0f342198a7d0f8e13fc4d788650c56150c1154a8b82be) (ReplayFast.packedGroup 6 0x35fc4298d7a9b17170c5e84b339a3a35d45478d17161a2cbc59984ad034a2cb45be8b03130a261c4d04c4d989a21b46cd8cc7170e35fc5cc8d350b96226c4d64c4d951e2c346bc49ad90aa2f1a6cdcd79161a2b9c5c9886d1696366c4d68a85189a2bac59784ad034a2cb45be89631605217e5868b4b135a2a1454787e513ea22645834c4d961a2a3c3f28d0d1b3203d462689f511322c1a626c86f166a2d740d28b2d16fa258c6c84d9b9af22b9c5c9886d1506366c575886f1a1a03d459a8b5d034a2cb45be89631b21366e59784ad034a2cb45be896316052a0e44c8b0d172a27044118a8f0fca2e645418a6f1b36336c66c89dd13b627d46268891186e2ae466186ff035e3302541cb0d16962a3c3f28ae717262e64541885f165a2df44b18b0290bf06942568b2f15d634d46cc89c513ea336c6ab88db12c6267461b8b030aa221745be8b689507258c5868b4b119a2a1454787e515ce2e4c4348ae317322c0c5be8b2d034a12b45978aeb198e34d4686892f035e24c462f89f5138a2a0c66d899d14f6007446d899b186e217c42e8b6919ee08846c58ac90a82036446b4d9789de365a6cdcb0d169623345428a8f15ce2e4c53d8d57133a366c4a58aeb165e12b40d28b2d16fa258c581494b92962e644a9894f1a6a271461b896310be21745818b7d04422da42a8897d0e3e2b3c6084d9b9b322bac59784ad034a2cb45be8963160536665cc8cc71a1a06bc62f4d97938a217461b4d9593b630da6c9c987130a2d2c5ddcbbb150d34365cc8d8f151936466c8891d1a1a2c0a6c8cb99151a2cbc5758d8f956e219469a4d8793322d6c5ddc8cd150936365e48cce99fb226437f8cd89abf2a14540486d922e21dc4368d5f04f633f46bc8d8d15d5357e436891710ee21bc5cc8d5f172a27044888cc715d633044388d849abf2e1c6bf8d5f1af2229443b891717262c3454785cb12c62c0c5be8b2d034a12b45978aeb136a03a45dd4d5f96ba357c47681a515d62cb44da8b7d16062ccc5868a8f0b96226c6c34d8d922e2e4c59784ad034a2cb45be8963160533f64378b9919fa331c4da8c5f1af2258c5868b03151e2df43f28b2d034a2ea45ae4a839af22c3454787e5114e2c1c66d818f1505362e4a9894f12fa19e26c4c8c50b862b726c3c0e91775361648b8b2f095a06945968b7d12c62c0a56bcad70349360e5758cc69b0324445cc8a8d156e2cbc5754d7f91e22a9c5abc84d171135f66638b2f15d521b643b891711e22a9c0518d7917262c3454785cb12c62c0c5be8b2d034a12b45978aeb198e26d45c3886d1afa2e22650c5231acd258e4b18d2096232c446508951129e23ac5ab8a0f97ce09dc5074b6b95d62cb45b58b2e9afb226c0748bba9af7226c0748bbe9af334744b18cb7173d34764378b7f174a2df468e4d77888e30ba6bacc1312c62d1a6b9cc071ae332a43464d6f83f626e26b6c91b123231526b5cb93097135a651b89b89acf105c6674a0b922a244c5054d658ebe26e26b1c86b10e22adc4d84d618636334a6afcb35165d357648e898895a72f845698bae9ab733145a78c5d12221e6c4d84d5989f630426abc6ab031e2dda6aac1dd0e9a317c5bc4d53963a2df42a58b03067e2b9457c8af69aa32adc4d84b23998a2d3c48889b0937f26fc5914d4f8f6e29da6a6cb2516e635345598ae29a9b33144298d4d1a22214c4e889ff06b227246a785c7101232345c58cd901aa037464988df11a5353e4e4835910a627444ff8bff0eca199466c828d138622fc4494d4d936224445a783bd0dfe03a466c828d16ea2ffa689ccc71a25352e4f98cd49a9334ec5564d4795de2c3a6a2cb7d168a038458e4d4399aa35062fe8bfe9a7f27d45ed4d3d956a102c69dcc7d05d934e65ff85fd1a6f27cc66a4d35998e2ae2699caf9165a32ec6998d23175934ce57c8b2d1976002c5d64d29998e34a2698c93b1a5f28dc47a4d2d969e331443289b09a5326bc6948c5c9a5724fc51b8aaa9a53219455b4ba596fe2e945be8b2d15c9349e3888bc0958b13bc5624d2594122f02691c85b139a30ba4d0c421134134865708cb49a3f2acc5714d1d965a343a68dc66917e534665878d1799f22bba68accc710e221ac6894cff916622b467f8cba9a2731744d78911156d34464388b4f10d6244466289b09a1f069459284ad1a1b2bb467e4d0b97323162682c86b136234144388cc115722e6457e8ab7095a2bb2681cd0510e2330462e8c5f156e2e645758afd1a05342646888cf1a0f2d6c4cc8983150923b659a8b2f15d621c44358a8d19f733ec55b4b7996f223b42a68561023d23b647488ed134534165ca89c09a0712b45974d01945e332a67fc12111221d3a67ec87110d626d267dccc712222ae267cc8d1119e10844cf4b5f896e29244528b5f16aa1a8a558ca4914a62ac267bc9ff14b20c6c24b4b2b8822297c5954a9b949225f454d4cf593aa127c2df856699e727543d5848b0acd33c62298775014d33be4ea85310086159a676c9d509520ccc2b34b0b91aa198c1eb8b0a99d7198c30c80a69783274c0b48bc099d323540458b0a97ab06645ea4ce789da029a552c94514a628dc4828a191492157c1fc86f9154a08c25acca1914a610445ac4ce59216292c1384a7794ee04ea671ca5d12a2051a670c88714a617225a4c8b31691337e4568a6f05a1))) (q (q (ReplayFast.packedGroup 6 0x258e1fc8bb0966b2cd44b18a831af12cd659a8b9910d6258c43b8aeb1a1a3664437886915ae271464181c91a7d2cd65478b0d1af136665cc896310ee21a46cc8aeb150635e25ccc96317322cd469a8aeb150635e2436c075024e0a8c6c34b3592c621a413d80a3166a35e45cc8b0d10da2a3c5be87e5165a06942568b2f1b022bac5d48cc718bd313644c89f519b521a65cc896310d2313443588f1123a24c44968b0316fa2cb40d284ad1b062cbc6bf8aeb198e26b453189ad10d23134435896311e224745818b7d165a06942568d831afe120c6ab8b3494c7317c4e28a6314ca226c42a8b7d12a2254c2e58c3717fe29bc3b58acf15ea2d12531ca8f161a35e26abcd5714c635e26abca8f161a35e2531c5cb113621545ff8b0d16961f9444d8b7d16d21dac3b28b4519b2298c6ab899c935b3134478886b12c624745818b7d165a06942568d831afe226c4d685cb151e2c346bc48f1989a21945cc8a8d156e2bac4b188f1034a12b45974a6390aa291c5318a6f139230da626c963189a35fc4da8aeb150635e24dac89b136a03a44768a8f161a35e2476c5cb10a62ffa6acc97d1ab121a64b18c8310d22b8c5cc895112a623b44358881123a24c44968b0316fa2cb40d284ad1b062cbc6bf8aeb198e2ccc2418c5f138a321453280d7027207e46bc8b45133a354c5868c0912922a3c09b81c915aa2c445ed8b0513d227c42318d6f15913216476886b12c6220448e8b0316fa2cb40d284ad1b0635fc6428a8f161a35e2642c5cb113626b2599c88111da21ac4b1891d16062df459681a5095a21dc6c18d7f125a24c44a88953166a2ccc4528a6501ae07e45a28d53181204dc0fb8c85162e2ff45be8b2d034a12b4597885d1af22c34547810f129e26fc55cc9cb0c3630da440c8ed10ca258c5cc8a8d156e2bac5418d7891db258c6268d7f173223b44b18c4d1afe22045418d78910322045758ab9136922065478b0d1af123b659a88ed10ae320c5cc85431af22c344368a8f16fa172c0e48b2d034a12b45978aeb198e26d44408c5e91db34d45758a831af122065bd888111362ffa59ac86f17322cd45ae88ed034a2cb45be8b03122e3642541c86d15062cba626cc4d10462e1c56d8cc7122e24445758cc110e223aa588c9f917b5367649e82a303262a9e6678a911add347658d8bb296ef271c42d8d76955f30345578d6e990721bc641886b16ee34744b18ad7190621dc6868aeb154e258c5968b7d10da35e2553c1a5095a2cba56bc91d01ea2b5a68ec9631a3a2bac47881a5095a2cba68ec96316ee320c43b886b1a3a21bc5cc8cc71a1a2e1c48e8b0316fa2cb40d28b5d0906317c5538d7891d72c0c5978a8396fa2a0c25648f1965a2df44368d78954f27144358b0316fa219c55388f1171221545328a6d161a2a3c4758c371aa629bc6ce8b11159d2b5e5818ad716b92a0e59681a496ef35e44b18b77190621dc541886d10be2df45b58d9896ef2ddc6bc4d83970e2cbc6c14b7792c6320c43b886710d634745328a6d12a223c44a98aa7161a21b45478b7d0b96043c59681a5095a2cbc5758cc71a1a2e1c5bb8931125a2e24452885511d6354c4a78687153e30245a2876b17fd253e4348951129e2fac5f387ef14e6252a475c855062627246174d958fca229442a8d9519b536764a8894f11d636725bbcb0d151e1f945a58867173223c45538b8718be2e244e289f5114a215461b8cdb160e236c5bb4c83990635e45cc8d3515d62e4c5738b2f095a06945968b7d12c62c0a57ac541153e3022641cd79122e21bc5c98c83161a2a3c3f2891717322bd413d8a0f034a12b45978aeb198e26d45d48c5e9907320c4aa80a316ba06945968b7d12c62c0a507cb93165a2df44b18b0299072e1c6638aeb122e24445ca89c1198221c459784ad034a2cb45be89631605255668e8af51afe35e45cc89551a6a2bac5c98ae7165e12b40d28b2d16fa258c58149559af224a448b8a6514da21bc5cc895112aa253c4758b9319062e4c48b8b2d16fa258c5814c83834a12b45ae8b2f0a862bac6638c5f1622258c4368b7d159e08440508c83162e2c845788ba10c92283c6a94d9d842236740504b11961a2e4c5328a6d12a225544a7813903f226744b1886d1aa62c4438685ad15e22e8412986a913362e8c51982a3062a2f9c5118be1050a1c1451f8c5a95eb31344118af5170e2b6c663891115d633044388d8495eb2bd46bc4d9f96261aac0c78d5e95eb2bd45738b93173234d45758b2f095a06945968b7d12c62c0a6cecc83162e283e5078bea95eb35fc68e886f122e24a457a8963165a2df44368d7895eb069468784ad12c62c0c5be8d79114a29945868b2f151e2bac4da8ab915e92b3e4a9894f15122da24a5cb0513e6335a57acb0d151e1f945a5886912a6253c5b48cfd0dfe2a2453d8d5719a218444ce89f713e62bd44a0897d13362c140c98bae9573172c452885701d22ffa599cd7f114a26b42e58a8f161a35e2469cc8d10d627144fa8b8b19b62c1c46d88d29b372fd44d38be090db2e4c5738b02989b2e544e04d1d9a3a313457581a5095a2cba68ec9631a3a2e4c6bc4d1d965a2df468e8d7510da366c5778c4d15d62ccc2e58b99160624745ca89c110462ae45ca89c11a3a35d46cd8aef15d62ccc2e5886519822e1c6bf889b13592ae655c8adb1982) (ReplayFast.packedGroup 6 0x24fc572885f160623bc5b486ff1ae236f46b9879115b2292c5d18a29109e2aac6a985af05da19246278aa118fa2e843dd837d14c22bec4bf8063035931465a78ab315c5370e5b980a31a3d37465bc8dd11b862dcc429889b138e2da4483885f08ba2e642e38809009e322c6318ca9125224946288dd311ee370c5b989c708ba214c5cc804f1952371456c8a2703de20246318a5b0b8e322c2b78c6f18d603a444d884915ca217c5818b6914be10444aa89f919aa335c5b08c07040229cc5368791110633746da8be7050a1a1c54b8aa1189e37226e9c5a51aa531464e38dc515b2289c15981ef18c624f442f8c5113f222ec66b4c5192aa34042d782ed189e2a846288a971ba629fc1598a5b15ca23bc5b48a6716f6292c3638a551ab22e8c1b98a6115f625fc0d64dd38b4a354a6e8cb4f15662b8a6e7ca4b14ba31f25f8c4cf120a24fc1fc84b31762003c0c08aa317e22b326e6c8b919ad264e5ed8c070f2221825f8c1490042259269dcd531a8a104469d8d009b8f16cc6e381ac948b2a5c5138bf9144229144db8c5b14fe320404382e10bd22fc44c98cce9b9727e466b86f716c136d6532841b1b69299e52d8b0314da05f45d08bf915e228845338717136d372653f82b314b6271c5728b0311de2da45b08c0714da1e445258ba31b462954510837317f22bec5d0897f05ca16cc0d68d531b8f106c5304dc593e2110c6034dc390a62d7c5a78ab315c52d7e07486ff16bd37064fc8b9b0886322c3b38c069b7f213c5d14dbd8dd6110c6b9484f87f219a45d8884f001d35c64fa8ba91ae22d826dacbd3168935ce4fa8d7319a136166c28ab51b7236d45928d1f1b6209ec5bc4dbb93e6225c5cd8b8119ed36e65928daf9b5e31726dacd85156a36145928db50a86347a6dbc85511362ffc3328b49939227444558c61171634f45c28c6d91be337a55ac865164a3682655c55b1b4536d66da8b2516e62da456388ef1956214c55a893b12aa36a41de8b4f15662b8a55acd1f120e284442989d1109a217c6a9811d15ca2c0c4ff884b113623bc55a83bd169e2acc5714ab59b522ad44aa856f0b8e20245ba8a35099e31b46378c8d1b4a2d246d385af05da2c7c56c8c4f15421a842ad8bf5125226fc3fe89cd1746318c52d8c3301d235645a28a6100d206b4544889514ca324c1348bb4956b214c5cc8b4f15662b8a655c9a31b622b02675c9d519d525464be89509ab303840f98c7c9a9b22dc66b4d1f9a3e252a6dacdb5164a2b945b4885f16062dcc592889b1a9a29ec6ac88531b520ef46d04d5992aa1d34267893b155a2c7c49d84cf146a2c945728ac711de1a84104823b0e1a30743a68aad0b5e2a846ac8a8f0fca172c483885313a227fc44d8a4f12522f1c5ff8a650eca19946688c4313b622546178a5b0b65356642f8ba50e9a2ab456a82791476241c50c85af1ab22a8c50888531136293c4948bc70b8e013c6468cab1b4e2b6455a84250ae224e44c08c2c956b156c52a855b0e9a2ab456a827905da31d44878aa30b5e28646ac8ab5056e24e44bf898118b21ec46164db5964a2b1c47789a31b622b026d9cabd129536c65468daf9a3e33126d6c93b1b571d342678aac9b4b1d345564da1957a2d3a4aacab3136526961728c2e956b2fd452f8c1b156a2fd460d8a6d14ba1eec0478bd714ce296c1728ba114d2269462c4ab592ea1edc6714d85964a361455a8ab315c625542418da0956b24444a588eb15c533a628c8ce89a7b0b946314d5994ca09841578b9f168a35645898b0e9b432c9442a885f16e60d646d08b7306b221546d4889b1a9a2dcc5928ab315c62b1c69e8ac1198a2a3269ecab3136624ec1ac889b11de268c205836d099e1d3469e8ab50b5e0bb453f8da51b4e2b641558a3514aa25d445a8c589b43354c5928da9156626cc49d87ef15c62b1c4778cc5151a2b044d1836d099e34f41358da09b53226c69c8765011a2ffc6a58b83009d369e4f68cf69b4b272442a828d07ea270c6308b8b05ca236c66f4da3856626da69cc85313e6226c668828d19622dd469c4da18fde24ec55685af116a31626c2cb2516d62acc57181af12ab331462e4a0f84d631f25c9c97d175d252e66289b0958321345604b6b964a2de45468ab315c633125bcc84d16f1217e55e8d1096d3152c19f8af916d232ec5be8ae5160634445718b25156523ae5928ab29983293c59a4d238016348a56dcb311b2319c45dc494f884e2ee25fec66b162323245e0494991960e541ae4c85910e043c621819b19a92cce50f89b691031a7466448ed919234924dac53516e127964fe82ef03921ef41b08bfb13ca2f6a57ac9f919a92b3e04b85d902022f4a4a9c9c3187525460858463175d27664ec89d71885355e33885c3176930e66468c38958b13bc42e89dd13b62b1461c4a6393ea33424d6ca931995267e210818f0d56267a61fc18f0d562d025dfc9ff0b961f945df87650cca30fa6bfc89f13e62c1a6c1cb4b024e01d45dd48f19696148c25e8bba961725ec51f8b0a9b0319c45df4c8381aa2a12686cd0d15912ae642e8ab893c7217444c88ab0fca13bc4658c3713c6276c62180dd19a12b5e69b808d19a121a646080e315b921be6688d998eca2ffa472c85703f22f1a61fccd113b2310a471c8e311ca30fa686cb9b16092e6644d8d7981d22ffa541ca651511)) (q (ReplayFast.packedGroup 6 0x2c866a98b211276133c43b8a4d165a2df4536830b197a2c544f34b2196ea2f6c5bd89f114962b2456589e715462eac5908c9911ea368c52a8a21143e25b464e8967103629a453b8bad14d634f46db4c0196ba27d46368c0117fe2f6c60387650ce229b4525879114c62cc465e828d0f762fcc5418c9f00ed36de2e7886096eb13642ff8b751b6d2c565518b151a0223dc4798bf29507226c5ba89c3178e296c5414dc98a960cfc57c8afd095a271c4e888491b0a2cb45be8b491b92152c19f8af915fa12b46c28b2d1b9626f44388b2f15d633ec5bc8a4f10a60cfc57c8afd095a2cbc57589c7165a23744298af9138e2cb448a89131582268c5af84cf10a6226c49e89c70822370c1768ad50736299c2e581c9185e2f1c5ff8a5b14ca19c459880e11ab22fac5258a6d16f5299e68c8b7d173e2dfa5afcaf716be16946174b5f965a34645be8b9f16fd23766b1891b12322b044d18b4715ee23742d28c2e91bb2df45bf8d19173d372e2a5833f15f22bf42568d85165a2df46e58b03067e2be457e84ad165e34445828a4f11b937265ae89ff13ea22646e48917123a26c45978aeb1a6a2adc5bc885316bd37265818871165e2bac67d8b79096e214c6008bdb180e1e446da8bff0eca1994531828d138622fc4494db5913215bc2e38c69191a33dc4304be5913221be2e587e510dd300644c876709b232345ba886e969b10445a68b2b1a152d1e267836d113624f45be8b7f182610446e182ed125635645078b310ce22ffc2e58d17168d26f6517893d138e29345be854b067e2c0c48b891d123e24844ab895b151626c45718b2f15d634d455b8b7915823744429845d134620240278c63099e32a452d8dc515922b2c4f38aa317562c846808dc311e6354c6d18d3d1442287c5348bac99f733ec54648dd965a21c468d8d1916fa2e7c5bf4d1b93f2225c4e389d1109a21240e4810f180e2f6c66b8b9b0f2221843a085cf19e6373445d8c65111e30ba6e5c9c7149a2cb45be833f15f2245c48e891f124225644ad8a8b13622cbc5758b05156e34d444b89f915822de44d18dd110a611742e38809009e322c6318ca91b962d846038af714da1e4452589e7197a2c5468d4b4990be2c0c55e8a8a980b24fc5558aa30e0e30124f3c70717bd374644d885301d211745ff4d799136214c6bc4d859b0a279c6e849c590921e6c4fa89c510ca34fc60387910c92218443385ce935b24141fc855f135a2ec26dfc89913ea35cc603808d0ece322c66a4a1d978e0c4c5ed4d9d941a34026e1ca2f1b85279e5b48b2515662b8c6628a8d158e2b044f38b79156a23bc4d1836d138a21ac5728d9d01ea2dcc3cd8a1d113207742678905127e0fe45d8800f15462aac5148ad9063635cc52588391b7d28766a988990f3627d46308ad9064207742678a19120a24fc1b68859109227144328ad9055628a455585af05da2a8c53f8c7518fa003c6d18a5512ea2ec450e85771a16338c4bf8a6b127222245a485ff0b9e21846034d9d964a2acc5718cc5151a2b1c56089e716f22ad447789a306da21644e2886b16d226cc4fc8d9d164a2acc5718cc5151a2b1c56089e716f203d455a4d9d96e61e6c6dd8ad906420acc6ce8d5315ae34f44334c61938a22643cd88591b4e0a342d289c295af225c08483f515ad219e42c89d110ce22ac6308b8b19be2374647cced18c93676482893f07f212cc5d885a9108231dc5078d5915422984537897f18b129be42c871f08fe296c5378952941f204c50749e7964a2ad447789a306da21645598ae510d62c0c4e2851f11362e8c4d9893b099e279c4f489f513e227f45b98ad9064236742e58c2f17fe19c42d28d3a9b3b0c84267893b1136147c1b6885910d62c0c6ce832106da271442c880910d6318c5478ba5191e133c49d84111a020bb463e826b161a26f2647c5a51aa536765ff8bc70ce234ec1578a8f084204cc5d28b9f161e2c4c6ce8b5b15dd279e5928ab311de2e8c4d9889b0a3e21644e8884913462ad4572886b1606271445589e706da24ac64749e796e631b45ff87650cca298c1468893117e270a636c5c71ba632346d34c8f899e24ec44d851f10b227444e288ab10d6323c33886651a7631b442c8b49101131b65e38db70bfe2f6c18986491862270c649830118da30ea647cc8f1136147c42c89c511562ffc2e38809009e2e2c6318ca9180e2f6c3c88cac991f133c49d889b0a3e216442489c510ca21ac6e98bff0ce234ec6db85ff0b9e264a656c9d10d9e32b46308c8f19be237446d89e70a2e169460088bb17c92e8e44d851f10b227444e288ab17462e6c0848c8b18c6171c5ff8665117e2e125d1c9f91136147c42c8849138a21946e98bff0bfa335439b8c8b18d21d9c4c94dd3938a21942b7804f18d232a44c94dd1964a37426e1cdc31a0131466658dc384ee26e2672cb9d136e024c6724dd19ba224444d88cc511d62b8a6e8cd85158e23bc68f8db11582268c6e88dc311de2b1c6d88ac11346271c5b48d1f120e31444778ac71b622b044d18d1f10be374c2598d53174622644fa8ba9051a32c429a8cd697472d3c5598ae29ba72da4483885f15ca293c6dd8ad90566374c44c89f50cae24fc4e38ba90dfe35c41468d730f2232c45258ba319ae213c29a8d529ba72d3c5598ae298a32554527892918a2077426788990cae) (q (ReplayFast.packedGroup 6 0x2c045938a0517b2141c0be89c299f32be457e84ad165e2bac64c811d10a6226c6888cf90b96287c5e38bff13d2276c5328671185e2cc452d80e117d60e6c56a8af316ba27cc69f4cf996fa2dfc67c84ad165e2bac64c811d10a6226c68888b3115e304c65c8af316ba36a45828a351276133c66585af15aa0e6c5a68a650216106c6ab8bc69a7b358c5bc4b81912e0c6c5cd8b8119a5358e13d81af1ac531d658f86a117e9234e5098bf49a7f2c1449d8a6f899e332a6abcb39166215bc6378d5695e7150c2418d62943f2bf45f28b5d0906150c6824dc9949e152c5b48d85165a2df45a48dc9143e21ac5818af31242247c432833f15f22bf42568b2f15d6247455b8a8d1582268c4ae895714de354c42c8af915fa271c69f895712ba219457c8afd095a2cbc575891d156e2a34490891f1582268c537865715162b8c4c3898510b2241449f8b7d16fe234c4f489f913e22c145648acb099e07745558a9b05da2b545518b9f0f9a003c41d8bb1199e29942bb8bc9166231d44e3884905ca34f415385ff0b9e2f5c5bd81d510c131d65d68c750eaa318263acc7514962dec0e489a11a8d234e4e38bdb039226845778b0f173d34fe5ae88991a7e1d9c46985fe98032a3458a886b10ca2cbc5818aeb123a2ada685ca7f14aa098c63a4ce3912e335a63acc7514fe31f452a897519c529be32b8859120a24fc4e383f909662ec42d48841154229bc544897f14b6342c6318a0f0bfe292c5bd4af39242247c432833f15f22bf42568b2f15d6247455b8a8d1582268c4ae895b12b2255c5968b7d16fe29b4579830b0c9232f45d68a4f18c312b44e38c611242247c4328b2f15d6247455b8a8d1582268c5458987130a216460089f1138a195c4ad8957127e271c51784cf03ba2aac2d7890f152e2c84578837d14b6306c6318a4b0bfe301a4e2cb05173e2e6c587810f13422bba630cb5d13ea31844e288670bfd287e2a5833f15f22bf42568d85165a2df458a8a4f1b92152c19f8af915fa12b44e38d85165a2df45a48b7f143e2d745f88d71113227d44ff89c713a221345268917123a247c4908a8b13622b045718b2f13462bac55b8ba90dfe0a341fa868d1b7a32c467a8ac918ca37346024d71960635c45978aeb1932344443889c716fa2dfc1858cbd17de22644fa89ff138e274442688491b762b5c6df8ced10c231946e0874097df2c140ee84cf0cae3444571889913ea24fc5cf8d1903921f946038cf714962b245148aab0b5e0bb445a8c7d06fa342a6b8cd3f039234645cf4bf18a960cfc57c8afd1b0a2cb45be8b49143e2d7444c89f513fe372425689c713a221345b48af717e2245c48e891f1242255c4ac895b12ba26c45608b2f13462bac5798d71156d2fc65818d11165e2b8c5758c9917e22c146dd8ad717de12cc32b8905127e36ec6df8ac914961e44159884f19792fbe6768d3f18ca37043b34cbf8966241438b884e964f108446888cf164e260c65f4b0992fe316258acb15160621c45978aeb19f52c5648b8aed1a6930165828a29180937066458dcc97e3195c5f84a1f9b92152c19f8af9143e03d40518d04943f2da46e48905127e152c19f8af915fa12b44e38d85165a2df45bf8b03122e247448f892112ae25644ae8985130e2a2c4d88ac115c62cbc4d18aeb0cae2adc50f8921123e2b044d18657067e2be457e84ad165e2a2c4c3898512ba256c4ac8957129a241449f89c7165a2df45368af30616192465e8bad180237045828a19145e133c0ee8ccb162a2a6c2d782ed001e20ec3408a9716422c245d88af106fa1e745f78c2107a210946c64a1f943e195c5978ae3120a24fc5be833f09660fe45d885a91082003c54f8aa1154611fc4bf8d0b102609ac5078d011812292c5828b3116f6225c4fc8dc1012e1d9c6548ac919161c5c66a8cbd011a310250fcd53143e271c44b89f916c21d9c645853519ad287e5828a2f099e07746658a9b0b5e0bb456a8aa314fe1f34007883b176229942bb8b31143e025c363806903aa2dec1bd8c6f177a050c5e94a1f997a287c448888b10a22fcc5658dc5039226845778b0f173d2fce04b8a7f199e29ec5e48bf303920dec3b384d9134232446598bd714ba31f45258717159219545de867b173e2f4459c8c14943f2a5c5458ae3130e26144ad8957138e287c5658dc509b216944e14a1f999e2f244e38bf309b217fc4e18d3d14b62eb43aa8af09933368c6b1891b123232626d1c9151226326656089a291ef133c6e14bf39b8a2dec5648a4b04c62952620c0691881300632b8a8b15c6261c4c2895b12b224fc5648acb0566289c38b8c0116420e142d0852707d629546678bf304c623dc54d8bc89643256c4ab8a9718b2018c5784c018e2e0df41b98bf314aa32941b24af394da195c482893f165a2df419f8af915ee12cc1fc8bb115e616a4420800f0d522c245508b17197a11fc334897f17de2fa44b68d0a9b93152c19f8af915fa12b44e388491b0a2cb45be8b4916d23724435886510b22cbc5818aeb123a247c490895712b2256c4ae8ab7151a2de4560851f1136268c600854b067e2be457e84ad1b922cbc6c28b2d16fa21ac5818a8b10ca2bac48e8ab7151a2de45d18b051276248448f8ac11346133c28f8ae3130e256c4ac895710b221dc4e38849149a28bc590893b099e29346e18aa313cd) (ReplayFast.packedGroup 6 0x22164f98bff110a3342653cb7d165a34e459c8ca716f22ad46364ca796fa2cb459285cb1ba22d3c5598ae296732ce4653886b143e2c0a653cb3916fa2cb455a4b83970632a4653884913f22fda4dac1dd09662c1457b88971369325667f8c950b6d247e2a5833f15f2368c6828b03123e2484630cac113452ce659c8b2d16fa2dfc6308d19173d318659c8b2d16fa287c5814d5797622a660078a9915462b340a48d569973271c42d8cb8991f0a346588b9b191d2e464e3885b09b20bec4e14bd187b62dc25a9c9f5113e3352523cd47173d2ce659c8a47164a09ec68f499f951e2e7c5878aef16262ca4462899f0e06170c55f8b5317a12f5e551800f15cb195c5d84a47948e36e26b9c13d14523142523cb3918db2c9468f89c71b0a216c0518b7318da0a3417d89c298db2ea455e8b4e991f271c4e8884d051a0fd46588dcd191d2ce659c8c6d10d62cb45be8a1f160531b655a8b389a7f272442e886b101234fc2778b8a99572df42a5833f15f22bf42568c0116f2226c5978aeb1392361442e887710d634a428f8cab1b0a21945be854b067e2be457e84ad18022de45978aeb10ee34a444d851f10d62c0c490891f1582268c5a78daf160a133c5a489c9109221742088c6d1276133c6e94c6d96ba27d46368bc717fe29943b28a47149635ca655cd5311cb111c4728caf009d2e5e0708b969ba7370c55189e692a7272442e8953178e20246318645171536be44d89c913a22174455851f13f236bc4fc88490b8e374c6458b9a9b5f2ffc2fe866519aa21ee43d8c630211254e4e4885d031220d44a94b39967236bc5968d19195536be59c8b2d16fa287c5814cab96fa2e7c5bf49939b4e264a5fbcb9b132532962ad8a31165a2eb45098af915ee04743948bf5025a0aa454b8ca517ee28845658caa967323bc5638b39158236bc5928ae516f2268c6c289ef16e6217c5818b5512aa28d43a684cf1276332c58f86a1164e354c5eb844710b6171c4048c8d18c6276c61f8b9097af253c5a78ab315c52cae1cd8be91656355e0108c2696b32c7c5ac88f50042328a69fc56f0b8e32345838b40940b24ec66549b5888e216c46489b4910b22146d04b279136347c5088b27129e2d3c5598ae2964f297c2e38809191a2a244df8bf5149e156c6d38ad89513216c00589cd18c52d565aa8b4f15662b8a6c8c89b01ae36424f7c5431a3d2d462d78bd91341253e1de8d78987f226c37f8b81877a33425aac9f311361bfc1de8cd116aa35e259ccb251b6136be5928daf1a722de459c8ae3164a2aca59ccd8515362d3a65cc447138526865518c2c98272c94559487b91362f1c5ff82db0bfa31145c18cd49537216c4e38dd110120bec6314d39964a36c2515c5cb10ba28aa53bca7714a928ae61b86c1178d2c0642b81f910f934f6577832c96d300746af4d7b877a35ea6e4ca2f11e936166c28b2d16fa37245a48b690a960cfc57c8d3d122e247448f892115162b8c57e84ad18022cbc5608aeb13462c044f48a35146228ac5828b5d15920c6c69c8b791536043c5cd4a9b8bba195c54d887b130e26145968b7d16fe304c4d08cb916722e6c5c08c3f0e6d223644d8bcf111a22444a74c1196a23042456c9ef1159339613d81af1a092d465a88cce9a73354469c48ad8ee62dba580cd3d1242247c6c28b2d16fa152c19f8af915fa12b46008ac113462cbc545887b1b922d245bf8b69160224fc48285dd0cae2a6c456810f0fca1b5410a8b5d1132339444c89f31a6e02345278cd099cb2c142678aad135a2a8c6a9800f176229942bb8b31173e364c5878b130b8621a2456ca1f16f92c0669e8d85165a2df448b891d0a960cfc57c8afd095a30045978aeb1b922d245bc8b011b0a2cb45be854b067e2be469e8917123a2bf42568c0116f2248448f8ac113462cbc575895d12ae37245b4893d115a1d342678aad0b5e2a846728a4f151133965968a1f16f922b669e8a8b1b0a2cb45be854b067e2be457e84ad18022cbc5bc8b051a7a36142a5833f15f22bf42568dc9149e22b2580cb5d1aa22de44298921123e2b044d18b2f1516247448b8da9160a24ec3a684cf155a2a8c3838bdc9aa30ef41ac8d509513172c429889b1af22f1c55b8a6513622a244e48a5b185d2b6e44d8a6508362b6a456cb2d16fa245c48e8a8b15c6248448f8c011582268c429889b165e2bac2a5833f15f222b42e5810f1af22ffc5e38b9b156e299456489b10ab60acc58048ad965a287c5be4b0193922c0457b811d148f25744ac8a470ce22cc40708c89026e30224efc5c7191620244e88cd519ae066c45b88bb1926277c6314dc98a960cfc57c8dc91a7a2bf448b891d115931ce5648acb18e629fc6724bd9930224e2458cbdb0f22301a456c4ad15da34a2580c8531136172c0878c2f178e2ffc0c885fd19c1287e4c38985134233e65bf8b9f15de2c3a6a1c89b021220246a14d3d9b0a2cb45be854b067e2be457e84ad180237245a48b6916060cfc57c8afd095a2cbc5758d151a7a0cfc5968cf910a62df45bf8b9f1a32287c4ed85a5185d287e5be8b7f15f22bf42568b2f15d634545cf8d1910a6293c50f4cf9867e2be457e84ad165e2bac68a8b2d15ee293c67c8a6d0e5215145d68b01139a214c45688b113ba2f64283817d13852c064298af916fa2dfc6098a1f1972273442988ad1162))))) (q (q (q (ReplayFast.packedGroup 6 0x2acc5718cc510be361443c89b301ea2dcc64781af18b933de67b81af18b933de0ee84cf0fca24fc1e589f50f3633dc56c83211ae616bc1768c1918f935fe6a58d8513de2c945448ab315c6331448d89191a722b044d18b491afe2c9442f88791b0a03d45b98c8f035e31726bfc9b301ea2dcc6bf89c916fa212443c89f50f3630f442f8ba501ea07742678a8f127e0f2c4958ba11682291c59480d5099e29d4462899f171e2d145398d5905da2b325a0cb1308c62b342d782ed183231f261ecb83163935fe0d78c5c970732e425584d9051a264a647c9f3139222ac42d879b191e2e0c6bf8cd1187a02342778af516821cda5d0cb0f173d2a264f78b251222252c5598ae296732af46624b6b938e30ba6a5cb2513de246448d8d4b13de2dac44d8b251692217c6c2885b16722a2445589c9156636bc205848316e60d6469f8d9117ee2d146a9887b18da26ca544c9ef164a24444a58ab315c5352e4d18ac1151a2af46624c6d899e31b243dc85b11362ffc33285fd13a227cc43d8d4a9a7f272442d88091a7e2a2463189e913e62e8422389b31426354c4df874d099e24ec63a8c509b5f2c945598ae3198a244448f8c5d164a2acc6c28daf1366217c44d89c911ca354c20884cf06da2d2442d891b125624c46a2892b10be24ec26789c906da2d2442d8d3b1b22202417d8c629a8b2dcc4fa8d3f1b222f1c5a28d4514ca3026644859b026e285c60448e590b6239259ccb191b09247e662894b0a3e3172653c91112a6252c4758ae2955b232c46d835c97ef216c5fb4c1991f230624aec8c91885369e44c8da69aaf0fe46ab49ef93de257451a8aad194e152c19f8af915fa12b4600891f0bba2d245928b2d16721f94527821519ca2d7458188991b4e26145458ae31592156c09e8b63163e1a845b48d850a960cfc57c8ca716922c9459c89ef155a2574527827b19ca2bf410a8b5d095a300448f8b030fca22646d38a8b15c62b2409e8b630b5e2a8c1768ad51632350457b84470bba156c32b8c7d14ba003c13c885b165a2ae453186ff19fa33444fb8a7b130a25145bf8d850a960cfc67c8b9f1b26361c58789370c5e0eac532894915022a1456786ab166212745894937976224dc4ad8baf1b3d2da65d68a1317ea03f467c8d8713ee336c5838b6892b7206c3b48c589a83152c19f8af915fa12b4600891f0fca22646d38b0315162b8c564813d16c60bb42ad8c190b5d25764f78ca70a960cfc57c8afd155a361459c8b4916fe12b442d87e50a960cfc57c8a4f042a09ec6728b5d160626145458b2f160a35fc4ac8a8514c6272461b8a4709de2a024acc89713e61bfc6684a6393622bb455b4aad8a960cfc57c8afd095a329c6008b7911362d245928d8510b62ce41d585cb16322ab46c2854b067e2be457e84ad194e30045bc89ef16922c944ab8b38955b2bdc0fc8447160233fc6178b031392245c4d88b2f15d62ada4abc4ad1802247c08e8a5f113623a44738b2d10b61f942e5854b067e293c6c08b3101c207cc4ab893b099e31b4556855b0b5e0bb454f8a6318ae25644ae8c0914ca2f1a4abca4f11362d24256885b021e172c2a5833f15f2255c527889b169212b408785cb122e150c5818b5d1a222cbc5828d411a95255e6828b0312ae256c5458ae3165e2c145cd8d2317fe2b2465285fd1a962d72531ca4f169212b448b854316062d746888da715922b8a4f7cca71692152c19f8af915fa12b4600891f167232ac4f78b03115e22cc6888d051a0626d62a5833f15f22c946c28b7715ee2bf42568b2f136a2cb449f890315c612b4597862f0fca043c52780a316ba27d444c8a6319ee02343b2814315922d4c5828d7317ae29941a38bb51661362e462889d1b1527be653854b067e2be457e84ad1802247c5978a8b1672361442d8b49164a32ac48b895712b62b8c5758d2916ee2bdc58c89ef160a133c32b893f0966293c4f1889916ba23dc51785af05da2a5c57849e3949e152c19f8af915fa12b45978b391b0a329c5a4891715d634a44c287e513c6152c59c8d8510b60cfc57c8afd095a329c5a48b251802247c4ab895b15162b8c48b8b2f15d634a45bb8af7195612cc58c865713de2c142678a4f145e24fc47b82ed0b5e2a5c57849e396ba27d45d48b07156e2a144d889e3150233e260cc6570966283c45a8c5895e331ec53f89c703920cfc6178d3314b62bc460c8a6d098212344f88b7b15922b2c5258a0f14ed27be32b84b3138e043c0e4833f112e27e457a8c2f1a66294452d8a4f1833301c5ed88b1149629b465e8af10cd22a5c60c4cab96922c94596854b067e2be457e84ad1802172c5bc8cab13de2d245928b2d0a960cfc57c8afd095a300448f8d8510b6172c48b8b0310e234446818b7715ee3644598889b095a1f942e58d9901c22cbc44d893d1a362c1420884cf11ee0bb456a8d59149610440e485cb149e2f1c5bd8a6514da2caa6cccb5d096e366453149ef93622cbc5758d291ba22ada68dca4f1a35329e5be8b2d164a2ad468f8ca71b7209ec4f74da18dfe36824f7cb7d165a2ad469c8b79164a329c6dc885f11de2b1c56089a31b0a2ce44f78b731136216c2e58a4f1242172c42d8a4f1b022d143f2889b1b4e2b644428955027a156c63649219aa62fde0fc8bc6943f276c6684c6d823a24ec6ac82ed1b49360644d80d71b01) (ReplayFast.packedGroup 6 0x298c4ef85cb149e35e24efcb3d097232d257acab7165e2baa619cc33021e2cf425c8cb4986727e444b853519ad31be4258b79109a2e8c63789f9112e271c4298c33169e2bd466b8ae30bfa277c5dc8c35156632bc592819115ed31be4fc885313be3742645c89701d2214c5ff85c71012322c4ef89d713b6318c44b8887117622fc670819b1709277e44b89de97d32acc57e8b5c97db2fb43a18be898cb2adc5978aea948b289c1b98a45070a2952677c84d06f613642ff88b9117633bc4e1888f18c930464368c10952f32d425c83db1339320611f8b6d07360a146408a97136e28845fc4c6b94be31ac6378cdd99ba299420d8bd3166132c64258b79174632c46a18b7898671cdc64585c71ba221d2658c84d191632c461985c716f2293c6bc4d43912e27e466b8a4f10a6271c6a188bb18c527be4fc8897198a2d3c5468b7908ba214c6bc89c71a86171c6318c8b1176335a6bbcb251aee2acc5714d77949e27e444b8db1169e2de44298d79138e350c2e38c63191622ec66b4b4380a22d0a42ec85d139235da5a4cc4303362dba496c3f9120a24b45d84ad394862b4a557ca29155d35864f68d609457229442d89c906b228ac6174adf95be12ea531ca63149e2d244f7898718262c0c2a5833f15f22bf42568b2f15d621ac58a8c9516f206bc68a89f5138e22646c2885b10e226ec4c982fb1b09264e63183f50bfe173c4c94b49982627bc2a5833f15f2261c581886b15fa12b458a8c9516f2298c5a480f516b9325653189ef130e304c581854b067e2be44358afd095a2c545978aeb19322d245928d8516fe26ec64a889b15d6216c6888da5149e226c596885b1a2222cc4398871115e2be44e388e515ee2edc6da8aeb15e536d65ae8db5172236445e38b051662299426784111811369668a848316ba36946a68b04992b2c646c24af395e634544e38c9494c7304c2a5833f15f227bc4c38b0315fa12b4438886b14c633fc5978aeb136a358c6814b9193ea22644ff89c713a22e446dd8c07116221843a08c69191633cc6e68c48936b152c19f8af913de304c5a48987160621ac57e84ad162a2cbc5758c991a222dfc45988af136a345c5d04cff9b0a27bc609854b067e2be44c38b0315fa2d2459284ad10d62c545bc8b7f163233fc60989ef0a960cfc57c8987160621ac57e84ad162a2de46558d0316922c946c28b7f12ae34645cf4cff95ee07e42238cff075634645cf4cab93de261c6098b03149a2dfc6558d19173d304e5be8b2d1a72304c4a98b79035e2df459688ef158e27bc69c8ac11346304c4a98b79164a217c5d28d8510f224444c18b39138e36bc5b9889913ea2acc5718cc51296356c5c18d53191e36e467b842118722a045234c39913227fc42d89d1119613bc61c8c3b01ba224a647c899191d36be5be8b2d1a72254c5bc80f51825254e44d8b7d165a23bc5638d391582268c592885f1b0a216c6098953081636bc5b989ff194e27241ac8ab31a7e360443d8bf7168a36e46368d52994f2df45968c131222252c4758ae29b5f304c241895392a62df459688ef158e34e456089a3182624446d7894b11d62b8a4a9cc1316fa2cb46c2889b1222254c5be8b2d164a304c6c28ca709062ce24a9cb7312a6252c4758ae292a70d644a94db9956626ca59ccb3918b9329e44d8b7d165a24445268ca7123e23ac5714c1396fa2cb469c8c1316f22c9455a8d1f1b0a216c13d8db9138e2af414682fb13852af65928ab51a3e028c5b98ba9157a2d3a609cb7d165a2c946c28c13163a226c65c8b731b4232341de8b4f15662b8a646c44710b62fdc2e38809191a287c6314cb996fa304c58e8b2d156a2c9468f885f1b0a32e42a18db89973226c426884b138e32e4472845d1865304e5be8b2d11de2b1c69c8ac113462ad45928d1f1b0a304c6dc811d12aa2df45968ab5164a347c6098db916aa150c5b9495592aa24ec51a854316b22dcc3508b26982736146098ae315362d3a5dbca5d01c22edc5984c0986da246c4958931181127be4f7854b067e2be457e84ad1a962cb45be8c0115122de448e8b03165e2bac43588791afe36146a589ef165a2df448e8b03138e2d1a6bfc1af1a252d1e5968b7d16fe216c5d08d1705f630ba544c89b13de352c5968b7d0a960cfc57c8afd095a30045444c9590b62e8468b82fb185d2a2648d89191582268c2a5833f15f22bf4256891d165a2df45818b2f15d621ac6888b4910f236145448d851632152c19f8af915fa12b448e8b2d16fa2c0c5978aeb1a2221ac42d8879192a2cbc575886b10f22d1c5968b7d16fe35fc43c8d1a9aff34645cf4b478906344a64acb050906344c4e38c951236246456089a3149e2d1a544cb5d15122cb45be8b7f10b63532544cb0515122cb45be8b7f10b627d425b886f1a2e2e82544cd131b4b0db420584cf0e9a24ec6d282ed18fa297458c88b3115e2cb45be8b7f10b62be45db8b3101c22bdc0fc844719fe0eac68b8ba0976f035c3388d91176e31bc2b74db593ea013c65488b11b6a301a6a6c9f313fe2e8468b810f1a9a321264acaf703f2111c64a4b83909231746ad89f5170530e661c8cd09a9727bc6a58a89113203d45b94a899a9636144f78b2515122acc5718cc51236246469c8ac113462d245be8d7f1ae603d45b98cf7163a2ddc0d78c5c9ae7352c4f78b251512)) (q (ReplayFast.packedGroup 6 0x2bf26c7cd8f16f1272e48c891315db2bb46c74cc1966a16bc176893914fe23fc4db8c549a8f33ec6d189b1156e234648d891918c1357e531810f151e2b1465a48cf919e23446af4ae589662b9259fcb3f1a8e266c6848cc09677186c4e58b3a971b24f41ce8c5b12f6049c6054a7597362b2268ec6a512863472524ca4914ea2e326d4c8531b512ff6501816117f9220651a8945110133c64ea8cf099cf27546734cf590c633d2675c90d19d5285e4808a1694c324045304cb7967e267465b4b0d967e2c3465b4b75933a12e2562cb0d0971342e5168d0a90df22644374c85912e3212557c93b155d2efe4528bbe935b25144d64ab1928e2ac24b6c4b712d923de49d88f69b03215c6c04951928e2542465c8cb158936561ac8d949acb24ec6b24aab928a2aaa6b0c8991ac1370e4a18dc296d7214c5b54b0b8bca2c2a69bc89f1a6d34064a18d0096672ccc5fa4d8f9b1e2a324dbc90b121a26da59ecb3d12962cbc5824b3d90ca2cbc5828b4e967f2cfc531ca63166b293c59a49c188c6212a5bfc83b13522f826b5c9f7028a2afa6b7c93b145235ba5d3c9f719a5212e3f7884a92bb274c4ae4b9382162e4a5ddcb4b0c9617945dd4c979192325a660ccc1174d268666089a095ff33042a58aff1ad632d2589cb1316fd30766608c1c924733044914c29998230a2616ccc1185930ae6608c2a931333044c44c5b9982316a60fccc1183d315e6608c56998727046614aef95de2dfa573c9f3113e335a436cb7f15de21b458988f1133533066608ae691db20f4476496d90a627d45f248f383de333a64bca0304da0bec5e049e7917622fc4f348ad912e22b2573ca6315ce12e465a49e7912e275a657c9c7185d275e4e8810f19ae33844ee89d703362f044288c429413282446086cb186b038c5e04d278b4a349a425ca35199127c65bb8af698cb230444e86d5021e0f6c5e1820119c1343e26b833917852e962d2810f112e14d466b89dd13b62df65e08b95912230ba587cccf061226e26bac93f03ba133c5664d279182280c6934d8b8e06362a6b3c93d1acd347e5468be915c633125d3cba7161a12e256fc943145e2b7c6674ab5956a2c9468f4b7f96fe35d45318b0f167d27064118b9513812dfe5bf8b7d165a2e9442fcd0f10bd265e4bf8907122a313c55085b3035a13e45304a71932e29c26cecd9d18ca2bd457c8b4f15c62fa457c8b7913e2212c4268b4f15c621dc57c8853138e30d45598caf164a169457b49f193e224f457c8afd095a2d3c5718853138e298c59f8ab3165e2b245658b25160a289c0fd89e715ee325c5518bab1a0235bc4798a5512da16946178b3d196d27c64f88afd095a2d3c5718853138e274444d8ab3165e2c945758af7156e26c4455851f16ea2f6c32488b118c630c44e18809060230ec5ff8cdf0cca237c64948b1938e27c428f8b7517b622c460388ab10a6226c50e85c71012013c6568b8a943b214c4e38a1c9b3b31945bc8af515f2271c4298dd11012318c6ce8b79138e11746e8804f1952214c4048c6315f2172c59e842110ca226c6e989c71b8a318c25c8af914c6245c6d18ba719622c245178a19120e245c49e894d13a22cfc4eb89fd117e32dc5c28889161e2bbc5ad87691a622a8c5a8883b19412c2658481ef099e245c49e8a5b138e298c59f8c0716c222c45258a6d0b4a2c745be8cbd02fa32dc5d6837d142a1e645224b0995b22c942d28af69963271c6318af91b722c942d28af69ba7347c59285a515ed36765b985a515ed325e49e8ac903f6279c64b8aa31b3931966328af515f22d3c5718be915f22bf42568b4f16f2214c4e389d114be226c5318dd315f22bf42568b4f196227c45848b2d1096368c43b893d10a6271c4268c3510ea2cbc654856f160a2b6c47b85af15aa0e6c6d18a4f17b629b45a64b0995c62c945594cb19096368c5a78ae3138e21346588b2d120e21dc48a893d15f22bf42568ae310a630d443a8b2f159232bc2b78b0503f6296c56d88f71a3a16bc4948c4f15422c246e34cb1964a2aca6e9cdd3196222ac55a851f165e2cb45828c03162e279a601cc030a3e22ac42989d1113631142e58bff0cca22fc6214c458a3e22ac4f88853138e274444d8b3f167a311445589f1138e171c404804f171632a460388b1195a2f6a622cadb17fe19c43328b3114b622fc65b8c4502921c3c6548be714da2f6a601cc63186220241fd8bff178e19c43328c031182324a658cafd095a26c455b8b2f15d5374e5a78ae3165e374c5824c6596f231945314dd3927a2b240fd8dd298cb37442e58b3d097232d268ec26b0822370c0a48d1c95eb2be457a8af918ca32c457c8d77165a2bf46458af915fa12b44f78ae314c6350c0878b3d097232d45314d43951a350c637888713f2271c5cd889719ae33bc4268a4f10ca2cbc5658ac915d6331c69a8b87122a244c49289291712268c51389f9112e335410085fd14a2335c5398b9b127a271c6038bdb1162292c4418a6d1866223c64089c7109a21244fc8a5f110e31ac45c8c4919da1efc2c78cdc990332045d68253196a2a5c25c8ae112fa0e746088d3c9867271c45d8c2f196a2cf425c4c6f956e2cbc5754c8b96ba36c2632cafd095a35f462f8a4f18ba2de46458c6495eb2bd457c8c6f15f2298c69c8c3315ed2bd662e8afd095a35f462f8b7915ea) (q (ReplayFast.packedGroup 6 0x2a3a693cd27151d2ff65fe8a8e94132824547485d90ba2a3a4f3c9e7151d28ae5158a8e92db25b45474d8b948a362a5a9c88916a530fe5a88c3e929f2e144a74dd1970a3742580cb8516012b6e5968b8515b52dae5b58a8e9af32e146bc4d81970a36024accb5112b121be4378a8e97ef2e145fb4be597ca2a3a5cdc88917352b3e58e8ace93b327645474c85990a2a3a4f2c9e5151d2efe5df8a8e96ef2ddc5474869948a21a25cccb85173133f65a88cfc9b2b36545474ab995722a3a626cb511899365e6cb8a8e9a6f222469b485f91122e6a617cc2f151d348e6918a8e994334945474bc197822a3a61bcc37151d2fee5d68b2c957f2d4455f4b0796a22c1a65dccbb1a712cc65988b2c96c32bdc69c4cf199e22d82623cc47151d310e6218a8e9a6734e46998a8e90fb2e1443e4b6f91122dba670c88919c1336e5a88cda99b32d4466c4bff970a2ffa66bc88919ad21d643a8bfa99a72d446694cd196a233425e7ca45179d2f1e5c28bc6978b32845e24bc3948a2f0a56eca4515b92ee65c28bb895872e1456149d3948a2d44547889913fe274c5e1814304d2334c62189dd10a22f0264cc87119312dce522889d06721aac5e14b25951e21e408e8c2f138e2724689497992f231626aec2211859330e4e389c91985306e205874d183525ee4bd8d5c9527195c5494b7d951e280c4e385a50cd62df245eca8f118222741ed89d693c327744f088bc91c329145e788e115b923be5ae8db8956b28ac5474b2d965a34e26d9ca8f10b60bec61789c91b6534e669c8ab511de2c945b9885e97b728a4555485f956a217c5278da698c331845624b4991122e6a42fcb25156a217c5a48b5111322f6c5278cda96932d4455a8899149e334245eca8f111222f445c8b489897222454789d1189633d462388b916de066c45e8c4297b72a3c06e889913a227fc5ed88591886272406a88d9189633d445e8c4696e724fc4fa89f3167236e40d78daa956b2ad45b948ab8f622e3255acd3901ea028c55a4d399a722de452788ab170a34e45bc8a4f10a62c945598ae317322c8a5edc6ff17b527be5a88cd113ee35dc65a48ab970a2a3c44d885313a222ac4e48c2f17fe22fc3328c42991732d46bbc99b158921c6435887119f527c654789f11975241e4be890697cf21745474c61969630a64678a849ba72acc2568a2f14522d746e98ac896130024584813318c230a2622c8ab1b65273e1ce897d139e302a601c915122631524e7c5e50c9630a25cec65d173930d654788c10b4a30d2484c909139e245462a4dc7947e2f8a6d8ca8f1b622ce45b58b7890eb0bbc5474a458daa2a3a65ec233151d2c763178a8e94970eac5474ca1817a2a3a5a8c7e5151d22260878a8e99e307245474b858b962a3a485c90912162fd2572c3f915c930964978cce95cb241457248f3928628bc50c88f3128630945178a190b5e2c7c0048b09170a316a612cd2f10361da457d48f385da34bc40d876905c22c244898a3b184e2c3465188f1185223cc51f892519e230925c2ca3b124a32c2584c5231acd32c658f80090b5e28fc63081ef14492e064528b80934b273442989a4911b1b542e582af1119245e6b486f3181537165648be91ba70d646d34ca99222343448fc9d1151e172c4a58cc5115621645468b79123e226c621866517fd2e2e19f8af917d135ae54787e51696266c6b58a84995b2bf425648cf93062a1a6c4ca8f0daa3622577c8cf15dd26664cc8aee9a0f341c5774b5b96b62bba684cd0915dd333666684ba98c312f449e8cce958f289c4794907920e24e261dca8f0b9633145a78a8d18763172610ca191286308255dcaff157523be4778ac71a7231826d5cdab04f62c7c6074a1d949e256243fc87f19b5301e51c80fd17c121fe43f8cd299272e244d14cdf925e333a61dcdd116f12a562468be097f32f8454a8bf892c333145468da312c123ce49e88f2954f07bc553496f92e225bc63e4ba9951e1f945d44cd5951e043c44b8cd49a1b2b8c547810f1a19270e57e8cc5095a2b8c686cb2f1a19236e54787e5113227d43cd8c3711b6336a618ca2d01b22f8a47fc8ff11f624e2631ca2f1b8622c61848cce981f239c4748c1c926b285450989ae915b2cbc547810f15c62c144568ac89b4f2a3c3f28da6970327b40cb8b8095232c7c0048cce951f2a3c5628cb49acb28bc6b38a911ac9251e4bd8946981b303449a8c0e955f13ec5574a63946e359259aca331acd251e56a8279128d343e44e8d0e928f08144a3839d18152d96526848316c92a6659a8a989aaf2cd46ab4d9d966a367255acb3515692a5e54b8a629a3f2cd468f4be9966a2fa257acb3515e9256e59a895a9a732cd469c48eb966a23aa6b6cb351ad9282e59a8a0a99372cd464d4cb5996a298a57ecb3515f9309e59a8c2695f72cd457d4c59966a3162651cb351945259659a8964982f2cd460b4c55966a3152592cb3516492dce59a8b7297b72acc5718b2299d7195c65d8af709662922512cceb144924c63018b0c9aeb2a3462e827b16f1352649d874d1a912a4e0ee820515522a4c6ba492d896624b246bc93111ad25864688d2c9437286c2d08961121b24244868a24925b24fc4964c87966a321a4cec2051619357e48d8b571345321e48a8913190d2b9e6af8ae6920326bc62f8da29a4334845314863966a) (ReplayFast.packedGroup 6 0x133c517893d06da04cc6678009166e34b458f899b18a237245b08b0d133a16944b58b13172a2b7c61a8bfb126627ac5038ce913312a366078b1f1b5a36745978aea90a321445568b2f1609214657c8cbb10a22a3453d886d164628026e8c009181e309651789431849214657c8b9b15fa12b45978b04951b2be42678a2f127a2bf42568a8d181e2bb458f8b7918a2226c5b08a4f17ed280644e89d111822f0c13483391a0e28045038c4310a22f02591c52311e212f462d8b0d0b5e1da45314db195f22e6c57e84ad165e2c12546caf9099e28bc49e8afd095a04cc2418ccf00122c7c5978c5115d62d846638b7710ba26ba6cecaf915fe2bf42568aed1b3a34a2696c93d0012168458f8d4295f32be457fcaff067d35765d488a9189928861de8a209617243c60f4a2186b2351a66fcd6d0b42337a486cc0311fe243462b4b9d887e1c3c63f4865868e2ec2631cb3715aa318a454c79b1a8d314e62988a895672acc5b24c5d998e240462f8c5d10ca234455b4a2d8af230c4516857114422e7255fc6ab157d25064a085af15aa2a8c58582791ab925c666489711995307e47388e9183d33166568cc6987727d43cd8b0699632bf42568b2f15d6331a47dcb87198e2bac59784ad15fa2be457f833e92c724f4517875f18a132b66568aea91fb23f447d896291f3242c60b8c1f11f228445fa4b1b8fde212c58d8bec9343253465889a096cb2b8c5cd4cad995a2cba5cdcb9b16ca30ec6628d2d01ea2e6a662ccc5151a36c443b8b23198a374462e4db196f2028c5cd491f9aee32d25cdcb9b15f22bfc19f48bf939230ba454c8a9161530ee6628a8d16f2317461d8b6b122222fc48f4b9b973632d26aecd5d18152f2e0ee84cf12762a645724b9b97362bf46628a8d17962d746d88b4f12c22de45278853173131b652780231b0231b459849619a5a2d3c4b08cc503ba25144818dab18ba271c26786571aae195c2678903128a077457f833f15322b945d88cbb14ca0d1c1d38a4f16622dd404b889d1b16362469582ed1496238c6e78ace91c7238c5474a4b90b60bec5254d5796c227c46ab8bb1001e2a8c5028d2b13d233d46bb4d5795fe0cfc53285770aa22cc45ba889d0b8621a26d8cdb11222252c4e48859185e258426783cb128a077417d85a51aad36c64888db112c224444a589c910b230bc52285a516c136c66d888bf123d21e644e8d88959b133c1e5894503ba34840a48acd05da24ac5074d5799762d844828d5697972e6c4b08bcb1222252c42c89c910f230bc52285a516c12f2e5a78cc5151a258443c8dab129e2de26d5c9451b5521e66628c5d10f22ea45a74b9b97362f2c4d98b9b1222252c4e4885913ce30ba4d9c9b317d232d40d788789ad735ac6bb4bcb998a2a345bc8b9b1222252c4e48859185e279c4d98b9b1222252c6628be906b232d45e58c5d1926216457e8abb0a8a2f944778d7699272e6c488894b139221646498b610b4a30ba649cc9312c22e6c488894b10b22bf44ff8cc517460fe40d78c5d1b722e6c64989111296272442c8c2f0c8a293c61b4db9925a36e443c8cb49b732d746dc8b17195d2e8e6628a8d12c22de45e58c5d023a2e8c5cd8911129633145468b7915fe0cfc649885915b625845cd89111296260c4e48859185e296c690826b00b22fac1cd836d19112e8e6628a8d16f22e6c488894b1392216457e84ad1b8a26cc4f38c2e97972e6c488894b12da2e8c5e54b17920a12cc52d800f162e210455085a918ee225c4fc8cd7190a29cc44a8bb30e3e03845304c9399762e6c57e8c93122232d443c8b5d1b6521e66628c5d1222252c4e4885910f227d46ad889911b62c1c6304c93973633145468c9319762bf45cd8911129636cc5158b5c992706bc5bc4b9b998a2a345a78b9b16f2293c6bc491b8ab615145fa4b9b9a5a09ec5cd4c8b98c232d26c4c7031b12362c15d8c8a97972fa44d94ad9996a34945ba4b9b969e331462e8b9b13662ea45f44b9b95fa30ec6628c5d169e2ea45ae8b9b15b22f2c539891b13f2335452889c719e2324c4b08657127e29b41fc8ae5197e003c58b8b6d047e2cb2649ccbb10b60bec657491b974a2d825e5cba916ba2f2c6dc4983998a2a345bc896115fa12b4488840b0642252c62e8ba31b8a26ca5e5c9f919c52f365e68983179523be4fd89f711dd2e3656a8279171931be637891b1232324a637cd8f122a244c6494d4392b63722556c8e911ce28bc07a80a31556243c60f4aef8a4612f45774a4b98c2292c5564a1b9482286a46cc9c713fa33d61b08cf0963b12b465ecb2f15d52c4617d8b109ba731746628ae3167227a45178dd316ba30fc6894a4586da36b420582ed16a2348255dc9c9185e16945b04bad96f22ea467d4c45947a286451b8a3f144927fe4ff8b5d18892d462088a0e9ad735ac00e88ce937308144dc4d25831e1aac6304d39998e317c5d48c4d0f3633ea438cd1510e22dac5bc487594061c442c0887493e327c469c4b95951e27345ca8d2497032d445c04d7b934a2a3a446c88d151d28765a88a1c90ff2d4443f4b85970a35ea5d3cb51174d2cb65968bad0d522aea5d6cbad15fe0cfa671c88919c5343e5228d0e9ac32d446b04a75911229d259dccbd167525764ae8a8e99d733ac69c4caf995e2a3a5d2cba5151d2c465888a8e992f325c54748ed91da)))) (q (q (ReplayFast.packedGroup 6 0x32844638a871626273c5864a87950e316451f897517c52ae655c8b3d13fe2fa457c889912f62be45f48cad099e28dc49d8c5115aa09e44a88d25196932b65b08d090b4a2de46568cc313a525ee65d885b16222bbc4ae89dd16f203746688cad0f36317a5a1cc0b12662d0c4bd49d390b230ba692cb751a4a23044e94ab9967a12b45978b0491a7102c51c8b2f160a1d346d68b1f0d4216b46cd88d3151e293c55c48d397f603f44694d9b9472151437c8d9a949b2d8451c8a4d10a635ec55d8bfb126a03f45fa4aef90b62ad44d789f5096e21ba684c96d10a62aec4d7491f967a12b448f8b2f1a0a3424577886b195a23446128b05161222b45914c25928637446128b1f1a86168248fc91f185a23c45624c2d946630b442888a1135222e445d8215167a12b449e8cdf18ba27e44438a5310be335452889c7195e223c42c8c47136227544e18c7305c22b1a4d4c851185a22844d48c2d167a12b44288a33127a337c5768b79114235f445c88bb14b2276c59d8aca94b328cc49e8cdf14b232ec57a8545159526a629a8b6093b7215c4ed4acb967a12b442f88a114e62b2a4edc2fb195d22864508cd7042a317266bc9f919c5228659e84ad146624f466f8aed16f2228466b89db144f214c4f38c2e959724f45198acb199e00242d0883b1352289a57ccaf9198932c657c8cb0995b2be46568d3498df21346374abb95f22aea5b2cb6515f23712547caf9151e2bf42568b2f15d624444a58d3515c62de447589a515ed27c657c89f0967f2d944cc8b3f031e2e2a5cdcd0d1735270e57c88891385218e57c886299d72be46754d1f95f2347a5f4caf917d22d9257acaff15e931ce6398b6495b72bfc56d4d55909a35525fdcaff17f532ee57c8cba971321345c44b3d95f22bf2582cb051735341657c8d0496632bfc5984b6195f22d82564cac916c934ce57f8d3295972b2c5b24ca395f22e6c57e84ad165e2c12616cc2d1946214459e88f115892cf657c8a3314e624f457e84ad19be2cf445a8939130224f4519894d120a286c59a8d69199d26064c0893d14662a9c2af8be1199216bc58f8009166a08544848c4518b524e6539893914c63482616cd771969318e57f83390b862a14598898f1739260657c821513e23172531ca19146624f466f894d14c635942d78c5b147e26044864ca39946247c4788ac4994721446518af9127a2bf42568a3319be2cf463187691a41318e57f8af9116a286449e8a33129a2a9c6318af9127a28cc553894d185a2bfc45a893d1466337c52c8b1b17c22fec4768d9d146624f4552855f078a2a446644c2d96c230b44828a1b166a35a46674c2d95f2286457e84ad1466337c6be8aed129a2de46168af915fe2bf42568a3319be2bb45bc8a1914b225346ce8a131af62fea631ccbb11da2fec5098be113e23172562cac51969328e6bb8cb497c3290c2468be10b5a2c7c5318ca292732be449e8a33154e32ec50c8afd095a337c6be8aed129a2de449c893d14662a9c50c8cdf129a318c00289a1143200242d08b1f14c6212c6518a27148212344848a2493432cd4667830918a22c7c06d89a1134e2f842a28bde927330b45b049e19946002262ecaf915fa12b44f08c5c9ad328641848425127235a250dc00914362c7c5318ca2985b2bfc6bd8b7717ce2fec50989ae927316bc5518939130230b250dc97f1435284e5218a13180e28942254b1b8df22864519894d109615143f785af163e243c58d86a111f223fc607898112fe1fbc0c088fd122a0f4c62c8c5b029225cc4bb884b05da2ba453e841717b9303e2d7884b029234826cecaf915fa12b46ce89e1965e2baa428c8511612278259dcaff14da15142468b3b135d2c265848c0f01ea2c22607caf9042a303c5b3893d15fa12b45d289e716c22b9465d885b195e2cbc5758d2896132c2460f8a9d15f22d9457e84ad18ca29d2464ca43180d2c2657c8b0910b6294c57e84ad18ca2cbc57588b5174a279c4648b61164a32a45cd8a5300120b845468d0c99532b1c2418ca8944f2f845118a3f1482316c2358ca297572bfc2468d3296132be45b28afd095a31945848af914a62bf42568bab144e28c445b8ca897572be4099893d15fa12b466780090b4220ec5d58db115f22b4465d8a73116a22f45c98c591736294c4098aac9727266c5c98b129b6314d45b04b09983e2a7453acac714e9319653d886d18ca2a3a556cd0d0642197452a49e190a229cc49e89e117362be449e885114e62bf4256836d155a21b45978b05145e23d41768b1f161224ac4cd8b0d01c62d445b04aad95f224f44288a7315fa12b45568009163e37246d84aad973630945978b0493c32be457e84ad181e2cf458f8dc893a3197402c8a5496772cec5fd485190a2274445688bd10d927465918850915b2e6c57c8a5315fa12b407a8c1f153a2b1c4564897912e216c4e889e116212c8e59188bd10d92c8e57c8afd095a2c8c5978aea9647225c5918aad1b1e214c6708a4f0bfa2ffa556c897155a22444eb8a8e964727a46714aad95f22e6c099893d14a62bf42568ccf00120b8445a8ba513ce2d8459288ad151b0db41908a0f1945214657c8b9b15fa12b44288b9b15f22bf42568a8d155a2cbc5824a8d96322be45cd8afd095a2a3453d886d165e2c145918a00951b2be452c8afd095a36c45468af915fe) (ReplayFast.packedGroup 6 0x30ee45d8a7b123e2cf42568cbb187634bc0ee86571a162fa46b08ac917b62c7c5518281001e2f32697ca7b1a5e266c5ad8a73133a28045894b5b9a5e2cf42568a7b123e2fa46b08ac9145222645ad84cf127623a447388f50b5e0bb462b8a7f05560c8452a898f150a03545278cd898772cf42568b2f16093146267891f18a22fa447488e714f62cf42568d6118762b2451a874d1b5a156c2d782ed163e315c53f8c7b0d420db41558d49166629544c789751a9d31465f48c5103ba23a447384cf1a5616bc1768c57167a12b453d8d6115920c846c58b7716ea32d2628cc5117d1362e6c58b31118a22642f98c7d01c22d842fb80e3179d314647388e9146e2be462885af18ae2c7c35082ed14fe133c53d8b3d095a2bbc3a6840b1a7235845644aef94f62bba69cc2ab14aa1ce45994aef967a12b45978aeb15f22bbc69c4b778bca192c62d4c51899e24ec6d68c5116ee2d82684cb3d095a2cbc5824bcd95522f32697ca7b167a247c2568be91a5e1be45978af912b62bac2d78dad1a1134be53d891f167a2fa46b0893b11d2239c2568d2f0b5e315c49d8d2f05da29fc2d78a3715920aac19089d1116a3162684cd091a7334e45bc48bb9176328c6068a4118a62cf448f8ab316ba2b145838a730df21da40c98b61196e2d2c45388c50bee2f3c4708d6e960f2cf4562891f15662d745838b3d095a2d2c44085af05da2c7c53f85ad178e257c65a4bc798b2293c44c8da7178e2b245168a8491032cf42568b2f15d6220446788a918b92c1e5278b3d095a2cbc5758b0716ea32d2629c99b158929066068b3d123e22ec5598b5d19462b144cd8a410ed2064c4ad85af149e233c65b4a41967a12b45208ac9149e369a6b7c18f18512c1e59e84ad123e2acc5ae8da715922c645838d6f163e16b41768a7f0b5e22d44648c5918a628b462d4b0798ba326444c89f5175231345838d471b2e26ac63384c2919f2d2c44c8b3d095a369c5e38ac9150a07ec4678b63031e313462e48a9975222a2606cb3d123e22ec5598b5d194612b45768c0d13362cbc5758d81133a2c4c51088d49b032cf42568c0d165e266c48f88bb1946360447d8b3d095a2cbc5758b5b1336247c5598b5d15da229465d893b16ca35bc2d78ad51ada09e46a888d5162625f46058221190627ba46ac8a5178e341c46a818f133233f442a8d469333266459f88c319b6336406e89d8978f03543558cd8981b22ec6068ca290fb22940fc887d03f222945e3487d90fa351a576c8fb167a12b45bc8aed1396357a5e3c359178d303647d8b3d123e2acc5ae84ad181a31bc37c8b611b8e2cbc5754c6f91f62cf45598b5d095a2cbc5758c6f16ca2e14532813901ae2cc45578b751969303647d8b3d123e12b460686f90ed2064c5978cb715d62d84637885315862aec6a34c0d91f62cf42568b2f14822bac5b24d8191f62cf45598b5d15d631bc5b28dc716c235bc2d78ad51ada09e46a88d811662303442b88c502722efa606cb1309f6015c6064b8590ae2e1455a8d469b8f31bc0fc8857170a2ad46a34a41927632ec51b8a191ade16bc1768b1f14fe16b45208c590cba28b46e34a419ada29044bf8c31121a28f462d4b65967a2acc5ae84ad18de2b245b28b811a8d22ee45d8a0711d2239c48f8cc7141e34ac2d78c5710ba34ac58f85ad05da16bc0ee84cf146e195c45a8a73179629245b0892b125e038c63e8b13196e2a1c4ba89731696233446b8a8490bb217447388e91a5616bc5668c5690bb2d844f881af15f232ec42e89ae941f2cf42568b2f160922ee4cd8ac4998f331c53988bb141e239c4748d310b5e315c58f85ad198623245fd89cd151e21646174cc3967a12b45978aeb15f22fa46848b791986274c69a4dc79b8e316a507c41111ce23a469885af18ae0db417688b518b224ac5074cc7967a12b45978b0492bf257c5704d0b9a562a8c00788e711d216bc62b82ed03ba133c6854c3b95f2247c5f48c3b15de2de2503ca07167a12b466388e911ce2cf448f84ad157224b46d685af1b36315a496cb3d095a2cbc5824cc7965e331c582490f831e341a503cb3d123e27fc2568a0711d2239c59e891f13fe243c69585af163e315c2d6892d1a56239c47485af035e315a496c92d1976216c4768b1117f627744f58a9513e22ce45ae889912ba03745278cd0940f2cbc5828be91132281c4cd8b0d17962a4c5b08b1311822dcc61a4a079976216c588895d13ba03745278cd096e72dcc5038d06952b28dc37c8a94925b22d46958aa3001e2c7c2d682ed0b5e0774267893f0cae24b44828b61176224ac2d28a6518fa29744ad8c59178a25d45368a229a1724fc32b8b3d095a24b44828bb1149e24ac49785771a162fa46d38ac8921f2cf42568b2f1609331e26788e711d2331c6d685af18ae243c1b68c1b08162b5413c82ed15d21d3448f8be91276266c44c8b0d04d625bc047897316c22cc456e8b4316252b76460865b0b862b72663c91f17d22cf42568b2f15d6266c61d8b79198e2c325bbcb7717ce26ba663cbe9099e24ec6638b3d095a25b46848dd3135e34a46288b6506da0bb41908b509877226459e84ad165e2bac6638cc318be34d461d885911b6341a6cdc74d1b5a2c7c350840b0b5a366c5b085a5099e0bb41b68c7d15aa09e42d788d312b632ec2d6893b147222d44648bfb1412)) (q (ReplayFast.packedGroup 6 0x228c46289e707b62dc2517c91f124a279c5178543122232ec59e84ad124a2bd465e8870945f028c48f4925924a328c6d1891f145e300c2d7893b1936258c50689709937244c48a891f127628bc60185af1936321c5058d0119ce370c6658a0d923e300c3e280a30a8628326d1c91f1a3e368a492cbe910ee249462c8b191aaa2cf42568b2e9aab2bac6aa891f163223dc2d78c4f142e0bb420884cf11e62b840a48c79166221e46c1887495c32b8465a4d5596c227c46aa889b1602344c4748dac9aab247c0518a2f127a2cf42568d7d16f2355462f88e914dd316648f8925014623cc59e84ad0a8631645b088e71aca247c49288f3132e35dc65a4d659aca2df459e84ad1afa236462f8b7910a6293c5cc4b7d96fa2cbc57548e7923e249462c8b610a86028c4798b3d095a2c344738b3d095a35f446c8c5f16f2214c5278b9891cf2df45978aea91d32c7c47488e70906150c60e4c79922231e454f81f3087e35645ce8b970afe29c26b2c99b10da35925bec87716fa344a4cbc91f124a31645b0854301462cf42568d7d165e265c44e8853055e2ee42138868932f2de44cb88d918bd2c364cd8b0c98b3247c65d88f3167a12b462c8ac513362cbc48f8aeb11ee0524527841104d62b541cd8bed14da150c0518b3d095a35f4678887716d635e46894cf196f2265c62f89c713fa33c25b5c85316d62b6c52d8d1c924b2cf42568b2f1609339e489891f147628bc50c81fb19ce24944938c23184225a46134d01923e300c2d787c509a6370c68080a30a8628324cbc877123e2bac67d80a316f1316648f88f70b5e32ec62c850d1252265a488c911123d21de43b891e9227244c48f4a3b9476247a48ac915123f247c5fe89fb04da338a5fec91f17fa37446148ac49ba337445fe4c29803a05146144a9383ba2a4c558890d155130fe61f8d47144221544374dd19132247c4fb8a4f19b52ff66518be917fa32ec6e88c5715da29ec6c1891f116a1c44460889d1786170c598890516c2279410a8c5c95db374462b8aed14f6223459e84ad165e2bac6e88c57197628bc4a1894d143222d448f8a791932374462b8aed113629ec48f871111822d2c5e14c999932120c3f78c7112fa27042d78b1f15aa315264ccc99197636746b685af12c63482446cb61111a360a5fecbfd1b06247c5018711162135966b28b1297fb21d448f8bfd1ace2d82482c085120a28bc4a1855f135a21943af8965030131c63f78483145e250c4a68a19116a32dc3af814912c616bc1768b1f15aa31c457486a1050223fc499898d179226444c78995173a33326c1ccb5158a360c5ba4b4b9a422b143af814912c62d2c63182ec98af247c5018c5716c219ac5be85a51782224457c8dad09062c2a57ccaf9117e26ba6e8cdd1123e22d466f821518ba27f45518b6106c2343c43a4cdf945e250c6e88cdf1a0a32ec6ce8a851aca3482542ca8516c2349c5ba8cb4985330a45a548759a4232d46b28b749a1f1c444608d0f10ea318465a4aa3997628bc4a18a190abe0fe455189631b8627844584d279a4e247a542c943123e359c5428cbb15aa09e44a88b7519692a164b189c1196d359e45a87111182343c6b38009163e258c4f04d67945e359c5428b4b158937464a1891f1406374458f8dc911ee36b45398b610b4a2df45e08891185e272457c89ae954724144a6893d0b5e2c7c56a8aa30012003c6678d67176230ac3b18bd898ab1a8447f490d98b221024f2c91f149e279247fc8ff121a31544c5890b0e522f52446c88d123d35965178943040a35944dc8b8d161d26e63af89b8961f28bc4a185af0b422c3a446c7bd1119315e47488e711ee16bc1768c5706da24ac5a888b515f5247e48f8c3b14f622ec4f9889f19a6023469b491f923e2fa261dcb3d1176247c61d8ab316ba27fc59e84ad165e2bac50e8d47149e21644434c3b917630ec44f8b3d123e27fc573885b13e6257406e8a4f19a12b9e45d8c3b13e62b9c55f8ae7117634545728ba516c134565738b3d095a2cbc5758af9117630ec48f89ff1a2a2b9c45d8cd7121e29cc52f8ceb152d243e29a8b609a2b26bc68a890f12622d246254931926234d45ba8cb492632e945b0490f913e27cc669808d1a6d2afe4cd8abf121e2c4c4988ba516c12afe44f89f319a6023469b493194be24c4675490f957e243a572c93f197623a44738ae50b5206bc4914d3594be0c546754ae7917630ec59e84ad165e2bac48f89ff15ce34d442c8a4f110f227c4f9888719a2023406e8b6f116e310a625c9c910b2227c4f98abf031e312a573c9f316f2214c57388b7190930ee48f8be89177247c45d8c3b1ac22cf45598b5d14f62cf42568b2f15d622645278cdb19b233f406a8d471196322a6b0cb3d123e30ec5598b5d194622ec53d84ad113235845148b3d15662d7451b8d5d14f6226459e84ad165e2bac5108cfd19b2351c3b2885517fd35766ae8aec94532cbc5758ac9145235745768a2119fa336c66c8d4701ba035442a8d951a0e237c4ec4d5d9976241453d8d61113224ec50c8b3d095a2cbc5648aeb03f6357462e8b630b5e0bb453f8ae9149e336452b89b718aa29f44c88c5b147a26346604c3b917630ec6848c510cae133c0ee891f17d223a44738a7b167a12b46b08ac914522f6c2d782ed18ae29fc155832114aa31f44ba88b518b1) (q (ReplayFast.packedGroup 5 0x12b4582891f04f6214a582cb0517d221dc59e84ad0cae2cbc5758b1919762a4c56c8a4f189a33f46894b05965e2c12562cbe9158a31745d488771a8d2b1613d891e96332c6448f887717d22b1459e84ad165e2bac0ee84cf0cae24fc481889913ea247c5f48899167a12b437f89e9155616bc527892913de369c66c895b159229ec56c8941163e25e24facd1313ea27c454c8bb1149e0e9c56c8cda93d32fa44f48a37185221fa58fcb1f0b5a0bb453f8193128e28b44c4485390a6328c48a887717d22cf42568913134632c44318b2f12022bac4fa8c3e9227244c48a891f10ee24ec60184810b5e305c4d1886316c2212c0a4802112c92d865b088a5122a2fa44d1886310ae2e2443e48a59976351c5f488a512760ef437f8cfd13de29ec56c819312fa245a6a3cb3d163a351a5c4cb3d1639218e4898863171212b46be8b8690a721dc5f48853146a2d8444c8b19175a2cf42568b2f15d62c146d68bf716f233ec5f486ff113227dc5628cb513362b1458f85ad0b5e256c5dd88c91a65266e4cd8d6b174d2fde5278bf6946b21dc5d68853167a12b45978aeb160a36b458f86a1146a2fa459e84ad17ea2b245278da6946b2de467d8be9113228d437f8ac5123e2fa408e8a11167a12b462f4c299852266a5fac91f1b5a2c7c3508a35023a28442ad8bf515fe31b2429c87719762eb459e84ad165e2bac58288531476247c5f48dad15aa09e450c893b0b5e2b144fb897d120e15f45ff8be914f630a4605895b13352ffe5278cfc90a733ec5bc8be91b5a2c7c35085af15aa1d3444c8b3d095a35f44298bff17d221dc4298b3d095a2cbc575894f19f60e6c65d8adb169a1ca45fd89cd02fa30ba5ffca4f1b4e2ffc56487650ab629344f74ad995b22fa24fbcbe9149e2b6467e4c5f98be27dc4f6899b12362b2262fcbe9149e33425d6cb3d095a2eb45978aea975b21dc5f48b3d095a35f45d68c5f1a26253c5bc4bad97d221dc4b68bac97d3247c5f48da30a86247c5f48da30146245443b8913167a12b46be8be91202271c4928b871346289c5ab4be997d22494517885b174a2d8242dc85b10da35dc42d8b3d095a294c5cd8ac7001216841708ad1192e0acc4cd8b0d162609ac1ce8603115631fa436cc9710d935de42d8d7714f221b4519485b90b623144514a33946629cc44b4a3394662cf42568a53175634cc5cd8a4316fe2b1a6bbcd7717a229e4436893c9aef325c6bb8cb497a3216c46288a39146279c5e8493d923e24f426d8a331a462fec3cc8a15047e12345218bf8927b24f45b88cb715ea042c4be8cbd14660a8c18a848d15a532f664b8b0c95eb348c5fd4b7190b6) (ReplayFast.packedGroup 1 0x44f89f31222247c5f48853167a12b45978aeb149e36a44ac8cd1156e02345a98d74913f214c44f8be893e7214c4f98be890a7214c5628853167a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040100000000040080060000000000040461000000040400800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040100000000040080060000000000040461000000040400800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [5,8,34,47,58,66,96,101,102,106,114,161,162,175,186,224,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b29,b33,b48,b50,b51,b53,b57,b80,b81,b87,b93,b112,b117,b121]) rfl
