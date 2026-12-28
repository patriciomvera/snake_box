import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4555261)) (leaf 53332555767885)) (.fork (leaf 106115691372719) (leaf 24740957921293))) (.fork (.fork (leaf 123710025097375) (leaf 43488321625)) (.fork (leaf 4358501) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53332287332425)) (.fork (leaf 31339638497305) (leaf 34638307647519))) (.fork (.fork (leaf 4571585) (leaf 66528306044981)) (.fork (leaf 29140078370853) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 56515293)) (leaf 58383297)) (.fork (leaf 137997233119323) (leaf 4440499))) (.fork (.fork (leaf 56367819) (leaf 1010224360840251973481186525208)) (.fork (leaf 4424165) (leaf 4489645)))) (.fork (.fork (.fork (leaf 4391291) (leaf 58384669)) (.fork (leaf 100617059360903) (leaf 53385567))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 91818415939715)) (.fork (leaf 121509793849421) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 4309347)) (leaf 663578176264681548157429039108)) (.fork (leaf 136905641205941) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 58384727)) (.fork (leaf 100615985488007) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 31339772813337)) (.fork (leaf 52212482138) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 35738356211743) (leaf 140204578693311)) (.fork (leaf 128104447402121) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 473711993635)) (leaf 42336097181701)) (.fork (leaf 57105189) (leaf 116008879808643))) (.fork (.fork (leaf 4571523) (leaf 18144022454295)) (.fork (leaf 139100905971885) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4506089)) (.fork (leaf 56908557) (leaf 55974555))) (.fork (.fork (leaf 453979579121) (leaf 97318524526737)) (.fork (leaf 4555181) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 57629541)) (leaf 130304007577645)) (.fork (leaf 58203051) (leaf 57252663))) (.fork (.fork (leaf 28039358603267) (leaf 99513654550581)) (.fork (leaf 85214231748619) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 473980461859)) (.fork (leaf 464449839883) (leaf 66527500738633))) (.fork (.fork (leaf 112706183635021) (leaf 133)) (.fork (leaf 4497955) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 1262776220732490710621275799678)) (leaf 53942691)) (.fork (leaf 99516339658901) (leaf 54893079))) (.fork (.fork (leaf 140204578889951) (leaf 1005262323854377006304043515926)) (.fork (leaf 35736342732817) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 52828443) (leaf 435857973953)) (.fork (leaf 655) (leaf 4456951))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 139105066262651)) (.fork (leaf 56171187) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 1158785629363652716749034913876)) (leaf 141304224555201)) (.fork (leaf 34636696870935) (leaf 4473271))) (.fork (.fork (leaf 67627952005219) (leaf 53002939)) (.fork (leaf 80823433846787) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 56728311) (leaf 463241732871)) (.fork (leaf 123709622509721) (leaf 137997233135739))) (.fork (.fork (leaf 42682916941) (leaf 442032743119)) (.fork (leaf 98416693764227) (leaf 577))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 55531042086981)) (leaf 4596271)) (.fork (leaf 58022805) (leaf 467671458581))) (.fork (.fork (leaf 4374827) (leaf 141304224768245)) (.fork (leaf 105015105904807) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 96218610196615)) (.fork (leaf 4424105) (leaf 39058595863))) (.fork (.fork (leaf 469013799703) (leaf 136905775554793)) (.fork (leaf 35737953542169) (leaf 106115557138605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 643)) (leaf 4407743)) (.fork (leaf 444985893593) (leaf 53188935))) (.fork (.fork (leaf 40133852209159) (leaf 136905641074869)) (.fork (leaf 138003407855771) (leaf 4473337)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 56138415)) (.fork (leaf 53332555767837) (leaf 62127843434569))) (.fork (.fork (leaf 4538769) (leaf 4571545)) (.fork (leaf 40134925950981) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54499815)) (leaf 55958169)) (.fork (leaf 44) (leaf 4505987))) (.fork (.fork (leaf 62127843418129) (leaf 96217938927759)) (.fork (leaf 615) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4506085)) (.fork (leaf 70927023611969) (leaf 4522393))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 55530236715013)) (.fork (leaf 105015105675311) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 737863646672391243276268879882)) (leaf 67627683438675)) (.fork (leaf 68725718556701) (leaf 141304358985967))) (.fork (.fork (leaf 42334217805837) (leaf 452771472107)) (.fork (leaf 437603017411) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 106114751766697)) (.fork (leaf 437334549187) (leaf 29139004497941))) (.fork (.fork (leaf 4440533) (leaf 106115288703145)) (.fork (leaf 95111849811981) (leaf 30239724216359))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 138003542139035)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4325729) (leaf 123709890863261))) (.fork (.fork (leaf 48453926946) (leaf 47245819920)) (.fork (leaf 4407759) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 4506029) (leaf 113811198828687)) (.fork (leaf 46734143692805) (leaf 441898509007))) (.fork (.fork (leaf 92918464454791) (leaf 139104127590573)) (.fork (leaf 4407783) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4465183)) (leaf 51944013910)) (.fork (leaf 647) (leaf 56335047))) (.fork (.fork (leaf 54696447) (leaf 48185458718)) (.fork (leaf 123710025212113) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 55794309) (leaf 135805190037671)) (.fork (leaf 137997098901619) (leaf 42951385169))) (.fork (.fork (leaf 119307280507017) (leaf 127005875364007)) (.fork (leaf 4391267) (leaf 105015105904783))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 106115288703129)) (leaf 4571547)) (.fork (leaf 139103322218653) (leaf 4473299))) (.fork (.fork (leaf 43756789853) (leaf 53746059)) (.fork (leaf 141304358772929) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1064700371882249584611865968782)) (.fork (leaf 583) (leaf 140204578824415))) (.fork (.fork (leaf 130303739125805) (leaf 70925010083873)) (.fork (leaf 1143928535060736335292688089166) (leaf 23641312026627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 66528305913909)) (leaf 1188499817268446144018875940960)) (.fork (leaf 64328477483107) (leaf 4538829))) (.fork (.fork (leaf 119311441764505) (leaf 141304358969537)) (.fork (leaf 80814775779332) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 792339655980340863884071403552)) (.fork (leaf 105015642808479) (leaf 135805324288227))) (.fork (.fork (leaf 67626206978075) (leaf 134702322573365)) (.fork (leaf 139103322218701) (leaf 4407755))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 841863304062557166928214392852)) (leaf 599)) (.fork (leaf 693292364427837485998026178580) (leaf 85218258280459))) (.fork (.fork (leaf 4571561) (leaf 128108608643239)) (.fork (leaf 54494462076) (leaf 53221707)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 70927023808625)) (.fork (leaf 841863304062539150880236142612) (leaf 4506059))) (.fork (.fork (leaf 123709622509781) (leaf 1119166712108022117865006071876)) (.fork (leaf 1138976170883411369896697167948) (leaf 443777786579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 119311441272983)) (leaf 4292939)) (.fork (leaf 42686259806) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 440690401997)) (.fork (leaf 4506001) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 103915996946589) (leaf 85218258313243)) (.fork (leaf 123709890896077) (leaf 54155709))) (.fork (.fork (leaf 55531042021381) (leaf 757673105447744466510940487698)) (.fork (leaf 827006209981051255601953816590) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1105924)) (leaf 70927023743073)) (.fork (leaf 1049843277800734667185862017064) (leaf 38521659407))) (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 681)) (.fork (leaf 24740152582149) (leaf 4522453)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4407803)) (.fork (leaf 11545476112387) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 120407060602907) (leaf 4456897)) (.fork (leaf 4522397) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 125909316690019)) (leaf 436126442177)) (.fork (leaf 40133852274697) (leaf 476665144109))) (.fork (.fork (leaf 4588005) (leaf 742796666782183246296282071052)) (.fork (leaf 635) (leaf 52642485)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 470758843163)) (.fork (leaf 95117218521101) (leaf 4407683))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4407751)) (.fork (leaf 98) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 103916265447477)) (leaf 55056939)) (.fork (leaf 35737416622125) (leaf 134702322327605))) (.fork (.fork (leaf 4538779) (leaf 46732801155093)) (.fork (leaf 96217938911367) (leaf 4538849)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 106115691372703)) (.fork (leaf 4424129) (leaf 43891023967))) (.fork (.fork (leaf 623) (leaf 136904298930389)) (.fork (leaf 4587989) (leaf 12644987756547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53332555702301)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4473239) (leaf 120406925860891))) (.fork (.fork (leaf 4227393) (leaf 4489627)) (.fork (leaf 665) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 4440493)) (.fork (leaf 4522431) (leaf 43433863553039))) (.fork (.fork (leaf 57056031) (leaf 54483429)) (.fork (leaf 464718308107) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 85218258296859)) (leaf 99513654485013)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384719))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 43085619283)) (.fork (leaf 39033266823171) (leaf 22541666164743)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 122606218076311)) (.fork (leaf 53959077) (leaf 478275953455))) (.fork (.fork (leaf 136905775554777) (leaf 4456873)) (.fork (leaf 87420906365063) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 10 3 (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 437468783299)) (leaf 461765157637)) (.fork (leaf 464852542219) (leaf 440556167885))) (.fork (.fork (leaf 4407727) (leaf 467805692693)) (.fork (leaf 86322065793051) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 4399639) (leaf 125909315919971)) (.fork (leaf 18143888236565) (leaf 4555259))) (.fork (.fork (leaf 53565813) (leaf 57826173)) (.fork (leaf 53332690001951) (leaf 4563499))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4456849)) (leaf 452368769771)) (.fork (leaf 4489725) (leaf 136905775325399))) (.fork (.fork (leaf 58384741) (leaf 70927023825007)) (.fork (leaf 4227353) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 96218744414255)) (.fork (leaf 130) (leaf 78624276406403))) (.fork (.fork (leaf 141304224751841) (leaf 58384657)) (.fork (leaf 439079592649) (leaf 46173003905))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53762445)) (leaf 4588001)) (.fork (leaf 1242966761957119472988094644342) (leaf 4334095))) (.fork (.fork (leaf 99509627953203) (leaf 68725718491165)) (.fork (leaf 4432411) (leaf 58384753)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 671)) (.fork (leaf 4432411) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 40132468775) (leaf 4227345)) (.fork (leaf 569) (leaf 140200686117047))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 7129)) (leaf 653)) (.fork (leaf 70926889607261) (leaf 4407707))) (.fork (.fork (leaf 476933612333) (leaf 4522493)) (.fork (leaf 139103053652125) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 601) (leaf 24740957888517)) (.fork (leaf 16079734143533146123) (leaf 123709085573325))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4424081)) (.fork (leaf 4588031) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 58384705)) (leaf 122608365592731)) (.fork (leaf 1168683104938148213610415063128) (leaf 4456855))) (.fork (.fork (leaf 435992208065) (leaf 5021748)) (.fork (leaf 68727329169461) (leaf 57072417)))) (.fork (.fork (.fork (leaf 4473219) (leaf 139104127393965)) (.fork (leaf 4407711) (leaf 127008962797667))) (.fork (.fork (leaf 135805190037703) (leaf 35738221977645)) (.fork (leaf 70926889607285) (leaf 40134926082057))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56924943)) (leaf 841863303177095435342177665044)) (.fork (leaf 443643552467) (leaf 432904823479))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4506023)) (.fork (leaf 99517413531813) (leaf 43435608825863)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4506063)) (.fork (leaf 935920755438411884356153589818) (leaf 57809787))) (.fork (.fork (leaf 53330676293661) (leaf 4342033)) (.fork (leaf 1084509830362490931464203714614) (leaf 1208304440598833875863278780520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 464584073995)) (leaf 87421443301511)) (.fork (leaf 55528894341157) (leaf 54319569))) (.fork (.fork (leaf 58384681) (leaf 55024167)) (.fork (leaf 1059748007188411278803332268172) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 4407735) (leaf 1084509830362490931463398277174)) (.fork (leaf 4588027) (leaf 53614971))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 37933755179011)) (.fork (leaf 137997233119347) (leaf 1124114240803434059977488121926))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 33538661785629)) (leaf 30238650343447)) (.fork (leaf 53330676293663) (leaf 124808731320451))) (.fork (.fork (leaf 53926305) (leaf 40133315338245)) (.fork (leaf 68726792233005) (leaf 4243741)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 35737416605713)) (.fork (leaf 4522457) (leaf 85214097530899))) (.fork (.fork (leaf 51407077454) (leaf 470624609051)) (.fork (leaf 136905775440087) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(endC h 19 true (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 51129505521691)) (leaf 62128917192777)) (.fork (leaf 127008828317795) (leaf 139104933028021))) (.fork (.fork (leaf 4588009) (leaf 62129722466349)) (.fork (leaf 141303956300021) (leaf 57990033)))) (.fork (.fork (.fork (leaf 58384713) (leaf 54680061)) (.fork (leaf 931005867408065628105368862776) (leaf 42280214599))) (.fork (.fork (leaf 107211712913411) (leaf 39192829977)) (.fork (leaf 52822711) (leaf 4522395))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4473257)) (leaf 91819355463811)) (.fork (leaf 1005271995260933923337441165334) (leaf 460154348287))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4227341)) (.fork (leaf 645) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522391)) (.fork (leaf 47830836371463) (leaf 466060649233))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4440469)) (.fork (leaf 40134925950983) (leaf 140204310323383))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 66528037642313)) (leaf 955748349207967563039883952259)) (.fork (leaf 124802288099427) (leaf 41743278143))) (.fork (.fork (leaf 53598585) (leaf 85221614641283)) (.fork (leaf 55530505150469) (leaf 55531042054213)))) (.fork (.fork (.fork (leaf 56318661) (leaf 70926889394241)) (.fork (leaf 439213826761) (leaf 96216999387271))) (.fork (.fork (leaf 49796268086) (leaf 141303956119745)) (.fork (leaf 4506061) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4260113)) (leaf 105015105904687)) (.fork (leaf 1247920940039705221736103870584) (leaf 51132995575837))) (.fork (.fork (leaf 106115691307167) (leaf 460288582399)) (.fork (leaf 55401045) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 72018749874179)) (.fork (leaf 58399683) (leaf 67627683438643))) (.fork (.fork (leaf 130307497500845) (leaf 466194883345)) (.fork (leaf 911196408632676376074215096368) (leaf 64328745918563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 47380054034)) (leaf 629)) (.fork (leaf 57662313) (leaf 125906229502117))) (.fork (.fork (leaf 51809779796) (leaf 172)) (.fork (leaf 455456154355) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4489677) (leaf 53582199)) (.fork (leaf 118208171548823) (leaf 13745036271621))) (.fork (.fork (leaf 44535523156041) (leaf 70926889590897)) (.fork (leaf 58384717) (leaf 4571575))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 44535120011273)) (leaf 990414901474535384244131266576)) (.fork (leaf 141304358969569) (leaf 452637237995))) (.fork (.fork (leaf 140203773452463) (leaf 56711925)) (.fork (leaf 5014110) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 54139323) (leaf 56351433)) (.fork (leaf 30238247673863) (leaf 101717107974297))) (.fork (.fork (leaf 42334217707533) (leaf 4276531)) (.fork (leaf 4440573) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 22541666164741)) (leaf 4522491)) (.fork (leaf 96214716899367) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 141304358510783) (leaf 4538755)) (.fork (leaf 101716973658265) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 74225826193411)) (.fork (leaf 29138736029701) (leaf 455858856691))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1188499817268455153417690808416)) (.fork (leaf 1015176725534081272640691126410) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 70926889590881)) (leaf 134705544077493)) (.fork (leaf 14844279480323) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 70927023808577) (leaf 55777923)) (.fork (leaf 4309361) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 121510062301261)) (.fork (leaf 112711552868493) (leaf 127004935774343))) (.fork (.fork (leaf 123709085573265) (leaf 4522489)) (.fork (leaf 45501833335) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 135805726941411)) (leaf 4473241)) (.fork (leaf 4440475) (leaf 43354087511))) (.fork (.fork (leaf 57285435) (leaf 18143888220177)) (.fork (leaf 51129237069845) (leaf 56154801)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 14844816416771)) (.fork (leaf 76425118900227) (leaf 72019286777859))) (.fork (.fork (leaf 31339772813353) (leaf 926053502972490749277473914934)) (.fork (leaf 55253571) (leaf 141303956119769))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4407779)) (leaf 4571537)) (.fork (leaf 4235779) (leaf 26941189365801))) (.fork (.fork (leaf 4424185) (leaf 1158778375661147563935220793428)) (.fork (leaf 141304358985975) (leaf 625)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 476799378221)) (.fork (leaf 58384761) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1044890913106860332580175134758)) (.fork (leaf 140202833862815) (leaf 4366867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 66524279119897)) (leaf 46843117578)) (.fork (leaf 44535388905489) (leaf 53328528777233))) (.fork (.fork (leaf 67626072629275) (leaf 40134926016521)) (.fork (leaf 105015105871919) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 136901614280857)) (.fork (leaf 136904298930329) (leaf 136905775440055))) (.fork (.fork (leaf 134702591025205) (leaf 56498907)) (.fork (leaf 68725718556749) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 127005338427527)) (leaf 101717107974313)) (.fork (leaf 140204578660475) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 100616656707719) (leaf 475322802985)) (.fork (leaf 767577834835439090877182820374) (leaf 55630449)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 55433817)) (.fork (leaf 85214097530891) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1193447346517305449837751713954)) (.fork (leaf 66526426865737) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 137997098901595)) (leaf 822024830477183337389646970892)) (.fork (leaf 575) (leaf 54628696190))) (.fork (.fork (leaf 42145980485) (leaf 14844413698051)) (.fork (leaf 121509793341517) (leaf 4440477)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 67626341195803)) (.fork (leaf 68727597867061) (leaf 4211043))) (.fork (.fork (leaf 53017886822) (leaf 44025258081)) (.fork (leaf 4440531) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 112705378295877)) (leaf 250)) (.fork (leaf 45636067449) (leaf 4407687))) (.fork (.fork (leaf 55530505183301) (leaf 4358465)) (.fork (leaf 53331750395977) (leaf 4440571)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 54335955)) (.fork (leaf 55073325) (leaf 30239321546759))) (.fork (.fork (leaf 53205321) (leaf 463107498759)) (.fork (leaf 1005271996146377638875499642902) (leaf 86322064891931))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 120406926254107)) (leaf 131407277777123)) (.fork (leaf 53795217) (leaf 5014111))) (.fork (.fork (leaf 4260137) (leaf 990414902064898750246649135120)) (.fork (leaf 473846227747) (leaf 4588003)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 455590388467)) (.fork (leaf 58384693) (leaf 66524816023605))) (.fork (.fork (leaf 136901614280873) (leaf 478410187567)) (.fork (leaf 54876693) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 657)) (leaf 56892171)) (.fork (leaf 53008689) (leaf 70926889607277))) (.fork (.fork (leaf 94018647187587) (leaf 4424141)) (.fork (leaf 35737416605737) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304224751809)) (.fork (leaf 101716972740661) (leaf 70927023743041))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 64328208916533)) (.fork (leaf 53331750412361) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 99517815234611)) (leaf 445254361817)) (.fork (leaf 48051224604) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 16079800114231795843) (leaf 26941189365777)) (.fork (leaf 54532587) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4522465)) (.fork (leaf 1188499817268455153417153937504) (leaf 100615985504407))) (.fork (.fork (leaf 123709622493337) (leaf 4227421)) (.fork (leaf 965653078595662189055595044870) (leaf 70926084202601))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4555257)) (leaf 123709890928845)) (.fork (leaf 53823291506) (leaf 62129722662957))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 100615582834823)) (.fork (leaf 4407703) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 15976151900248694787)) (.fork (leaf 140204713140347) (leaf 140203773255855))) (.fork (.fork (leaf 4473321) (leaf 4440549)) (.fork (leaf 4530727) (leaf 53331750412305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 43433863536647)) (leaf 120407194820635)) (.fork (leaf 70927023349823) (leaf 84122371432583))) (.fork (.fork (leaf 470893077275) (leaf 827006209390692394298373619726)) (.fork (leaf 101716973494325) (leaf 451026428647)))) (.fork (.fork (.fork (leaf 689) (leaf 44535120437257)) (.fork (leaf 22541129293829) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4506083) (leaf 80823165411331)) (.fork (leaf 57645927) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1188490447982663666200514658400)) (leaf 85214231765019)) (.fork (leaf 58384725) (leaf 99513654517813))) (.fork (.fork (leaf 54352341) (leaf 123709890961617)) (.fork (leaf 4522421) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4268551)) (.fork (leaf 96218744217647) (leaf 136904298930391))) (.fork (.fork (leaf 56548065) (leaf 4243813)) (.fork (leaf 57088803) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 54843921)) (leaf 53330676293649)) (.fork (leaf 4473267) (leaf 96218744414351))) (.fork (.fork (leaf 55450203) (leaf 117110136316053)) (.fork (leaf 35737953558581) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 40133315338247)) (.fork (leaf 631) (leaf 56695539))) (.fork (.fork (leaf 96210421899303) (leaf 55990941)) (.fork (leaf 4227413) (leaf 85221748859011))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 585)) (leaf 4456953)) (.fork (leaf 56187573) (leaf 4972590))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4276579)) (.fork (leaf 54303183) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 5218911)) (.fork (leaf 48856629288) (leaf 95118293082253))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 62129856700463)) (.fork (leaf 62129454227497) (leaf 53332287234073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 99509896421429)) (leaf 121510330736837)) (.fork (leaf 4522423) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 4563499) (leaf 1109271653573446052925511303232)) (.fork (leaf 35738356211759) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 4588007) (leaf 4473301)) (.fork (leaf 123709085556881) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 70926889525313) (leaf 114912858316945)) (.fork (leaf 46732801122309) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 136904835899561)) (leaf 4596271)) (.fork (leaf 53332689936415) (leaf 226))) (.fork (.fork (leaf 106115288719541) (leaf 66524279119913)) (.fork (leaf 66526426767385) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 4489629) (leaf 57269049)) (.fork (leaf 99517816021045) (leaf 7147429601283))) (.fork (.fork (leaf 58384665) (leaf 437737251523)) (.fork (leaf 443509318355) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 713101823203226734181224775704)) (leaf 140200686117039)) (.fork (leaf 99515801968661) (leaf 29140078338053))) (.fork (.fork (leaf 62125695672337) (leaf 8246941245443)) (.fork (leaf 56531679) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 54860307) (leaf 46440415236)) (.fork (leaf 4538777) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 22541129293831) (leaf 18143619719177)) (.fork (leaf 40669405231) (leaf 34636696870927))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 140204577906811)) (leaf 103915996749877)) (.fork (leaf 96214716899371) (leaf 70926084087873))) (.fork (.fork (leaf 122) (leaf 4440517)) (.fork (leaf 62129453998121) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 141304358985919)) (.fork (leaf 4555177) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 62125695672361) (leaf 95119232573485)) (.fork (leaf 4342049) (leaf 113810124972175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4440525)) (leaf 58384685)) (.fork (leaf 100617059377319) (leaf 87421577519247))) (.fork (.fork (leaf 136903762026649) (leaf 38655893521)) (.fork (leaf 70926889525345) (leaf 26)))) (.fork (.fork (.fork (leaf 4588029) (leaf 140204444672231)) (.fork (leaf 120406926319643) (leaf 4465183))) (.fork (.fork (leaf 138003407790235) (leaf 140200551833775)) (.fork (leaf 99509627953173) (leaf 2163392811492445440261135065858036871672676356))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 105015105872015)) (leaf 111610833232003)) (.fork (leaf 50601672770) (leaf 47782756376))) (.fork (.fork (leaf 48934106603593) (leaf 4235779)) (.fork (leaf 434515632827) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 41877512257)) (.fork (leaf 136901614297269) (leaf 53331750363153))) (.fork (.fork (leaf 54663675) (leaf 451160662759)) (.fork (leaf 123710025179351) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 141304224768237)) (leaf 469282267927)) (.fork (leaf 4530727) (leaf 55810695))) (.fork (.fork (leaf 53330676293657) (leaf 139103053717709)) (.fork (leaf 106114751783085) (leaf 4522495)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 87421577486363)) (.fork (leaf 4506031) (leaf 54712833))) (.fork (.fork (leaf 55614063) (leaf 112711552966797)) (.fork (leaf 124808194449539) (leaf 861672762837914890463374573596))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4489665)) (leaf 4325755)) (.fork (leaf 136905775308983) (leaf 4538781))) (.fork (.fork (leaf 450892194535) (leaf 58384695)) (.fork (leaf 58186665) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 4538837) (leaf 62128917192781)) (.fork (leaf 4497955) (leaf 99517816152117))) (.fork (.fork (leaf 4358513) (leaf 4456929)) (.fork (leaf 639) (leaf 1010224360840251973481320742936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(monoC true 30 9 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 29139004465157)) (leaf 454248047345)) (.fork (leaf 4587981) (leaf 62127843418185))) (.fork (.fork (leaf 4489723) (leaf 1247920940039705221737177612408)) (.fork (leaf 52883652708) (leaf 134702859460661)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 5218380)) (.fork (leaf 1158785629363652716749034520660) (leaf 4374817))) (.fork (.fork (leaf 44964896879) (leaf 131403384971311)) (.fork (leaf 1247920940039705215139034103928) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53975463)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4571549) (leaf 50467438656))) (.fork (.fork (leaf 139104664330421) (leaf 4440451)) (.fork (leaf 1010224360840251973481320841240) (leaf 4211019)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 812149115899509319876720771140)) (.fork (leaf 4210975) (leaf 16084238292916330507))) (.fork (.fork (leaf 47834058006599) (leaf 13745036271623)) (.fork (leaf 58006419) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 87421711769627)) (leaf 4407799)) (.fork (leaf 990414902064898750246514917392) (leaf 22541666230281))) (.fork (.fork (leaf 4456857) (leaf 57730333745161)) (.fork (leaf 72019286728707) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 154) (leaf 4301323)) (.fork (leaf 62127843385361) (leaf 92919001391241))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 134702322065461)) (.fork (leaf 35736342749201) (leaf 56875785))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 96218475782191)) (.fork (leaf 641) (leaf 679))) (.fork (.fork (leaf 4292987) (leaf 53401953)) (.fork (leaf 53778831) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 55827081)) (.fork (leaf 4555201) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 461496689413) (leaf 55417431)) (.fork (leaf 106114751766673) (leaf 58039191))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c2524c9f1015627ca523c9f1102e27ca522c9f1107627ca521c9f1043a0922520c9f10c6e092246ec8dd13e128fe4f8823713e528f61cb89f0947702cc4f84a39903e27c251bc56513e128d614989f094671aa44f84a318d26093a517c9f30d7e0c4c3828541145b004c514c2ef086527964f289e1109a00cc248827104f608440a6859b13d1286616a8945128624fc50a86351046128c4448a090afe28642054a2b8e92158c22d8a25135626a425283871456278442689e5135608440a68a210b360a844f4839504f60b8424883c70446041c5144a2b84e200cc18d822304f6041c4838a01863e28040d54a29885e06aa512c72d13562892513c72d144b1e040d54a2193c221344948925042205342cd89e69447281c46188c11176288c46088bb142a08ec4b2896914421462511c82312ce25b411d85190b620282510c9f50b6207ac50fc80d143b128c41a4a1b93be1c9442288c51186016419c87630816208c336832914331de41a74a179132074250aca0705aa028431a85b10946146441a896f03d627d2509c7b10a1e08fa4fac7e113ea21fc4408763081601cc1de49f593be1c94068866d00e61d8c442840a942328345038a1108a2203425186e9014227b441a81eb00e627d420588b512d208ea4fac55908a2203425180a10dd227d2508ca07141a1ba422880a1117222fc507c23b12ca1462506c559140f06d4505c6c103d61f845048a0b110222145034a0b9416096c30486c1055207ac41180731282102a505c0d1077a1c944ef887f0ec624ec49e840b104614c415486089413220c4438a07908a277c3b18a058cda1c92501c27106360e1a500c42f0ce127fe1bf897112d627fa4fbc72d09ae1e0433889f693ff217c016850513fb146445a823a93f70d3c20549f982660f1c29a842f13ef0c7c4d381aa93eb14644f6896f106a102c0f5807293e71f744f749f18a5a27be30d836293db27b445a88bd0476259c41149ed8a3225944b6823b116e208a4f5c379124218aa4f4c923124e279e1bc89c50c5527963ff89e38f2e278642682c293bf164425b49dd8b4211aa4edc6d908d527660a8846a93af13dc23549d58c5211aa4e9c37308d5274601b846a939f20bc23549cd8ae211aa4e5c1db08d52726235824b02ed271e235871302ed271623582fb02ed270e25685229383070c29149bf8bd2148a4dec4990cad26ee0d68656937300f432b49b79066195a4dac5790cad26ce35c86569363106c32b49af818a195a4d6c5cb0cad26ae32b823d074926a632b88250749269e32b86ad07492696235818f017d268e2358309017d26862358015017d267e2358869017d267632b865d05e9266e32b83af05e9266632b80c305e9265e32b871705e926563f8852293270ffc29149918eae148a4c7c4a90a4526362f0852293170cbc29149898096148a4c3c31d0a45261629180350491260e29184110491260629181d9049125fe29185f7049125f621680be92f7135405f49798c1e02fa4bbc393017d25d605f881b0e1d25ce05f828f0e1d25c605f84070e1d25be05f87610e1d25b605f84af0e1d25ae05f81c50e1d25a605f83350e1d259e05f80550e1d259605f883f0e1d258e05f866105e9258605f83b105e9257e05f80c705e9257605f871d05e9256e2d7852292b30b4c29149578dce148a4aac2f5089e02fa4a9c2f502b602fa4a8c2f50f4e02fa4a7c2f50a0602fa4a6c47d05e9252e00b82f49293170417a49478dea0bd24a2c2f50eb600024a1c2f5037a00024a0c2f50662000249fc2f5009e000249ec2f50b0e000249dc2f50566000249cc57502ed24de1268176926b196c0bb4933875a05da498c17710ee11aa497c1770ba211aa496c2ed02ed24ae0bb87cb08d524a60bb824108d5249e0bb839d08d524960bb882b08d5248e0bb829908d524860bb86b108d5247e0bb86c3074924760bb84290749246e0bb8131074924660bb877f0749245e1ae8248922b01fc12449138a7a0922488c67b0491243e3e183a4921b08e41d2490b874a12d432b490983960e92483c3a50406195a482c17702161c3a481c1770eb21c3a480c17709561c3a47fc17703721c3a47ec85d049123ee09b824891f31e0c12448f789ba092247ac1f7049123ce1ad824891e31fa412448ef8a760922476c265049123ae339824891d30924030852291cf09243ea852291cb149412448e384920ea429148e184921c5429148df849202e429148dd8702092246dc7b70e1d2366118870e91af02bc38748d58ac21c3a469c3330e1d2346028870e919f20f438748cd856a1c3a465c70f0c2a02fa464c70f00fa02fa463c70f0fd602fa462c70f0cf202fa461c70f01ba02fa460c70f090a02fa45fc70f062202fa45ec70f003e02fa45dc70f10aa02fa45cc70f059602fa45bc70f0dba02fa45ac70f088e02fa459c70f02220002458c70f09660002457c249054a148a456c129049122ae3b882489153133412448a783c60922452c6010491228e1a28248914300043ec870e913f0004295870e913b0004129870e91370d54000489980ee000244bc7e50001225629b8000912716740004891858a0002447c6d700012236000873f05e9222e000849305e9222600086b305e9221e000876905e9221600084c305e9220e000833f05e92206000805f05e921fe00087d305e9) (q (ReplayFast.packedGroup 6 0x115c0c04bd3883e197a5e8ca2508b52e2e5c5824e979f2bdc3104bcd89c619f40ee4b9b97361d225e5c4391682145a5e4c7190cc611925e3c09506f227842a54bc587be18ac36a836e978711041088271063609ea5dac3c7176a135a4fcc3f9130a04125d7cae7175d2d9623a8b6496c705bc5b14b8d971a0062506c20914192d9e5b389f8971f2e3c11a49e593ca14d25e0cb67085d2c364838b0c94032d9c4838a0096f32044430827a968b06bc26583b305d61944357833b08762d145bc826d0bfe128c24d824f167a2c3c50c4bbf849e2ef624d85fe97770bbc24b4bb98d922ede1fd8002976b09ec3a48bb386362e6a5c5c33717152c165128b0504f52ec621a867c975f246448e800495cb045c17b496395ca258a5a2cb4514192eb61db84e703612e7e49389c713920de43158b9f0e912eae31288110e7a1bb25d4c44106de13cc36a89e893cf0f7c1b784f30daa279a5d3c22f0a992e96582827a974709b42d84b7196e209ea5d0c43507a12d1e34785ee969f28345a78a0b168e193a5cfcb01094a13cc1c383df0b692e762ee861097370e1c2524b4396861f225cccab70e852d1e5048b4705cd28265438a08972f09b408c805b09d52e5608c805b0f2127c656a89f097272ba407549f3903a21024f8c34b0c0a27c408689f297232ba40d24b8f90da2e3613089e582662d9e5b389e504452e2e27180f707a22e262d3862e970f0dfc16a826d16ef2ddc2754b858b4e0cdc5c1c4e307a1289e51386fd00752e0618d89e301292dfe22b858896fb20c454e857296f719443574b79901a11441eb879116ef016c38c81190cc611941cd4b758736046402d4b73861a04d25b8c9c706f2280e3a489e1140612925a2cb450411258e4b1899d134605f25b7c0d90f7d2db63e48b6b8c3a02dc25e884896d319c422d4b67820e1d225b2c51d16c7209c0e7859506ce28325b0c8450ec52d7e57f83d70c3a212425e80b70f9203242ff81af0936132c1d9866305d61194328839b0d5e046419d805b028e13ac3fc826d005a16c41bf880d0206128c4f6877913f6208c41a81eb167a093a5aec7330dc12d6e22b817896b31c640c186630e0d2d4e5a9887f0ec60ef450883d70c3a212425e80b70f92032438c4b57951226a417285c5051a2064352849514fa253c4a98986942b281c50a85b1104625b428c4b5588d225241224b5393be1c940688a1107ae187442484bd016e1f24064871896a32c3c4114b4f901a11441eb8b4d8c3a1c6442480c9097a1f2405b4b2995b2265443a8305103208bc24a800b16512d2e49d840a9693128c31a823a968f08245a2c849097a02dc3e48b4381921c6258dcb1b10f92d0617f81170ec92826557870a93f722244fd8a0893db0b542bf83290946203431a85b113d92cbe56c898d165d2cfe278870a967b24fc4a189f49677256414b8b37164a1f1a59cc959052e2cdc592823e966f25644e183b9052e1a8259ac2ef10f92cce4c689591336265c3e38b250ea52cc6347880e965f050c37f4b2d83261cac40c85ef08712cae186836896531bfc2218986964f1ed417f4b25901e1a3c43a4b2388ae11ca590c66713dd2c7e34781a8963b17bc3b288190f6a1cac17f81931526145a58dc2ef00252c6618283fb00152c5e43e82ef10dd28664a289431046222445e8a09081628641a789ed0ef216c4589857e962b20d44114a1f916a22dc28c88230b62287a589c80d09452c46503845107ae05a2587c83503d528360b4873902ba2832586c9a913560c7c0d5878101b12c2e1bc827b13c22c26138831a960f2c043154a01935226ac5004b05842209c418d8387094a1d22581c3df09e60de2580c84d0b3527864f0814c93c7278c0464aff8dd22832503c0a1140d282e3a88a0a95fb16443c749ef840a27ba57dc0870fe92be62a2826a95ef19fc1e94af5891a067a579c315004d2bc642d85aa95df0b443724aed889a0562575c7a50a012ba610c863295cf0df404f4ae590121552571c27f0d312b861f780fc95bf0c940214add854e1af256dc42302552b663b984ce95af07943014ad5869201b2569c0cd0e412b4623c818c959f219c2de4acd85b21bc2565c7b10a1d2b261158644958f0e340544ac588a627ca561c15f13e52b063d589f2957f14244f94abd844227ca55dc63d13e52ae62c885f8956f27cc1b08522956b27cc0428522932b26544f94ab3891627ca558c19b13e52abe18989f2955b00944f94aab90b227ca554c5a913e52a9e16789f2954b1b8c4f94aa3889627ca550c15713e52a7e12a89f2953b27cc33289f0953727cc06589f0953327cc38f89f0952f27cc23b89f0952b27cc0c589f0952727cc18389f0952327cc43289f0951f27cc2dc89f0951b27cc16b89f0951727cc37789f0951327cc3118522950f27cc1b68522950b16440344a838fae27ca540c52713e529fe12889f294fb164420182f494f7176c4f84a79865a27c253bc04913e129d641c89f094e716044f84a71855627c2537c9f10052092247ec8fd13e129b64f885ad049129ae40589f094d3155c4f84a67850227c2532c69b13e1298e1f889f094c303fc4f84a5f8e9a27c252ec4a113e1296e0d989f094b30c9c4f84a5793e616fc4f84a5593e60b6c4f84a538de627c2528c9f108aa27ca527c9f10a2227ca526c9f10c8e27ca525c9f3071e) (ReplayFast.packedGroup 6 0x1c344b889ab1352244c1e181ab01e22bec18f8bff08b62c3404c86e10e66186442086a7103a1efc15080d9174a1e02586c9a901e20c7c40183770d121954565897102d2266c4cb8b0d05422d14480890505ce18ec4c88ac916752c36518874905221efc58680d90f0212941c389e9012a2aec5fec92f1336265c59b8bfd174e0e0a511c9df12e228ac19b84e302d224fc06f867d0c321b844208099103a06bc38c82a10996198c60d8a2297670fec2764b9795b2081c25c49ed964a27e24f7ca8113dd283e4fd84a3141e09b40b449ff95aa1a5a5decad507d92db65b685ff0e3206bc24d84cb177a27fc33181eb020611944f6839b172e05a259fca8715a607a459f49ff8e3227fc3318bb30d09311e4378c4585de18c2621c73511da3032620c66913f128560fa826313c1308620c87330bd618625b0ca7d061a1a92442cae101c92d2e298825b077a2d2c442888116c12d2e5a58c2097f31944357833b17f127ae0a08bb5838e2e3e5c780b105c22ed413889eb078e285426b4b6596ca1c6261fc2e107292db638c8b6d162128c62c58083183312244efc4490aa6277c1a18c18944b049c5afcb5f144a2e945184a15974a0a825afcb9f1449277e02085ff0646277a5a9cb530bfe126c4a2824e942305a449e8a1096a705a449e8b5293bf287c1274bc38b6a2f0c1ef4bbd967a093a446c88d177a277a446c943049d2c3e0b4893b142330841eb8a1093bf05a449d8b52940b28144ef4bd9924624ac5ec4c23970e308c2514b87970e2c3c446888114312e1e4448c3d1045286642289f4987b30f450c80bf0f0a0bd250cca190e1e1b7c05f4a1980021e7c17a4c3d987a286400084fb05e9286638782cd017d30f605f813b05e930d657c824293f72cf40f58945128615fc41a877913f6208a4f0c74913c209c45f9845b167a07ac4b589cb098a0a3461a82a1103a210430c87330dc202640d784cb187a1c6433184650736046402d84eb02d209b450c8835170e0fd40d784cb0e32198c232839b0232016c275816904da25944a1894516be146450a8c3b0f220b9455a898b15f622f461b8aa915560b9c32787551026073261eca1f0bfe01042a984490912020c2c5896b186a0a8414887bf0e9227841388bf308b6207442086190e661b8404c81af187a287c0d7876f0cbe2c341ef8b0109e6065c1bc4c3d8c56287c3b786db0cbd30ee49f8c2114220f5c0b44c3995e61fb261bcad90a2d30d64b2892506f2287c2ff80410aa6112424480830b1624a438c862b186a2c043df84f307be2c3261ac96b12d2259c353829110820a8430c88c102d21ccc28c86e101322d7a4f7cae7133a265c0878abf0d6d2c6e4ab896b150e2b2c58d8371109e1c142e68875051a20642628495130e273c4e54b1b95a62a1c605870b163617543cc83c91032199c24a89ef130e1df424f4b678d0613c458d4bb596ce2ed258dcad3150e2b2c58d8704986714a41754ba5925624a44928ba495ff2b543ba4a07940e08ea5ffc9a913562ffc18f49fd959e07f25a7c93f049e126c2ff8acf02d22d145a7877705cd2c460b4897112d60f5c5888aff13f92d8e0648b629863231c0df4c2f8c2e2a4c3f74c2d920a23fc489846108552c5641a84d0942b2204444888d117222fc4228a0f13ea285425181eb12ce2c5250ac8b9117e285411d4c2b8d760d7a614c6a71081309e30c8732984b23740e849e993c6152c18d89e904f52e065c0827a96bb026430c8b5c982b2b4c60a4c23917222fc50780e30c3a212425e80b70f92032438c4a2589ae0f1c17080b1038e0504133802309fe1d2c349862f049e169c51283d108b6138c2b18336984303441de87250ec621fc4ef4c1f920e2e965d28ba994062c1a5e1cba91785307624d81e0983709b45d9c46516eb2dd42754bab86f218ac36a8baa941f0b5440686350b62283a5f9cbf317662892584c99515b21bfa510c92b14422c2413d4a1d835e132a50fc93f16a605a24f6c97512e625c44b582d513da287c3bc823b13f618d450e882293d727244e389e18422278458089ea96db03245b64c1996ca1c6260bc3fb06092c6e58d870a982b1afc5044c13873e2a543e64c1195a61afc6054c0d95b229b46064c0f942e204c0e64c0d8e4e298c25c4c0b950e1c2c58d8a1298132b3c44b8278980f2b9c4ce899716fa211c5a3cb47035130163b7865e980708442a54c01932a145c08986fe97ff06ac5e0867097fb2adc1dc89c30e852fee146887313592fe60a387f897ef2b644ca86fe970b0bbc3844a3185422e3c0e3814104ce008c27f874b146218bc5158b84940727141bc8a0304f52fd618682ac97e7280413d4bdd9316050c5ee4bf187ae2bfc28c4b67920e2d9a5e5cad9132a10c41dc8bca97df263c4b6896f02862f74172886f051a0e44352887d14fa13c45044b9f8e9212945cf8386972b0e6c5ca82e697db0c3404e4b9f93922e7c49089230c5609ec5808b71863608441384b9f973e2dc25f5ca7910f12fa61ef836f09e61b544f54b0d8e9226ac0ca85b5070e12945864be795be0702586cb0d04f621840d5881117cb17740f84be38c32037a4fbc9f708b52f86139800912592f7e396845a9643127c5904bdd932a2b6437f4bdb95ce0be24f4c21113c22c044f44bd9920e2d9c1708563072a116c1508b9f13ed2f5e573887897ab))) (q (ReplayFast.packedGroup 6 0x2bf26b0c929124a11044f34d5f9abe230c46088bb1a262e8c4b7896d12ca28645a48b509abf230c45d8b13140e28464b4896716a22862587c98f13262e545878a1116962862596c8c7156a2cb2573c05908161d8c411856904361a742eb8ae6963b2b644ca8b1c95fb211402c8afc945f26445678a2e981726445698c0a97df2b4c5548bee99130164205876310460ca46444d5d80b2102c3b18569008a2b9a615cacf154a30aa608c991155e30426adca6d15b20c5c25c4c4b948618340068c4a9ab3291425f85e30b092e66497811710022e626abc8df016a05c44144d5594861fcc1808c4a98df231c238825f18dd354e52184c70b8e312a6a8c92f0d1e0f8c5cc4d4f8d1e19040534d4d918e1a3c3958c6e9a97290c0ba8c4a915f22742be88ae9a9324bc13a8b989a8f24bc0478b989a8b24bc2a68b989a87231c3378c6e9a83231c06b8c6e9a7f231c1e28c6e985f2b3c303841d185d30b630f88ab185934f64af8acd04f934ee4af8acd01e934e64af8acd0aa12bde57b820c95bb2b744cc81549a6f266456e879c942f23745698a1697cf24145f34d3592362bdc2d94d3391fe2bb43d74d3194da2b6425c4d2f92be2b341f54d2d95a217ca695cad9132a117a694cad9132a1f02693cad70391349656c899502cd348e5438ad30e1534865438ad30f9d2d565698a8716a9347e5698a87048934765698a8708d12b7e4cd8adf134a192a68dc05908161d8c2bf8c88950b28fc34785fd15092ae656d89971571281642287630fc228124f4c90b07f613244f44d1992161a3c2fd89e89a2f242c1a089e89a2b242c09289e8944b1c640c18a250a52173a5b1c71916c6060a619c719144a30ca5bdc2e716f60cec21d4a0d85ce283405b84bc974705a45d1851897e32fc40b44bf997f205a2689c16904da0b52688c16907ae1142687c23b0c9e14141fa4a0b8476193c31a8a0a9a1b08ec282810296e32dc413d4c3f863e00ec33886fc93cb0c7c15089e5187d2d9618f803b13ca170a5b4cb69063d2dbe5b7831e971b0a8401d8b8d07292ed615083c7187d27ce4f982a0946328c414882a09763048c0ee8bb51761277e09181dd13be1e2406f4c19983207fc0914ba182462ed45d049eb93d6150c0ee4be383ba2f8c4ef4c1d849e197c60e8b649713093c5c480f69a1700b428c4c03980602525c7cb8f09621062684c5eb08312f963a48be503552e765ce87489a0f1e040d54bc1978206aa682c03b078e170a5afc03b0e5a1bf25e9cb5f17a5242630688211211340e30683529a0312fc2b389089397045c35a89ca930f045c1f0898699ff045c43d49ad87f6061c4d64cfd87f603a44c34a7d87f6192453e4cfb87f6138267cc3fb0df133de1fd82ae99eb0fec2b64cf387f60e0a54fc2ef00d62a7a678c2ef015a29f2677c2ef03f533b6177865899d70bbc10a4ce9816a1a7a673c7f303dd33963f9856a92ef11c422c897699c711c40b08a7c99c311c43d14bf5861a006c5fa4cdf861a13144e54cdd861a0fa40794c75861a0ab463a4cdb861a19344bb488b861a19ac4454cd9861a10fa66bc30d0f71335618685a499a70c342044cd1861a0dea667c54f0d56242260dc54f05be306a666c54f0061332e2a7875e9863131c3ae8c309993193c10d8282998f193c1bf83f4998b193c4068a0a9697208c2b4832902592c564118569162a2d2a661c68f0ed6272a660c68f002226b265fc68f0fb62a7a65ec68f092a261a65dc68f046625da65cc68f0abe29f265bc68f075532d63478576925b03044964cb382fe24b2658c46f125932be1cc890894a70a6c52948e5881e2392656c4c1186132ae1e68bf499531cbc5fa4ca7823e272a652c29d1395328e20989ca9943025c0794c9f8e3626b264ec347153d326e3a08986993305944bb4c978a2a25da64ac7bd12ed324e038888a9923144c53e4c8f832a1efa646c6e10131322e1bf8102941b21245064ae7884a2b9a644c77915cf0d3c5024bcb95e22f2a594c98b16512cee5658b3a96732b2c59c4c0f95a6303a603caf1180d2cce5658b3297d72b9c5f54ae995d21a32643cae70009321657882ba95c32b841ec4c8395c21a1a640caeb045931fe565846298fb2b2c3e34c7b9596146a63ccacb0e0922be457842098ef2b5407d4c7591921b12639cad5093931c6573841498df2ad40c94af995f2194a636cae70d6d31ae573812098d32b9c14f4c6795e2164a632caf10d95318e567835e98c32b3c0404c5f95e210e262ecacf0a81222e44583ba98b72b540f34c5995f2147a62bcaf901753156567827898a72bc40ce4c5195ce05ea627caf90579313657083849897242c3804c4995961e2a60dc8c90ded2e9e570863a93d32a240334b45959605b25fac93110a12e5e5368b9697bb232420e8aab06ca050c5ee86c517ea0b9261bc995186d30c647e8c30984b2b4c6124c0195b23002504cad314112df65738b7c98272be460949e3959e30ba542c95d15092946573871114a211b2597c995165d30564c88c1497e72aac5ee4c3d987a0ce2511cae711fe240c1748a3d08d92ffe4ca8aab186d28065008bff08b6288c0ee4b0195c2201c3b681a30a0d303e46e8a67181d2c16565899b132e152459d4a01938a28045828b010c561d245f989e315f613e404a8abb17f92c3609187890e652ffe2f388f10d12) (q (ReplayFast.packedGroup 6 0x35ac5bd838907fa2b9a741c96513f62c4c6898ba31916384c7084e819a52096421b89e09cff0d6421889e09c8f2dd44fd8b131b7a25945d188bf117a344c6458e111c0a2dd46898c8b1c8e3842727ce4f18bd372e5548c369c8f27ec5ba8dbd1a26331c53f8b1312ca2e8c6458c3b127e2b1c7238b9512b619a44c48aaf1a82372c6758a29166a3614504820f1a7539f65e484cb035e323461389f3138e27247104e7b9792132c0d78c8d184e27cc4e389c91ced39e6222830f17512db65f18bcd16d939de222830f1c4139d645f88bd1c6939ce45f88bd021202940e64e339c66395a738c8bf117a042405281cc9b33344c6634be38ac60cdc50f8be3179a3662607cc0f16f539be72d8e109cdb28ec3218cac9cc725ac7314e6b920223fc6294e6993f6359c6de896b13e538be50f89fb17a630144a081af191a309c4f9896b1c5d399e7228e5517913996720885f19163434689896b12ca2dd46858e639182395a730cd2b162e37d2623cc4718e5397e45f88bd1c82217c4a2893f021202945734e05928a24fc7024e5d94ca2e5c583801d1405396e45e88bf1c7d39664b88e5793e62f2472acc27099632340d74c1995da11ec6568a3b1831385e6458bc91c2d394e576847b195a28ec5864e518ab62cac6414e4f966217ba50ecda11c3e39146138a1c9c9b1b6c0cb8e209c97266c4cb89f89c931d3c4f04e47917e22f44a2893f036e0a1c6444e45974a2e7c4f94e439a1622f445f8e3e9c8330cc5fc4e3f894e15740e64e058d46381271ec445061e1cc46bd4e3b9c0237dc5e18d6117362f245e884cb035e323461389f3138e27245f44e15914a22e445b8945127e31242ae8e149c73143471bca33115a32b271ac75510260732719c9c9138e38c65b88e299c522c2a6c3c9fb1c5a2c4a717ce2f12e2361c4f94e2f93f62c4c5e48b751c5b2e8c45a8dbc9c572f1c6018e2992422c1a713c85f1a1e331c712c8b51a15303e4758c0e9c4722b440a8cac9c432c1c5814c1f96be2e6c5e1882d1c0226ac4d488f9172e065c60f8bc1187d387e4d589a91c1938762ae84a71911386e7008df71ac238664b58bc317362f245e88b5d899627cc5ae81ae9aef38046fb89fb118235dc4a08d811ac2342c2fa8c8b1c2223dc70388a30bbe286a703cc490d46225450d4ce599ca381c5e48c8b1c2f2dd46894ce592ca27ec5898ba317922dd2703c8f713f62f245ba8d13198e298c703858d0bda33945cb819717c1381e45f88bd128a24fc7038b21114e31243518e15912a3222709c8bf117a251449f855d094e3222708c945167a24fc6aecb4b1106221c4448d5c981b287c2658c0d1809236e6898bc916e9303646389fb128a2cf45cd8bc917862dd42fa882d1a26283c6458cc7117a310c5a58b2111ee229c60688db1891383e4838bc1187d38364838e0b97822da26cec9ab1b3928766468a1d179138265158337143e30645868d999b3227ca703c8bf117a251449f8e03114638162ef8c889c0723bc07c8c489b4338044d589a91b412d7e70089ab1a0e2d7a700ca1f185228c46138d9898e326744cb8ac318e137fe4a2893f18aa28d40848c889bfb353443a8c789bf730246fcc0a5039937de64789ab17c937d61078d1c93d3270403289e89be728945ba8d5e9be325bc4b68cb89bdf269c5b44ded9aee217c46188c111762844685896f12da259450c8d0f16a137ae5ec8a0309ad37a65d284d69bcf23d447c89db172937964228059187a338a6f1cb9b13862c2a6f0c54918f1377e21b8d2a9bbb25a44b38a7c9423331c5088a0a9bb71e5468e4dd9934e2f026ebc8bb11822e8c50349db97a62f224eac9d513b632124eec9dd13ae32126eac97119bd374e52282ef044e029a6e8c9c71929373e6888bf1198a25943f18a069b9b1b6c0cb8ba89b9729fc334895b13fa28a46a04dc99746281a6e3cd1117e225945034dc38af6052c3bb8aaf1312370c15c8a09151a0bc46e2cbed13fd370e4c484f1155e1ddc6918bb913f9363e6898d8e9b7f36fc5044dc196f22e726dfc88b05e136f66898b489b77244c4724db99a162d226d9cd131b6536de4c48ab116a936d65f88d11116a281a6d9ca0b1b5233126d8c98d15622cfa6d7cc8b10be342c45a8d0c9b5b220c4438dab908a346a6d4c8b5174528c66148a31184e2db66468b6c9b4f1d1c6a54da594f6352a6d1c08918f92fa62208be89b43241c6cfcd0716dd36765e08d049b372d0c5b54d99991a3622668c013145217346688d9794fe25946cac9fd1a7636126c9c047164135866b0892b16f1364668988c11176363e6628a0b12ca2e8a6c6c90511fe244c2154d8b91822fc445d89651a22281a6c4c1af177e132c6c3cb771acd361653f8c5c9af335e45854d839176281c6bb88c11a162d244fd8b891746132c5bb4d819aee23046858cc5198e2e8c4fd8d7596ea2e246ba4d7f92ba257c4fe4d7d925224946bdcc03178e35e64e28b0692832f4c5e48b75118222ec5898d659aca2e8a58acb15128215a42bf812c928324f44a089f49aef30cc5fc4d7589962f226b9c3d5083a31e451689fc9ae329fc4c8895b141230442ea84d31a9935be5548d229adb25946858cc714fe27f462e8d3b900a34ea6b5caa91312083c1008d699a462c5c5844d67918222ec5074d659a2625945a44d63918a230c61e8afd839a) (ReplayFast.packedGroup 6 0x2e6c5e1882d1c3e2dc44cd89971d422f4470f8d9d1c8e3acc75889df16ea3adc46388b9116e2e7c515833717362f0c720885f1336265c74f89db1d32087c4fc8e53114a22a470881cd0b462e04145810919913a8658583b9138627e410f86391d322e644ed8abb1cba2e02755cc8d035e132c70b8e11057e3a9a74fcbd11736387c6e68b7093bf231c5cd8bc30bea2e7c51583371332266c4cb8d131b0e322c7088ea7114a022c7298bcd1ca327e408084e91ca13ace75b8bd11c8e36745cf8a2b066e387c5cd8b71178627ec4cd89971cda3acc6e689d91326277c5c08aad0bca0a2c61b8b0d0016323467981af166e132c5858bc91c723a365ba8d9893bf387c5e88b9b17522dc275bce47118e36745e88b9f1d6e256414b89df1b3a3adc14b895917a2391c4638b9b1c3e2dc47468d9d1d6e0a5c5e88e47118e387c5cd8b711786287c4fd8e9f191a06bc2658bc916ea344c6c38dcd180a264c5828b0b124238e45838cc707e63aaa746ce4f131a0ee47548b0b12422c1c50a8d8716ea3a344ed49df96423a7c64681af09962f245ba8d87131a152450a8b0518fa305c6514a15931a15241f98c7d18ca2c8c2064eb797a2391c5cd8bc30bea3adc5e88e47118e36745cd8bc30bea2e7c51583371c3e2dc450f8a1513be28545e88e47118e22d46ce8b9f14560cdc70f8b9b16e22f0c7208eb11c9e394c1dc88a5161638444908c8b160e344c68583f31b9a2dd46328ea113b5277e64681af0996385c5e48e111d4e2dd44528ae30116361c7278aed08f632b451d89df1b9a04046028ea118c93ade5908e9f1d6b32340d784cb1c2e25de70888fb0292385274fcbd117362f0c7238e6d115a231c6ce8b9f14560cdc4a2899d1286265c74f8e53161a1df45be83e501de2c7c4bb85ef18ce0fcc4e58a9f95862e62750cea10819393e4cd89971c9e27e2758cbd111e236745cf8a2b066e2e6c5e1870d135626a457186cd179a179c7498bc116d128565e888f11c8e36745cf8a2b066e2e6c5e1870d0bea26ac4d48a151c2e132c0d78c8d1d3e2b8c3668bcd0bce3a4c7054eb397a22e6c5e18e471cda17d45cf8a2b066e3acc5758e47117222dc6ce8bd117362f0c0eb85f51c3e390442f8945127e17940dd8b811d6233245198a6b1812089454f4eb3961a32340d784cb1c2e3ac6708820b1d4d34b645c88b713f6322c6638e051c213aae7558bfe9d3f2e6c5e18e6d115a2e7c5158337133a265c7298e9d161931de13181f51c5134f674b8cc699eb2b0c6a349d995d6391c45c88b71b3a2f445cf8a2b066e2e6c5e181d71c3e287c4fd89db180a2dd40d78d13191a2c342f281bb1702331c5358a331bf53a7662f8b47968e2df2757ceaf07ca10346368c6515860fcc6524eaf96462b1c63d4ea193163a6250ace1102923a9a54fc0a515cd39b64568e6c9d4f38444778ead9c2a3842723cd9d1c3e2f445cd89fb1c8e3ab47238d9d1d4e391c6ce8a9f17a2387c5cd8a1517020a5c4cd8997131a3a8410f8b3713c22f4470f85a314052a7e723895712ca36745e88b9b1c3e26ac4cd8997127e2a7c14b86691d5e3a744ed8993163a3a54642821f000e0f3c59b86a113c22c2c4c089dd13aa2764694800b0b8a21bc60b8cf519ee35346758c4514262a4c54e8a8d14fe34f463b8bad0b46184c5c08e9f1a593abe6ce8669052e2f4470f895717362dc44cd899718be12ec67986a11306390c6e689da9d4f26344ab899b132e0a5c620821f16462b1c5094ead9b7a2dd47568e8f1d4e276a756c29712b22f444fd8dbd16ea2e7c4a289431336265c4c68ea713b63a6410f8b37194a10dc694800b0b8a305c65d854918f93aae5a08c649d4f2f445cd8e1f1b9a2dc2754cea90a92050c7538c7c9d532f445cf89451286325464c8c17164e31f41e48d289d4f2c646944ea58cd23104751ce95043d3a864ab8b23158e284a74fc3a118b13a765e88b9b1c3e37345b84e8d97a22e6c70f8dcd16e12f2e3e28bea953f391c4fd8b751a262a7c6638965162639cc5d14a9f97a2255c6ce8b9b1c3e266c4cb8a7f052e19a45968c6f0516087c5c08b370b462c2a6e9cdd3153d390e58e8c5e9cbf2a0c0678b2c9d071a447054e479c82217c7238e83044a397a741cd0d044a3842723cd9d1c8e390442f89fb1d0636f45a48d0d1a1e384457d8bd11c3e2e6c5b88e431c3e2f446198b9b158e2dc472089ab13520a1472d850b1a162dec55789891b9a276c5f9800b10de2f545db8cfb1452103468f8c390516278c4bd8c669c87390c5e5828b17522e025e5ce1f17a230cc5cd8b710a162dec55789891b9a276c5f98bcb05ca2f547468dd49c8739047214e8f9d1e2dc274dc3b919493a665e88b9f128a250c5ea8977028634a274bc28b17013a565ea8c6f152630da749c91101e20f0a748c98b186d3a3e1ac84311c51397e72089651c22322c72f8d0a975313e42d18ba89d1b10341f98c649d1303c47054e5d91f23972741c96517a2387c6ce8e47173630cc5b88e4110be27ec57d8e831d1237344ed895b0cd23a2c6648cc71c26342a744cafb17a2387c5cd8b711c82217c7088cc91b9a3a244ed4e8b94fe35342e28bff131e142c5bd4e899556259453f8c3313162ffc4378ceb14523a145638d849d0f33cc69f4e85955639047088c8b1a1622fc45e885f128a24fc56389fd1a76)))) (q (q (ReplayFast.packedGroup 6 0x24144928929165a30cc32a811d11f238044d589a9158e2ce44c88b7b14c23a3259cc95912e2391c4cc899b132e2ce45098b030b9a2c1c59583f316022f8c3fb8c82965b30b450d4ec196be2e6c6e68b709d1b285c1f38d9e9bf7391c2fa8e2f11f2229c74b8d7191863862738c9711ce1359e7008df716f23afc4b881d70bea391c7178e9f13f62dd46b38d131b7a3ac445b88b9115a39b47048c0d1ae22bac0dd8cc71466298c6fd4d71852e25c44ce899b132e2df4603874517760fcc6798b37194d3afe7238e2f1d3e158c19b8b831b06361c5ba8e19832e1b6c73e49838c8628ec6184e719ace395a4eac29712b2391c4fd899b132e2dd46b38dbd131a15244568c0d167631f42e6887516462dcc6ea8b31081a015c35089d5130201e2757c971133a265c54081bb1d5d35de5bf83e494a3230c72b4e979892227c71f4b5d9c82217c6868e1711762d72727c9fb1a2636f46458ea69cd3384447b8eac981b267c4f98c189d3f391c7178e01135626a474f8c0d120e368450e8bc1173616d45e186771cd230fa606ce471c5e19dc7008df716f2391c7178e9f181a279c5718e011bee2de4723896b12b62c8447689651c8227ec4cd8997105a091c727895b16e237345af8afb1d2d393e5cd8b5f0cd2310410f8c6f150629fc7048eb916ea398c6858cc714c62e5c57d81971c9e39f4575890311fe121c5284c0d9c0237dc5bc8e471c5e279c7238e2f1d3e256c59088ed0e1a30345cd8b5f0cd239bc10f8b2318de29fc6bb898d052e2b1c5094e4984ae179c04d8ba693cf11040cb86db13cd39be4b58b211c0226ac4cd8997135231043668be30bce3a4c6cf4e699c8e20b459088c71cca25944fd8b1316ea2e8c75c8e691cdd30364168e011bee2de44b288c71c8e28845b88c0d1c662dd475c8dcd1cd22d7a74bc6691d2d30367238e651c2227ec5898a211c662dd472d8ba29d3f2bec74f4e5d97362f0c5b88b81105a397274fce471c5e19dc74f8da117362f0c12389ab1782241c72388c71cca25ac70089a9187e303439d814917c638440c8886b1c9228fc5418baf1c11303674f890713562f0470089a9187e36845cd8bc3105a16d450e8b751c8e38bc60689831ce130367238e9f1b4225ac49589f3184e32340d788c71cca38446b68c0c9d3f391c71786771c8e38bc74f8e011bee2de44fd8e191c8e27ec75f8e4718762dac4c18b5f183e39147338a5914c2309c5638b95191a35c275fcebf1d1938666b08e1916ea344c7608bc317362d7c14b86690882256c59680db18053b066638a631d823aec08a4e9f9c8e231c7328e1102923a7c5cd8b5f1ada35da761ce471d1a27ea760c44111f22e5c0cb89e69d1b2d7c60f8e6714c63a3275fc82d11f238046fb8b7912ca391c72089fb1ce22dd47318d0b198e298c5cb81971cfa0e8c61681091ac53af63e28a509ce323e44b289fb1626344c5d18cc71ce2298c5cb819701b635ea724c2970cd2256c4cd89971a9a34fc2f78cf3190a2cdc7244d719ae206bc265820f16b1260e53f895b1336265c33482971a9a34fc43a8cf30d42260c5638a129d77065c36d8be09aef391c4638e651c2225944b58e2f0ac60cdc5c18d769adb2b1c334895b1c8e231c7328c331c8227ec49f8acf14fe3534316813f0baa384c2858a0f16f62abc4c48a09041e35b26c2ce01135626a40e98be30bce3a4c6cf4e69931a23e44b288c71c8e27ec5898c3b16d639a45d18c271cc61cd46468d31032e036c36d81af14aa29645308d7b09962d645ca828b041e1afc6c28e5597722822672ce63174535de6bb89f31caa339275cc9fb1626344c5d18c43198d35e65b882c9090635e2738c669052e255c4fd8b2d1ce2331a596ca7f05162cb274bc96513f62c4c5108e471c662dd45d18d13178620b462188ed0e6a331c6988a7f14ca3a5c5964e9f92ca27ec5898a211c8e38cc5ba8ba3118e399472d8e109d432a4c6a649df84022c22714cb710a72136c714497793f6322c4bb8b489d67256459084d31a9a29fc3f38cc69c8f2f4470f8e47173639e45b84eb193f6344c6de8c8b12ed3aa62978c709d5725644c68bd1173e26644cd8089166631f44e185cd164632945958cf58df62b824ecca291b09394e55d8d509a7b31d41724b999732350a71ccb271a853ad61a689e0943f095c6294eb79a16322a723cafb1c8d31de63b8b709c8f391c4638d9d17a22e7c515833717362f0c70f89fb1d6e287c5908e6d1d6a38e45e88b9b1c3e17945c085a316162b0c5fe4e39961a32340d784cb17922dd46898d87131a2c145858e390b4634f275aca1f16422f447238b9b178617d475a8bd117362f0c7238a1f164239b44568eb7118e36744168b9f14560cdc70f8b711ca62c342f28b811cba27644c58e990b462c2c4e18cf4943f2f4472388c71b3a2e6c70f8b71143e3aac4ac8297131a3aa47588eab1c8e231c6ce829712b226347548bd11736387c5b88eb316ea37344ed4eb39d56391c4638d9d052e3acc4ac898d17a23adc45c88b7173e28ac19b8b9b1786387c4fd899b132e344c6c38549160a31f45858875166227e472988a90b4607345c0828b0212331a758cc8d035e37346024eab97a2391c5cd8bc30bea3aac7598bd11c8e36745cd8e1f16e23ac44ef8b751d42262c6e689da9d432f446ce8e471d663ac44ef8b75118e) (q (ReplayFast.packedGroup 6 0x384c708489f9a16380c5a44e5b9c762dd472d8ba29d4f2c847538e011bee2de444f8b211c8e27ec58985f51cb62e8c5ba8a5111dd227e71d8c489d4f3a9c4528b491cb6342a624c9fb16262dd472d8ba29adb35342ea48ef91de35b444e8e3e97c311141878be09a07340c1344e03917222dc71f8e1096db158c19b8b6c914f17d44538e471c062dd452888fb1892227c71f4e0393f62c4c5d188bf117a38fa753ce471c4a384472089fb1b0e2dd471d85f51d4e380c6dc4a5192d62942737ce471cde25c44b28b5d1c220afc6964e6f9cde34b2752cec31cfe3a92696ce011bee2de47618e4713f6266c4cb8d2d12e225945ae8e111c322c844c581431c9e17d42c685ed10862f0c71d8ce717362dd45af8dbd114a30c466789f91d46087a727cd2d1c322c84723897112ca2d747088e4f16ea22547038e3e999f23bc3668be30bce3a4c6674e199a5a38046fb8b791d86386469685f51c8e25c44b28b5d1c22229c47d8eb116ea225474b4e1997862e6c5af8eb71c313a8e5ea8d291d6f0d64507c43117d134b672389fb162638947088d2d141e2c847008df716f227ec5898eb71c8e38947088ec31c8227ec2fa8ea31d4e39fc5a48e131a153ade71d8b751d6e2e8a696cb5f1cce2dd472d8ba2941f391c7128e1113f62c4c5078e011bee2de44fd8b131a5a391c7128e111d8639042fa8ea31cfe25dc72d8d0a9a5b38ec5ba8eb71745283e5af8e6716ea283c5d14cf59332266c2748cf4930722ec72c4e199c8e25c44b28b5d1c2227ec71d8b751b7a2294689899d132e38644218c31130638246968b7d01de2c7c2f78c5f18ce1df41f98a9f17d138664b28e3b16ea3ac2696c1bb1a59381e4628e589adb312444f8e3e9d4b3b0c4c5895b1336265c7524e6f9c8e38944318e10941f22fc45e8e3e9d47391c7128e111c8227ec2fa8ea30e1a17d47238e251c2239044fd896b118e256c3348eb71a16283c5ba8e6711f639bc4538d6d198e381c72b4ea391f63ab45a48e5b1a1539be7618e471cde262c7514eb79c8e389472d8e109c4b39046458e251cc929265248a4711c93a9e72088b51d6e3a9a761ce471c0226ac4d48e2f1d86241c5e08e191c8e3b0473489591d3e3b0c50e8b751b0e15244c68da117362f0c12389fb1b7a16d47228b9f124e248c48f891d123238bc536899b132e0a5c59d8c7d160621d45838b3113f22bb423d8c191c1223844688a5318a229945758ebf1af5386633b8c3e9cd33b0c6d08b9b178617d474f8a1d16ea27ec6de8e47173e2d744d58bc1120e38bc70089a91c2239a470c8e471c5e27ec74f8ec3143a2dd46de8da117362f0c2fa8b9f16ba39a45718e11114a39146c38ec11336265c60c8afb13f22cc42f7808b1c2a321270cc6cf187d3b0e7618e470cee38ba75fc26314293b0e7618ebf1c8e3a7c70c897116ba218c7084c319c8e2bb423d8c31159b28ec7044ec395f6391c76188bb1c3239645ba8d131d3e25c45ae88b9116e38046fb8b791c5e27ec4c6854912b22b347238e191c5e2dc46ff8e47131a38bc5828197161537fe6e68b5e959b2e6c5af89e701b6065c36d8297160a075c6bd814518fa0fcc02b8a150b9a31d4575828b159a331c5318dfe9d7f391c74f8e1912e22d747618e011bee2de47178e690bea279a70cce471c5e3b0c7008df716f23a7c6c38b7511763862761ce011bee2de44fd8e9f1b7a2dd47238e671d862d7c33b8e2e9d8727ec74f8dbd16ea38ec0eb8e4110be34344cd89971d863afc72389fb1d3e36f47618b75112a39644628e3e9d7f38444c6854912b20a5c59d8c7d1d7e37542e64ba78d2a179c5d34ec39d862dd2760ce471c5e38044d589a91d82241c5e08d8d1d8236845cd8bc30bea3a7c50e8b7513f636f47238b9f16ba38bc60f8e471d8236847228c27191a06bc2658b9f17362f0c4fd8e9f143a2dd46de8e6d1c1222e445b89271246361c689891f123238bc4ea8e3715da234c5cd8bc315f63abc57d8b9b178616d44ce899703a6036c5008bc7160617945838b7d07e62c7c2f78c669d5f15244c681d716ea344c53689fb133a265c7578cc714c6294c52081cd18122bac74e4e3791da22b44168c3b16d627ec4ce89971c6e32b46638a3f149606ec6ad8d3116b22b5c61586bb027e1e1c58f8b7d0e4637542a48d70983f39a41058e109b1b19dc61f4d7187e631d2760cec11c8e19dc717489591863962760c61f1d813b0e74f8e471c5e158c19b8b831b06386270ac10117c53b067008df716f2391c71789e71c0237dc5bc8e9f1c8e38bc4cd899703ae3b047338b5f1c2a25c45ae8ec3074617d447c8e47114e312444f88951ae207344498d8d1c313b0e708829712b226342a48c7d167621d45918cc3081a0fcc75f88bb115a303457d8c849c2b391c7178e9f0ac60cdc5c18d831c313b0676085f51c8e38bc47c8e9f13f630ec5ba8d131b7a361c7588549191639b470a897113aa25647048b5f1d86307c5408e5d14c2043c5178b949d7f0fcc2a4898d18fa173402b8c75159a391c74f897116ba38bc720885f13f62f2426581af191a309c4f988c3118a3afc57d80db142a0a2c6be4ebf9a1e298c57d8a1515d637fa760ce471c5e3b047238e011bee2de475f8d671cce3a7c4b88b5d1c5e37ec7088e4712e223e43868d851ce20e8c5e484cb035e323461389f31202) (ReplayFast.packedGroup 6 0x305c5638c7a9cb3179c4788e01135626a45af8b9b17861c347498bc1187d386e67a89651cde38046fb8b791c8e390442f89fb1c36399c44a8e07052e2d7c72c8df91a1e22ec73d4e599cde33d4761899312b215245f9800b182e2b1c63c4e1b93f62dd46898e1b198e33d44fd896516ea36f445b88b91bf1386e67a8ec31cde264c4ac854917e6002c60b8ac718f127b635f8d1e9c672f546a34e5b922a369267ace6f1c0237dc5bc8e4719ea396c7198d8716ea399c71d870d13d938ce72d8e6f19ea39044fd8b131c662e6c70d8e471cc622fc45e8cf51cde396c72c8e7d1c8e398c7258d03143d386e6858ba316ea386c386811d1c8e395c5288c3312b22c84761899313f6367c570800b1d0e2c746078cc69c6739bc7238e5b1cb227ec5898bc3144238cc3e88b751746380e45f88bd16ea344c4fd8a1f1bf2331a50fc96b12b23b0c4c98e4714fe3a1c00585c5182e353463e8aed0fbe02247048b6d09020f6c50f4e5b9cb2391c7008df716f2158c19b8b831cb6391c72089fb1626380c5ae8e031c8e22f445f8e631cf92d766858ba3198e2dd45288e571bf1396e6c18d871cf62dd2701ce031c8e39bc67a8e011642165c5b685e711e22b8c4fd8b13135626a472d8a7f19ea391c737859716da38046fb8ae31cb225645bc8b5d08822ff42e28d4d069a0c3c5814e5b97462dd470d870d1d26341c5b74b5d964222fc2f388f10caa1c347248e9317ce34042024e039cb22e6c73c8b709cb339bc7238cf5164238046fb8b791cd639647238e6f19ea2c8473589fb16263a945af8b9b1cce2dd45d188bf117a2dd46898bc30e1a39bc4fd8e4b1bf2331a72ccd8716ea399c71d870d13db30cc6c38ec31c8227ec4a289431b3e2b846e889ed15522aac5bd87ad1c4d27b6005895916423b0c4c9899b132e300458483c9194631f44cf89ec95c32c844788e4712b23b0c4c9899b132e305c6798bb318fa1d4c5708e589c972c844788e4712b23b0c4c9899b132e3a1c0058c1719e62edc5d98c7d0ea62b847258e59811223a45b68acd8d120f0a735ce01135626a457182970b2e2d7c5b68b9b0bce2f0c478870d1d262f0461f4cf58c3e33d272bc96b118a395a67ace011bee2de44fd8b1319ea38ec5ba8d87174639ac5668e011bee2de467a8e3b16ea27ec5898ba31a2639647008df716f233d471d8b751b0e29fc737895717fa17142698d4c9cb3331c45f88bd1bf12b364fd8e011bee2de471d8b751a262b3466388bf117a37e2712cb0918022c6a58ecec313262aa458e8c36959b38046fb8e6f12ae2de42208bfd001633cc5cc830f1605367e70089ab135203c46cf4e759556255c4c983c90402334463c4bfd9d8639bc4c98afb17fd39ae7008df716f233d471d8b751b0e2f0c5cd8b5f1cd60a5c7374e6b9cd63b0c5cd8b5f1cfe39bc4ab899317fe002c60b8ac7142539ae7008df716f238ec5ba89fb16262e8c45f88bd1cfb27ec5ba8d131bf2331a67ace471c0237dc5bc8cf51cfa158c19b8b831b06361c73d8b749d672c3464649dd94de239254aca951ce617146638a7f1a992a5676189fb1626344c5d18e73198e2bec5ff4e7d9cde255c67a8ec31326391c7208e7d1cc6342c54a8e011bee391c73787d116f227ec5d689dd0b8a3acc7358e7a952b2a540058c17158e284a54ac9571d86264c57d8a949cfb39bc4ab8ec3132627ec5898b75174639f45fe800b182e2b1c5094b999336265c1a689c30d412a567618c371a522a4c54a843713c20d344e18b989d0f3b0c7438bfe93bb391c4b58ec313f627744c98afb17fd277666387e71cd627cc6138c8d035e132c5e449df9542277a5fecb751a26255c761899313f630ec5fe8b9513ba3a1c73a8cc693bb3b0c4fd8bff1cea331a743cec31336265c53f8aab180227844e789d11d0e1a825fecec3132626544fd8aa9186e2c246008b1b0d7e2ff258ec9571d86264c5438aa9161230041e489e118fa273c5944e7d96ea344c73789571d86264c4fd84d31ce6331c53f8d4d0b8a2bec5ff4bfd9ce6331a6fcc1091bf133d67238cf51b0e2dd47338b5f1d8639bc4c98959052e2ff40058c17158e284a5fece471b0e158c19b8b831b062bec5ba8e471d8639bc4c98e011bee2de46948c37086e2a545568bfd1c5613e42d18e7c95c326644cd8af50bce2db40448ae099eb39bc7238cf516ea399c5af8ec31cfe255c46389931336265c14b86691d2a2c7410f8b3713c22774694800b182e2b1c5094cf593f62c4c6898ba31cde27ec67a800b0b8a305c56689571d86264c53f8d4d09a62b1c5094acd9ce6331a67ace471cc627ec61d8cf51d8639bc4c98afb17fd33d66638cf51d8639bc4c9899515522c2461b8c01158e2c6a67ace751729390e3348e429c973b0c4c98c3b1d4e0ddc5ca4ea78d7e305423f8c789cdf39bc7538e471cca1b3c7084e05914a25c47238ae30f261fec5b68e0500160b946798bb31c9633d45768dd5159a32b2702c8b9116e3b0c7238e6513f62fcc7028cc69ccb322c7328e251a2622ec72c8b74959b14bc5664ea79c8e3a9c70188951c0e391c4b8896516ba38fc7084e039c8e3a9c4b8896516ba27ec5ba8e031b793a9e7008df716f2391c72089fb1c4a38447538e471c4a38447008df716f227ec5898e5b1c8e389472089fb113e391c71288a71c21227e44f8e471c4a))) (q (q (ReplayFast.packedGroup 6 0x2dd44b7896d1b5a27d46c588bb119202941c48d8f1c8e2e526ffcdff181a39145df895916862dac688896f12da36b44fa8389141a391c0528cc49ad3050c6b44dff8aba308a470cb4d1a21303660688ef184e32344468b53143223846d64ccb91da332a606c563066e2e0c5c484cb1102303444f8dff1b02157458a89591ce62c445e48e4707122e524eac48117ad39ce440889f1bfe27cc6c58bc91ce60e245ca4d81981a158c19b8b831712132c6c0896b17922dd40528db29b03158c19b8b8313e602946c04e73955e26443038563066e2e0c4f98d8312ae2d9a736c8570f423302606cc27191a3af45df888d16a639146d689f51b3602946068e6d12ae391c1c48e729cdb309c6468e451102157458a4c1f9b5a28626b4c98d03d213c45548d689b1b2a746a34dff8ac60cdc5c18bfd1b0627cc4b989751c2b36b44fa4ebf953a353260dc09b04ae306a532c68318f5314e1da879b18a530664c48d2299cf17546738c1891a30efc69848e1977e394260ccb35194d39165df8e509d3f29fc4c98ec11cd13ade5528eb69cd32aac6004ec192b6002c2e28c171a9a2a7e2698a129297252c4fe4b4f969e25344fe4eb78af627f274bc99115523002758c5b517353a8e5548b54981f296c6074ccf8772394a607c7a918492f960f6825d1b91323e1df83511b912eae49189271756323c4838be5173a303a6dcc0d300ea36e2618cd0b0fc62d22673c9c31979356e2ec8d5a9c9f258c6344e1992b619a44ec4d2d89e2348a4ecca7f13b23502477c563066e2e0c70989f312e625d450c8dad113e2e242654dad9b5a22245a84e139abe2dd45e48b890995227e589889f117622d45e489f316ea25c45d14d9f931a367a44fc89f13e623045e488a796ea359244fc96b16ee36f25aecbfd1bae25bc4b68b5c97fb25a44b38b5d9b5a27d2607c9a716dd35966b28b12974f022c5d34d3d9a7a2fda58ec1e912b226345b34ae197862e6a750c6691426302c75088749b3f07a45548b669a07256c54187df1a99392e7258c78943f256414b8a129c97305c555800b161139f6581801d180532261fe8389191130365df8c0d198939be45c88b71c3933d65b984d89d7b22d45df8ebc97cf15ec5f34a4592b629fc4c58aab09e225dc2ea8b35176e3534437834d1802328a6a7ca451a9d366e6cd8c3e9ca32c4c606cd9b1a2138164c48ead8eee13c450449778eee282275ecb4d17e139ce5a18a0c9d0f21146444d33950206ec62e4e038a5e351a665ca591ab52f9e16089fe97df1ddc5f74e558eee262420e84f11caa278a633cc65050a319a724cbc3048e2ebc5eb8a7517013a2e48c891f14a53a6e0a98b06942b15244ac898d052e31f4591840d142a3a6c62f4c3f9a22281a740c5d91a61391e303898d155e2d9a6d6cdad16a139063038c2f145a31e2611cbbf18462c545898b4316d6344258acdad1629383e5a68d8a9aef2a046bb4e019c0226ac4d48e0e9d0b3a1470d8e411c8e22f445f8df89c8f342c64585b71c212a562998e109d0b39044fd8b131d0a39947088a951a162e8c7238b749d0b2f4470f8b9b16e23a147408bd117362e7c70f8c331c3639044fd8b13128a250c61f8a951d0130fe6858ba3198e2dd461f8bd11c3e2dd45cd8c3316e2256c3348afb1b9a3a2c4ed4c3f9692326445b88b906a22c9c4ed8e8f17fe263c5bd81b70aba0732742ce791b393a065e88e1f17362dc4720885f1c2233247408bd11c3e38446458d1316ea390442f8d0b116a343453f895b0cd2353409f862d18662e6c5b88e851b9a276a740ce791b3939fe73f898b17aa3a0474a4e4793f6391c5a488b7117238fa723ce5714a238fa742caab158e3a1462e4ec39136137a624c6911d4b24546a54a95917e2a526bbc99d132e06ec62e8d7716f92a5645e8e3e9c3727ec70d8a1d16ea2a544b28dbd1a263a946248959152a1524761899317e6002c60b8ac718f13a9666388b9116e37e2656c28919592a566248e1b1b422e6c5e187d1143a2dd44d58bc1120e38044fd8b131352361c5d18a951d4a391c54a8b211c3628745ba89fb16262e8c45f88bd1b0e231c6248da117362f0c3e882470caa26ac5e08923120e247448c8e0113522b8c14b8597187e2db412b85e7013639246268be70eda332c0e685bb1c061f9c51a8c5319a234ca701ca951c3628745ba89fb16262e8c45f8b211b422b8c5cd8bc30caa26ac5e089071c0226a46248e47052e30fc2cb8b6d117a095c04d85e7189a1db40e68d871a263b0c61d893f198e39d41c48b949d4b3a947018c3e99a30ba45ed4e759556255c4c986bf1cea35ac5848cd100162edc7534a9593f6386c50e8b751a26361c54a8e87198e2c4c7398ba29d0f31244ab8ec31326386c6d08b9b1786091c5cf89ab1782241c48e8e471c0226a453f8e870b8a353457686690fbe30fc75e8e08952b312470d8a1d16ea361c4ab89fb16262e8c76189931a26134c54a4c499c3636845cd8bc30bea28745ba8d1313562f04483892b1c8e399470089fb1332266c4cb89a91c2223ec62489651b7a25dc4528ead15c638140458c3f16da30347284c499c3628746244ebd89023af270dce1b19ea25947238e4110be27ec73788951c0e260c6fc8d0e9cdf27ec70d8b751a26331c67a89651b7a22dc45c8df89c37386c67a8ec31cde264c2a48bf30016) (ReplayFast.packedGroup 6 0x28525ecced1176a2f6426b88e917362f0c6ec89e502d6378c53b80f11a9538267688e089c4f2fe47134b8d9da2158c5c68de91a0937de76889e49ac335846fb4cc994623322573ca3115cd32567688c9499b73b4466d4d0b97f2342a5bdcc3316f5325e7688c9693973b444e54ca39da2328a653ced1194d32967688ca499bf3b4466f4cc39da2330a64cced1193134365188d0c99773b4465d49c79da22ed2687ca311a1d2de65bc8df693e73b444f94a2b9da228aa73dc9fb116e22f46b248cb93f622e445f8d6492d707b412e8d649b3327246cc49719246249c6bd49c99c3627ec03a80d31ac92e7e70d89fb0fc61c9c6b24ce5916222cc52948a793f6386c097807501a6276c4534e71986627ec5898c3b172a2dec7388ce51b0d30c65fc8e1b186227ea72dc8711cb53b466fb8c291da226ac5cf89c9144e25c44b58d8716ea36845bc8bd1119639ea4e4cdf712e23b445cf8da116f22f4474289c9138e26844cf8ebb1bee3b445cf8da11c9a2de275dce2f13260a5c57d8ebb190a2d0471549738886326a4f4cac513d13b466fb8bf91da225cc6c48b15173e37fc7468b7909ae27244e3897112d639dc68289751c562bec6d2828b014a389a6d2cdf71392271c5cf8dff1d1a2de476889731b1225d47158da515622e7c6ff8ec713122f7c5d589f71a0e24442e48d4b0f42376c52b8dfb976e37ea4bacb9f1756268c4fb497392e625d459c8cf10aba211259ccdf710de2e7c6ff8e8d15f62ce45ba8da516f239344ed898f1b953aee4e489c71d752ce64ba8b39110e25cc5a8855d14312d065a08d849b4b30cc4ba8da516f62ce4443897316a22864768855d1629369676883890a163622475c8eb181d36266c4897512e62114765cd5d1431302e3058cac9da33b444ba8c0b16ea2ce4443897316a23b2c50c4ed19bfe2e7c26b8ed11a0a25d46058b751672221c4b98b5113ea07a44c88a1912e225ac4ac82970d0613c45a28013166a28240528db29da337dc4e389c9173e37fc7468e7716f13b1e07889f698172e7c6ff89f71792132c5c48c0b1d8e2e845d58b0194f6244438189a581e2352a605cdf7173e37fc7468b7909ae27244e382971cee3412763cdf7173e37fc7468ec716f22eac26b89c9138e25d44b98c0b134a37dc5cf8dff1d1a2de44e489c71ced269668285e51c56269410f8ce3108a268c4fb49a597562e7c26b89a5133e2c044fc89c116d205ac6d34ebb8b463aea4d1c5c91b4d302e6fb8b9f1bfe3a347638b791756135c4e489c715b601945b48da71c56179473b8d0496232abc68f4ec7973e37fc4fb8b9f1bfe3a3426b8ec7052e34146fb89c7139239dc5bc4ec7973e37fc5ef8d0712b23b1c588897512e6302c48889a3175625d44b98ba101e23b446d24c0b9712132c5e48b751672221c5a889f514320e245ca8ab10da607a46054ed1830a3b444228cf101453b464d2899f15b621c44fc4e4d9392271c7264ec79bee27244e38b9f1bfe3a345bc8e2b13462eac4ba89731d8e37dc4e489c7173e37fc7468b791c5627dc4228bab0b92369a763c9f51b5a2ce45ba8bc909962e245d089f70e06369a75dcb0309f22c1a4d1cdf7173e37fc7468b791756135c4e489c7134a268c4cf8ebb1d8e21147688e2b1b4e2b6c1818b7d0e8a33cc4fc82970e623412768cec7108a3b445588ab31d913b467688b1f13462afc4cf8c6915023b1c4228b1d1d913b465cf8dff157e2f7c683846715f63b32767cb9513222d524a3cc7d128e284a766cc351366315a765cb1107122e52764c389186625c44b58b7b014a36ca763cbf91bee30cc5cf8dff17be3aec6838e8d16f227244e389a3133e25d44b9897112d632e44fa8a7d0baa119c6d6874516722df456d8ec71c562afc6348a931502389c3d68b7b13221e8468e89bd15f13b1e6d38baa9d8b05ac7524ebb973e27dc6ff4a658c0e2992580c9a5133e25643504e8d920e27da59ccb1312e225ac7164bab985237dc4e489c717d22eac5bc4b2d936e13626d3c91114e6369a6c2caad0b0630da6fdc5d318ad377e4c58dde962b2e1c58a4d6796263abc5b58d109c2f385c7084a2f976a2e6c26b4e5d9d7a2efc6cd4d71911a2d4c4fa8dad177e39425f1c98f15522b8c6ce8b5f1cce2e7c5ba88891d0a361c4ab861f0d122f8c0448c7d166617340c48b271386300466f48899cca263c5548ae302862c240058c17057e38442a4895918f9346e4c78aa91a9a17146004b9d920e38045b28dfe96df30a45ef8dff13522dba6fbcc291bee37fc5ce8bde9b1325c45fc896b1b5d28c642f8bf998662fe2614cc29184e32345188e0f9b12383a443c887110621144448d1a98572e1c58a8c2b170e1a8c58a4c2b8bbe36aa74ec88d16a6307a71cce3917ed37064838dc094032a244e08cfc9aeb22e445f8d751ac93abe5a18b8918092d965b28d0511a7269c5e04e378e9e321254bca9713f939ce52d8b629b0323940d38c24913f256414b8c7c98631c9c6184ea192ae26447504d5b94b2356a516c98b1cd123be5a18a0c91c323846624c4792ae391a550c9df1542311a606ca291d6d37f64ab86071bf9367e4ab8d9e9bff37fc6068c8d11de309a606cc0d12da25bc6ff8a191b5a2efc7284c2f98fe28b46174dff981a158c19b8b831712132c6ff8c8d184e227c440855d162a25644b889f31792)) (q (ReplayFast.packedGroup 6 0x37345cd8bad1c0e2cec5e98e851ce226244cd89971552050c7478b091d321714437821f081a04f45148d2f1a7a0fcc4bd8ca513860ee44fc8d510e6e2a746314d2f9ce226245548e8502862c240058bb7027a10342e289ab13522b1c6978d6b1ade347c4c2847f1872325c1f98ccf194934be738898915523a140a18b0910de33ac0058bb70b8a265454389ab127e26a45638d6b1ade347c23f84f5187233f44e18cc307e634ba5e9c9db17a62dd470b8e7b119638fa566ce791b3934f673889891552050c584800b176e26ac4d48c67051630e468f8d1d033211fc69e4c979ce22aa4584886f19d624fc697cd3d18ce1b1c6974b3b9c0e39c44c489fb1736386c4a289431676361c64b8c9919762dd459a8b2710ea25647538e2717f230c46ce8b3393b63a3c6e54d999b3227ea59dce07175a3aac2a488f11ce226245cd8b7113f63944570870d14560cdc4cd899715f639e46e68ba91b3a2e0414b8b3b113e2ac459985cd031223a46ea8b271bbe30140d78c8d1d122f342f38acc9c0f2e6c5b88e071b9a38ba703ce6716ea39ec73288cb1c0e39c45548e6716ea344c4c489fb12b222247388e6716ea344c5d6898913f624fc73a8cc7139228c473589591ce226244cd8997182e33cc6d18c4116da2f8c72c4a3180162bec6e548899b0e15244448b2f0016305c5db8c7d113e3a9c2cb8cc716da272472c4e079c7e3842453ce8513ba2a545f98e2e9d0725944ab8e849caf38d44ed4e89935626a474448cb91962dd450e89fb1cae2f447418b9b1b9a2dc2741c8cb16ea276c45c89fb1d06259470d8d0d114e38444658b751cae2f4450e85b71a1e28ac19b8bc9099606bc6468e07179a28c45cd8b711332266c2748bf300162ecc64181011c15381e7038de91641382e73c8d9c9c0f232c5ba8a1d13f6395c5e888b91d06259468688a71c222e6c5b888bf1c3626ac4d488fb1c0e244c71a8e0b00a61eec2db8bc1160e20dc5b48a0307ee05ac53b8d549463232c5ba8a1d13f6395c5e88bc9099606bc6468b9b16e228ac19b8a3114560cdc4658b75143a27ec72b8bd11792132c0d78e7111723a0c4b28d0d114e38445bc8e3b044a343c5578ac7191a2e6c5b888bf1c36134c71a8e791b3a20dc6bb8ce9161a2c046574a31964237a45e686cd1cf23672453c9fb11962dd472b88a7052e381c6ce48a7914e28c44fd88cb16ea395c5e88b9b143a286c6f18b809463232c5ba89fb1cae2f2426581af191a28ac19b8b211d5628c2453ce7113223a0c4b288cb16ea28744fd8bc9099606bc6468c2716f238ec05e88b914560cdc4cc899b114e343c55786bf12b2284c2e68013165628a459a8c5d13c62c4454082a312f625e45798b0d1a12320c0a78bcd03be30cc6f48b2098671f140d184de914f2bec4658b7513f6395c73889911d06229c4ac8e7113223a0c0058c170a9231f2453cdcb114e28546ce4e839d0630cc74288b913f622fc6858b4912ae39c44c888cb16ea287472b8bd117362dc457d8e791b9a367472189da9d073a144658b7513f6395c14b8e071b3930ce74288cb16ea27ec72b8bc9099606bc6468a2b066e30cc4fd88cb16ea395c5e88a1d1736286c5c08e8316f238ec4d589a913ca2f045b44c3396423aac518cbcd1bd3179c4788e0a9bc7232c5ba8a1d16f238ec4fd8e571d0626ac4d489e517822da24f2ca731d89286e515833711962dd450e89fb1cae2f2426581af191a2de471d89ab1352381c6ce85e5161a2c045e08b689c0f232c5ba8a1d13f6395c5e88b9b1cf22dc2705c9fb11962dd472b8a1d16f238ec38689ab13521a247498e0a9d57165c7554e57917e22e472b8e07181d2cf674289651c36251459e893f143537662068c6518be0fcc1dc8ca4943701d43bd8a1a93973a144b28e1b128a2cf449f842703da286e6868d5c952b3a144b28e1b13f6344c6de8c8b152a331a4eece8512ca386c4fd8d131b7a322c1a88e109c6b387c5e88b9b1b9a2dc270ec28b18ce25ec4f14e719ce2251449f8e1d1ce23a144b28945167a24fc2858d5d1a1a22dc45c838907fa2b9a70ecb7b1a26232c73d8c8b1c3a3842516ce8512ca386c4fd8d131b7a322c5164a2f9d0a259470d89fb1a1e3324516c60b1c2139c67388e1f17a22e6c5b88a2d052e39e46ce4e71945e39c25cfc9fb1a262e7c6634a2d945a28bc7384c0f9a162d22516cbd11c3e28b45cd8dcd16e12286450889d11c931ee4a289430312284c63d89570a923262516cac7187627ec516898d181e2b1c71a8b7513ba39941c483fd143627cc6138c8d035e132c5e44c0f928a24fc5e98bc916ea344c4658e7b19163222516cb9516f6344c4658e7b13b6264c5138189182e28b46fc8cc6945b2c9c4c98aab145928be732838907fa286c51789f316ea309c64681af09962f224eec95917a2387c5cd8b7115c21c3408e88f5158e284c0c489dd164e277c5128c0f1642244c30f83c315f624e46948437160d38d64fd8d13119639ec71a8cc71556289c0c48c17164e28b65978bff145a361c4e5895714fe274469f4a27942631ec4ab85491b0d27764d589a906ee03c47058e7092d7386c4b589fa9d0726ac4d48e82945f232c73d81cc9c633b444838e31145d2ed67688bb5145e37ac4ee8bc29b733b445174bf997f236e2673ced119cd36be5fc8dae9853289c6144a159da2) (ReplayFast.packedGroup 6 0x39c44c88b0516062c1c1f98a1d16ea387c23d8e97180e38bc0dd8b9e9b3338243e28bae9c0338046cc896b0d7e38bc6ce8d8714fe350c74f8eb49d2f0fcc7388e9706b22c9c3b28c650072321246acc71052e386c4fd8b13143a2dd45d188d511ae361c7418e1f125627cc6138c8d035e132c6d08ae10ade246c7388c3b16d639ec6088ad1041e27c273dc9fb143a2dd473d8d13119637e466349f193e22d62507cc01141d2fe621883591ba931c66388bf916be39c44d5899b132e26a44c48e6517a21afc50f85cd10ea004c60b8b3114522cd467784bb166e2c4461c8d0916923872684cc711cca2fe45af8bd11ce2262435f8a1f0b9a34244a2894319b52d261318dd497a331c45e88d091692232c4fd8e2718e22f445fc8b5f1cca39c44c48d091692232c4fd8b050a92227c2e681891baa2c9c74b8e2f173e2dd44c18df91a1d389e6fc8e269ccb31c45e88e651c2234245a488cb1c7d2c2673889891552050c5844b4993f622dc45e8e7b1692342c44a8b7497f331c45e88bf9139638bc59e8a2f1d0a2fcc2e28b1f16f228b45ba8e3b135638f468389ef16de2c047044bf99a1231c45e888cb13f62fe46848c7117a228ac19b8b830cee38bc6ce8d871b062dd44f98c27191a06bc2658bc897f336645fc8b75130622546fc8d0e9b3b3674738493f92ca3a14738893f1b3225ac73a8e2e9a1331c45e889ab1a1230a44b28e851ce22e641a689e11a362f4446589c916ea29446fc4d1b9a361afc6e98e9f0cee38ba5cccc7117a226ac6848c2912ca27ec5cc8d4314fe36645ba8a511cc6342c66388cb1bf12e6633b8e2e9ba725947428bd11ce224fc5908e750cee38ba68dc96513f636646638b751cc6342a74ace951a8d350e7388aa912ca3a144c88e83156a2a1c4a28d431a82346c59389e11b962c244e682011ba534265638d0912ca3a1414b86691ce226447418c7117a22de44d5899b132e284c43a801303122cc46818d4d166a2c9c6208b991c122a4c68f89e115e630047178b9f16ea38ec72d8d0716dd34263348e7112ca3a144c88e8314fe3422638ce71131231c47608e0712ca3a0c3348a7f1a123a12703cec118e2381c5908b9b16e2399c5ba8d871b9a3a3c5f9886f17aa28a4633828b17522e026e6cb9b16e237347608c7117362dc4699828b17522e02699c9fb1d82394451583371a660f947548e3515c226ac4d48b0117822da271acb0d191a06bc71a8c049b9b37347174d099a9a1afc43a8a1e9a672b1c5918b5b16fe386c4fd8e6716ea36f446788cd1a26322c6c38e711d822abc6388e071642244c4c48b9b16e23944570870d048e28ac19b8d1f1a66278c50f8af3054627747088c0511f605240d783c3191a24e46138b0d160e3424501814f1795399e7338e571cce3b046388e7113122e6c4a289431d1e3a646e5840d027a002c2e2886f176e32ec5148ac71c39319e2068e71155e319c6ec83f312f60c643be8ca51b1a318a70ece71135626a45888e1d187136764c486bf17493b066388e71131227ec5cd894512863b046ce8b75186236745ba8bc9099606bc6468e251c0e2c845708a2b066e26ac4d48e89166636745ba8e2518de395a599cb0d1cb62f045b44c319932389c5938c31166536764fd8d13198e39ec4658df89c4b381c7608b211cce2dd46c38b9f1c5e2b1c7124ec19d822a545ba8e671d822a545ba896518e239c44c48b9b16e236745c08c7712422e6c6388d9d170231dc7388e791d822a545ba8bc9099606bc64689651c0e2c844c48b7115c2091c515833714060fcc4ce8b0d146e0e2c6e689db1d3210346338aeb1795248658389211616270c1dc8abb1a8e3a6472b499d933a265c23d85e5168e319a6cecb9b17522dc2760cb9b16e23b046388e071ce226245828549113e17346ea83f3182e06245938e9709762e6c585829712ca2c845b88ae1048e31dc50a8c8500722bb46e68aeb13f6394451583371c36276c6028b75035e36f464688cd1b393b065d48b809b3b2f2c5864e7998e239c44c489fb198e344c5ba8e790a922c1444f85cd031237545938e971cad39e64fd89651a1e22dc66488cb1c7e3842638cb9b16e231c473c8d9c97f3386c4fd8bf91c4d31c65cd8b7118e239c44c48aa91d82399c5ba8d8702862c240058c17158e31ec73889891cce2dd473d8e6511962e9471f8e1098f7378454a4c719b9a38ba754cb9b13de2a045c08ea90b462c2a6f0c9591bc12e960a189590a92392a760ce07164227ec7288ec117362dc45d28c8d184e27cc73c8d9c9d8306bc2658bc916ea3b046ce8ac71c0e2c845cd8b711c4a37347174c6f9d0639c43ef8a8318de346c1f28c7113c138964b28e851d062ad47388989150e2aa4712800b164e305c5db8c7b18f2348c3be862719f938967388aa912ca3a1455a89891c4a372a760c9651d0a2ad473889891b3225ac55786bf14fe301474f8ec11b962c6c5844e0797362dc47038b3b159a25947428e83175a39c44c489fb1ca22b84416899b132e39fc56689651d0a3a0c55a8e07175a23c4738898915c21c345438a2b066e266c4cb8eab052e19a45e68c410bce087c31c8b5b164631bc63e8a9308fe0b1c68e898715e623a434483c29cff32340d78297099631045e4821f16ea2d6c5918e7f1d4e3ae46024b3b9cf23672566ce0717362dc45668b9b16e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c60b8ac7142532766d4895f0b46300a4b0ce711a2a28046cc8c39066e2e0c5c484cb17922dd45828961145a36a25abca8916ad3ac67388d151b3230e419b8b831712132c5e48b75160a344c6458b9b1d621a8c3aa8e8692c32f0c4b08d0715522f0c4598bc51bb62f0c4598b790882257c27c8c0292c339c45548a8718720cdc5c189c31a2a28046cc898b132a2c845c484cb17922dd42ea8bb71be2002c7168c2b12b232f44a98443192a34ac4ae8961139a32724afcbc319b71e846834b578b8a2d5c67bc95d12c232fa500c98b1402301c5558d1510de0b945148cf7129e336c4ae895f158e27f267bc86f14522aac67b895d12be2b1c4fe4a0195f62ffa67dc95513f133de7388dff001633dc2e28bc3180e2ebc5b58aab1316265461c8337170633ec6468b2111662e242658bc91cbe2de453e895312a228046838b6915162a6c5468a81197a2cb458688e913862d6453d8be9086e058c26c87951b523a5c475811b0e06354a545ce71178630e419b8b831316002c53e89531a0e254467b8b8909962f24545843702c613643ca8da91ce230e419b8b831712132c5e48b75160a344c6458b9b19112a2e7388bc3132a262c0058a7d12a6341c4a885c5180e2aac4598b7917d2270c65e8a8b165a21bc514896b10de33ac5148d9d1a7634e26cecac713f925ae5638c5c965b21bc622800b19ee262c1008599165a2ef2603ce711be217145f94d159ce230e419b8b831712132c5e48d151b52259c5ba8b051a26322c5cd8c889b2b25945558a7f13be365268ace7118720cdc5c188d517fa359c4b4896716c20bc468a8bc30f2a341a68acac71add2b164e08ac51a293a5e1f38a449b3339c461c833717062e242658bc916ea344c6d98cc71c3528b67388c39066e2e0c5c484cb17922dd46898c8b17361d5451648a79ce2229a5d7cd111b6a38265898bfc99c739c44ee8c39066e2e0c5c484cb17922dd458a8cef135625a46714d77891e2fa2570ce7118720cdc5c18b8909962f245ba8d1319162e6c253855d1d0d39a65e188b313ce2de2758ce7118720cdc5c18b8909962f245ba8d1319162c5467789ab1b4325bc5fccd5d13e923565e188b313ce2de267dce71111a2d4c7228e14914f25a44b38ce293bb39c44b7896d19c52a5651c81ed1c45234e5c588d29bdf37bc6ff4b8b9bfe28846f74a459bfe2f0c5228e5f16d124ae738892b120e2f244698b8a945b204c7434c39978635846dc4a278016305c4a34b259a222c4c66286a3162936a65ca8d11162631c45fe8c3e9a1f344c6638cc51a1e307c6d44c41941624fe6638bfc960b22dc45e89fa9c3b39c470e896f12da29f270ece7116f6375c70f8db917172e2c2654b9f8b6a22cc5bc4e2f9ce23aba706ce0d1bfd2c267388b8899df38b458a49a9978228844e349ab92da259c5bbcb771c5931c65ca8c711a2225bc4b68b131c2927ee6b28bfd140e2e8c70dc96f12da38526c3cb95187d37264228d65183e2ff46e44997932e2aec4e181f50772394c2ea86d108ce316462b828b0d8e33146888b951bb637d45e74ecf96ea344c6638cc514162c546888ecf17f9228e4518b149d0b211460f8bfd1b69265e5598ab1198a2e546884adf917a2b7a4cdc1f515762acc1458ecc948b2f0c4d38d06973739c45e18d611b720cdc5c18d75170d307e4b7896d183d2b7e6b28886916737fc4838def9cbe37bc6834bc5938a2f145bc4c0b91fe24142154e319c62370649289291c412f7e5ef8df71b82241c5c08d7d1b7137de6ff89a716d237dc5108e5e9893304c62b83dd1526393a607c8bb1182303a502cb151b5a0a1c0db8a049ae7181c6b94aa1931608045504b6783d226345b34ae7987a21145734a7394e605ac62448a5914a302a6adc8ed1ab527b6557899113d93a1e61e8e8696bb23145ae4d59916635626a7c9611a9d25564aa8ade9a0f2f7c5cd8d069cbf2e6c26b4ea793223a9a578caf11cbd37864c68de0974b262c5d24da3931a368a750c2971d4137f653f8dfc97cf2a945f34e4187aa3902725c9931c953b467688a44981728ec6054a11932630da656ca3b1959376e4c48dda967f264459f4dcb931e372a4efc98b13bd343e6878a109adf263c6b74d0f9a1e221a6d5cb871b552ff65c38bfc9c03322c7008d0c9c5b38b458948d3938e234c6fb4a1d938e135c5858b9a9c3f31c461f8bc9172931c645a8bc9172a2fc25efcbdf1bff39c46ff4d0f998e22dc45e8d0f1c0325946854df593122a8c6fa4e71958e39c4700898918e2387c5908a1d16ea266c4cb8e851b0e3a14738898918e2387c50e8b751c3627ec4d589a912ca37846de88750026062460b8a29166a33bc59384bb161238bc0f68b9f173a2abc4f68b051c39361e6c3893f173a0a5c6208b25144d387670e8c3904c6330a742ce71131231c470f8a1d16ea3a145168a9513ba229c5ce8e2f001621bc1728b27176e33ec5148bf911a938065638e7118e2387c50e8b751c022774717898f145a2e7454a8e851b423ac449389231cd2386c50e8b7513f625946de88cf119a39c45578da115c2091c70f83b91aee38243e28bae9cd32c0c5838e6906b2002c4378b27176e33ec51488d58eca3872700cc71143a2dd470f8e711c0231c46d08ae1048e28745ba8e1f1c3627ec46a89651b7a233446782971b32249c4918da11d62) (q (ReplayFast.packedGroup 6 0x2edc3648c5c953b2e7454e8a7913122c42711ce2316c92a765598b9f124e248c54e8abb157a31745818e0d056e2c1c67f8b4f891e36b61318c1294f317545db85d318ae257c0fa8cc293bf1e8442b8e0c990f241c5228247123a24640078401190d306e5df8e511836307474e8a41120e29145368e8b14c6277c4704c1b98362c945df8e511d3a290453c888d16a636b44fa8b4316d6241c5228b4f17e2371c47e8e8b1846181c4c98c37001621bc5db8c45145236c475b8e7311dd308e2ae8c2298372efc5a18b6b1a22394474e8cc518362efc5a18b6b14ce34446628e511d3a22345a98dad13ea2f845a18b6b116a367c61f4be1902623ba60dc6a31629315647e8e8a964b2e7c49389230a72136c7104a67977e2d0c5b58d11198a22345a98e511b5a27d474e8a41120e29145f88dc711fa3a2c53388ef1ad22efc7288b4316d62c9474e4b4f977e2d0c5b5888d16a639446d689f5116a30fc4a58bbf1ca23a7458a8b4f131e0a1c4774b4f977e39445a18b6b116a30fc53f888d16a636b44fa8c37001621bc5db8a29158e28145a7494b8c0e29fc4ab8993186e002c4378c171452252c63c4a79920e291452a8aad1d1629b460e49df977e39144468b531b5a27d41c4855d11de345458a4dff9bfe20b46214a0f9782271a673caa701ce31625b0c96f12da2d82597c96f12da29f24a9c953129e32f2694c437131634a2516c93b127a32526ccc9a91a0d312e5418a8114152b0656083b91aa12fa661c88d3120e29cc5ef8bc116f235f44e3487f90fe34445898e849d9721144b7896d1d95332e6ff882d1995234652c81a111a135b64ad86691ad92b160328ac499c72efc5a14d77932630da4afcc5713a62be249fcc39066e2e0c5c484cb179236a44af893e95bf30e419b8b831712132c5e48b75116e2b7a459cc171b8b26346e2493f98720cdc5c18b8909962f245ba8d13127d257e4af88b31aee174c0038bb713da338a459cbc311662de413181f517d135de5e18d0705162f0c4598b79133635dc6094dc58c0e1a0c4ab8c78922f2ac46ed4a71955a377a727ccb7163e393a46acbc311aa118422088b316f213e45e28b0314e2245c6e28c4b14892ebe61c833717063abc6b38bae95872b0c3918d509bff2eb446a4d759d5e2832738ce711ae939767388e5c9ae339c46b84b6596ca37fa6b3ce711acd3abe7388eae9cdb39c47364e459ce23912709ce711c252fbe7388bee9d7b39c475e4c239ce2308a6f8ce711be137967388de49bbb39c46ee4cf19ce233c25b0ce7116c134166828dfe971339c45c44c9f9ce2327a5fdce7117f533067388cc0935b39c44d64c919ce232425b4cb691bfd29f67388a7c997339c465c4bbf9ce22efa60ece71183931ae54089e900ca1d146354baf96d6386c5d7493f927e366271cc9c31aa139a65a18b6b1b8d235646a8e6907122112734ce711cd238e461c833717062aa446a88451712132c5e48b95155634440528cc49c7339c471c800b176e305c5168e69131623544228c39066e2e0c5c484cb17922b1c6968b951a222c4c2ae8de1162938e67388e391cd228b446a884518720cdc5c18b8909962f245ba8d13165e339c46a855d1089339e58a80a5198d38e67388e69145a235461c833717062e242658bc917de2e5456388d5108a34445898e6911062e945708b14945b39c46ff88d5108a2f0c4598c39066e2e0c5c484cb1792397c6b08a2d177e323471c8e691316235455484f119ce2edc5638d2299cf235449e893b192a2bec46a800b12b613c47348aa9150e262c4ca8b211bbe34ac2218ce7158e348a71cce1f172a28344ad8d1117e22c4c71c8d05141e39c461c83371706256c6468e69131623544228b211712132c5e188b316f2110451a8c2b01a61a0c4ef88d50d0639a44ad898b0016305c5638c7893bf277c53c8b5915262954556845d0d02300c03d8c5506ea306c5e6859718fa21d46a6834d10a62c0a53cce6913162bec61b4a0f998a29fc50785c51a9a29e45f083a6941f39a44c58afb17fd38e6589895b1cd2262c46a8bc311662de43348e39198a30ac341829718fa21d40c48d4d164e2a4c5078c369c7339a44c58bc311662de45558a7f1c72353421b85c517d210c461b4a2d96862dac5168db4997f353c65f49d596262c543418b13198a37f458a4a7998720cdc5e188b316f21104576834d0fbe2c0c5868a7905d228f44ea4a2d91aa21144418e51145a2b8458a4d6d94fe35b44bb4a2d91aa211451688d507122112516c8ef188e02944704e699ce230e419b8b83171239a47578c051ace28b26dfc9890eee36fa6b9caa51ae528b646a8845145a327446a8d1514022c5264ec389141928b646a8845014a2382500c8d5108a220c5704d1592b2391a6e2c691148935ce16082b9083a26344ac86071ae637825f3c98d12b2390275bc2b91d6e2a345f34d739ae617345468dc491ab39c461c83371706235468a8a011d5e359c5b589619c3636d2500cdff1786397c5008d05088222cc5bc8961061e2c0a500ce711a2a28046cc8c39066e2e0c5c484cb17922dd45828a2d193a2f0c4598b7912c22fa421b898b15522fdc0058bb71bb6341a516ca2d1b5132767388bc311662de44b08441160630e419b8b831712132c5e48c9d178622cc5bc896117d20d6421b8a0113163ac44ac82971a52) (ReplayFast.packedGroup 6 0x393c68c8a9d161939be58782f117da17546048e191502211452088c9164a363c1908e610296277c57f8c1b191a241c4698337148a091c48e89191cde38645408c09108a29044648b250572363a737ce6f15d631cc0ea868b01ce383466189bf1aa2314468c4b0f981239845408845148238644648b251b1e052c4ef8aff158e34826c7c90711a60cdc5c18b89099624ac5ba8a451b1e241c469833717062e245228b0f1d5e30145b58b631b8e297462a4d8f91c233146c78c051a2223f45b58e8b14b22d62592ce6115fe3024592898f16aa2edc0058c369cc330244228e6112560e245ca4c5195da018c6284e61950230244228d11014a331257fce19119230244228a41120e291452a8aad15623a2c57f88fd1b8d38666048845150238647308ab118b5398657d8e609aeb098c0fa8ca29cc3398470c8d751836323448388d3066e2e7c4938923157e2aec55e8b0d160638345838ecf091e30244228bb70ba6304c5758cd09cc32a0460488451c32398462d8a871aea2b4455a8ecf0baa2edc65f82dd0ba62a0c62b8c5918e219d46404c5b9482241c469833717062bfc6888cc5161e3abc4098a0c9d9f38646ba8ad1118e30244228a811d9d398670c8d751cc22edc56888c7181221145408ecf92560e24052855d1d9d398660482171cc22a3c55d8abd19463834073805d0b1e2ef2730c5d31c3235d45688c1b191a241c4698337148a091c48e891918ae31646738aeb0d16328c70689bf1a8a2bb40378c5198a22c326bacc09108a2904540890711a60cdc5c189df15fe34446628b0f0f5a35d270ccc09164a38645aa8bb70016372a70cce191cc2302270cca8112562e546888cc5181202944224e6187122112568cc09108a2904540890711a60cdc5c1892b16ea36cc6da8a2d161e2dac5db8eaf16aa204c5ca4b55955a277c4c78b5498132a0462e80a5181125866888b1317fa258262ec92b16ea344c6638bfd1c3636ca71cc52f1c712c3e4838a4514da298c7454d9b920e234c19b8b83171230146b38bfd1b3533464838a45048e247448c8cd098e32bac60d8c8d120e234c19b8a45048e247448c85e519a22c32604c92b16ea2c146898c8b181227ec45f8e87150204246874c09950224ac5ba8d0f160a344c645890711a60cdc5c18b89099629142b781d7123e246c45c8e8710fe2dac604892b16ea2a046878b25155a24ac5ba8b051a26322c45c8e8710fe2dac463890711a60cdc5c18b89099629142b7891f12361d542ef8c71161e31744ef8a1100162edc68e8ad11cc22d6452e8e1898132bfc7578a630fc630245758afb18b6277c5588e6f1be9316e5ac82e31133226462d4e618402398262ec92b16ea344c6458ecb19dd38661718c5a9cdf2edc5ad8e6e97b724ac5ba8d13191622fc0848e869503306c646892b16ea344c645890711a60cdc5228521048e246c48e891915022bac026828b021e30845b28b0d18a22f6c14482e9108a37245828b9295032b1c5598a811c3229fc62e4b93917e0ed474382fd1725276653f860718b93866563890711a60cdc60d8ab3150238645b2813f12b632345228247123a246468189d9161a2bb42408c509cdf174c7374a819566241c469833717062e24265892b16ea29145408e2f162638b46de8d1111fa2dac5ca8aff11ba2c947458a5b16b21aec2728d2510de28a456389e29c5f38bc60f8e1b17ce157458a4aff9256241c469833717062dac5ca8aff1d5d38be5408ab3120e234c19b8b831712132c6da8e1f16d62bfc7178b25188a24ec49e8cbb0b8a35dc5024c459502241c469833717062e242658e1f1b6a2dac62289af16292bfe46e8907148a29b45308e8a935f28140db8287187931165928ab3120e234c19b8b831712132c4c98c3710de2f546228b85135e23745c3888712562dd46898c8b120e29142b7891f1236296c74588fd13f62bfc46c8c5b0dd60e247434aff94b62e1c443892b16ea344c6458907148a15bc48f891b15fe1bac1c48e86935f2d6473789af1576323c3c68ca4935f21bc5c28b25132a3b3470689af16ad323e5478abd0be238344da8bbc9cdf315c6098abb01ce3292540cab3120e234c19b8b831712132c4ef8a81164226247378bb70ba6277c5598c8f0ba6277c55d8abd194638342478afb1825323e57d8c569cdf27b47568df51bb63474706830b157a27047378b151c3636d45b58b59191e38bc4ca8b2516ae34aa647c92b16ea323c6654e6f92562dd46898c8b120e234c19b8b831712132c71689ab1b7a25bc4fa8e6f1ab92a763cd8adb17b52a064ef8a871566306c646890711a60cdc5408a9d16c236ac4ef8ab314f2241c5228247123a2464200848118a129e65ce8a7913be249c4918b9f15762af45818e0d160e123c1318c130ba62edc48b4a7994f227b42538b1495032c3455f8a8113d217545db85d318ae2be44af8cc3156e274465f826f1c9d27a655f89df1566376c70689c113d201946358d170ba614bc4af8cde96c32a7442289df1566306c646892b16ea344c645890711a60cdc5228b131c5a36f46888b6113ba2dac178817313da3b2c7118abf15762af45868ca51c1a22942478dad1739388e48388d3066e2e0c5228c5712be2c946528eaf03ea0d447114a9d958e277c5598a9d18362b1c4ef8ab3191a241c4698337190e2c3454089891a3e))) (q (ReplayFast.packedGroup 6 0x350274dcbb715f6174c62c4a19908a2c5476589ab19de35744b48a18929f253c4a88c789cfb38ac74d8e7c947f2d6475783511995301e6038607174929160058e90992b24f449d8ab5192924ae5b88b8102a62c1a5cfcb8909952de64e28b0a9b8337045bc4e319c622de25e2cb9f178939f673e8b789af32e7c6bc4e2b9c562de24f3c9e716f131de5cf8c769c7b38f45bc4e29973e38a2747cb9f1d1d2c2e5cf8b0a978f2f1c5bc4b0396062de2680cb9f1a0124265cf890899672e7c6594b71973e2dc26accb9f1ab132c65cf8cb0925b2e7c4964d7b9af62de2601cc0316f12e065cf8b80920f120c60e49719576270c1dc8d449497136c4c58d2a97bf276c5ba8d649afb2de46be8bdf1782271a50ecb9f14392de65bc8b9f973e292c4b8890711a60cdc5c18b89099624ac5ba8a45023a28fc6318ac71526297c5ce8927123e22444c9893b127a21145058bff001617144378c17197628a4532841d13c61cdc5ee4c63960a36a453488f50126285c1c48c629417282c5498a3f173e292c4b8892b14d6204c4588d8694172a4c51f8b9f149625c44958b751a2633145058b111a212a4e5638a93124622444ab891f13262e7c52589711c4231745358e08952722444ab8a5f173a249c48f899310ea06245938c371526353412c8d29198538863418c789247297c5ce8927123e22444c98aab17fe002c4a58ddc924f247c5cf892712460d647104891947e22444958b1517f22c4c4228d1107122e5251fcb9f149625c451f8a5f173a366c0058c1717e2247c4c78ead17f21afc50f4a3f947e29ac7044d9b923e263c5548b9f124e248c6e58c011c4310c47104bf185e22edc005891f131e2aa46e58c010862337a5fccbf9112224ac5ba896912de33ba5fcc90711a60cdc5c18b890996224458a89ab12562dd46898c8b17f128fe448892b16ea344c6638b1518ba247c6cf8d691b65297e5258e3d173d2c464588a69172922464958b7511222c142ae84a718c534fe3ef8d3e9c2b22345a98e451c2922c6520890711622912448c55d1089247e48388d3066e2e0c48f8eaf1ace2dac7428891120e234c19b8b83173e247c7578a4b12e22c445348a0d1712301452f8b631ace2dac51f88b517e2386c5358dc311c128fe5cf890711a60cdc5c18b89123e301452589711622297c5b18a6b11c23abc5348a0d14aa2dac6888a3f1b36281c3bb857b029625dc53f8bb70d9227f2588c90711a60cdc5c1891f1ace3abc5b58e85171230145888907148a281457988d3066e2e0c48f8eaf16d6359c7428a411d1623f45cf8a4b12e2246c4838a4505e624646278aeb123e366c46983371706359c7578b6b1d0a0e242ae88b2962302944704a05920e234c19b8b83123e3abc5b58d111ace3a145208a451d1623f45038d9b1712301451f8a0511c22c4448f8c1d120e234c19b8b831712301450288e1173e3abc5b58d671d0a29045228e8b11fa371c6468a4b12e20bcc290891b123a24645758c4f19a22c340dd813916ca30841da802115d12c4656383890aba283458a8aaf16222ee44ec4a05920e234c19b8b83123e3abc5b58d67014a3a12704cb9f149625c44838a4505e6246c48c83571006313a459ca0d155e22ca48fcb9f1496036c4b84c479d5a311c5db8a2c947f28fc5cf8a4b01b625c251fc90711a60cdc5c18eaf1ace28fc5b58e8514822e7c5258971120e2914534891f16d622d4704893d131a281248fc8b11b8d28fe4c48a0c916323f451c8e8a95032acc0878c569497292c4488a809c1334447048c3e94972a0452588b118c628fc48388d3066e2e0c5c484cb10fe2dac5ac8907148a15bc48f891b112e2262631c92b16ea344c645890711a60cdc5c18c62947f2a04458892b16ea344c645890711a60cdc5c18a3f1476277c6304a3b95f628ec5ed8aa718ae304c55e8e0c98c32244631ce871ce236aa5bfcb4b13e928fe5408891108922ce48388d3066e2e0c7578d6716d62c5461f89d911661b2251dca3b17b62a9c5408a3f000e2dfc6318ac718c1318e5408c630ba62edc0038a3b120e234c19b8b831712132c495857b1ae232345868a3d1bca277c65b80071502241c469833718c628ec2bd8d71191a2c3451e8de51496291408e88f506ee285a65bcdf51b51277e5408a4b120e234c19b8b831712132c4958a45023a2bcc4ef8da911ea285a631ca81147e2f6c0038b7f14762a9c2338abf163e00fc6314b1f963e32dc7278963082e31b251dc92b16ea28ec6878a81146637244588d13191622fc0848e869c1b1a2c7064a3b91222a025edca81120e234c19b8bdb14763acc483828b16ca01345ed8aeb150222c44958b751a26322c4698337148a148448d891d146a30845868a3d1726372251aca81191a2efc72888911d393ace7598a35146e21145868c8d1ae13ace4958b75120e234c19b8d0f11c228f47594a3b916224ac5ba8d131916241c4698337117228e451d8e87161a21fc6468ce316d53ace7598bbe97b72a045ed889110892f6e0878a81116224ac5ba8c5d146a28cc5ed89fa95032a046048845148238644648b251b1e0ae44838e6f161e2edc6ba8b6505e22fb42ea8c091c322a044228a4111922c946c783211cc2052c4ef8aff183632344698337148a091c48e891918e627fc3b3833d13a609bc3458a8d1986308470689d1139e) (q (ReplayFast.packedGroup 6 0x26e467a4e55988623ba4a4cbf31cd23414722898d1c2a25345df8ebd0d0625244778e05188e39546df82f105622dcc66a8c7515ba00bc26c487f999623846ff8dcf16862daa5a6c297169925264438e0f1887065c36d8c42929b39146b88e15177e2fcc7348d05109613c44a6894911de204c470898d12b221fc2e68013031228a45fd8a891382261c54bca91152d2d364c68acb03e625645b985cd169a3afa734c887032e1b6c440c8811cbd310e56f88eb07ce24246584ebd9c8a38543418bbf131a2d8c1608ebd1ae22efc4438e0f1cd2310a75ec1f312b22dcc2e68ac718f1310e5708887177e2d8c70a8e4516862dac6218ae1177e2d0c5b5888711da34c45b18e451c2a22d475e8d731b9d310e6e38c3f18862384606c6071b8a29fc6068012921f2f1456f890f121a3602734cbc501da23b45208a6d1cd222a44728a3901c224d46598d5914a6243c6804bf38cee221a60ec98d14c6298447088ef1b86311a740cae11d01221e4438c1c9c97181c72548879c8a35c470a8bbf110e35a44778bf30016305c5638de0910f39746b88bbf1c8a38546cf838911dd2fce5f9881311c139166b88e450aba2c52734c7351cd135c64228d70974f328c682490597362e0c4f58337138e24044828ba699472e0472f4a7597862fac5eb8a751af534fe45d88c11ac9283e5e28a0f1b4e37da541c95b150634fa724ca3d1c9122064518b70992b2f0c1148bea91472de45834941962e2f14478891114862e245c1843d134a3a4c19b8a4f04ee271c4728941114522366f78e5f11fe34145588b21122a2234277884511560c0c6058db9066e2e0c5c48c95110223ec47c80a5194630146b388e11a2a2c52440cb2111560c0c44080f1110d32565e28b211bde245472f88ff1a0a26245588ddb09de223442288ab0606302c6dc8337170622042ea8a871486174c64a8a2d12b6355c47d88f91d862c546b78d669aaf355c5138abf15062bec5a94d579aae23945368d6f1839328e0058ddf0286292c6514d578016237c6ab8cbd1386328c4988ddf120e24b2443cbc5164224542778c0b14863a945278a77110d3b0e5c488451312311c6cf8c05014a2382446cdef1cbe23fc6828ab11bb6175459085d312c222346f88b6b191a32e47618bc51562376c2ea8df1122a2e245c1816b06d60cdc4e388bb1182230c4628c0b1c02342c4558e8716022e8455f8afb16a604246254ec39b5e132c5bb8b43178a2e1c59084ef1bde245452185d3001605ac58080f11d8a293c53b89e7181636e419b8b0d110e23e46028ddf1946270c29784db1ca5221e5e288e51aae111449649e7978a279c0788ec514ae05ac5c3888709de22ac7438afb1d9a2bac7614cb992d2259c65c4c0b9872302a47fc8ff1bde397c57585e505162a146508bbf1ca2238474e881311dd23fe2e98b4f11fe07d465148ff8ba62d3c47f4bbd8d162ef24d2cbc5122217244d24d37957607d462b48ff92e2328a650cc8d1942172447f8b8909960e2469b8b01178934de5868337138e2f245ca8d8a99432f146468e311b720cdc5808b0c975f02946634e319abe37b46b1875516f52a165428def108a17244228ab11bb62cd40098989051638c45df8baf03d221fa542c5d30f662ac46ed85d50bca0a2c5428b5303aa2aec651816305e233543638b5b0f2a328469b874f19522a645958b3513122a1c25d88851562376c2ea8df105e22dcc59a879513122a1c3d985d30016151c6c289b71562376c1788cd516b61e543638163091e32843668d36936f330c4db8ab71576254462c8cb90d16257465f4885990a22141e487991642364c1958c9a910b22141e080d50e5225cc5904b5395622a1c62c848f0d16330c55b8cbe950b25745428969197126de2e98295136e330c4c0cabb18b126de34589b703aa349c26c89811a92330a446c88d16a632e2718cbc50bca1ecc2e98c8d12e224440788b011a962c3452b833718b2123c71848ff974228f447f4baf9ca223843518b14944f2f1461c8c8d160230b45868db9066d23fe5e18b8317420cdc53d89c711fe2f5a43fc9590d060a5c5a24b178e1a2f1249fc7d117892c0e2908bc49787091c5e24b9b8caa2f1261cc3a31789279e05e8bc495c320b45e24adf823a2f162208bc515be2b844f38c39066e2e0c5c484cb17922e6c4c58aad1786397c5818d0515f62b1c1c480a5172a24fc6968b171d212f1660184f90b462f1256fcae113ce2ab457d8c39066e2e0c5c484cb17922dd46898c8b143228440058c1715c2279c61c833717062e242658bc913162f0c72f8b031a0a2dd46898c8b1432256414b8ac714252b8656f8ae09737279c5568c39066e2e0c5c484cb17922dd46898c8b15be2e6c43f8e870aba3444589896113ce2f0c72f8b031a0a2bec58a895913260a5c5138a1093cf2f0c72f8b031a0a279c61c8337170611047578d67175e2dac7428c0113ce30e419b8b831d5e2dac6b3855d1d09300658a8959131a0a5c4a380131802358427c85a311aa32c2600cb35180636c41c48a0c96071104222830f178b2f145814ebf9a222584589894716293a561a6895b186e3a5475f85c49d2b270c4ad834d1d2935be2788d6f176e002c59a898f155230dc60084db194d35be5638d6e98c738c44694ddf8a72377a468cd691c3523de47b88d09aef2aac6bb4d4192b6) (ReplayFast.packedGroup 6 0x34fc58c8b3f1b0a34fc5ba8bc909962e2454f8e3318692c6658c8d3f16ea2f242658b8915c6187c3448c3913d635f44ac8da311a621d460b8b0113462e844228a83141d2c665ba8bc909962e245908c3911e235f44ac829711a6268c58b8d6307fa179c57d8b7b13d62c646e54e93971a38f47498c390016314c4228c1f9bba2cbc6074b199632368a507cdf1181d36164698b3f160236e44d489c7132633e45c68da71d1e35f45568d85001621bc60b8b851d9a2e844ac8297171231f44a384cb0a9237745bb4b3f93262cfc6298a0f153e38cc60f884517fa283c7098daf13262ab461a8b8d186e187c489886f170a234c6cc816b13ce302a59fcb2111e22cfc6dc89c715b62ab47148cf9171a3614005886f182e2e1446989a916023b344ac82971b462ec42f38689162d3b3655f85e51d9933e62228cf3861e220256dcd7d1b4f271c27c85a311012cfe61c8d7d167e2f242658b8912b238f45c6829711a6268c6d38b011b56357c56d83fd17422dec23d8aa915f63a440058c1719e633e46d18cfa967f2dd46af89a311a5234649e893b155223446cf8b3f15ca326261ccc071d26002c5db8c391d2621bc5c2800b182e38cc5568b2111e22d3c5c4895911a636644888b0117422afc76685e5171a10f449b85e713d6165c6d14c3989962f245ba8d5f16ba36c41c48b949d2738cc5568993186d377e7098e33155a377c4378b8511a63664580848f17422afc7668c59021e1e847184e338a72136c6e04a9f9afa29cc4694c35955a2d3c508886f17aa2e1461a85c513862b0c54f88d2986b32944698d991d8a396c2478a571742179461a4a9f9cb62e82507cbd9141e2a7c5568e33169e2f144694e33943a2aec71989c7088a2202719cb8d077238cc5084a9f9afa29cc4694a0f9b7238a45f44c53985a11846dc8c531c52283c6be4c5388c230b46298aad185a2f644c98c370016171460b8a9f169e2f144694a9f943a394c5638a9e98a7283c6be4bc594ee3b1254fc959153d2d5e55e8b56980f25844228c071afa268c4694c079b1636e47148aad1a222c4c4b088450aba029458a8cc51296301c6da4b4f81e2234a75fcd1116262c544ac8ebe9a6f2edc2e98b5b1a6e32945a78d98987b02444824ea586063a926fdcabf1bf529f64228059187a29f2646cc8d12e2174c25d8d9911a6362c51088ff0f4239145268b7b172a2f242658b89134a2c0452b8ba108f6179461a8ab31b220a5c62f492b925600745bc4c8d9b3225c42478c6291ef065c36d88809b23364469f86a316292b8657088f6984330846464a95952a2f12450c8a117893a967528bc49cb7396c5e249a393462f12539ca731789369e6d38bc496032c045e24ec59d8a2f126adcae11ab532b66568bc4927f24fc6294b17962e3a4a6a5cd4b17892ec65d88c8c961b2c346464b9795c22e5a5e6cbcd191930b661c8c2c97872f0c5f54adf95be285a5ebcbc317ad31365cd8c4c926f2c5c1e14a2397862e245d08a23147a0ba450e893717d5290652088d2949b2b7c59088f1032e28746b18d5f16f629345308a16949f2f145c48b4f0bca293a47acdf711ea2dec4e188e9178a37dc4e188f515f619dc0cb80db171a28746be87a111ba2dec2658d3f17122c045d085e5176a261414b8a1515e2375a5dac55d162923a66af8197143923764e1819711ba362c50e48dd97922e5447a88d296bb34fc5ae4dfb8f42245c55885e51bf523d64e18adf178a290459083e711ea23744748c631c8a2ed421e8b1715be2f145818c63126223a472283e7164223ac52088f515a60f0c1098277061e1cc46128b79143a29246838901120622ec7098e311ac6357c6f987fd0b322e0c44b889b036e2dd466688ae976b2e345da8bc518c623744748a55148e29a44508d7d04c60ff44228dab187a016457e8a7d116e22f45228bde976b309450b81a71ac630f45da8a1d113a238c4998ce515f933364ed8ccd154234d401f8b91171d391656f88f507ce298450b8a411ac6065c50e490f978a043c527cb01174129361f388d2911f2f146828b6514e6328a649c41d0eee324a520cbc512222c844788a4107ce224c6a5888f149a293c4874939962e24e41e14c8d991a39144ac8b6315c239147078ad7110e38545df8a591a622b545638e4512b2383c56b88871c2a2efc52c868315b2263463c85cd19a639744648dcf12fa015c4ac898d0d0631e460b84bb15ae29647238e4111de23cc7408bf315f60a5c1458c85077239f25f9cd0517e624bc36d88809b9f373c5a18b6a9cbb397469389311b8e23847238dfd11de19a44798e811a0a065c4404d3191f234c25f9ccc310e9383e72288871c2a2efc52c8e0f17e625fc5518d71181a310c4774d719c8a221c6b88e15177e29645f98a41164222ac46f8dba981b332c72388e11bfe373c5a18b6a9b772f1453688f91b752a8e72288871c2a2efc52c8bf312fe2d8e6b88e451c2a2efc5638b630d06263463c8013166a2a8c70a8c0d1c892a8e4708aa3102623ba551caa3167d30366068d731cb9371e39387e31b8e2d0c5b54a5994b230745b14bf39c8a2efc70a868317e639a4682894d169a221c75e887f1d7a221c7228bbf1c2a1a0c5f98e691a0a25345a6898d1c1e252420e8c47188623ba4a4c94d1c8a221c70a8bbf1d7a1a0c4c68e0f129239547028dbf05e2)))) (q (q (ReplayFast.packedGroup 6 0x2edc2e98ab10a5e35426a2ceaf1aa219dc6a2494b92c236644698389172a1e8448b8b35002626245588b75164238044a58aab14da2c044788ba11a8e2e345c2843d19f225045ae8b170d0607a44ac85e7168a165c4f54aab96d638045a184cb180a2f245364d4587722e325ebcba109022f5a6a3c5e51a6d29b64b088d307122e546cc8a6d1bb6234c4d28a57176e2d6c2e98d5113862bec6a34d5191a6269452b8d9918c6123c57d8c5892972dac6cc88d31712132c7008bc91d5e2dd44a58961179236644e18abb15f635446a38d450baa119c5558af30f422e5447c8a6107122b7c53e4aab97922dd46898c8b18b22aac4de88a7165e2c145bb8dab071236a45638d209b5736ac74d8b751a3a26442538a189d370ff46d4494b98c6123c536894b134a295c53b8a1d16ba3a6c555494b9712132c5e48b751abe28746dacb6b1c02065c7574a6d92c22dd46898c8b14da290c57987a1172a23e44888a6107122b7c4508845160a3a1a555c961108a0e245ca86d3158e3482567cba117af28f40c28a7b94f62f5a4dacd1f136a348a688cc8b1a220cdc5c18b1295972e7c6894d119916344c6888b751c02276a747cb4f0c3e24e2589cb8909962f245ba8d129a2322ec6888b83066e271c36d8197110134466458d1316ea2f245c484ca973f2e7c5ba4b6b96d625825cfcb9f179125864b088451a222c4c747855d1629264e6518bc708623412747c961108a344474780a519893a3e4b086831d1e264c5658d11159e2aac6da894b12ae37144ea8e4b10ea27444eb8cc29b6b25843038e8f174a36d2679c44519e53a3e4b088451a223a3c0528cc49d1f3a3c5c1833712c2211468a8d8b17060cdc5c2895b14fe34445898961108a19a46a688751b8a157458a4d159b6a34542ae89611b1634445898b1517ce0a2c56d4d159b162e1419b4d418cd23502747ce8f12c221146888d15014a331268acd111626258468a8b1512c215744224e8f9d1e31fc66f8931141a25841c48844941b28347578961108a344451f8961108a224c5068aeb12ca30fc51c8b89099635cc54a8b8d066e223c586864317ae29ec5b24d7392c221144498aeb12ca30fc51c8b211ae62d646ad8ccb171a341446783371cbe30bc586810f125528fe0528cc4911f043c447492b9256328a617cbd714f62d92498cd11162624c458a4cdf92c221146888b1319be25844228e8f1a2202945f38cc499bf157458a4c7f9d1e31fc4b0841d19be0d945908965187e2e242658d11162630bc5068a3f1d1e25844228c7f1a222c4c6b9855d162928fe51f8b1515f6256414b898d0c0e2f9c75f828b056206ec2e688750026062460b8cd7196a2cc45148a9715ee269c4258ab9111602444aa89f9166e00ac63a8dd495ef33646608af713822b045448dd5130e110c1f98ca898eb015c63a4c2f92c20e244224c7f92c2211468880a51989337e7478965187e337c4b08845147234445898c7f19be34445898961108a02942ae8cc5158e2c5414583d512b230ba63fc931162a0f544ac80a5198a2b1c20e8c7f002628a44f18aeb037629d43218b0d17d20cda53ac46114ea2c347248bd714f637ba53ac3371afa29cc469493192c215744224cdf9a222c4c4b08845052e27662ae8b149d1f25844228d1116263a3c2ae8b149d1f3a3c4ec8db5131a25846e285cd159e2b2c68889d5069a1f7c3348aed108a362c66f8931170a0cdc58682e9147a29d41e58481174d27666da898d12c237145678acb1a2227541a687df0cd2004c5148aed156627645758961108a362c5c28337161a0ba451e8bc317ae2c2c53d8dee970b271c67c8b8c930f167c66f816319822a2654489c1130d3a4633b88f71a093a3e6888961108a02946624e019c023a3c5568da69d1f38044e38db919f22e347478e9110de2e147008db9138e33e45c68e8f1bda0e246038d031d462e545e484cb1712234c4d48b011b4e3b345d04d039a0637b459f896f16ea2f242658e9311a53a8e0058b2f176e1714700898b1d46369a4b7c55d19dd340e2e28ded0712301c681800b1bba2edc2e28e0113163a8c6d34d03972a2f242658b891a062e8458088d2943328644b7896d16fd37b66f688d2943333bc4b4896716fd37b66f68d13191638046dc8b71138e2cfc5a7891113522c046d38e291d26132c50c88fb057e24dc49c8af511022c1c5e2830f14e210dc2478b21171a21bc1728bf50bce2e143a78ecd17613a4e7008db91b4e38a458089a9138e2e245d08e9110de2e1467c8ecd1719369e6d38d7c9bdb234c70089c716ea2f242658b891b7226a45808ba119f22e347478e9110de2e147668da71af938067008aab155237b45568d7d1346234a6f6cd5f1bda1eb45bd4e01931638047498b3f1d22002c2e28bb7183e360c2ae8844983f2c5469f8c1f108a0e245bd8ea31afa268c4694d639ac6357c56f8b7a9b073a4c748800b165e37746c1892512522204748886f164e2e143b28e331b82234c5808d9917423b345f48b21120a11ec3668e369d2710c41ac8dc09c6717144e18ac317422c044694e01917623047008b3f171a38f45568e3313163a4c6ef8d3f13162e3471e8e33155a0e245bd8e91001617145db8ea3183d377e6ef8d851b823b2c74a8c0e9d272cfc58a855d1b093a8e7368ea29b0b129c6b14b3f967e36147498b3f1b0a) (q (ReplayFast.packedGroup 6 0x2ebe5658baf0aba2c525e3ce39178d22de45b8d1107120ff474348b5814a22d2565cb8315952c4e5c18b12973f2e0c5cf8dbc97132e0c5c484cb17922dd44b28dbd0aba2c52584cb831611359e5c18d6696d72e0c7578b6a961b33dc5864e719ce222f45734b4b917a2d2a5cacb83171125865ca8960979b33dc5e64e879ce222f47434b5996b22daa4c9c8bd1ce21a8c4c94ca5970625845c484cb17922e5245bc8b7194a22dc6b48aad1c5203c46f74aad97062ab4579898b1a222e242658c371c3e220c45e8e7113162ab44ca8b571aee2afc0528dc89107262c5568c37110532960788db29327177c74348b792c22e0c5c484cb116e2f245ca89931c5232943d08d06994b38a429c84db155232946838b5b1bb5264e71e8992916f25845c1898b1ad22e2426588b7170622f4738898b1a222e242658aad186e387c69189b30f4233144d88d77157e02946e449b1970622f47388d111712132c5bb8b15094e157474349b3917a39c44c58aad1a2226544d98b571aee2afc05281091d0d26ce5c188bd1ce234445c484cb155a30dc5bb8b150aba129c74348b797022f245ca8a87155230dc5bb88b71b66341c4d989b11b9633dc5808b0d131630dc6518995001617145938bd5182e1d944cb8cf71222300c65188fb057e2c5c49c8e3d1af62c1c6828bc5086e32ac590874f0bce2f324cbcb15132e3b145e28a57178e270c4a9499799ee265c4c58b2112b238f4682829708f631f46d18c5f190a2b245e681f915de1a242f38c4d03be30824c9cca31326341449783591c55397e72f8d04916f2aa45c08d071bb62edc0058dca9b9304247434883970622f47388d111712132c5bb8b150aba129c7434cc5921626b2691cd111a4633143d0885717822da2662c8bd1ce2262c556899516ae35dc55f80a502123a1a4d6c9ad00152afe5c18b8909962afc6624b5780162d5c5db89171359348e5c188bd1ce2262c5568d111712132c61b8b77162a15742538e8696af27045ab4abf97922dd2540cabf150135a66b48389108936ce5c08dee9ad325845c18b89099635a44688bc9172935a657d8b831712132c6b48db309e22aa44c581431a56002c5db8ac71a4536ce5168bb71c0a36cc5e48b749857002c6e54d69970625845c484cb17922e52468cb831712132c4688d6916ed36ce5c18b8909962ddc6158db2917b2e0c45e4e719ce22e0e5c18cf7932e0cda61bcdf10b8a30da4a9ccb912a633dc65d4a258fc627ea4edca2513b52d0e5a18b6a917b22f45c484ca917b22f45e48b74917b22f444188b71b9134466888d0c9ce339c45c3499792c2265c4698e0113b6380c5a789130c3e379c49c81971102271c6168d631abe29845bd48d3932e2f242658b8911a6366470089db16022e8457d867701b62e346fd8d7c932f265c5ba8d5f138e2f044b0899716ea344c6458845160a22e47438cf316d6380c6fb816b122a2dd44cb8d5f17b2271c4228a731c022a1c55887a1127e2d3c5808d4b178a295c50e8881156e3a3c47388f91bb617545db89531972174c57c8eaf174237c46e883dd12ba2c7a679c3fd172924fe4cb8b751a26322c4228b0511723a1c539893f16d633cc5758e031bee05ac5ba89971abe36e44228e01115a2dac539899716ea380c45a8d0f009a0dac6798df71abe36e47008b8f16d609744878eae971f2e3c6bc8eae915b27ec45688151c3607b44668a7a9c372dac6568ba11af23aba49fcb8d051604246874a7b9d5e29ec5d04b8f97062e845c78401127d22d66898c8b108a2c1445c81091d0d33ce4cb8b751a26322c4228b0511723a1c539810f0212343a4cbc96114e6380c0528389172a2d3c6168db9138e36646fb87a1178a28745bc899719e62e32539ce031afa29cc4694cc59a2631046638cc5116a386c5d148b9917222fc6e44e0391a6380c5ba8da716d625847018b7511a62c047008d991296357c6dc8b8516e231dc47889c5160e1b6c7578ba11bf625c45ca83fd14f923c64b08e0316ea234c4a58d5f1b722c845c28c77108a2c146898c8b11e22c044888d991486287453788a11d0e0ff45ca8dfb174236d26d3cd7d1b4e268c6af4e0391a638046cc89db0db6036c6be8afb1c061e8433b8197171a22044e388bb1182323460b8e451c02276c46980db1afa2bec5e484cb0cee2e3436d81971102271c6468c1714422c045c48ba11b32380c3d088f51586119c4cd8e3114822dec70e89471b2138766ee8e1c9c8b39145268b7b16ba35944a3855d1629380e4698b011792132c5c48ba11c02276c5908abf1c062bec4698d9916b6245c5918b011792132c5c48ba11c02276c5908e5318c63914247816316f633840b98677032e2e346f58a1d16ba34fc425894719ba30f458a4ce191a638044ed8bc909962c045c48ba11b322d6c48b8e5318c6338455f8b21149e2a046098e311709380e0038afb1c062f242658d99149e339c5128b8c9c07318c4e18e02944b356c5124e53957e36644e1852f1ca635242338ced177631242f286771719304e5e484cb13b63664631848f154e304c5128aeb1ab6288c2f28b8c954f16646738aa70b1e2a3c5de4947931a256414b8946929725845b58e011b320e245ca8ab10f42245c5db85d3129635145768d990f42245c55888d317ae34dc6a38aeb159d2f5e57688d3171a2f5c6cc87a1122e) (ReplayFast.packedGroup 5 0x38164688e0499df2e542658bc916d62b2c5ba8961108a02942ae88d1162a33bc5f78cc6916f344445b838907fa3a1a484c909171632c245bcafb116d2cd65db8b3515ca1b24009894e9c0b211470289d8916f22dc5ca89a5168632946028da1160e298c5ca88b7168630145d68ab115e62dc447c89130c3e24e44514ab19562264468f8bb7166a2b9436480131b62344405281091d0d36c655f86bf129d298e5318af31b61298e5318ca4960f2e5445b8b43180a2c1c6d088b7134a35ec5ca8b43180a32946658b7519b6276c5904ccb994a332c3d08d06999732945908991199637fc55f86bf13da17545db8b351be2174c0098be51502287c5868b0116c9332e6528b21172a132c6658df516b135ee5ca88b7168635ec6024a63972a132c5e48b751322298c55f8aaf0d7e27b45db8b3515ca1b24009894e94c723e45318a25172e2d9a68fcab113222b1c68f4a258e4e28924a7c94f1afe3242451c19711452eb65d687a11a0d2eb65d68b791a0e2edc4464b799a2227b455f80a502123a1a583cb710db62c1c0cb8b789af71b6c0cb8d7a9bff37fc5124da19a2226945bb855d1357129c7434b779a222e542658b1516ee26ac6d049db9bea341c4ed89171cbe2edc47f4df593122ac45438df50baa0bc45db8bed0ba62af4660868b154e260255ecdf1157a27046738953156e330a4d2c9a501e237ba4c0c981198537be6f788ed127937be5c08dee927b24f44d2893b157524f65c08dee927724ec49e8af31b6e175465d8365176e174c2788ab1108a2ebc20e8dbf15022c3451e82e9171214fc64a8b0b15e636dc5db85d315022c3442282e9147a14fc64a82f119b22ac44d38abd18b2315c33a8def16f2370c5e74b0b961637ba4d2c9a5108a2e542658d13192638e47368b9509962f244b04c93992622dc4228b9509962f245b589610aba2c545cf8db3108a22a47028b5b176e174c5598abd10ae315c562828b161a23dc6568d049b6723dc5b44c93908a2b2c2ae8b15014a331a689cbc912c2344c70285d519262c846d98e5b1d4a2c3452b8a77178d36c6489861f11f224e45b3c1971af523b64ac88ed15622d9a476cb9509962f244b049a5916e26944768db1166a004c49d893d0baa32ec0f48de0934b2dac6d98845134a1b6c53b8d7a91db2e542658bc912c1324e278893b127a344c70285d519762b941b28c93116e2dac5c088ed1b66341c0488bcd12221a242f389369a272e542658bc916ea344c42289d9814a331c4ec4abb972a132c5e489609cdb38145db85d51cda174c5408b0116192c2e5858cc1157626ec62c4e39908a2b2c2ae8b15014a331a656c1ed1959))) (q (q (ReplayFast.packedGroup 4 0x2afc3aa8b6a9ce318fc3aa8e709923231c5548b6b172a132c46d881318812aa65b5838910892dae5b58ca517fa22dc5548cb90baa26246488ac7136932464b38969116e32444538ab515f622dc4c48aa9197217546ee800b1a562b1c1b88c1897fb22dc6b38bfc96d72dac4c788b7108a367c5ca84cb11b63b440528cc70aba2c524c7cb9509962f244b04ab5916e2ad44ad898f1512327a463c8c7116d259e4b388b6956b2ad445b496992d222de45b8d1119de0ff47434cef871222de45b80db19de32945b58afb121630ac5548a1100162edc4d64c2b98562ddc68884a70aba3a1a615caa9131e30ac5db8ac71a5933be6778b43180a2dac5168bb71c0930165ca84cb179225825a1cca515f634445ca8b43180a2c846bb8abf014a04247434b2196422ddc10588b7122623ec40189390b462422516ca2d108a2b2c4688bef13b138165658e0499df33bc6528b95168630144e08b691a222aa44c789ab16ee256475389ab16ee2aa44c78bc10f2a029455f86bf166a3052753ce8702122afc35f8b351d4e26d46604d779552263c6bb86bf001621bc5938c171452253a660ccc110e927065ca8b43180a270468889ab16ee25645438abf014a04247434a879552263c54386bf16522cd475349ab9a2215744d549ad9552263c4d68ac71369) (ReplayFast.packedGroup 3 0x2112663ccc7194a331c5ca84cb179222dc0f484f11d423a425e4cbc912c132966528ddd157e2e542658bc916ea22d26eec8b7197217546ee86c909fa2abc60a86bf041e365a663ccc7194a25a44638aa913ea2c4c5848c8b13263102554c96912ce231c55488b7172a132c4c48cb90baa27d45898bc919162dd46ae89fb15c22d641078ac714112c264b38b091696132c46d8c8a94ff22dc53f8d40998f22dc5ca84cb1792331c4b084f1131235b4748ce911551331e4228b950996236c66380a51089331e663855d16292aa645b8aa917fa2dac6ee84fd00161b245638d9496d72dac64887ad199132465548c911d0e)) (q (ReplayFast.packedGroup 1 0x32947388cc6994b329453f8e90957f0e246634ca5994a2afa53fc96714fd284e5098cb910e9259e652896712d233c265ccca5197222da652ccc70712) (ReplayFast.packedGroup 0 0x3a4455f898d158e256c45b4ac7852e2b1c5094abf957e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002100040080050000000200020440000002040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002100040080050000000200020440000002040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,73,102,106,113,129,160,162,175,186,200,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b56,b64,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
