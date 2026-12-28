import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4260121)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 55220799) (leaf 649)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 48934106603545)) (leaf 443509318355)) (.fork (.fork (leaf 117111747322053) (leaf 4243805)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4465183)) (leaf 4407759)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 138005287166179)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 42145980485) (leaf 127007486189767)) (leaf 405252596461)) (.fork (leaf 631) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 4243797)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 53565813) (leaf 35736342732825)) (leaf 50403315))) (.fork (.fork (.fork (leaf 455724622579) (leaf 411293131515)) (leaf 114912724066449)) (.fork (leaf 122609976598687) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 137997233135739)) (leaf 4210987)) (.fork (.fork (leaf 70925010313297) (leaf 112713163448397)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 454113813233)) (leaf 4325755)) (.fork (leaf 101716972740661) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 51132995575837)) (leaf 35737953558581)) (.fork (.fork (leaf 35738356211743) (leaf 133606435217507)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 47596229)) (leaf 48699171)) (.fork (.fork (leaf 443643552467) (leaf 4473257)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 13745036271621)) (leaf 48857825)) (.fork (.fork (leaf 461496689413) (leaf 54843921)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4211019)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 51878055))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 467671458581)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 403641787113)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4227393) (leaf 4522495)) (leaf 122608365592731)) (.fork (leaf 129207986053219) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 469416502039)) (leaf 40669405231)) (.fork (.fork (leaf 64328477483107) (leaf 931005867666333557036501762104)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 49993665) (leaf 4538831)) (leaf 26939175854089)) (.fork (leaf 140204713140347) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(incC false 11 23 1 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 29140078338053)) (leaf 69827243729007)) (.fork (.fork (leaf 57056031) (leaf 577)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 52828443) (leaf 4260111)) (leaf 53554823278)) (.fork (.fork (leaf 131403384741935) (leaf 4276581)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1084492905179650891422031331382)) (leaf 54494462076)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 140203907735783)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489713)) (leaf 653)) (.fork (leaf 18143888236565) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 452637237995)) (leaf 4227373)) (.fork (.fork (leaf 107211712913411) (leaf 51484791)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 40266702889)) (leaf 131407277777123)) (.fork (leaf 4432411) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 135805324288227)) (leaf 4440531)) (.fork (.fork (leaf 68725718556701) (leaf 51129505521691)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 52418793) (leaf 48338679)) (leaf 599)) (.fork (leaf 935920755438411884356153589818) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 30 9 (by decide)),(monoC false 8 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 47782756376)) (leaf 80823433846787)) (.fork (.fork (leaf 53017886822) (leaf 68727732084829)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4522401) (leaf 409682322167)) (leaf 136904835801289)) (.fork (leaf 693292364427837485998026178580) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 29139004497941)) (leaf 4587977)) (.fork (.fork (leaf 100617059377319) (leaf 34637770743847)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 141303956299993)) (leaf 990414901474535384244131266576)) (.fork (leaf 136901614297269) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 96216999387271)) (leaf 35737416605737)) (.fork (.fork (leaf 52232775720983) (leaf 54091759734)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 140204444672215)) (leaf 138004616012003)) (.fork (leaf 47834326425623) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1188499817268455151218130681952)) (leaf 70926620958785)) (.fork (.fork (leaf 44) (leaf 871577492225609516479219892256)) (leaf 55777923))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 140204578889967)) (leaf 473980461859)) (.fork (leaf 593) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 55810695)) (leaf 141302345244833)) (.fork (.fork (leaf 138003407790235) (leaf 400688636641)) (leaf 5218380))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 891386950410734484999266664520)) (leaf 4440573)) (.fork (.fork (leaf 53008689) (leaf 112705378295877)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 118210990497927)) (leaf 4301323)) (.fork (.fork (leaf 53330676293661) (leaf 99509896421429)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 66524279136309)) (leaf 50993211)) (.fork (leaf 4227417) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 688339999733882083300511727622)) (leaf 49633173)) (.fork (.fork (leaf 57465681) (leaf 12644987756547)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 53598585) (leaf 85222151577731)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4588017) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4555259)) (leaf 48934106603603)) (.fork (.fork (leaf 4587981) (leaf 4489631)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53221707)) (leaf 4555235)) (.fork (leaf 4424129) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 52238547)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 96210421899303) (leaf 1049843277800703140339202981928)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 48722395174)) (leaf 53332555767885)) (.fork (leaf 58022805) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4342045)) (leaf 4407731)) (.fork (.fork (leaf 70927023349823) (leaf 836910939368709853920291733522)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 405118362349) (leaf 4538849)) (leaf 56892171)) (.fork (leaf 51124299) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 51337317)) (leaf 132507192074449)) (.fork (.fork (leaf 49665945) (leaf 4211031)) (leaf 5218911))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 44531361898505)) (leaf 123709622509769)) (.fork (leaf 408071512821) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 51697809)) (leaf 52822711)) (.fork (.fork (leaf 4292907) (leaf 1262776220732490710621275799678)) (leaf 415857091337))) (.fork (.fork (.fork (leaf 4571561) (leaf 127005338443943)) (leaf 727958917284696619459446849542)) (.fork (leaf 4473315) (leaf 51517563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC false 29 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC false 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC false 26 9 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC false 21 43 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139104933028021)) (leaf 100615985488007)) (.fork (.fork (leaf 18143082831881) (leaf 56875785)) (leaf 4358451))) (.fork (.fork (.fork (leaf 4555263) (leaf 57809787)) (leaf 35737953542169)) (.fork (.fork (leaf 4407767) (leaf 95115071037483)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1138976170883411369896697168012)) (leaf 645)) (.fork (.fork (leaf 422031860505) (leaf 4309347)) (leaf 428072395559))) (.fork (.fork (.fork (leaf 4325659) (leaf 107212249784323)) (leaf 134705544077493)) (.fork (leaf 132505178595533) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4407687)) (leaf 4424165)) (.fork (.fork (leaf 130307497500845) (leaf 4366867)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4292893) (leaf 4489711)) (leaf 53330676293649)) (.fork (leaf 120406926319643) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 53385567)) (leaf 98416693764227)) (.fork (.fork (leaf 47421063) (leaf 4260113)) (leaf 681))) (.fork (.fork (.fork (leaf 48453926946) (leaf 16084304263614980227)) (leaf 70926889394241)) (.fork (leaf 58384761) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC false 25 51 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 132506252353681)) (leaf 132507057627309)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4440501)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 414648984323) (leaf 139105067032699)) (leaf 46843117578)) (.fork (leaf 52232641437767) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 127008962797667)) (leaf 46732801122309)) (.fork (.fork (leaf 4276505) (leaf 52480950366)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 412903940865)) (leaf 1049843277800734667185996464168)) (.fork (leaf 401896743651) (leaf 136905775554793))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4571553)) (leaf 139100905971885)) (.fork (.fork (leaf 51407077454) (leaf 53762445)) (leaf 50944053))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4489645)) (leaf 1188499817268446144018875940960)) (.fork (leaf 413172409089) (leaf 390084141765)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4456951)) (leaf 45501833335)) (.fork (.fork (leaf 4522451) (leaf 30239724199943)) (leaf 4424141))) (.fork (.fork (.fork (leaf 49796268086) (leaf 891386950410702958152473182248)) (leaf 69827243728959)) (.fork (leaf 1223161534459014884902752075886) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC false 19 39 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC false 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 54628696190)) (leaf 35738356211759)) (.fork (.fork (leaf 4342109) (leaf 30239724216359)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 85214097530899)) (leaf 49239909)) (.fork (.fork (leaf 14844279480323) (leaf 138003542139035)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 945862961526514563876414799934)) (leaf 99517413531813)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 22541666164741)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 127008828350631)) (leaf 58383297)) (.fork (leaf 68727597867061) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4473299)) (leaf 54532587)) (.fork (.fork (leaf 397735486167) (leaf 112707257475149)) (leaf 4506085))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 50064736314)) (leaf 58384685)) (.fork (leaf 123709890896077) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 95118829920301)) (leaf 137997233119347)) (.fork (.fork (leaf 53795217) (leaf 48497367)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 625)) (leaf 4596271)) (.fork (leaf 56908557) (leaf 50386929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(incC false 9 18 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC false 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 99513654517813)) (leaf 68727329169461)) (.fork (.fork (leaf 4424109) (leaf 55040553)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 54139323) (leaf 1109252612881106658073752371264)) (leaf 123705863954577)) (.fork (leaf 403507553001) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4407683)) (leaf 57645927)) (.fork (.fork (leaf 124802288099427) (leaf 132506252353737)) (leaf 4309291))) (.fork (.fork (.fork (leaf 4587983) (leaf 46574649350)) (leaf 47601309)) (.fork (leaf 11545476112387) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 141304358969585)) (leaf 35736342732817)) (.fork (.fork (leaf 54663675) (leaf 58039191)) (leaf 56351433))) (.fork (.fork (.fork (leaf 54696447) (leaf 136904835670185)) (leaf 4456879)) (.fork (leaf 123709085556881) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 141303956250849)) (leaf 139103322218701)) (.fork (.fork (leaf 127008828317795) (leaf 7129)) (leaf 4522493))) (.fork (.fork (.fork (leaf 58384741) (leaf 53331750395921)) (leaf 671)) (.fork (leaf 49527799858) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 29 11 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 66528440148023)) (leaf 52883652708)) (.fork (.fork (leaf 51173457) (leaf 4407755)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 467537224469) (leaf 122609439695047)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 141304358969569) (leaf 4407779)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 66524816023605)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 141304224751841) (leaf 464584073995)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1267728283084220674327277469824)) (leaf 53942691)) (.fork (leaf 105015642808479) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 69825498701903)) (leaf 50370543)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 68726792429613)) (leaf 48317141))) (.fork (.fork (.fork (leaf 4424193) (leaf 52642485)) (leaf 629)) (.fork (leaf 4374813) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4260151)) (leaf 124808194449539)) (.fork (.fork (leaf 4530727) (leaf 132507057823917)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 141304224686305)) (leaf 91819355463811)) (.fork (leaf 4497955) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC false 19 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 54893079)) (leaf 51129237069845)) (.fork (.fork (leaf 135805190037703) (leaf 50870140998)) (leaf 4301323))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1049828770395719859609753681960)) (leaf 45631544647683)) (.fork (leaf 66527500738601) (leaf 48502539)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 46977351692)) (leaf 132507192058031)) (.fork (.fork (leaf 4334095) (leaf 70927023824991)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 48934106488855)) (leaf 50010051)) (.fork (leaf 112711552868493) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 49256295)) (leaf 68726792233005)) (.fork (.fork (leaf 4292909) (leaf 643)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 50419701) (leaf 57990033)) (leaf 140200686117039)) (.fork (leaf 1158785629363652716749034520660) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 931005867666333557035696324664)) (leaf 56171187)) (.fork (.fork (leaf 140204578660475) (leaf 33538661785629)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4571585) (leaf 70927023808609)) (leaf 4440493)) (.fork (leaf 138003407855771) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 43354087511)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 112706183635021) (leaf 139104664461493)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 601) (leaf 132506789388489)) (leaf 69827243532351)) (.fork (.fork (leaf 112713566101581) (leaf 47832447000599)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 455858856691)) (leaf 50796579)) (.fork (.fork (leaf 105014032031895) (leaf 426595820325)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 438945358537)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 50467438656)) (leaf 72019286728707)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 141304358904033)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 48682785) (leaf 134702859460661)) (leaf 121510330736837)) (.fork (leaf 53332555767837) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4391293)) (leaf 98)) (.fork (.fork (leaf 136905641205941) (leaf 99517815234611)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 653673446877058986333161201668) (leaf 130306155323469)) (leaf 452368769771)) (.fork (leaf 48856629288) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 683387635040034771392100712452)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 69827243728991) (leaf 72018481422339)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 990405230067978467210733617168)) (leaf 955748349207967563039883952259)) (.fork (leaf 4489725) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 906244044492249402425136169006)) (leaf 99509627953173)) (.fork (.fork (leaf 444985893593) (leaf 130304812884013)) (leaf 172))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 123709085556937)) (leaf 1109271653573455062324326301760)) (.fork (leaf 16079734143533146123) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4292961)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 58384665) (leaf 4260223)) (leaf 54335955))) (.fork (.fork (.fork (leaf 58384681) (leaf 443375084243)) (leaf 4342043)) (.fork (leaf 58384693) (leaf 49076049)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140200686117023)) (leaf 57088803)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 418944475919)) (leaf 4211015))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4366867)) (leaf 53331750412365)) (.fork (leaf 101716973494325) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC false 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 22541666230281)) (leaf 4391263)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1109271653573455062323789299776)) (leaf 51894441))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 39058595863)) (leaf 439079592649)) (.fork (.fork (leaf 56187573) (leaf 50042823)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4555249)) (leaf 29140078370853)) (.fork (.fork (leaf 4227437) (leaf 4374849)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4243741)) (leaf 103915996995637)) (.fork (leaf 405386830573) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 130305886871629)) (leaf 24740152582149)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 443777786579)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 131403384938543)) (leaf 396124676821)) (.fork (leaf 29138736029701) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53332555735117)) (leaf 4342025)) (.fork (.fork (leaf 464852542219) (leaf 1188490447982663666200514658400)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 673482905652448238364382052364)) (leaf 132506789159081)) (.fork (leaf 4555177) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 1247918824308831417896466317432)) (leaf 4309265)) (.fork (.fork (leaf 31339772813353) (leaf 5021876)) (leaf 4309293))) (.fork (.fork (.fork (leaf 53420589164) (leaf 119311441764563)) (leaf 4588001)) (.fork (leaf 641) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 4309289)) (leaf 129208120270947)) (.fork (.fork (leaf 132506789404841) (leaf 633)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 51675545682)) (leaf 139105067163771)) (.fork (leaf 861672762837928402911926845516) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4571565)) (leaf 96217938911367)) (.fork (.fork (leaf 453979579121) (leaf 69827109511223)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 55450203) (leaf 4522453)) (leaf 114912858317001)) (.fork (leaf 128108608643271) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 478275953455)) (leaf 123710025179297)) (.fork (.fork (leaf 411561599739) (leaf 473711993635)) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 4506083) (leaf 136904835915945)) (leaf 118211393167559)) (.fork (leaf 1163737994057491022556762914902) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1124119076801887445271303995462)) (leaf 665)) (.fork (.fork (leaf 134702591025205) (leaf 85221748859011)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 50198970428) (leaf 140204578824415)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 50601672770) (leaf 4227381)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 96210421899279)) (leaf 49305453)) (.fork (.fork (leaf 623) (leaf 57629541)) (leaf 55827081))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53286355050)) (leaf 4407799)) (.fork (leaf 437334549187) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 140204578791547)) (leaf 4424161)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 48158433)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 42817151055) (leaf 124807791796355)) (leaf 4407719)) (.fork (leaf 439213826761) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 72019286777859)) (leaf 132505178546321)) (.fork (.fork (leaf 647) (leaf 66528305913909)) (leaf 48142047))) (.fork (.fork (.fork (leaf 53926305) (leaf 42334217674757)) (leaf 411158897403)) (.fork (leaf 52615425) (leaf 121510599237781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 38521659407)) (leaf 437603017411)) (.fork (.fork (leaf 57858945) (leaf 990414902064898750246649167888)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 466060649233)) (leaf 4530727)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 58384767)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 68725987057749)) (leaf 138005018599603)) (.fork (.fork (leaf 106115691372719) (leaf 737863646672391243276268879882)) (leaf 55024167))) (.fork (.fork (.fork (leaf 54352341) (leaf 87421577420827)) (leaf 52435179)) (.fork (leaf 58399683) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 131404458745903)) (leaf 434515632827)) (.fork (.fork (leaf 4489697) (leaf 53331750412305)) (leaf 51533949))) (.fork (.fork (.fork (leaf 4563499) (leaf 1163730740281207899548793618518)) (leaf 469282267927)) (.fork (leaf 4358441) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4489647)) (leaf 34638307680279)) (.fork (.fork (leaf 48051224604) (leaf 127005338427527)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 404984128237)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555201) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 28 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4538829)) (leaf 414380516099)) (.fork (.fork (leaf 4456959) (leaf 4563499)) (leaf 4456945))) (.fork (.fork (.fork (leaf 47961801) (leaf 43891023967)) (leaf 4407783)) (.fork (.fork (leaf 66526426865689) (leaf 55531042086981)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 42951385169)) (leaf 136905372803303)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 120406926254107)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 22541666164743)) (leaf 111610833232003)) (.fork (leaf 138004481728715) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 134702322327605)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 424985010975) (leaf 128107668906183)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4374837)) (leaf 454248047345)) (.fork (leaf 426461586213) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 42280214599)) (leaf 411427365627)) (.fork (.fork (leaf 575) (leaf 1129071441495734758279226654792)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4440523) (leaf 469148033815)) (leaf 123709890928845)) (.fork (leaf 50026437) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(incC false 20 40 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(incC false 28 57 9 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 133606166782051)) (leaf 51861669)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 125908377215173)) (leaf 54680061))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4473337)) (leaf 120407194820635)) (.fork (leaf 127007083520135) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 4211043)) (leaf 47235773)) (.fork (.fork (leaf 58203051) (leaf 1158785629363652716749034913876)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 72019286745091)) (leaf 55056939)) (.fork (leaf 655) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1143923699357457876775989264462)) (leaf 421897626393)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4260167)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4325757) (leaf 4489633)) (leaf 461765157637)) (.fork (leaf 4588027) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 123709085573325)) (leaf 51320931)) (.fork (.fork (leaf 4276565) (leaf 657)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4292987) (leaf 96211495673871)) (leaf 74225826193411)) (.fork (leaf 4276533) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(incC false 25 51 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 4473271)) (leaf 473846227747)) (.fork (.fork (leaf 52617515) (leaf 827006209981051255601953849414)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 16084238292916330507)) (leaf 4587989)) (.fork (.fork (leaf 53330676293663) (leaf 56924943)) (leaf 52074687)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53689057392)) (leaf 141304358985975)) (.fork (.fork (leaf 48322293) (leaf 4465183)) (leaf 400554402529))) (.fork (.fork (.fork (leaf 395990442709) (leaf 140202833862863)) (leaf 85214231765019)) (.fork (leaf 141303956250817) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 124808731320451)) (leaf 141303956300021)) (.fork (.fork (leaf 22541129293831) (leaf 1064700371882249584611597336622)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 55237185)) (leaf 413038174977)) (.fork (leaf 22541129293829) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1158785629216065251710269030484)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 48895803) (leaf 141303419248833)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 53328528744465)) (leaf 4571537)) (.fork (leaf 4227429) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(endC h 20 false (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC false 28 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1134023806189564056888371396682)) (leaf 57449295)) (.fork (.fork (leaf 4440533) (leaf 58384737)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 402433680099) (leaf 133605898084451)) (leaf 136904298930377)) (.fork (leaf 4235779) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4424137)) (leaf 68725718556749)) (.fork (.fork (leaf 113811198697607) (leaf 58384705)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4227369)) (leaf 30238650343447)) (.fork (leaf 85214097530891) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 460154348287)) (leaf 122606352326811)) (.fork (.fork (leaf 136905775554777) (leaf 4555261)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 35738356146207)) (leaf 423374201629)) (.fork (leaf 4473255) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 138004750229731)) (leaf 47978187)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 70926889590881)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58219437)) (leaf 402299445987)) (.fork (leaf 4506001) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 472235418401)) (leaf 455456154355)) (.fork (.fork (leaf 136901614280873) (leaf 4325653)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 51304545) (leaf 99517816152117)) (leaf 140202833862815)) (.fork (.fork (leaf 51353703) (leaf 140204577906811)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 48715557)) (leaf 53778831)) (.fork (.fork (leaf 4210971) (leaf 47380054034)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4309357) (leaf 425119245087)) (leaf 1030033819615609697566438064160)) (.fork (leaf 931005867408065628105368862776) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 432904823479)) (leaf 55401045)) (.fork (.fork (leaf 56548065) (leaf 46173003905)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 56679153) (leaf 57072417)) (leaf 67627683438675)) (.fork (leaf 464449839883) (leaf 51140685)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 67627683438643)) (leaf 55253571)) (.fork (.fork (leaf 140203907735727) (leaf 1105924)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 461630923525)) (leaf 419212944143)) (.fork (leaf 130) (leaf 141303419363537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4211027)) (leaf 56531679)) (.fork (.fork (leaf 42682916941) (leaf 69825364418639)) (leaf 4407803))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 95110776004621)) (leaf 4260161)) (.fork (leaf 4473319) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 54712833)) (leaf 4391267)) (.fork (.fork (leaf 54762930304) (leaf 135805726941411)) (leaf 5021748))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 114912724066501)) (leaf 250)) (.fork (leaf 99517816021045) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 475188568873)) (leaf 5014110)) (.fork (.fork (leaf 4473317) (leaf 4440525)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4588005) (leaf 1257824460501553204927940493436)) (leaf 445254361817)) (.fork (leaf 52212482138) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 127004935774343)) (leaf 69823350956063)) (.fork (.fork (leaf 70926889607261) (leaf 402030977763)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 15971647750865510403)) (leaf 414514750211)) (.fork (leaf 4432411) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC false 12 24 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 132506789404873)) (leaf 402165211875)) (.fork (.fork (leaf 40132468775) (leaf 69826975031351)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 452503003883) (leaf 119311441666247)) (leaf 58006419)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 114912724082765)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 414783218435)) (leaf 58186665)) (.fork (.fork (leaf 53205321) (leaf 53332555702301)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 55630449)) (leaf 96214716899343)) (.fork (leaf 1228113899115946189564484649072) (leaf 409816556279))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70926889607277)) (leaf 4227449)) (.fork (.fork (leaf 4424177) (leaf 88521357615247)) (leaf 55433817))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4588003)) (leaf 4522491)) (.fork (leaf 48731943) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 52232641470487)) (leaf 408474215157)) (.fork (.fork (leaf 55528894341157) (leaf 1228113899115955198962762645616)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 400822870753) (leaf 767577834835439091427274276902)) (leaf 49930502200)) (.fork (leaf 30238247673863) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(incC false 12 24 4 (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC false 20 40 10 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 4505987)) (leaf 397601252055)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1247920940039705221737177874552)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 881482221023039860632889884708)) (leaf 471027311387)) (.fork (leaf 136905775308983) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 52058301)) (leaf 40134925950981)) (.fork (.fork (leaf 42686259806) (leaf 408339981045)) (leaf 4276563))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 792320313167227029817276104736)) (leaf 131407143362735)) (.fork (leaf 70927023611969) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 26941189365801)) (leaf 114912724033613)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4268551)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4260137) (leaf 56154801)) (leaf 141304224555201)) (.fork (leaf 137997098901619) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 136904298930391)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 53332287348761)) (leaf 4235779))) (.fork (.fork (.fork (leaf 122) (leaf 1242968575382764907675556167798)) (leaf 69823350956087)) (.fork (leaf 55530505150469) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 26 52 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC false 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 400420168417)) (leaf 131407143526567)) (.fork (.fork (leaf 136905372803241) (leaf 112706183602251)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 49059663)) (leaf 639)) (.fork (.fork (leaf 35737416622125) (leaf 4456849)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 53614971)) (leaf 70925010313305)) (.fork (.fork (leaf 4227457) (leaf 29139004465157)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 51681423) (leaf 4374835)) (leaf 53332689952847)) (.fork (leaf 1188499817268455153417153937504) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4972590)) (leaf 51138609226)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 106115557138605)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 35736342749209)) (leaf 436126442177)) (.fork (leaf 4456905) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440541)) (leaf 134705812644067)) (.fork (.fork (leaf 52254933) (leaf 56515293)) (leaf 4342113))) (.fork (.fork (.fork (leaf 465926415121) (leaf 128107668906181)) (leaf 112707257376845)) (.fork (leaf 4424105) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 23 47 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4243755)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 23641312026627)) (leaf 58384669))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 26)) (leaf 133605897429091)) (.fork (leaf 53823291506) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4292929)) (leaf 464718308107)) (.fork (.fork (leaf 50812965) (leaf 414246281987)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 50976825) (leaf 4440571)) (leaf 4456953)) (.fork (leaf 53959077) (leaf 49649559))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 136905775440055)) (leaf 44533509398537)) (.fork (.fork (leaf 412769706753) (leaf 66524279119897)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 76424849481731)) (leaf 4358463)) (.fork (leaf 70927023825015) (leaf 431025546033)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 49485699)) (leaf 4260193)) (.fork (.fork (leaf 95115071037453) (leaf 53975463)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4391269) (leaf 50960439)) (leaf 4473301)) (.fork (leaf 47797941) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(incC false 20 40 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC false 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 440556167885)) (leaf 4424149)) (.fork (.fork (leaf 4407791) (leaf 57678699)) (leaf 53582199))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 55974555)) (leaf 127008023060679)) (.fork (.fork (leaf 57105189) (leaf 4489665)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 43433863553039)) (leaf 127008023044231)) (.fork (.fork (leaf 469013799703) (leaf 4506057)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 57285435) (leaf 1138976170440675999679115264076)) (leaf 101717107974313)) (.fork (leaf 423508435741) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 116008879808643)) (leaf 138004481663099)) (.fork (.fork (leaf 4325683) (leaf 4473303)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4506097) (leaf 53332690001999)) (leaf 51944013910)) (.fork (leaf 4522497) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 52078248024)) (leaf 140204578857083)) (.fork (.fork (leaf 57662313) (leaf 423642669853)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4571523) (leaf 67627817787491)) (leaf 103915996749877)) (.fork (leaf 55073325) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(monoC true 27 11 (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 59930430972003)) (leaf 123709622493385)) (.fork (.fork (leaf 50599947) (leaf 138005018534011)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 451026428647)) (leaf 4325661)) (.fork (leaf 50763807) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 56695539)) (leaf 4497955)) (.fork (.fork (leaf 4489679) (leaf 141304224768237)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4325753)) (leaf 48588161060)) (.fork (leaf 132506789388457) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 679)) (leaf 141304358772929)) (.fork (.fork (leaf 130303739125805) (leaf 50780193)) (leaf 49436541))) (.fork (.fork (.fork (leaf 4489723) (leaf 1143928535577249675704961974350)) (leaf 66527500640329)) (.fork (leaf 130303739076653) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 2698708711537573147103288501221146424141955106)) (leaf 123710025179351)) (.fork (.fork (leaf 58384725) (leaf 136904835899561)) (leaf 4506087))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53332287348821)) (leaf 140204444672231)) (.fork (leaf 4325725) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 7 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(monoC false 14 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4440499)) (leaf 635)) (.fork (.fork (leaf 44964896879) (leaf 64328745918563)) (leaf 4227357))) (.fork (.fork (.fork (leaf 460020114175) (leaf 762606125262424593148619816980)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 45636067449) (leaf 841863304062557166928214392852)) (leaf 408205746933)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 123708011454623)) (leaf 4506061)) (.fork (.fork (leaf 4473321) (leaf 125909316690019)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 56367819) (leaf 123709622460617)) (leaf 99513654485013)) (.fork (leaf 4473335) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 112706183602245)) (leaf 615)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4260135)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 66526963769429)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325697) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 1025081454921766890906921844766)) (leaf 134702322458677)) (.fork (.fork (leaf 99515801968661) (leaf 54499815)) (leaf 49272681))) (.fork (.fork (.fork (leaf 450892194535) (leaf 445120127705)) (leaf 56138415)) (.fork (leaf 841863304062539150880236142612) (leaf 851768033450251791294456725528))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC false 16 33 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC false 13 4 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 226)) (leaf 80814775779332)) (.fork (.fork (leaf 140202833862871) (leaf 53025075)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4358523)) (leaf 4276521)) (.fork (leaf 31339638497305) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 132506252353741)) (leaf 54876693)) (.fork (.fork (leaf 4522423) (leaf 437468783299)) (leaf 53002939))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4555237)) (leaf 95115071070253)) (.fork (leaf 583) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 846815668756404478836625522758)) (leaf 54303183)) (.fork (.fork (leaf 42334217707533) (leaf 61029271330831)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 50616333)) (leaf 931005867666333555936184696888)) (.fork (leaf 95117218521101) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 50223069) (leaf 7147429601283)) (leaf 87420906365063)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 103916265447477)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571575)) (leaf 53152120936)) (.fork (leaf 136905372803273) (leaf 416125559561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC false 21 43 9 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32fa68bccbd159a32fa68accbd058e0bc2689ccbd10220bc25b9cb731979344665e82df197d343e25c8cbc9a1b038c65e4d0b952e32f2684c7111979341e1ae8cbc9a0b22c465e4d0394ea1bcc0774ccd999a0522680c88d060533fe6558ca715ca00dc2f88329066e0acc0d78753196533f666c859514f2032c3078abf197133ee62489830e1e16a46788c4b188a30fc30a84a519f6329c5728cab1896311415981af0ea60dec65984b7066e0f142f884ed059e054c67b4cfb865200dc20582cf066e054c67ccb9719a31054668823099ef158c1184cf192b631146784cf5858620346158c2f12c533ce4ad8cf193a608c2677cb3f04cd33b632c8615094a2e5c01b840b059e0cdc0a98c4319d7158c1184ce994221a541734ce7947e339c5928b27134a14e404684e899cf32944aa811110b602344d28b2b0a7133966538ae5056606bc3a98cb699c33364670859514f2183c0658cc299c7100c018888b02d231bc1c34ce199b216540658b5f05c5337e37b8cd98482337646c8287147e336c66e8b271656336266eccdd06121f5446c8383050e2a6c0468be10a71337608884e912aa329459289a517b62f7429c8a9b0d7e0e0c3ea4cdb96522cb466ccadb194a269466bc85b12a933565ba8aa299a70ca420584a499a3158c4304ccf84c22132666c49b076e04943f88adf0c6603a451281071289332e4ad865913a621846624cc988c614e2663c18f09da1b1c2b18cc5882a30e41184cc399722ffc55f8539050e0232660c28900d932fe51e8cba997b1aec65dc7ef08f532e65fe82e316ba2a6a65bcc81190e32d62488bb5100932ce5db8bb91963124463f8804995f32bc6238982995f0cdc5db898319061242656c2311882260a655ca65195327ac653cae5074532963a3862c9947240c2dd4ca1836616ea64fc9f10b75327633b85ba99371ff42dd4c99891616ea64bc03b0b75325655785ba99271c942dd4c9184e616ea647c5bb089e079a646c5bb145e079a645c5bb05ea079a644c5bb1086079a643c5bb099e079a642c5bb1272079a641c5bb0b7a079a640c5bb03da079a63fc5bb07c2079a63ec5bb094620fa63dc5bb019e20fa63cc5bb150220fa63bc5bb0dfe20fa63ac6230d5931ce12c86ac98e31ea43564c6f88721ab2636c0630d5931ae56a86ac98d320fc3a085ba98cf20fc1c985ba98cb20fc47585ba98c720fc2b885ba98c3261441f4c5f846a20fa62ec417107d316e022883e98b32aec41f4c578e5620fa62ac37d107d314e468883e98a3154441f4c4f89ae20fa626c77f107d312e41f892b0999312641f81db0999311e41f8a210999311641f82e50999310e41f88330999310641f84bd099930fe41f8a9f099930f641f8719099930ee41f8361099930e641f88b9099930de2dd820901e930d62dd83f501e930ce2dd801b01e930c62dd8b0501e930be41f884b07b530b641f84d507b530ae41f810107b530a641f894307b5309e52b86ac984b10343564c238d5a00e41784c218d5a2ab41784c1f8d5a1c8c1784c1d8d5a0dbc1784c1b8d5a23141784c198d5a09bc1784c178d5a1efc1784c158ac203d2609c18d01e9304632b80f4981f0a3407a4c0d88d603d2605c09301e9302652380f4980f1b1407a4c0581ea2a4c49b4c0381ea0d6449b4c0181ea14cc49b4bff81ea268c49b4bfd81ea189449b4bfb81ea213c1ed4bf981ea13641ed4bf781ea04141ed4bf581ea25241ed4bf3876a1ab25f8c3db0b2603d25f7c3db038203d25f6c3db140603d25f5c3db0d0e03d25f4c10f07b52f9e2ea83da97cb0f6c4cc800097c70f6c128800097c30f6c218800097bf0f6c02e800097bb0f6c39d800097b70f6c1c6800097b314340f34bd7826e079a5eac5f903cd2f4e11681e697a310440f34bcf807e079a5e6cab503cd2f2e39481e697930ddc0f34bc78102079a5e2ca3103cd2f0e17d81e69783211c0f34bbf83ce2c6c2dd4bbd83ce1e142dd4bbb87a2079a5dcc1e7098a16ea5dbc1e706ce16ea5dac1e7118216ea5d9c1e711b613325d8c1e70ab613325d7c1e7031213325d6c1e7139e13325d5c47505e12ea605282f0974f29541784ba5943e13325d1c69f09992e8617084cc973f20bc2664b9d899a14dc41f4b9b899a18ac41f4b9984ba13325cbc4cd054a20fa5cacaf505e12e4e32f82f097231f8c1784b8f88e20bc25c6c6cd05e12e2e18b82f09713219c1784b8785e201f43564b858d5e0bc25c1c2f105ee1ab25c0c2f101f21ab25bfc2f112761ab25bec2f10b7e1ab25bdc2f103de1ab25bcc2f1000e1ab25bbc2f116321ab25bac2f101d61ab25b9c49d05e12dc606d893696df1e8c49b4b6d886a24da5b5c05f126d2da6568893696cf1cfc49b4b65872224da5b1c937014603d25b0c6d1126d2d7e49b83ab01e92d7649b890501e92d6e49b858b01e92d6649b853500012d5e49b815d00012d5649b862900012d4e178837f0d592d460bf82f0969f270c1784b4d8c920bc25a5c27f05e12d263e782f0968f11741784b45800228dc49b4b4380021adc49b4b4180020c1449b4b3f812e000259eca4900012cee364800096731d540004b37874a000259ac8ff00012cce000897707b52cc600085f307b52cbe00088c307b52cb600089b307b52cae000863907b52ca6000844d07b52c9e000807b07b52c960008a2d07b5) (ReplayFast.packedGroup 6 0x11c301884d0de20c0c613858d185230ac6168c2f188a040c2ef816918021acc51a8457137a08c44f180a70542190c1bd856300ee1d0c0bc886106d20d6c49189310086250421789b9119e1ffc2fd4e7f9c3a33744184e7d832239ee1fd82469cf31fc4074863315bd39de2d48a949ceb21842d44caf8492054c65784a49ce706441fd83c89ce308946124e6f91ee120c490801d02261b0c0c58427113628242f5812b0166071c1ce83470206091460f855d116a290c25984eb05b20fdc3bc4e6d8caa013c290868b17662eb45ca8d711aba35a437583e502062a3420387a10dbe0e3c2c080a10f6e13cc3ad89f714de08bc7358269073a02cc2f58a091136109c0c586c3022600742d282d9096622d4560830d030e1acc22b8643154e152c26983d29cd705a435886430d66152c26380ff163939a6021843b117e276c0bc80851b1a24342178e45810e2b4c72287c89ccf30a46158c2d0d6628d422b8aa705fa002a732c42b0c2a32bc40d4e61987e393618181d90c061f347104e5f98ca0fe2731cb9d19fe1a3c5cb88af1432398c4578a1904222e7467f868f172e0a3c72f8caf1c9a206c7304e63995a08c472f8c390fba045420a4e61822a10ac4e94e5f8c2a1e64665881b1c6316a43b88a950a0e0dec6428c8b1c61327e21982d7151a0d4c12986990a2229c46328c59193e1fd41fc839f07aa256272ecb251b2e049a72dc609172a26743e08e5984aa29145c24e578d46395655082650e9611fc66f4e5395b62692728ce4f195e12941248cad066e158c4308e4c9c9f311c4c14e4d972e105461d89829c97259c4874e498b4207a2723c69b0251391644083569c8711044264e419c1e389271fc3d5132138f6291814e9c0f2fcc7034e3b9bf2184a71ccd47124d38de6aa81e29c6b078c1e64e33988a08c2718c491100a371433a4e2f854638b64a281f910a224ba710ce21164a26942748ce10a021fc456f863301d2289408389449c572ef42294e298e1e16a44ad87dd0f322a0c57e85071c5220146e28dcb0cea196424884ed190a0f1425b837a9c5331fc645849106f6329c25b8329078a102c27684a50c2a1962713cd57187e0f243be8351151622942fa8d5117d62fbc6124e2580a6222a711cb951a162a1c12a4e21994a25540888ce10a021fc456f863301d2289408389449c3f375454d4e1d94f216542808e1b8fe2251456f81070c6628940744e1997b614e270bc60f101e0b8a70acadf0c6603a45128e13820e2512708c8710ce62fcc6ab83af0e3a38040f14ddf9bbe2c82700c3dd1c020772707cdfd132138361f18e0b82c626a2664c9d50d362b1a66dcb2f1992336a6fbcd9f02a237da704c6731269381e38e81dc9c0b2f7c5f18ce69c0735546124e01942607fa6ffcbf306ca37fc6f58a229bff2fcc63a84e506ca22626fec3d5164137ee5f98c2d1852288c6f5898e9bf3220453d4df7834224926facd8108ca1f5c426869d0ace010a6f9c97b1b0603026f8c14f0a4618c26f7c3fb090137b650983e29bd729ec4408b169bd316842e54de78e3a22626f2c8571975378e440822a9bc31c346efc3d5002537761f585230019376e5908dd987aa2c3a6ebca790c1d375655f828699bf07644b681c319bd37366e68983191e0dea657c983188e320c6448caf1b8a20145da8bb91ba532be3b88507056619d4194840b195d374e2488337194e3746194840a9b9f37144024dcd99ee260a668cc3f188a334267bcc4118920c0c0a088090ec613d4332843b096e0f1467b84ec9b970acc194840b094a10ac30a8a8313062bf46418dc98a0e19d42484dc7846e030c48789670fda2b5c54a85a90cb233c427683c5096e10ec33284f50ec620240a083029b8b2b943a94ca7994e06ba654cca9016933660658cd899bb263466e4cbb854e32ea6e1c0ab14b5370636c831e9b7f21bc27c4dbd8bca087a6ddc403006136e657987689b6f0ecc4894db58b2206fa6d9ca010d0936c6161880c9b5f12640644dad94ea1bca6d5c33d112536a628b81429b4f107c0244da5957a1cb26d1c38111a536862aa81809b3f27143254d9d85061f426cdc45f0115366608689509b2f17441034d9587e2005a6c9c3bf1239364650886949b1f0b4c4114d8d8b3232fa6c5c1c9197d36265068cbe9b0f1a3465f4d85859a32fa6c1c819197d360665f84790d59309e6138cbe9aff086c65f4d7d805a32fa6bdc765197d35e61d88cbe9aef163c65f4d75837632fa6b9c307197d35c665f8853197935be65f84df197935b665f8109197935ae65f894d197935a665f85cf1979359e65f82031979359665f83ed1979358e65f80151979358665f8aff1979357e65f87731979357665f83bb1979356e65f891b1979356665f859d1979355e65f87f70d59355665f84850d59354e3a380889aa31d1c29683da9a9f1e5465e4d4d884a32f26a5c04d197935265618cbc9a8f1ccc65e4d45870a32f26a1ccbd00660bc25cacb951979350665e876b05e134fe53b8cbc9a7b1bd465e4d3b867e32f269cc895197934de28c8cbc9a6b051465e4d33931232f2698c60b197934be11e8cbc9a5b108465e4d2b997e1dd465e4d29997e0f0465e4d27923e32f2692ccbd0b3e32fa691ccbd0d2e32fa690ccbd104a32fa68fccbf095a32f268eccbd01b232fa68dccbd151232fa68cccbd0e0e)) (q (ReplayFast.packedGroup 6 0x1de41fb84eb14862744213889b1d6e030c11b8c2f03b226f471088870f9a2704023884d0de2309c2c68103001e177c50480a7006a1d0c36f815b0b02075c3db80431cce26b41bc86429d6f0c0c72b8c0106f60d6c3a180a70bbe1634378841b08b617344a24e4d846231147264e87941636f47438d03177621fc5eb8bcb1b662e643ef8b9b1a8e34cc49389a71b763adc0ec8e930f9a35ac0ec8e930f9a20846378e8903b22c9c5ba8aa305d212243898b9909820cac0b08a871c6a31bc74987cd10422a1c6da86030186243c4b38ea118ee31ec6468ce51c9e0dec1948a9519da13b41e2877b096e010c21d88bf13b6014c0bc8613151608ac1808ab29d433a4c410869319fe0cdc1678caf031e0c3c5858ea11d56050474c825b01c20b741e2837b09da3a5432c4ea19d262084543869318de3a840c7830f161631bc5ba8b951d2a0dec16e8a9504b63a640a089c1199e309c7458c6f032a06842148e7d01313a2e2488ca70652102c252861513063104118856309da1dec02188bf1596014c0a78523001a1a7460585ac9d4319642768c0106f62a542d4877b19e6010c6308ea09c6b0c0c6228c4b046233fc1678caf0ac613b46158c6f18020dec54a877b1d42010a744cad71d1e1c34257899102d2014a6b5c88b1d6a0c0c30180c3121e259c3f68ad71d1a33fc3478e6518020dec54a8dc70b52191c67989e9079a3a9466e88309d6f2c9c5ba8aa305d212243898d13166e2e545438821164a20dc53387c71b262d6c59482ff1092020c7438b9917362ddc59c84c106560f2c6d880b70d4e340c43f83891b661f7c6a389271b7634cc6e086a5056a17043498bbb177e082c1e185a305ae285c59a89291d6e2ddc5ba8c6f001e11b409e81910aca0d445458225048e0554268805308522c1c45f818708ce115c45a86b309660b642d2801d02261b0c145804f0a421a2c3b68d6b0dd62a343d0838f014213cc3ad89f714de35bc4de85fb0c82134c1e98aa70f6e3a240818c250b02358c53085c69d6f222c66f8ac5029a2c9c5ba8aa305d212243898d13166e2e545438821164a20dc53387c71b262d6c59482ff1092020c7438b9917362ddc59c84c106560f2c6d880b70d4e340c43f83891b661f7c6a389271b7634cc6e086a5056a17043498bbb177e366c10583c30b460b5c50b8db5001e11b440b81910aca238c48b8351151612bc1eb840f09a20e7c6b789bd1d6e35846b18d651ace040c2d78e3501ca1bac1ba82ad12422a340bc8adf003a1e84319811311d203a436187e9144a062c4348201084e009c22d889b036e2824246803502721b7c0ba85810f6e399c181841b0de216342ef82a115ae3a3467f83370ce21a3c732865909da076474587cd1c3a33744184eb799be238c257839f03220d4445583d7164e2dd455186a5056a17043498bbb177e208454385c70d560c941e682ad15be18cc0748a251d6e3a3c56b8e8d1d222ca44108b2716ea2a8c17484890d4e340c2b28a8b09a235bc4de820b0786168c16b870b0c3a1cf4331831b0bb606dc24681390cde01dc47184af073e1a9415a85c10d262eec5df8a17150e2ddc5ca8b391d1a33fc19b86710d1e399432c84ed1d72238c257839f19fe0cdc338868f14e2399434c8659114e13b43d0838f014213cc5768679065e104c3e28e8b060630a46158c2d0d6628d422b8369128224c275cce8b027a0c0c610885d139a1cc4615810308ae190c3598a350352152c22484d30f0e1c7a748ccff066e19c455c868f186639941bd8659152a13b42d48e8b1d213ade3e6810712893ad602386f10b1a177c6148c2f188a31246258231130633fc19b868f1cca33c42d48dd115ae3ace1508e8f02f20d5c545822b1d632acc6b887269ba322bc54a8a1906f60844642828f09221e646538dd110353abe6158c2918de3a546788923008622fc0298991095e1c3412b4ead906a22ea755cb950c8e27046678d7b10623aa666e8ea7879a3a9653c85950a02277c751c071128a059442885b3097d3a8645f8053132212bc38680609d3f214428085b313be3a7625f816500e13a6e1fd81909d3331bc404876309ea05a42b9805302f2264474bc301095e1c345694e95990a323c2488cd39306329c66986149d27337c7108673079a385670a82ac9d2333c41814e8f808e1bc42c685df0fda0a844b38179121e030c3018303060230ac21b4e8d98863234672837b06522a5401b85a90d1e39946794e8b878a22bc50c821103220d4445586030186243c4b38e8b11c612bc19d856515161c246018c05190a323c2488983194e0ca4205881b0f320a3c1188c45027e0ccc6a84e8b86f62a5425b877b0876010c4ed8179135a0c045694e899b02309c1264d6f97f630bc61a8c7b03e135ae6b58d6f18493a1e6d8883714ce02dc260832b07122c0c5d68bb11766349c43f8d331b661f7a742c115143139a663783c5187e355c18186030186243c4b387ed15ae30041bd8a95096e1dec7344e31972e2e7467f82cf195e331c4578e63143204547188c6f078a180c061890f12ce30041bd8a95096e16a43bd843b10c2010c4ed8563117e05e411884b518ae31847128991060210bc257870d086d38c61818c45189208c44c1856313a618544308e3109493a0e6dd89f89d031fb44b3890f018608dc67f82cf195e2e5473f87cd1382) (ReplayFast.packedGroup 6 0xdec19486031d223b1a767ce930f9a33fc1678caf1d9e3ad44454ecf8606180c600837b1d8e13b432c8563046231044c186150d1e222a718cabf0a3a20c2734cb97173a33fc1678caf198e2ee474987cd1cc6222c7348e3108293b361158a8b02d23b2e1ab82569d932f946228e0518022a6c118828706f6158c55f84ed1d4208dc3238ebd0a3a20c2763c0c3121e259c3f68ad7152a0f143bd84b7008610ec4d6806111560d5c1a88a8b01f608ac6b78e818186243c74089669d8b36ec33e4e358e1e248c71a4ec383b23a4c3e68eb919fe0b3c6578b291d863174118856309da3b145f28e0518022a6c143837b157e3a8411b864710623af428e4ec58606180c7508c0106f53b0e5cd81d91d261f345928cff059e32bc0c7830f16163b0c6378c2902d2399c3d24ec38606180c7618c6f1d060d44123816900a53b0e1bd82dd04b63a842768563046227a457183cd134a13a4670850113be01c44a28165097e16cc4288647028220243b184f50cca15cc21d8179096e10bc7454ec18cca050427a8ebf8ec6202275ec49b076e0c84751cea30cd93aee6aa8c6f0b521dec67880430c2a22fc252840b0652329c2488d8113aa0e1c3098991151612bc2848b211d0d3ae66258c8d19ca393c181837b0652180c7508e9199da13b2745c02100853a86061890f12ce1fb456b8a95078a1dec25b8e35808610ec4ed842f02f13a263b1843b1ad7199427a4e6780a635b671f870c9ad3243c2d489670e1e1fb421d8ad713b622bc0bc8923085e010a75bcc331d2a01bc726ccf31ce3248c0214d719d261f3430180c3121e259c3f68ad719fe0cdc62682cf162a32bc1a88563115613b46b88e930f9a180c061890f12ce1fb456b88af1d2a33cc4918043117e01826b8c37b152a1dec02188bf00c135662058ca9018139be54a877b00853ace6178c29008e1bc42c68eb30bbd39ae63788bf070e053c16a86311cdb01bc6068578989f284c44e4d5b896e259c21d8e8193b605e41808eb09cff315c5ef8c29185a1eec35984571aaa03cc2e185af0b8e078432a83690e6a01dc0a6866f102e0c9448b4c9f861e3a6458582dd04b539864e081a110993a0e58a88a5180630146478d5115c63132743c97b1ace0bb272ec34b12d21a4c4418a17164e2dd4551883714ce297c3b786a5056a17045928d8f16b6244424a8d930f8e228459488491cba0bfc0418db11b520ba424487130d4e02dc260832b07960e240b08821150e36d45bb8b95043217843808b371672344c743834b12d21a4c4418a17164e2dd4551883714ce297c35282b50b822c946c78b5b122212546c987c711422ca44248e5d05fe082c1e185a305ae1c2c30e8da909820cac3af8b0310422a1c5ca85e10e022cdc6898a3b14fe231c1388bbb172e2e745d68bb319fe349c6968d331d0639840ec8c9f03b22e5c5ce8cff059e32bc6638bb316ee2ce46898c6f001e04f42508acf0fd221a401381b71cfe39a420a8e3115ae3a0428289170772205c1f2814d1ab61cd432a85ae9cff1f3473f4c9f91161a3c7318e6515ae1fb473f89670f9a243c02380c30de2180c2c683030bbe30fc62280a718021054118874306f6274c742835a9cc324a4562814d164e2dd455186a5056a17043498bbb173a2c9441b8a670f8e364c5ad8b2905fe2cdc5d98d13172a13041958b03175a349c6998d2d1b36082c1e185a305ae1c2c30e8a1710422a1c5bb8b391cc231bc007813d102e2b3c48b87e90a0a21a401381b7193e313c6378b2716ea2a8c35282b50b822eec5cb8b9d19fe0b3c6578cc7115e398c50c81151cda1f746378b75190a322c6478491100a260c6e287990cea2a0c28389190ee221ec25280c10c2a332c4e989230462010c25a8493117e11b473e8e249cdb0dec54a85a90ef621840218563117e08c425a846d0322201c1a882471c49313e56b8e8103b1327e6378b9d17662eb45cb8a17172a2cdc59c8b351a26105461f8d570b5e327c385861d159e028414c838f0bfe1e846278a8d0dd5327e279875b13ee29bc1178c9f17ba2e746ab8c6f1766285c5ca8e6d01ca39ac1348e6f07ca356406a8d7109522b041a88e709ae32f746ab8bb3173a2e5c6af80d509520d4422c890d010d327e7368e6b01ca09a473783e517f2356406a84a90d220d4416a8225104e30945f58d509cc32c945938b75154620dc53387c71b262d6c59482ff166e1a9415a85c10d262eec5d98d13172a13041958b03175a349c6968b9d172e21240418db11b36082c1e185a3142e2a1c5bb8b39166a222c73082d70e16187460d8c1f18462b041868187001e16bc081813d0d66115c3218655159e013c3f4852110d21a2c013876d036e21d424681a912fe11241bc871f05fa16d458e8941098e26e41348041073a0cbc05986790752046c528856b193e1bac6af8d7107ca03942f589211412007444d8113084e062c3614e61916a12cc16c8e6315ae1fb44b3890f018639843f68967121e030c5ef81d90606180c3e68e1d19ba20c2730ce61082a393467f868f1cca030c2d2801d02261b0c16b870b0c3a1cf4331831b042a162415b8b95166e2ce44e9811514323adc5ca8d131ae235746b48d6d0dd60f9408185af193e062c0cb84270142226c27982cb0eb6101c4fb86df14de160411787b702ea399c18186030f9a38840ec4eb781ca))) (q (q (ReplayFast.packedGroup 6 0x27340c38e029d67222c6578c4b172e0cdc62282310ac613b40ec8e05050e33f428087f115be18cc0748b2917ca2a6c55f860f18563a4c3e68d971b522c9476682370c8e3a9442883cd125e0ac40fc8cbf141608cc6d88a07197a04cc5e787df1b82351c6998ae11b763acc75d8c1f952a2b5a65fcbd317b232f2765cc2f185630a4378858d0bbe029c3a185a918020dec1ad8a9512462b5c02182a102f23ac41158a8b135a3b2a738c5a90e1e10ec6178c2b1852030c740890f0456259c54587ed06ae2b5c12b88af135a39c265ec4610fa632f40ab8cbe983736c41134ecf9b2e2c946c78b5b164e220c5ba8aa3106e299c48884951b522cdc10c8b35172a1304195861f04aa1f1c4b485e111422ca46c988491cba0ce44da83710dfa3b3a73fcb0b1d6f0c3c68cc18f195f32bc1678cff806e33fc67283289d1f34b43174ec5859e32bc76384ed0cb2158c1188c4113061854347888a9d73030c740890f0456259c545816913b60d5c0bc8e778602095a718c65909da31bc20782471d0210ec38785a90ef633cc02184b5117e014a766cc2f18523b347404ecf91422ca44108a870d260d2c38081d91d261f347678e6915ae1fb44b3890f018608dc301864706063af45f28e05153638c41434ecf8696076474987cd164a2c9c5ba8aa3106e299c3e388a11b262d6c59482ff1092020c6d882e909121c4c4108a870d2636d43808b991d9e2c9c5ba8aa305d212243898b9917362c9441b8a670f8e22846c98b5b16520bfc260832b0ebe0f2c4108a870d262ddc1a587011672344c0078e770696076474987cd11421c045948eb919fe0cdc1678caf1d86315c118856309da3b145f28e0518022a6c143837b157e3a8430782370c8e3a942ee83cc9d8b0c0c30180c31d42243c1bd89671d2a1fb46798ad70b5238d44574e779cee34846998ec5124d39de5bb8c6f027a2c9c5ba8aa305d212243898b9917361a9415a85c10d262eec1a581d91d261f34592883714ce1f1c4508d9316b62ca417f88490106366c53688d509820cac22383cb1606285c1058821150e36d45ca8b391a26233c73b8c6518ba260c1188e8f1b76024423489270c8634646a389c7179e0aec3bb81d11052229c3d0838f014213cc3ad89f7017a3adc6148c2d185e1acc22b89bd082609dc73f85c30a8607841a883690df201dc44c8c1b183e16bc081865513c61cd4282814d122e205a75bc3030c06030c48789670fda2b5c75b8c8d19ca0dec54a85a919e6185425287710dc20ffc0604eb7915e33fc19b8c4d059e2c5465783510ac6110c2768eb706f62a543bd8e6d00853a3e118898317360d2c0ec8e930f9a1c047478b950e022cdc6898c4b19fe0cdc1678caf0ac613b47598ad7115e2864108828f0f322a0c57e8e6f09c6349c6a38d5b18de30cc6428e95092233c465389230dc2010c06088bf11ca0e1c6f8806e9ab70dec54a85a90ef633c402186151cd612944728d589cdf2efc4428dc318020dec7358e6e9d1f0c0c30180c3121e259c3f68ad71ae23234672837b06522a5467685a909da33cc3bd86150086129473587711b86239437080c11a8e1d3273bcb7718de04f45938b7515460ba4244871317322e6c35282b50b821a4c5dd8bbf0696076474987cd164a20dc53387c71142364c5ad8b2905fe21240418db11b36082c1e185a311aa130419583cb142e20846da8b391a26144473b8dbb18ae249c1188d19138e367404c81910aca238c1a88a8b095e103c268801106d60e7c6b789bd1d1e312c6468ce51c9e0c0c1bd83290c0633b406184ed121e0f146ad4e8f98ae344c67f87f5059e29c465786990ac6229c2768253078a15ac528811b075219e43748ab708aa39fc1818c4d0c06323c061837b1ab6243a73bcb7718de04f45938b751546082c1e185a305ae1c2c288899b071e0ba4244871317322e6c35282b50b821a4c5dd8bbf069607647498b25106e299c3e388a11b262d6c59482ff1092020c6d88d9b14da2354260832b0ebe0f2c5818a1710422a1c6da8b950e022cdc59c8b351a2639dc6378d9b1b3a138c04c8d27032215945d08351151617fc123881f09a211cc0298d6f02362c1c0c38467137a0ea422b88b50d6619e425986e905b22adc2d28455003a170c08981e10d860da414580770e6a19bc0a68875102e2bec1f28bf918fa035273bc885138e370c68c8429124e091c1a88191013239dc7478c4318963234727823106060dec64f8527141e32ac1114c9f91c2327c0a04e8f9d261f346378429132212bc3868e8f15ae22bc123835119fe0cdc1678e8318de10a44c884af1642184c5458509048e0d4431d854317be31146248eaf0f7632446aa8d811d0d3a0e65783031d06063c0a08c9f06f539de33e81b51cc13b3e7678eb919fe0b3c6578ec90606180c600837b1d4213b432c8563046231044c186150d1e222a767cb2716ea2a8c17484890e262e645cd86a5056a17045dd8bbf03b23a4c3e68d9b106e299c46a84c106560f2c5bb8b391a263b3c6dd8c57124e08c468c8d211116271c6ce8e770f9a011c378858d0bbe2dd46148c2f1892312c4c18cff066e1a3c30a8cf10b52374456b82a102f23ac420783510322083c1fc80989cef0c0c30180c3121e259c3f68ad71d1a33fc3478c011cca0dec6798e769d9f3a4c3e68ecf189632346728e4f0606) (ReplayFast.packedGroup 6 0x2a541e2877b096e010c21d89db1c0605e2754c0c3121e259c3f68ad7115e16a4491870f008610ec4ed8e8102f208ac54583571c070c047014ecf8f321f72734ccaf06062fa4061890f12ce39a45cb8bb11772331c1e28ecf186a32146458c8f1d72124440289830876371438786750b52141c665877117cd3b3e1bd8169096e10ec4ed81790602095c4558351032211b46de82db1d9d39a65948d0317762e645df8b391a2639a45cd8c35190a32346478eb909220cdc4c1843b194e3a5438785a912b633cc3ee84b50f3211b4541819115fa0d443708ea91c6139a61bd8169183613b41e284b708763ae463d8e6897cf129430a4be98c061f345f481d8983732bc5cd8c6f0ac608c462084b5130611b4676819119520d441238ea900a53b3e6d48b25078a12dc21d8ecf1d7236dc63d8a0b1cee36c41194ea99b76124c4938d470181384e7098a249cd30f1425b843b01863b3c73b890f12ce1fb456b8a950ef618340214dd19b0225ea5f4ce1d19ba20c2767c0c31d72243c63d896702d21fb44ed8ad702f22a54180877b04ae010c455870d06a212bc0c8863b04c611b40378c6513aa3242759ccaf164e220c5ba8aa3166e086459a8b9509820cac30f825510421a4c6da8e2305d21224389834b03b23a4c3e68eb30606180c061890f12ce1fb456b8ecf18c22fa4600837b152a16a44ad82310ac6274c27683c50ef612dc021843b135a3744181866509ea1d8c40481410c8e1c041a581d91d261f3430180c3121e259c59289a509d2338428087ed15ae39a45cc8b9b1cda17741e689df00e2059425f85b310a225126e8ce6f11153b3e7598883166e086459a8b95164e2dd455184c10656187c12a8a1710421a4c7118ecf195e0d2c0ec8e930f9a0c0c30180c3121e259c3f68ad711421c045928dd1172e331c1e28c0106f62a5425b85a90ef610ec021866513b613d40bc87631012050432389ad0602095c1ab8a8b0f923a7c118856310c210546ab8c731b1a3aa26e8ccff0696076474987cd0606180c061890f12ce1fb456b8b251b1e2d6c593888316ea2a8c41b8a67122212546d48b3704322cd45ca84c10656187c12a8db50d4a0ad42e082e909121c4c353879d016e1dbc53988d5088e0f2c1c4816116062ddc4b485e111421c045948d0317762e64600837b152a16a46e88cff1d261f3430180c3121e259c3f68ad706f62a542d48bbf1b2e363c6de86fd14fe2f5c5e88bcb183632f45f38ecc9ba3374473f81d9060630041bd82dd04b63a4c3e686031b522c947328bc917a62f5450582331b62281c65f8caf078a3ad42768c5d19d532fe25b843b1d7231ec73b4e6583b20c0c5cd8c0106f63a4c6cb8da9172a2cdc59c8d1316522c947328e7f195e31bc16e825b0f9a180c6d48b251b3632fc65e8a0b1b3a2f3c2f382331b6204cc3ef8dc11a8e34cc5708dbb1d8e13b42b18231188212d44c180991d3233b40c8814106520d444e08ca7048e21342488195085139967328caf1d261f3430180c3121e259c3f68ad718020dec54a8bbf1b6e28ec5ec8bcd17ce319462e82310ac613b41e2877b096e010c21d88bf1d7231ec6b88c4d01221724705806e9ccb282c1198db102661f7c6a38927034e349c68b87389ba337445e98a0b111608cc3478db11cca3b1462b8cf29ba333fc061890f12ce1fb456b8a950b522e6c0ec8da916ee2ce46898b251ba2282c1198db11d8a04cc6dd8e390fbd39be67f868f1cc939b663780c3121e259c4ed817906022b4c45583570e1a0d4454584af162a08ac4c88e8100a631ec6328c4c9d770fec18c4ea9810e20c40148ea89d3f27a457183cd134a13a46708e9f1289380e4d682569ba333fc6cb8bd9197a3b3273bc0c3121e259c75c89db17f607c40bc80fb06a222ac0b48e769d9b222c3478e6519e6371c4f48ae30ea2191c1e689a503f2136c274878319c212fc2808cfd82ca01c44ef4be79cfe0dec16e825b0f9a180c75a84b708763ae463d8be69d6b3adc6578cdf18de2e541e2802109da010c2b188bf046227a462b83cd1d32014c1568141048e2b7c32389c106a218cc0c880e9013238bc7214be798de030c48789671b2e3ae44ed817902d20c0412b88ab0e1a0d442578543032203ec18c8583132202646b7805302d6315c2ee83ff0f76279c5f38c1507f932f66cd8cbc9d670d2c5928d8f16b62c9c4418b75154620dc5338911092a2cdc10c8b35172a1304195861f04aa285c41086931b6a388c35282b50b820ba424487130d4e037c05b876f14e6235422383cb071205845bb89690bc222843808c2b1d9e33fc6578c491306076474987cd008e3b2c67886150d1e312c6228c3f165208c42b18861082a2e5c6818bbb066e3a541bd8cfb087625147598caf187e3114118856303b23a4c3e680471d96218420a8b9716522f9454d8e05050e2afc3078eb51b7a38141438cfd0a021fc456f863301d230ac6cb88ad17ae2f446008cfb08763b3411b86471d4a0f341588cbd03f224bc42889449d6b33fc622823116522f9454d8e05050e2afc3078c491306312c61f8c2f185630a40ec8e930f9a011c378858d0bbe2e5459c8d1317762e6419b8bd71796222c75a868f1b7639944938cf11a4216a46e88ad70fda0a844b38179121e3ac4061822b0bee08dc54584af0c8e27041ab89791d4a333c12b83cd184e)) (q (ReplayFast.packedGroup 6 0x2a542d4895b0fba2c9432c84ed078a371c25b86470f56153c4e981d904623104621850f13060cdc3cc840b10363a7c734888a9d87095430f852f06560ad4459863d170a2ea45cc4c1b8a0e32c6243867511fa32c25f4c88b0f66389412383510902051c0944bcf8f6630f419b840b0652329c2488d81199227546c48eb9829e25ec16a86e49c8b355c7224e5d9b4e1e9a5ebc3d5149d39ce73f8eb71a320b7412d80c3121e21ac332843b096e0f1401086c700861054061890f10d615cc0bc8a33154a39ca71acdcb0c2a0cdc2528c811b921dc2701c0c3121e259c3f68ad7152a16a44ad8da90cb2274c27683c50ef612dc021843b0f56276c2a78179060226b4118850f1c0622ac1ab83511516285453d882b11312dde5ca861f08a23962764c0c3121e259c3f68ad7152a16a475980c3121e259c3f68ad7152a33cc2d44c619862300a766cdcb066e32047668e4e9cef206c57e85070cea124473b8c55111627547354e779cee222a718c0c3121e259c3f68ad7115e28641088095186a32146468c8f09220cdc4c1867500aa141c57e8a8301a21e643ee828f12b63aa4445823118c238c2759cdcb066e39446408ecd8c2a3b342484c059036222a601c0c3121e259c3f68c03180a30d46428c8d191e124419b89830cea141c57e8a830f321f744ad85a91d521c3c21d87ab1d02153c2078351114a22246a84c5d995e31740ec8b3704322cd45ca8b2716ea220c55184c10656187c12a88211d6622845948e231d9131766578eb3166e086459a8b95164e2dd44418aa309820cac30f825510421a4c71188a106063174061890f12ce1fb456b88af16ee2e5c5dc8cc71d420dec6428c8b191e124440289831b8a19d42838771094a185466585a91c692dde6578d8f0696228410c8b7511062c9c55184c106560c0c62e8eb3166e2cd45ca861f04aa20843498e2305d2122438983cb16ee1c045eb8b2716ea220c55186a5056a170459b8219166a2e54260832b0c3e09543498bbb1652208417484890d4e340c7598a17164a363c5ad883714ce244424a8e23016e1dbc4b48da31cba3ae42768659179e3adc061890f12ce1fb45f48e7f05ba189c483854e9d73030c48789670fda3ae41e280e10c4e241c2a74bd797322f5c60d84ed0cb2158c737823118ae3b0c4454c1b9d4230041bd4bd797320c0c62e8b391a262f5c7378e9506f63a84276888b02d2306a5ebc65909da3a84600837a9cfb15cc0bc4ceb938221346be8e619cc216b272ece5d19d52f3e1bd8e95991a3a5419b4be993b605e4330842f0a9e010c3d58021096d3ae64ed81790cc210bc2a780430f561dec3874cf98ae613d2759ccaf11062cdc10c8b35172a2c9c5ba8aa309820cac30f825510421a4c6da8e2311421c047598bdf187e31140ec8e210f9a011c7658cf903b22f7c71087cd008e3b2c6788e05050e39bc5948be515362afc6258c2f18560cdc74a8cfb08763ae411b86471d7a14744184eb3995e3acc5938b7511062a8c5928d8f16b620dc5338911092a2cdc10c8b35172a1304195861f04aa285c41086931b6a388c35282b50b820ba424487130d4e02dc3b788d514be0f2c0b08b7712d21784450870106062fa46d18e5d18ba030c48789670fda2b5c5e78b971772398c66383c518020dec54a84b70b521dec21d804313b605e44d6888b195e0c046378e73082a21842b18231096a31542368e7d00a52f3e1a588a1060631746d1870116522c946818bbb19d6049c5cc80c3121e259c3f68ad718020dec54a85a9179e030c48789670fda2b5c1bd8a951b4636a459c8d1302d2306c27683c50ef612dc021843b0f56153c444850f17ae2f4c5ec8bcd197a3aaa5ebca0b17ae2f445e58cbd1d552f3e4458e6f0cb233cc27683c5096e2f3a5f4c3031d662c9c5ba888315462c946c78b5b106e299c4888495166e086459a8b9509820cac30f8255142e20843498db51c461a9415a85c105d2122438986a70ede29cc1e58b7712d222843808e6917d2030c762890f1772259c3f68ad71cc6222a762cb2716ea220c55182e909121c4c5bb84c1065620dc533876f0d4e1a9415a85c1166a086430f8e23164a363c5ad8911092a2cdc5ca82551b6a1a4c4108a171d661c044508969079629cc7348c0106f62c9c5ba888315462cdc10c8b35172a1304195861f04aa3acc4108d8f1c461c047628dbd08da222c0c88e6f06a2196445584ed1c053b161bd8b2716ea220c5518b3704322cd45ca84c10656187c12a88211c461c0476283511156380c27686591cde222a762ccff06f62c9c5ba888315461a9415a85c1166e086459a8b9509820cac30f82550d262eec5df82e909122ca441086a71a063acc592883714ce363c5ad8911092a36a450b8db51c461dbc53989690e02064418c820f08da0a4463283f918a231647628db10466282c6db8c0f07f93ae675c888a9ce7355c6c6890d1c8931763018c5d03b1333e44087b09d572c944d284e919c20c0c33284f50ec620240a0864717362e5459c8d1303b239b471085011b7627043f8892715be348431989a71d56333c0748c271c5e2b2c1488e730b592f3e3d5850f0a9d33ae6d48db11476089c5e88a0a9c6312d462a846d1d3638c262ec7cd1d6b387466e8830997f0b545474e659b8a1854766c675094a141c3b84e038186243c4b387ed15ae) (ReplayFast.packedGroup 6 0x201419b898311fa1e642438b769daf2bf46448ed58a0e201447e8486996f161415983290ee2102c2838337090e19d447e8cb69cd313b468c8659082a30ec61e8e689ce7030c487886b0cca10ec25b83c509da19647418e6f111631bc7398cad99da32b2769cecd0cb213b41e2870f096e16a41bd895b1cb21f72768c57d1aaa08c44c081b913d20184743ce7103c52f2e180841518e636345e54eaf8186243c4b38c35186e39643ee895b0b521c3c21d866513b63a0443581790bee09e425780cd060215f4663c51f1846052a718cdaf1c61395e2e68e569cab077c72a4eb79d6e008267fccff0d1d337e1568cde995f32bc6634e7f9cfe0b7268ccd190d8d3a0e657856299ef32bc67b4dcd995e3732655c387193f383c1764d5b8e1a0f541314e39846e191c75e8b2919ba147470e87cd0c060c0c5f28e1f1c0932c62c28cb09d973b2c4ba4cd1995e2e5c6684e0b95062bf419b4d71997a030274cc3031d8f180c3e64ec598ee31ec1ba4bcb805239125e8c3d50bed3aae2918002979b36e43b38bcd043932f642681b5088139f6404876309ea10bc73e4e69866e372e4c1840b17cd397659c8b35164e388c543861f0a5e0cac15a89a100a239742af4e9f896239245144eb59b86185a72ccc85191a323c2488337130619d43cc8b778a0e318657e8a829d8310ec7604e8b9596390a62ec79913053b0e76188a103b208dc3238ebd1652317430187cd1d1531761818be51c0a2a6c1438abf0a3a20c2745ce1d19ba20c25e7ce7f1d6e0b7412d819f09ea1b54332827908762f3c74584b69ad335a40614e7b9cf61202761c0c3121e259c3f68ad71d86344c59a8b370bc2086462e8c61172a2ddc66286370a8a39625bbcd13166a2cdc5bb832b116636cc5ca8b391d6a344c59a8b3716ee0cac4598c61172a3a7c061890f12ce1fb456b8b350c7a151415a85850a5e0acc71183291732372c061890f12ce1fb456b88af190a32346478491066e260c33a850715fa2a0c3cc87dd12b616a4491870f008610ec4ed842f02f1372e1bd8ea1152a13b42d4865919da372c7284e9f970a2ea45cc4eb59b5e208412a815909120bcc58f8d4f17313b2e40288fd0ff13b0e6898b35166e178410c8c5d172a2ce47618daf1042095430f81590a5e0cac24482b511660bcc31e8b8517522e64718cbad17620012738c0dd02c60f72761cc5d0432178445087011d8639c45cb8d13166a2cdc6308b951c622e5459b8b350c7a151415a8ea90a5e09547118db51d96180c3e68eb503b13b2e1818bdf03b2388476580470f9938c65c28a4504aa18dc65985070ee2129471886030f9a3ad40ec4e3186062f7c61f8c451892076420a82311306388460086150f9a0dec4e98e31008d39c67388ba91a262cd459b85e1043231745bb832b11662e62718c1150de228642c6835b0bbe1d0c0534e039bde22aa73bcdad1add385670a8cde9ce32cdc10c8b35172a344c2f08c5d170a18f415a852f04aa36d471185450b0a3b0c63088a10e0239c41818bdf1896076419b8e211b961f346788ecb008d3b262708669047539c630187cd1d6a0762761cd13166a2cdc2f0821918ba31845ca80c3121e259c3f68ad71d86331431b854504aa29145c24ec39a262cd459b85e1043231746308ec318960cdc6248e711306030c48789670fda2b5c4578a19187e2ea420a81150fba1e645418afd0a0e31145ca8a4504aa18dc2c286751d921244642837a98ab0f543864e65977232146458c8f092220147328982998b22bc50c8b97198a2ee475485a9152a0dec6428c8b191e1244402898311fa1e643fc8a8312ea2462662c2110fba0a3c08a8cc49d5332cc2838771094a16145cb8ccb1b9638d630a8e5099671614243867511fa32ca738cb3704322cd45ca8d130bc22e1431e82b50a5e09546da8e230a8a161463087011b9633c47384c61972a2eac3498c03970a095431e87d90a5d3b0e62e8b950432178459a8d131d86388c30f852f06560ad4459863d170a2ea45cc4ec39d861384334823a9d8731745ca8b5b043225a42f088a106961c046c78b37166a344c5948b27164a215c65d8e5b14ce24443b7849516ee0cac41d88b30012340c5dd8ec317de305c60c8c691306300c6d88a3b18c2030c48789670fda2b5c5ca8db5148a285c5c285450b0a38d4061890f12ce1fb456b88af1432084404a80551b5230d46428c8d09220cdc33a850715fa2a0c06887990fba0a3c4ad85a91d52248c3878da3008610ec5058e811b7a08ac4458231151622fc62a86131c4938d61bd8a950b52256c3ee87991c6a2a0c061890f12ce1fb456b8a950b52256c15983290cb2274c27683c50ef612dc021843b0462310c19b840b1ced318612a852f056a18f45c28ba91731300e6898b35166e2ddc19588b3172a300c4c18b951b6a291450b8b850a8a1614630837b1c6a380a601c2550a5e0ad431e8b8517522e62761cd13166a2cdc5ca8ec31a262cd459b88571976396c533876f14e62e545948db5148a285c5c2845104ea151419584890b0a20ec45980091622340c6018db11d9a0acc19480c3121e259c3f68ad70cb213b41e28e3106f62a5425b85a90ef610ec4ad80430fba274c1188c411886260c19b8799081639dc5414c0385660ca4061890f12ce1fb456b8c0306f62a542d48eb30186243c4b387ed15ae)))) (q (q (q (ReplayFast.packedGroup 6 0x161400480c3121e259c3f68ad7198a3b345dd8ed3196e196421d87ab09da19944ed886b04f215f4600837b152a371c2d4877b0c8e256c3ee89d31a060d34021883119ba3a941e68d551e2e2e6c6a78927046236ec62085a7130227a44c181e30f320f5c590881b06a212bc240899112de048c6714f1788a20cac4598b989a071c046d98d0b04322d345ca863d056a14bc12a8db507de1f0453384f708a20cac534883b0dda3b0c3048cbb10ae223c4b48b29164a0ef468181791b7219842a7810b15e22f2443f8da30c013c3e78781d89e2b3194634865a9be736047218cbd1b8637ca789cc2918561e92778cef1198d3be634d83991df13c4676b888a9e1f38e44184f0d98de222a76bc073193d393e65b84a5085618545418e4f13063b5c19b4f0b9b5e0f7a76dcb97195e0f1438784b70b520dec7328cca9ccf222c34d8e6704623a0c4308edb08293c265cb80c3121e259c3f68ad7199616a454a8c0106f53c1e6d78b1e9e0b191c5ca8ef49e03222c2be890f12ce1fb456b8ee118020dec54a8cf30b513b6e3588eda9e0716147668cb7115e2864108809510363c0c6428c8d191e124419b89830cea01542838f009e070dec54a85a918bb256c67987dd18823172780cafd01a13bfe2d081f49dd714ac30d8eea9dfb154c4264efb8ec620240a083031df330a46158c2d198e3a5c2814ef78daa21ac3b18665101210ec0a08cfb06053bd64188cdd1c3a3a944e083cd1d72327a779c3511516285453d8cc717e2319c778cda710553a2e3238b951062337470e8ea513820f346aa8eb90bba0bb459084af13223a2c1c34e9f9aaa26044f481b91d3e1e9264fcd550d36177464f8052986730cc4454e5199e216a2777c65909da2e1c061890f12ce1fb456b8b9518020dec54a8ea11b8e16a43bd8647008620c466e8e1d1d4a27041e68eb91dde355434d85dd193e3942777c88b172a3ae46aa852b12b6274c3ee8db31996353c5cf82311d1a31042d3898113d206e419b898314521e641eb8b2110360d44257840b0902144c5878329195225bc09f82b3194e030409184fd131636fc6e28491073620146c08d390d3a32f275ccd291af63ae2760cec106053a2e6e18e8a986730dc619869b025212041a886f9048e331c4eb80529ddb196427683c510d6199421d84b718020dea775c179069a010a774c0e11cfe0f141bd84ed1d2a1962773cdbf0fe93b96061890f10d6199421d84b7135a3adc0214ee38cca21ac13c4dcb99521b846538ce509220cdc6418dca97cf2f9c4c14e0d8af2383434e4ee18b4e399a76fc94510a216ca730c0c10922329c3704ceb9b3e309c6758ca7092225ec6b38e609c6b10ac541877115fa129471a4e879b6e262c44288049c2b01bc2048adc9d273a4c7108e1502760f340308d551d0d380e4028c8719123132675c6e10182251467581069ca32e5456380531b862b2c2ee84411ca20f325fdcb95019a26446638ac700a630b46e18acb0bba0c0c22083cd02823946728884c9c8b36143b08e449db7243434d8edb1c493b761bd80c3121e3b740b4857d04f221ac332843b096e0f1427686591cde222a76ec0c3121e259c3f68ad706f62a542d48d0b169a2e5431b82551b6a2e1c76e886b04f22fec76e84f50ec62024061890f12ce1a6c73382311d0613b41e284b70876276c7018179095e0c040668991198e014c61685dd06060f340a086471d4a33744184bfb911639bc32c8cf119e613b44c083c5096e10ec4ed8e0302f212bc18080cd055e095c455835706a22a2c45280fb04562fea733c981100e399c0304edd9cfe096c3328573087605e425b8301078a13b432c8e831cde08c444584b5100e014c76dcd6d15a5380e061890f12ce276c0bc83010e1a21142fb82571d0217f473b4e5998aa095a76cc4b7078a3464734841506521ac465384911b123914486888a9d7318bc4264bfb8b4e331c7588bf117f636b46b78d51091e0d044b74cc99b02275475c8cc89ca3270470a4e979bde1be2723c0c3121e259c4ed8e8102f217dc18084af019a331a61ac33300c139ce6d98db5077a05e46dc86610c36153c060810b13ea2bc2757cdb51d5e2ed45db80d705a22f1465b84a50b0a0acc19480c3121e259c3f68ad71a2639cc061890f12ce1fb456b88af1432084404a8c33186a30dc6458c8d191e201419b898311fa0154243850715fa2a0c06887990fba256c2d489230e1e010c21d86651d0221ac207827906a223cc44584811c8d39ce1bd8a950b5239cc13c8b991736249c6dd8e970856185454189831dae394274bc0c3121e259c3f68ad7152a16a44ad87dd0cb233cc2768c410b4e0f143bd8983096e010c3cc843b11e6206c4ed888b02f231bc0298e9713213abe2c280c3121e259c3f68ad7198a3b4c21d86650186243c43582791d9a19642768db512ce1fb456b8d131d5e0d342be8ed90186243c769843b0cca21ac13c857d12ce1fb456b88af143208446898c33186e39641478b991736353c11889270b4e26046dd83231c06018276cc37b152a16a43bd895b0086274c5cc8b9b1a9e08c449385a7130236ec03088ab06a212040a3896e9d5f3b3432c84ed078a030c48789670fda2b5c757837b152a371c25b85a90c8e10ec4ad866513a621ac13c8ed1079a3a9466e8830995b13b47348e8319592dde6458c8d191e) (ReplayFast.packedGroup 6 0x390c65e85091b8603045458d830b6e03c43408cf29d872aac2a28bc3178e3b0c7214c33985a30bc67d843b1c8d33466e68491194e0ca42058cd106060504404876309ea199421d84b71db60f145e784ec99a3312c66883369cd73adc3bd84b71d8238ce2768e831c65398e6218cf29d1b206c2058e8d066e2ee47314ee5900a340e6cf8c270aea027416d85ad158e3bce71e800c9d73222c63784b500a533162c28cc51c9e2ed47594e419b5608c40dc806118b6222c6378e409deb00a4664c6b115a532be5cb8cae979f33b47344efb8f162a2c3e483d706a218ec6aa8415187630f40148c730d6232446c480869c1b367c613856709ca383274ac1b919e532367278bb51d993bb66628db91aaa3c0c776888b132217742578b2105d9327e6c88b95176a035c4028255191226744c18a670f322b6440d89dd14c6222c13c8c6f193d39064458d5513d20af47208934986b06e461a4c8f991e260c64686151d2a1292745c1411c0a0c0a774cdab13b93bb66628bbb1e062154445802f02d217746378dc3070d33165db8cc499fb12fc67e83cc9ddf0fec0624e9599163a52788ce390186243c43586370f7a3c3c1a58d91169a388c3048cbb10ae2e344ee8a63111609e46378f109d53153c00284c9163d3a5674a8bb5176e201419b8dc51ccb102c15983289d2b399474a4c9d993a3242630c95b13a61f741188c411886260c19b8c610f31300e71a89830c2a129460182ef1d5232da601ce31163e372c6a480c09b1f353458f4cd58a0e121c33a88fd196938e60ec88a11c7220c272dcd91169a342c5ca8d13164e215c65d86091cb63354260832b0e8a187c6c74e5b8c1236445ca8e5b14ce2b644ee820d0bae300a76ec799051d3c163f6811e9d1f3a3c4264f09865600245dd4f0192b616a2747c4051d1d3abe3048d91172a1ef431b8d8f93ba083412a4de58c123792761c13517093c3e4508f0f1d86182465d885713e6161c447821912d217846c788a106961c045a68d0b172a3abc7808bb7174e2f1c12a861f065622cc5cc4f01970e3c040ec8b97195e0f14061890f12ce1fb456b8cc515562ee4731888b02d23c24732837b152a12dc2d4843b19a2199418184f510d61d8c13c880902823c12780c1d90186243c4b387ed15ae3c045a68d0b172a18dc55583d904aa3b747778eed1cde05a44454eed8186243c776857d04f13bbe0618eef121e259c3f68ad71d2a0dec54a85a91c6a372c7378db51dd2096c0cf831d00561a0c5c3888b1d16373430a84a51dee09e434d8efb09ea19942b9843b096e33ec1e28d0109da3a0c5e7834d02f205dc1188981100e1e946b68e24979f13d4332843b096e0f142768e831a323adc774862711161a6c6d98b87179e010c20a85690a562e945cf8ced1062153c0608231065233746218981100e329c19b8e25092238a4123814f1b0233244ea86fb06a20b546b380750902003464f81b512de0f3427e8ea50d3a3bf2745ce6f1116243c74a8ee904b62e1c5ca86471d163bd4323837b1b6a2e5413c886b0cca15cc21d84b719f63adc021834d02f205dc4188cdd1c3a3a944e083cd1aaa3ae42ee82ed07ae3bcc3c54eef8186243c4b387ed15ae2e5432c84ed078a3bb413c8eef069a30041bd8a95096e371c2d4843b0c8e276c0bc81771062337470e8ea513820f3475c8e9f19e53b76600837b1a162d345ca863704aa3b741a68d031dca15f413c4d039a162d345ca863704aa3b741a680c3121e259c3f68ad706f62a542d48db515562e1c6818b9b1cd630cc7378e3511161a6c77082311d0613b41e2877b096e010c21d87ab0cca13d43b188091d2617741e68e0302820c0c6148c2b1cb22fea701c6471d4a33744184e939cde222c770869b1d9a37146858b4d172a18dc12a8db516462aac59280531d26091c3098991029e0d4454584af05aa2c54284870d001a18c40308c2b027617f41818e03134a153c0a084e919c214043f88adf0c6603a45128ceb1b8601bc48a8be899d727047668dc5172a390c5658ceb1c2a1bec7434c338b5219646e38cf309da191c3bd8043186606e41e68ea519ba20c2619c9810b4e018445583510902051c4b74e6b86f6030c487827910d6199421d84b7078a3adc27680430cb23a0c737823111163104403898319da0ca4653849113aa39aa681cb870fd60a7419588b317313c062c28f031e0236cc061890f1da610ec332886b04f215f47668b4d1a162e54681890f1da610ec332886b04f2222c34d84f50afa259c4ed8ecd0cb213b43f687ab05662e1c56b8db518663bec1bd8647152a16a43bd895b0fba274c78281610a761c5c1958a6713da002458086d7177608c46208c4313060cdc3cc8a8315fa141c37086751ce612441a68043199220c46b38cdd193e3a9a681c2550c3e26741958a67001214ec27b87b517762f347774f018186243c4b387ed15ae3c0c2c28ed30876199443582791d9a2e1c7804eaf83b22d346898b950bc23b0c3048cbb10ae220c5c285450b0a0acc1948d0b043218f415a852f04aa09d42448b1108a20cac459888f1b1e22841a5870116723abc6818bb5176e035c1688d6912b61f745bb837b195a3a82681cb390e020d2c4508d8f0bc2086476186091976215c4478b4d1a262e544418b850a8a114419588b304ea12245888d0b0c7a0ad429782551d5e)) (q (ReplayFast.packedGroup 6 0xd7c74789449c6b277471a8cb7103625147208e8f1b6610bc750853b05a235345338841163d3396061890f12ce1fb456b8a9519ba387432c8dc709da191c4e0877b109a3ba40214c339c663a846194e35972a18dc76182549dd3337475283cd1d22251264fcf11176e3c3c1a58d91169a342c5ca80d704aa267431b8a67196e23f456c8ee9193d3c466008f109da3068c52e4f119e22342c5a68b951c72030c48789670fda2b5c1bd8a950b523b44662863704aa36d455589451c6a33947878e5b114220c466e81d90696372c7888b4d1e1e38e4061890f12ce1fb456b837b152a16a47688cc51b221ef44ee8dab155625147378ce51cb62284418834b1d1e37347358615008612946688c751955372e1e68ea50c8e373473586151a02010c252817d0aa6334435a884d190231d41e78835117611142bd8321076e126c4078cb90a3a2afc1438e0506060504404876309ea199421d8edb1b960cdc6f98e290a5604846b84e8f9aaa076466e8a790b2a14043f88adf0c6603a470e8b95164e2c9432389c11d7a2144747851d0b6624bc25f81f902ca0ac403889350cda0f5c3c5832106a22a2c1db88590322031458a87c9101e32e46618395157e13a414389a51c0a11f420c8f1509ce22441998d5f18fa31345cd80290d6231cc0434f119a162d347878e390186243c4b387ed15ae0dec54a85a91da233146c887bd13ba36ac5ca863704aa339473f825b033e396c450883119ba07641a5870114c60b0478883cd1d4a191c6e68ef71cd6185413c84a519a231fc68085531cde222c63787ed15ae33145558e35172a2134721806d024234e44028dc505663acc3708b971db60304733843b13b63baa768c34b114220c466e81d906f6371c3238ea5079a38e4061890f12ce1fb456b8a950b521964276877b1da2010c665895b13a626b47818f0f1b222d341a58e390186243c4b387ed15ae396c672837b152a16a46658c610a0e0764450883119ba38746e389c10c8e3a941e687010cb213b43bd8ed1008626b465889dd09c219a411d8d551d2a0bb41ee8a1301ba1e2c5458a7b07ae0d4450a819110b222944ad89d319e2317453c85950a021fc456f863301d2342c5ca8b250c6e2aac12a8e8f1b6a3a346858b4d172a18dc12a8db51556030c48789670fda2b5c54a865909da1dec02185a9199632a4770852b1d4203046a48e929d1b3a34720894510a224bc0fc82b117fa2ffc1ca8d5108fa106478a84e7023a04ec7784f039e063b62658cb95087a1ef415a8f0319620d7c7014ed19c72030c48789670fda2b5c1bd8a950b520d2c450883119ba07646e386471d4a0f346728e1d138221346658c610a0e256c4e98f0f1cb636445a68b951da23c0c6588121074e390c1af82b5087a27746d58ed899cb0dec73f825b033e0c7401586831c72030c48789670fda2b5c54a85a91e1e22844188cdd03b20d2c6c88b4d1a162e545938b25184e367c6728cc5128a1ef431b8eaf13ba09546d58db51d122d347878e390186243c4b387ed15ae0dec54a85a919ca33146c887bd13ba36ac7378d9f184e39fc12d819f114220c466e81d90696298c4458f11079a3a943238dcd1dee185413c84a50d3631bc6688195158e053c16a800d034216b2744ce891b5638e4061890f12ce1fb456b837b152a16a44a28e6f03b20d2c65e8dab1c72030c48789670fda2b5c1bd8a951cde0d2c3bd84ed1d063b6265ec0431d22191c6e68615094a334463a8caa9d130f3475286471b9a33dc735861500861294668823b1902159c63a8e89060622340be86b5079e20d445d84450af60c841db849b101e147444f81a11986249427483c90efa0f8c4d283511516284c23e8859162a14244d4897b072e36246088c4d15c60ccc2734e899b3e309c6148c2d198e29ec545877d034216b2748cd551b3e309c66e8b27164a3af4428851d0b6612fc0b280710cda0c841db880f1986227c0d084e9124a269458786731bfa24d2788ce6f1c72030c48789670fda2b5c1bd8a950b5233141a58f110cca10ec25b83c509da3a0c76ccd55111617741768b21095e264475c823099cb0d2c450883119ba07641bd8dc70c8e3a941e68d551c72030c48789670fda2b5c54a85a91d2a0bb459084af161e0f5c1a88859114a256c4e98cf11b3e309c592823113d22ff45ff81a11aa22494199847d180e139a679cc4119e53a7e6cf8c27124a10242d64ed19e1e38e4061837b0cb213b41e284b708761994380890f10d6259c4ed834b114220c466e81d91b8e191c75283cd0fda2b5c54a85a912b6274c6c88b4d1a162e543de863713ba09546d58a63069a09e40bc8ed102ee3a7c6794e6d87aa24ca712c88b18de05a46aa85dd05da0f5c59083dd06a212bc5098b15132203747128ef500c23c4c6328c5b189a260c7368b9d19ca10ec19484b71db23a441e24d0186f639fc12d819f063a00ac34189871a02202467d8e889be731fc4268e6f1b963b346e28805024237cc4458cbd0a1227540608a8b1b060ffc2db80f09957355444585dd13aa32aa701cd55109a0484721888b1b8631bc2ee8caa99a731fc6438c890922334c19b4e9395560db46858b951a262ca44268e8f1a7218bc69381211a2e2eec39c81f30c6a1e7271fce3f1265332e5cb8cca9dc321341948ca90566329c6e2849118fe31d440281211be6) (ReplayFast.packedGroup 6 0xd2c4508e3903b236542328e231cd6010c0618e631cde076475084af1cfa21344e08e1d19ba20c2731c90f12ce1fb456b837b152a16a473189c11c3a33744184cbb879a243c4b387ed15ae0dec54a85a9197633143c682ef1cde39fc12d8bbd176e2ed46858b951d2a373430a8d01135a129475284af0e1a38cc181814110121d8c27a86650ae610ec31384b7078a34646648e6908a6370c62e833708160ca41598dc5100a3aa44d48a1307c633446544ea59a0239f442685531d4a33744184e4593822132654c84d0aa63a9466e88309d5315e447885d3047e3aa262ec4ed1d063172734cd19176e35346a58d4502f239a420a8301195231cc72280c09d533aa40bc4cc9974e222c20a890d19913a563238ea519ba20c2679c2b30dc132ee1bd8dc70c8e32ea672c5dd11153a866aa8b2105da17744454e7d984e2c3c34e8acb11153a9e78887d716720d2c4508e3903b236542328b691c4639ac021837b1a1610bc4188cdd1d4e36cc061890f12ce1fb456b8a950b5239fc12d8dc7198a0bbc6c78e7c9d4f191c75381d911423c443eb8b39069638e46ca846516d2388c73580431062337470e842f1b66030c48789670fda2b5c1bd8a950b52342c4e08e63198a0bbc6c78ea109da32ac7418ce49cc7398c6798e951be939ae061890f12ce1fb456b837b152a1dec7358647177a31842768e831aaa33b465584ed1d062c3c0b78c0319a23bea630c3cd1d4a33744184c5d988608c2727c1b911f628a277dc84d13823bea672c647177a20c466e8ea5079a3554676816f161e300c668884d1382387466e883099db12bc59082ed037208c2655c4ed1d0631041184cd1984e1a740af89249807324462182309c47300471c80c3121e259c3f68ad706f62a542d48e231b9a34047888465180621342a987d71b8e18542528cd11cd6010c0ec88a1069620c466e8ea5079a39bc4d68c751955300e6858b391c723c445b487d706f6388c60180c3121e259c3f68ad7152a16a46e38dcd0c2a12946688e6b008636547064e33985230ac12b4e0d935a3832601c0c3121e259c3f68ad7152a39ac0218dc719ee16a473f825b1b6614ac2178c031cfb3a8473e8e3302820c0a77dce1d19ba20c264ec351162a3132711c647069622840ec8e231c72030c48789670fda2b5c1bd8a95069622840ec8f11193a1f5c2328d951df622840ec8f1108ca33b40ec8e39069622847888c9d1cde11946ca8c2719ca1a74565888a99db21344e08e1d19ba20c277dc0430ef613b468c8caf19a63a0c6aa8e6f1df608c462081b913060bb46768b21065212bc6538b0f0922393c613869d032a222a727c84d1382387466e88309c470f347528cdd10613bee6aa8efb082a00a41764ce59aaa2c3c2578b2105da17744454c9d8c8e030c48789670fda2b5c1bd8a950b521964276877b193a33cc7318e951bea270470e8cdd1061327664e83cc99773a9466e8830993b3a9466e88309beb35543eb804308ca36544268c2705da0f5c5908351095e18ec5878df51d3e327434e4f1183b222844188cdd1c3a38e4061890f12ce1fb456b834b0e022d346858b951e222df45c68b9308ee215c65d860919ca2ed45db869304aa18dc7118e4f196e2a546e385a913823174630884d1036141c445848718de05a447e8ee49c4730041bd4ce59802215c65d860903b23374061890f12ce1fb456b8b4d1a162e541bd8a950b523394061890f12ce1fb456b8a950b522d347118a871cba187c4ce86370656299c662800909ee371c3238ea51dda0f32672cce51cde3314445863702d209546da88211c4a16a44a2837b1cfe096c66e8ea50c8e373473586151a02010c252817d0aa6334435a884d079e20d445d84450af60c841db849b101e32e428e889f157e38341438e7d1d1538961e6837b1cde222c0b48e251d4213b47418ed89e2330047888f0f1cb638e4061890f12ce1fb456b837b152a16a464f8e6f198a25141bd8e7f04b6067c18e802b0d061c0471c8f0f1b222d343de89dd1b56342c5ca863704aa36d406b869305a230cc181888d02fa1ad41e78835117611145e38bc503ca2aac061890f12ce1fb456b8a95114220c466e81d90696344c76187011c720dec6d58c330606030c48789670fda2b5c54a88a110620d2c59c8d131d1e39ac0a080431b5639fc12d88091cfa1d8c27a86650ae610ec0bc84b7078a13b468c8e831c822f2c3868b9b124e12bc1188dbb13223ae2747c1d90c8e3a3c6cf8c271aaa1fb456b837b152a33745938b251d7a2144748851d0b66010c25f8eb70ef6059425b8e3300e210ec33689db064205e41db8301101e330c5ff81a109d22694339847d126a0f5c3c58b2106a22a2c25788590322285453d8b0f1e2a331c4928da7180e20ac09d84e69d870f34752857b0c8e154c1908cf71cd6050476183b70086202473e8c271b3e126c4078cb90ec614745ff889f03422afc27a8925050e15cc1e4877d161e339c0bc8351151612bc1808a1514f61c3466382571b4e04ec4154c9f9c72030c48789670fda2b5c54a865909da1dec2d4895b0fba3c445db8c610a0e121c1a588a1106233740ec8dc70c8e3a941e683c5096e10ec332886b0e02327c0218e951aaa38744e089d318ba3c3c72d8b391b222d346858d1305da0f7450980dd1dd238d466e81d90c8e3a941e6843d056a))) (q (q (ReplayFast.packedGroup 6 0x2a6c38a8423030533b654d871519da38627c4c881136e32427c3c881002231326b9c881147235ca7c2c8810bea30927c1c8810e1235427c0c88111ad3dfe44084d09efb22040e94e2b919a38aa7bdc1731c553de63c68e2a9eef03f45dd4f7583e62eea7b9c5c117753dc625d8b989edf2c0c6934f6d86da349a7b5c27517093da62a28b849ecf056476d4f6591523b6a7b1c6371db53d860cc8b609ebf15b45b04f5d842637ca7adc9611be53d661b98c909eaf151c6484f55928e31327a9c97918493ca65648f289ea324645414f4f842228627a6c90f01853d2e4a585b29e93126c0a44cdf95be337a7a2c5571e893d1e4e48f4588c632926d4cd910e1a12bc00985250b613a9e6d28ea69daf366476b4e0d9b7238326ffcd911bfd33166cc8cc49c4736e47114dfb9b2237ea745cdc11d153be66d48ef89b5f36bc0024f439b8609327a0cdb9072d3cfe6d483229e7b36a42814f3b9b5221ca79ccd910b613cde6c88a229e6b36443504f339b2224b2798cdbb0da53cbe688882c9e5b36cc1494f2b9b66064a794cb6311bd3c9e6ca859a9b37366c11c4f259b36181a791cdc10afd3c866d785489e3f370441e4f1d9b5e232a78dcdaf02e13c666d7837499c736e43a44f179b7223c2656cdb90af12dde6d284369ad336945694e739b4a095a743cda500c138566d2862096632cc42734be99b822b82675cd9b050939666dd890897f737043544cbd9b8203c2744cdb915e13abe6dc821c9c0736e42f14ef19b721002749cdaf03d53b866e0839a9d1b37043a64cb19b8610b2781cdc300b1332e6e189949dd736e43b34e679b7200ba759cb9b124d390e6c889dc9def355c0434d719b4a1e92714cd9103b937ce5df8ae89dd335047744bcf984e2f3a776cd9f1dd93b6e5ca82549d5336647544f139b4a3c4a719cda51c653b166d78ec49d6336bc7584e6f9b8239ba6a9cbf51aa538ae6a18e2a996b370465a4df7984e37da769cedb1da5327e64f843e998b2dcc69d8cc49b9714946c88c2d18521b746ff4e3582f2276c4b34ee99b3e01b4154862e9987312c6228ee69d23366c4484ebd8e3a2fcc6744eb99b361452704cd551b3238225e5cc6f131d37666ec89329c830f544054e8f92d62e2c65d4e698a9e259c3d587ec9ca735441fd88a49c331afc18484e91c322cac5938e529c3338647344ed1906a22ec2228ed0994f067c657c25b1cff39fc07083c5195e0ca4653837a9caf395c4a24ec3878a12da599c7431d8f029c601c5df19af16343788cd708b6300a678c17d1a0334046478cf099af011c3e6841b19ad388671087cd0c062f941814ce183b22f746704e2183b22f747104cd79dea0c0a65bc771196e141a5f1cbe31d8e335a5f1cbe3060537560ec8bdb19c339a42808ce099af07645ed8e20994b335c6524edb976e3b6a6e6cbc51b9a183a5e2cbc51baa2ccc5938c32978b2cbc64f8a9a98672b6c6734c9f993e30cc07a89d907b530ce6198937121603d2619c00113f60f6a64fcc9f1866000433f83da986724dc1d680f4993f03d40ce83da9cb737041754cdb9c0a0a1c5f28be30e5e2afc4e48cdb15353b665ef8e6919c214040ec4e8b9a920c4c2bf4bcf9b3e1a726f3cc2d1852379a655c8710ce633da657c4ed195e32ac5e7898299ef36646aa8d9119ee24b265cc6b5079d38966e187e699b333641714eed9a8204845c582609cab041c72a4e5d9b82349468f8ae09adf36b449e8d6e9dcb2fcc637871d03ba0e1c77dcc4f03fd33b655f864e98c3299c3e08b849beb26ac29f832b09120a6c45b826100da2dc45b38b60995318d429f4cd18fda259a754cb7304cd35666ac83369c97030c3f68e4a98bb322c598830303b238843e686030186243c4b387ed15ae2a541bd4f0d9b5230ac61683229bcf31bc6f34dc5976e0cdc5de8bb5100a32446e2863b05660d4419482250816309440d8f0c9b9b2d7c6e681250fe22b7c31980e9144a041c4a24cf18cb213b41e280e104b6067c18e802b0d06261c446880906061d8c67884f50b521994387843a9cd304442748955134a2c946524cc9972e3b34659ccd31b9d32de6598cb69d4b180c13e4e9d9d3a19b26e6c3b7101e0b8a74acc271b3e249270ecc2d185231d435e88989cfb191c11b80c3121e259c3f68ad7152a0dea6c7c2370c8d3bd65ef8e2103b133966138d9f02a2287265ac0751a4223d2653cc8b190a0acc6538dc51969300e72b89449d43148c1f54cf79bbe24d2660cb951b3e2e2c69c84f1198139be2658d67144d32ee6cf8d41197533166778a8504bd371e63782db013a2b1a731cc6f05b629345634cbb92ae34dc3174ea79c6637846744b3d967a0cc2735cd910a822fcc36e8da51c6637840ee4e239b5e30bc6148eb115ba333e667822a9e23300478887d716721c041a588a11c7207646ca846516d2388c735804301863a9c65d8ea71e221f5c59c87010696228471c81d91b2a11945b48e231cd6010c1bd80c3121e259c3f68ad7152a16a46858e631b8e331417789ad1b8e39bc67b8d551cfe096c5de8ea1095e05bc6018d55185230ac12b80dd142633941ee82ec98070c0c0a088090ec613d433285730876189c25b83c509da34647418c03190e339417683d707ba0d445098b1501ba2b4c0308ef50602105462681791b1e352c28780050992153a731cf110fae) (ReplayFast.packedGroup 6 0x36cc66d8c2f185a30a47c68e17022e341483c8eb112fa3f0485690af8a82331a856cb51150e3d8a855c0d71ec642a65c18f78a14f2e2c4b58ffaa14b17641d390a39b9e3722751cea31f1942866008db3185e30a408b8ae720f23b1c7588cf51d76103a84ccf4d1b66312c6178c2918aa2f447588e3512be42646ac509f98920ffc67f509d988a30fc840509b985a30a46378898a13330ac614896516ed425e0b68ca9183622dc7fe4e7b9cf63cf284ace7116b1306e2c285d9074e306a849cdd31ab21f846c18217202a16dc65e50919ca2311461f85d9074e33247418e74a11f191c60f8e4b9c9608da846ce9d1fb9422e59d8f46a11330b46148c6f117e2262843cbe51c0a2f7c812ce1916522cb45979024a10b26b483d5083972e3a0c7614dd99afa25c43658e5b1bb24182840cb9720ff3a0c73a507d988a40da83dccbf1c65363e7a68d8f1dbd41e660f8c02a0ef1e6c7a3503b9666311461f903aa0eb2ccc6228fd31df941ce6178c291b163c82838cf4f188a312476e506f856230da836cc73010a3f92835cbff17fa3e0a834cc391ce9419e56d806b193e3eb2832c7030bb23de2831c6dd1e6541862ba8ff2a0bf27a461b505d98863a0a82dc8651ab141662028ff8a0af340476f4ca39936328c7a04ce198023e926eaced91baa33847c14f95997a38fc1c34dad9fb63e2c5208cd89e5b1a6c0294daf9e0e36bc79684c907123e546d64f2d9e0e36bc2648f2ca0ab174c4d683011ce63ac44448e76a0a73f6c66c50519fba3372827ce0b1d9d413635c8ef0a0972cc41eb4f4b9e963a74824cfdd1c2d411e6bf8feca08b35fc704504396522cb4820cadb1fd52cce6008b32a07f2aac5d587030ab23de46908ffca07b353c8084cd58b0a335281dcb971d0b3f4c74250399b922ee46e750379d063f4281ace131cf13ed655585851f6a372467980251a8a38aa819ccdb1f0d40c66028e6517c32f846e9502d9d3a3afc816502f99e639845f0cc7f1b9d33b66768be10e2a1cbc0c14be197ba2f84673502d8c8e3b7a751cea31fb940ae6bd8ff0a0533fc46ed8e94a04f3f7470b4f4580d614e44d28a9b0e2a0b1444b878f1e8938466c88d991c213d1e0358539134a2a6c2118f46a04b01ac29c89a50e2a012c7a250239a82367c202862e986b369461a502196ea1f643528aa2a03f345c31a879d0e7137465de816314d6374280ecd1701ce265c39c501b9a2e296430c8738a033345c373805b0e71405e5ba86e709822a8a80acbbd110214246e8501398fa220440f80d49d6734540fb8eb2a02334540f28eb2a01f345c1278738a01b2dd41748aa29e5f2d5450d8f2ea0172ef41968dd0a0132ef405c8dd0a00f2ef43728dd09d1734fc7454e63917e398a700cd991afe2fcc6aa8d910a82259470082ec9c9f35546cc8e4e9dcf31e47734dbf98f236fc0d54da39b4630ac4014cef96e6366467750059b6a0ef2801cd9d015940066da8c310c993ffe6a08d9f0f5d3ff66a08d9f00d93fee6a08d9f08813fe66a08d9f04c13fde6a08d9f0c5d3fd66cb85e89fe7367c61385ac9b7b367c6138a1c9cbf36f472f4ff19aaa366449a4e379b3238da7f7cd551b3228a27f6cd991aaa0bb25accd991aaa0bb261bcd991aaa16e2703cd911c0d369e6168da7186e20aa6d6cdad16b22aa27f5c06b0a7226943978f469aa7344444087cb1aa5329656d89a5147e32927f4cb870fb2066c3f54fe7970e0a743f54ef79736058c4df8ef69fcb2e6c29186451ded3f8e5cd83d504f63bda7f0cb9b11021f2477b4fdf973605ec77b4cf1928a07e467886b50f0539564a28e5503f132e64a28cf119713ab61e68ead088a15ea66fc3cd19be03a43194ed19da207627eec1d906420eda7edc1d90a0216527ecc2e310621a2428e4cdd85c620c44078cdc9faf0b8c34481489ccb399419b4ec3882a010c43089229a3310541bd8d191d85395e20a80431a321dea73ace7508293a1674284149d8f0dec2a78ec7152a019275bc37b00863adc25b4caf86f613b47614c1f983e0dea599cb3306b60dea66bc17904f2335c4ed811e9807300c150817899f305e46578cf8994f329c36a82789e0b09e47828cd69d4b0c0c4268ea51cad3afe1818ebf02813b2e765849099e733cc0604e7f9cfe189c2a74fd58f56153a76ec9831dba08c267fc983111633fc30a4ecf9d9e260a7e9c9d304613a0e74182309fa3010c276877a9dfb010c4ad89229a03340477e4b998fb22a645cc4b858fb218f45c24fcf8fb222f27e6c6350e262e62693c63507e6349a7e5c63501613f2631a82b89be7058c08c8df29923058c4648c90989b058c2e48c4c9f8f058c3824fc58a461bbc09f4fc38a4607f46264d518a46209c6a84fc18a46127a7dfc3d5067604fa7dec3d507d231327ddc3d5053d3ee61ea88449f6f039c4a98d269db7039c1aa8eda9f6b039c54e4fb381ce1c6a5ddca59127e2eea7d8ca590e2d3ebe52c8362984b171443e8c249f5b17140e78d509f57171443c4fa98b8a27fa7d3c3fb004637ca7d2c3fb0c7632427d1c3fb0a2604fa598c3fb10b22cc27d0c3fb0b053e7e1fd820e9f3b0fec07d4f9b87f628527ccc3fb0eb93e5e37388b317312d86373829b16c13e56373883a9f2718fc00c8d269f2318fc4ce8eda9f1f20c416283429f1b20c424d851c9f1720c453c8cdc9c33)) (q (ReplayFast.packedGroup 6 0x3e3c4b98ae717ae4342873cc4b166641c48678e0b19b6421c5c98b4921161ef43d68ad921b23a747ee8f8d21cb3ec46828d371f223ff47748bc317753a8e6258c4917ce39947fe8ee91d45438e2e98eb0a1c3336c8248e9d21c23d3466890b9197242c486690cf1f82336c8248af71fae421c6d98e5121ba3f62870c2370c8e3b7a86fcc8f183d43766258c4917ce39945c98b3320e2382c74e90d9155634dc40e8ee91ffa3ab4751cdcf19a633fc01285dd1ab235fc7514fc199723b42858d0b11d3a3f0486dc2370c8e3b7a7e0cf4d19a242e47a68c4b166641c486690cf1c1642c474e90d90f7a36cc6248e511972415c7e0908721b6422c5c88ead19fe35ec86e50dba19a433c7288cb91da22bdc6478c4917ce3d3466d8c4b113e436c83e50dd8bba3a8a83bc8a120ed436e6ec8fd91afa026c6ac4dd999723b4457b8cfb087633446d98cdb189630bc6148c0b180e30347ec811715ce026c71a8fd51ab233d46c387e50d9e3bfc6f18eb11bb2325c7f94dd9989631246ec8f88a13f1a6c79e4fc1a19a433c7288cb91da22bdc6478cfb087631245f38cd11b66312c6178c291816301c606889f1f1e41f408b8ae7013638d47ea8d5919ea35f46c38dd90fca1b3c77f8de31f123fcc64b8eb09d4730ac614909516ed43666248cb717ce3b7c7288647046e3d346688c1f190a322c66a50b198962ccc83890cd219e382c6d98ef519b631247ee8c011816301c60690b1219a3f747a4908719b641248678db30f7a422c5c68de51c8e42b46828f8ca163161465b8be71ca2307c6688f4d046e391444f8f8d20ea2b9c04d8ec719e633d46be87e51dfe3fcc1c58c049c8f300467d843b1dea336c6258c49185e30a47238e5120fa2f9c67f889f18de39147c68237218e434c7a68db51042374c71a8d8b13aa42c2723cc011dea336c6258c49185e30a460f8cd11e9a08dc722889f1f1a41d486390d317ce33fc6da88211ba631bc83c8d8b032a42c67588bd12015433e5998ef519b631146248c3f172e40ec84e8e83191e2f9c60f8cb719a21ef47a682370c8e3b7c74e8fdd20923d24843908b17262e347228de51f1a341444f90ad1d85422e5a48b5f16ba2f945ef8e431e1e422a866cb331dea336c6228c49187e43346478be7196e433c5d68b97176642747418c1f19a23d3411b86471dbe3a7482490a1172a341429281511d8639148588d371b6a42647b650cfa19a31245f38c4b1cca433c6698dd31b9e391c74e90d9219a323c6248be71896433c6e98e6519a6373c7238e9d1dbe191c11b8f4d19a2307c75190cd191e31245f38c4b219e374c7328cd31b9e391c74e8edf0c8e08dc7a68cd1183e424467d843b196e28ac5558db318ea3f0471a80f712be399c6ac854117b2360c7ff909f1a5233fc3f08f94a1b3054482b509996fe3d8a86bcb8b1d7704847fd4fc197e636cc6178c290d7a3ac44be8fc10a823872849cc8f18922f9c6258dd31cca334c6e78e471d3a3b7c32382371e9a334460f8cb9196e2aac67d843b1b6634dc7748b8f19fe3ab463a852520fa045c04d8e351ab21af46bf90929c8f31245f38cb71556323c67d843b1b66336c6178c2920924284682852502a2391c69b8ee916f62e2c7b18de519fe36d44108bf3150e1c7484d907d019a41e45e88eb09c8f34146d98ef5185e30b472282371e9a334485c907d022e42b471a86bd1c8d433e62490cd17ce323c86a8cff19f632dc6d98ef519b630b461490cf1d3a412485090d3180e149460681511c8a08dc7a68cd117e61c7463790b9131e41f437c8ae71d76434271dc15120ad434667a8fd4a19f054482b50d5989631245f38cb9196e323c6d98cdb21aa2df45c58b8f1bca33fc38e8c6f219e434c8248ead21a238ec83250cf997232dc62590a11d3a3ab476f8647046e3d346688c1f1c76419475150d598922f9c65c8ed115ee32dc5558cdb21aa36d48678ffd1a42347c69b8f7917063d8c7ec50d59892435438e8cfea1ab31245f38c8f21aa435c65c8ed115ee33ec21d8cb71556336c6168c290bb23ff468f8d351a6e428474e8ead1dbe191c11b9099019a3f648568cc6a1af149483e50d5989631245f38e65176a373c65b8aab191e3b6473c8cdb183e33447a682370c8e3b7c74e8fdd2092302c6068f8d1a6e34147fe8cff1b8600945e18d591ec62d4c5a88de520460b6c84d8e2d0df204bc7d350d38d26431a868ce9d1dbe191c11b8f4d19a2307c292907c9c7739945da8dcf1a5635146ac88651afe085c7ca50cf989631245f38e65176a373c65b8c8f1b86176467f90cf1c763a7476f8647046e3d346688c1f0a4a41f271dccdb185a30a48248d051ec62d4c5a882db0e3a31bc4c78e3b158d433e8508e9d1dbe191c11b8f4d19a2307c751c52520f9428666d8fdd1f19433686690a11862336c6038c0d1d46394485c4ea399a23d3411b86471d4639446d98ae71d8e33d404f8cbf185630a42a08e72a19b149483a50cb895643266a68f78a18f34145a88f62a18b2eac7bc50c393262a1412f50c19a3e3d8a85fcffd171e3b7c67e50a19ca2428411b8f4d19a2300460f4e478a82391a85ecc8b190a42ee85a8e64a143191c7288cdb180e30348508ea2a16b42d46e950b198023b7c84690b0a173300460f50b79cc233cc85acbb51b9d42ce5c48cc4a15f30b461490aea163) (q (ReplayFast.packedGroup 6 0x2a1c6698de521ae373a751ce51191e33ec21d8c4917ce32dc5558c4b213a39948768fc115ee3a8c86a8fdd1d3a3b7c32382371e9a3d147c790e7210e36ac5c98b491cd635648678e51191e33ec21d90f6a19f38ec29590ce9d473f0457b8cdb20923f5c7ec90dd210d3d16728909d21aa3f745af8b5d18922f9c65b8aab04da32e46258e651f822bdc5f28bdf1a0a34dc59e90c321ba3d147568b351ec63a8c6da8e51213a43547ee8e9d1dbe191c11b8f4d191e33ec21d8c2f1852208471a842f1d6242144be4ea39bca2e2c7358ea30a56356287bc52b21d143766248e5117ce312c84e8e65196e2aac5c98e6b1ab232e429590dc9cd734e47748ffd1b9e009466950cfa19e42c2725cc0102a2392a876d0ed1b6639aa876d0ed16663bd46228c3f21ee2e5c81d909d1b1e3a0c74e90ef21e23b0a87bd0f721a243ec74e50d1a1a243dc8768df3219a36ac6d98ef519b63f747a48c01180e303460f8cd11e9a08dc7228f8d21d641d45738ec720f6027c67a50fb98023cfe60f8edf21e733446ec8646a1d734145ae8e0517ca38645a48dab1b6631245f38cb71ec636d486790eb21c1434687b90ed1dea43be600889f1c97307c7258e449bb33d3411b50f79be62d748668dab1b663f0457b8c4b17ca31246178c291c0a39446478be719f632dc21d90f721da376474e889f20ad37668768df316ba43346d58db31dea2f947028fdd1e92227c70c8e45046e433c6ec50f7a0fa031c8788e9d1dbe191c11b8f4d19a2301c606907b12fa027c67a8fd50eb227bc5738d591c6a3e3c6c38e191e3a2d246888f62a1e343340638c4917ce32dc6f98b5d19b62f947028fdd1e9238645a48f631a0a3e32876cdf3172a43345998c45189230fc8768bad172e2ecc81d8d8f1d062f9c74e8cb7155643c485085251a0a34dc7618f6d037a2de47fe50f1a1da363c74e8fdd1e9237cc624903b17ce32dc84e90df191e31147418b9716ba43345998be51c0a30fc70c90f11b5636cc87b90d121dd43c68788ec2a1df04b478250eda1da36cc73550ed98962ccc8388e0b1be62d748668dab1b6630ac5f28c2d1852381487690ef21e608dc6008647183e423470c8f3f1be643b46258b3320e2382c86690f31802307c11b8647211a2d747028be51c3236ac6d990fb1be643b486690f31802307c11b8647211a2d747028be51c3236ac6d9812d21a23c1287dd0fb1fba43da79fd075037a031c53190c11e0a161465b8c050d36301c6068f3f055e31545eb8e1519ea0ffc763875919e543ee5a48e9d21b243e486790e0a1f336d42e98f631a1a300a87bcc1f1b66336c6038c0d1f1a41ec867809f21c233d42e98ec71202300a868cc2b185a30a46068c0921a142367a48edf211943d66278ac6a1e73d346688c01183d43c60de80c7218143be8768df316be2d748668dab1b663b646158be5189230b47028be721be32dc6688aab1e9a08dc3238edf1d3a3f747a48c0d181238645c98b4921c60d5c4558df91bde3cec782812d21c236d471c8f6304be347c1258ea319f9438e6158c291ce543b686690ed1b3e36ac6d98f2720f604c2860caab17262d248608ffca1db39446f990ed1ca2323c67d843b219a36ac6d98fc115ee30bc6148f4d19a2301c606907b12fa027c67a8fd5219e37648438f8f1202438c71a50ed846e191c76f8e9d1fba43526eccf4d1ca2323c67d843b18922f9c65b8df3219a36ac6d98b4921d242c471dcdb50ba63d8c6868e34a19f30ac61490cea1ab31245f38cb71556312c7328b5d19b62f947028f491f1a38646828d3717262d247b18ffd1dd22f0c6594df39be6336c8248e9d1b1e435466d90491c763a7286acc0121aa394466d90491d3a307c6688f4d046e191c76f50db815e38a2849cdf90f6143567e08af71be6336c86a90931fb137ce66d90491d3a363c66d8df320923a7486d8dd91ca23d3485c8cd09b1f40ec84e90df19a2363a6eccfc115ee336c8248e9d189631246478be71dbe415c32382371e9a334460f889f20fa3f6404d8d591afa3762867d0cf019943ae6248be71b5636cc6258c2b185e30a44f28cff20fa437c83d897d0f123ac46018313120235647638d7d07160ffc70a8e6f197a0d5c4b88d831f113d6e1ff8e149be7336c6f9903b213a437c6688f4d046e191c76f8e9d209137ce7e08af71fae336c8248df31eb639447a68cd11802307a6f9c2370c8e3b7c74e4f5ba10e323c66d90491d3a3b7c32382371e9a334460f8cfb0876312c6248be71cca2ccc8388e0b21b22aac5c990cd1b5636cc6158c2d1816303460490e91bca3d6c83e8a63037a3b8c67f8ffb1ffa3cec34d8121080a34e44f08dcf19e23564432812f1be53d6e6f28c0d1816336c8248e9d189631245f38e65166641c470590d915563f0457b8fd91a6e3ba47fe90231b9e370c6788cd319fe009473182db1ab238f40978f5aa1d330246068f4d1b5630ac6168c29025a3b8c868cf3b055e433e62a8e72a1c330b46148cc6a16330b46148cc6a19b433485890e121ce32e48708b5f16ba43348678fc115ee42c46258b3320e2382c6d98c2f1e923f7474e8c0121b23b7c67d8aab0c8e10ec11b8f4d19a2307c72890d11f1e341469b90c31d5a3a8c5bd8b8b1ec637946da8821210a25f474050d1a19a3f046008c1f19f630346038af72162367c6d9907d1e4e) (ReplayFast.packedGroup 6 0x2fcc41c8e51191e312c62486dd1b963cdc3c081ff1f4a43766278e62a1ef37746de4ec799423c5a84fd09f015e06946f48f369d4741f47518fc115ee336c76390491fae39446248cff210e32e445f90f721ba421a87bd0f720ad3b1e7e08af71fb2336a7e4cfc91cc942be2728f589c4b3bfc802c1a11b7937ae1ff83871ada3852870ccad09ca32427e4c46f0ace42d287bc81d1d5a35ec87b4f77a10a18c46564e978a363c5a725c66b1e7942866b68386a1db390c4478ee29d473a748248cdaa127424c6564e479af62f3a642cedf0c8e08dc7a68cd1183e321464590a2981b3a2442a8ee296b72d6c6068e9d1dbe191c11b8f4d19a2300460f4c0d96b630347238b5f16ba3a8c8768b3320e23bd48508c090a4a392c6828d371d2e3ddc6f28bf31ede37cc29d88b71f922cf412f8b4d1f2236d42a090e11bd638a27b7cc49206233fc81d4f779a0a42b465b8c049d2f312467f907496b730346248cff1ca13c4e2a08e28981b3a8c77a8c0d1c963c4c6f28b5b18962ccc8388d8f1c164364555826d1c8e3a5c6828c0d16be2d745ca90ed1a6e2e2c6f98b3d1fee408c7748ef904be04d46898b4d1ed23d8c5e38bbb1eee3c24102901d052e3dbc8028d491c493c4e7238e971a0a2d6c6258b3320e2363c70590d9181a43cc75190ad0a4a41d25adce471d2e303475190ed166641c477a8c4b189230242928e4b16b6391c6068c011d2e3bd47518e4b1a6e34145af8b5d21da3b646178c2904da430c59e8cfd04be2d347b18db50986177484a8f131aca359c1ab8df91bc642bc790882120f12d6e65b8be7207641d47058c1b16b62fcc38e8bcb059237a47144b5b9a6e34145ad8a8716a23d9476d8f911f623b1c52c85769d8f02a420e88011be63ffc7758ef106622f642f68ec7161a400a763cdb705013a5e60690a11d3a3b7c32382371e9a33446008c1e9df33b7c32382371e9a334460f8c851df130367238ea3189239445f38cb7181a3a5c68290ad17960b246f48c091c0d3a5e6068e51191e33ec21d8c4917ce32dc5158aab189642747328e471d4643b48508e9d1dbe191c11b8f4d02a2415c84890d71dd63bc46d585971dc63cec84f8e9717953cee55590ad1a4a347c7fe8fff16fa2f648328cb2981b3a8c292907c9cfb02740ca838b216d391e7238cdb20923a746008e7d1dbd40c6599907118960e9c2ec90309df3322c85250bda17a3cfa874cfdd1f193c1660f8f049c8f3a8c7e08af719b631247288be7196e2aac72390491fb23a748748e511d3a3b7c32382371e9a36ac6478cfb087631247518c2b185a3be42f68cff1dc630346048f3b034a37a47034ef99d46149483e50e99bca149483e815121d2415a84fcc2b185a02bc84f4e479ca231245f38cb715563a8c7e08af719b6391c6f290491fb23a740a8852520ae41f4874d0911be72e2c69b8ffc97972fcc6168c290e3a2f2a723cc491ca22f9c65b8a2b1556312c84e8e651d4643b47e08af719b6054429290491fb241f474e90571a6e42447448eeb1ffe1c0c5ec8cb29d47336c7518e4716ba2d7c6008c1f19a23d3411b8647211a3b7c8438e9d1fba41dc7c650d19a163d8a878d0f513c1391e7518cdb20923a746008c1f19a23d3411b86471dbd43365af8b5d20ed433e68688211ec542e677a8e45046e3d3485c8cd0a1e7437c8798ede9d47336c6248e51191e2f9c65b8ea3219e2d745af90cd1b56391c8789087181a3024868889f20fa298c67f8df319f610ec6258c2b189230b47a68ee31e7643a477c87f313c234346278e351b8e1af47c44df3846e191c76f8e9d1fba41dc7c650d1a1e2415c74e8fdd16be2d7466d90771f1943c65af8b5d1ca2312465c8fc115ee3d248468fdd1a023e3c8618ead19fe35ec87850e998de30ac6168c291df23cec6da87f31ec637e45a9898e9c8f43348678ea31c8e421c4f2907d113e433475190cf1c8e421c4f2907d1ca2323c67d843b18922f9c65b8ef519b6391482b82371d3a3d347ee90e9085e3e3471a8821218d391e6248e5117ce32dc7e08af7211a340444f907d1f1e43ae68290aca19b433c5af8b5d1d4631247288be7196e1ef48668b4921d631247288be7196e28ac3de909d1972312c73290ed1f822bdc66d8c0b1c8e42b45438d051dd62f346e18dcf19a62bac67f8d5921a235f47c78f8d1fe6422c7ee800d172238f4756821718de37ca868ccdb20ae3a747ee8f8c9c8f39446478cfb087631245f38cb7213a3bd466d907d113e391482b82371d3a3d347ee8f8d218e391c41090d0a1d737945c68e431e1e2cec12f50cda19e2d7c5ae8ea31ca2312465c8fc115ee421c7a4908d1fba34047c790c31d5a35ec8788cfe9be70b6c21450d1885e38d2878c16921ed43be7f98ddb20dd433e7518fc115ee336c8248fd71d3a421c82b8fd91ca232e440e8ead1af6433c624816919fd433e8679094a1ef177484ad0951e2539c65ac8e711ae1433e6248e510bba33fa83bcbe517be41da7d5c53107160e1a793c21720dd439e82b8e9c9d4739446478cfb087631245f38cb714562aac625909d1cca43b46158c2d1b3e30346048ea320fa424487390d71dd63bc48608dab0b2e421c8468647046e3d347718f3b034a3eac79350e79d4641f47e08af71fae421c7288cdb1f822bdc6248be7196e2aac8488b931ffa34dc7ec50d781ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334c6e98dcf20e6312c84e8c491ca22f9c7328cb720063bd46f290a119a6373c6e98cb318de28ac6478cfb0876336c1cc86532012362c66b8c0ca0e72b1c34d8c0d1a2337948018e51191e33ec21d8c4917ce32dc8568cd71a221af48394c0da0923a7476f8647046e3d348828c0c99af28ac54390cf1cce215466b51079dea37948018c491ca22f9c65b8aab189642747328fc115ee05a48838ef51bca400c7288c4917ce32dc555909d1972312c7328fc115ee43fc74e905721223cec7eb908717263ff46948d351d5a085c84a50ff9dea37948018c491ca22f9c65b8cdb1fba41248568d051f19441e6ac8cb3220e3a7482b8e6b1e762e4c7eb9086a20f31247288be7196e400c77a8de519b63f7482490ad1a0a3e3279dca2b150e3cec7334ef5989239445ad8ec91dea43d467f4ef59892394467f8b5b1d923bd4728909d2006441c6248be7189643fc6ac8e25059236ac6168c29198e36d41a48e65196632dc5158c8f19f610ec66d8c6f1e8a371c5638b531eb21a6c35e8e971dc638d42cb895f1de13a5e7a682370c8e3b7c8468e9d210e41245318f631a1a335a725c69b1c953d166168c2918de263c16488131dfe313c6de8863158d43fe77a9107189239445ad8d7d179e003471e8cff21af36ac63783ff070d3bd68838dab200639446478cfb087631245f38cb71556312c84e8e651dea30ac61690d71ca2312467f8e51220e36ac84e8cb9189631245f38e6518de43fc74e9057171643347a28405024234a469a8cf11b9e3ab415882db042e30dc7078ac6a1ff336c7ee90491e922d745af90ff210d435e6ac910b1c8a415c11b8e9d1e9a3f747a4908714c633fc7718c6f0d362b1c1238def0cd63cf26f5cc2b185231bc6f551079892394467f8ec916b643d48834cb395d627d465950f598de1c745e58dfb10260c4487a5107a00639446478cfb087631245f38cb714561ef4625909d1cca2d6c7e08af7220e389425890d70c8e08dc7a68c6f1d2e33d48818b5b034236f41e4877d1e9a400c7288c8f19f631245f38cb71456312c84e8e65185630a47578bcd1b6605a47ad51039ab2440c775809b1f1d3a5e7288ec921ae191c11b8b5b220e389416484b1200631245f38cb7145642746258e651f822bdc6158c291fae421c74b8d59171a36d47758db302d239ca5c6cb8d191e33ec21d8c6f1e9a31245f38cb70f7a30b4614824321622d4c1cc90eca20736d41a680d71c6a440c6e94eaf9b6a035c6488dd2979b35f46378cd108762f347578dcf1b6e0b6c6818fa7073225c47ea8ee29d2f31bc0b48e96a1af31247288be7196e1ef466d908d1dbe33d474e90489dd72f347758dcf15d6334a883d003189239445f38cb715561ef4625909d1cca441c67a908d1a022e2c84890cd21ae3d140908d211a3e373c7b190a919a5441e8018c491ca22f9c65b8aab1f822bdc66d90491d3a415c8488df31fb132466368e3b9b06405286ad0031ca2336c6248be7196e28ac7e08af7179a026c7ec4fd5929e3f527a2d003189239445f38cb715562e2c8488ffca20b3f0457b8cdb01363f6274bcd7d179e003471e83ff070d43368018c491ca22f9c65b8aab21223fea850c70317562bac8505003989239445f38c4b213a41f48018bd719fd44268848e64a14335147bc50039ca231248018cfe9d471b7428d8f371e2e37a429e5093985a30a48498cc6a00741f45ad9003189239445f38cb71d4642846f290cf191e33ec21d8cdb219a3a5c6d9907d117e31bc7518c491ca22f9c84e8c8f16b6312c3cf8d5921c23f7474e91051d4641f46248e5117ce32dc5558c4b213a39947e08af71e8a39ac7c78b93210d441682b8e25069244146e38f58a19b38d47a682370c8e423476f90871d3a3f748668f8ca14341f445f8e51191e2d6c77a8c4b189230b461490a1200643548508e971b6641f445f8c6f1d4631247288be7196e0f645558c4b213a39946478cfb16b63b6473c8cd11c760b244098df91f52389462787b11cc62b1c1c38dcf1922218c4ae8dbb09ca3d046e884ef182234ac6b38d5f1b063f547488d5922161bec68091071dc143567a682370c8e3b7c74e8fdd21aa391471282c90692331c6e390aea1433a5c83e8b5b200631247288be7196e3a8c86787bd191e33ec21d8cdb214210bc83e50a19c6a3d3411b8647211a3b7c67a8e9d041a3f748638f8ca1c32d7c5ae8cdb1e923e3483b9086a2172e2c7354e97a0fa22fc6378ea3189239445f38cb716b63bd466d8e9722163d3411b86471dbe3a747ee900321c23d3411b8647211a421c84e8e5118922f9c65b8aab189639945c98e6b21423562870ce451c4a14f47c68cad1b6a431a74bd07d117e312c84e8c491ca22f9c7328b5b185a30a474b88bf1ca2323c6258c49102637e462787b11cc6438274bccc709ca374c5da8dcf1cc638f43188e969c7722fc6378c8f19f610ec6248be7196e30b46148cc7131e2d4c71d50a187fe4284871510b98922f9c65b90cf16a2323c67d843b16b630bc6148e3b199e38d2884c315052a42d25ebcbd71cc9441e6998e2ca20b00f4881cd8b2011333e6568ccf1d6144066568dd1135143fe83b8f8ca1ab3a8c728909d21a943f64d48c6d1b063742867cb51219d33d68438b8d2117422c8434ea3a0fa3a8c7288c4919ea33fa5ebc9d5149a42d267acb5b2007) (ReplayFast.packedGroup 6 0x31246168c29155630c466382c90df2204c6fc8fa9189e1ec47318ac71e823384431895d182237446b38d5f1d2238b479d902296db370c59990711ab637945ad90f5180a2d6c6ad8de51b8643d46248b6d1dea356c5f986dd1b86300485c8b5b166641c46258c4906ca372c6fd8dd31832307461080251b8a35642958ea296db33fc83a50f199b6412477a90fb1d39328e1588cf69c4737946e190f520613b6e70783869ab72ccc66d8c45189230fc6ad8b972076363c7418be71d3a32dc7ee90491db631246ad903b17ce32dc3de8d8f1d3a336c8248ef5191e423c85c8e231dea356c81d8c8f18922f9c65b8cdb1b1e3a7482490cf20f22d7c5ae8aab1fba2ecc5d690b9194643c46da8b6d1e1a31245f38cb71b8603b41368e9d1fba35045ad8cdb185e30a47c68d371eda344c12f8b3d1b66333a786cdf31f1943c666d90c71f19388e84590871b5604b47118f049db73b0c8568d051f19356e77a90b916b62ccc8388cdb1896382c6ad8edb1dea43ec8788d5b215a341466d8e9d1fba3e3276dccb721b23a747ee90491e92300476d8dab13ca17b460290871e1a3c1276dcc01150e2d446258b3320e2382c86c8e9d1fba3d2460d8cb71db62a1c5a88cdb0a763e446828f8c9db7387436e8c051836436474e8fdd1e9238745f98ef5183e33447a682370c8e16145ad8ed918de1c7479b8b17002607fc6fc8dfd189e379c7938fff217e3b6c5de8cd505b617740294edb9b9231fc35e8ed520f22f646868e671db602a2793ce791a5234e46968d3519e638b47938cfc9c3b422c8438b9321c540fe5d58e2aa1c71eb456c8fb121c63e42878cef519b6412487d8e9c9e1b2fcc84f50e59d7a3bec1c34d5b966641c46ad8cb7180a312c59990711c16356c86c8e9d18023f747a48c49196e2f9c83a90e51b563bd45ad908918de4374843812d1e0a051c34d90f11e193cee74e8fdd19b634dc7c650e39a3e3ff26adcef51ab643ec74e4d5ba1ca083466d8fdd2092431c7c64e2398023bd4867907916b610bc0a38e231b6a43046e18f171ab6438a67acd371fed3cfe6008f3ea1cb312c59990711c163bd485c8b5b19b631248728ef516b6336c6258c49180233d479d8bf3207e41d45f390f319fe3a74637871d20921b745a890cf1e6e41e43c08b1703fe37e46278e1d1bce374c6708db517560b6c7b18ac71a4a370c7bc4f3b9dea300484787bd2172336c84590491d3a3bd476f8647046e3d3460f8cd0a1cb32dc86c8be7180a3a7483a8fdd20923d245a890dd210e422c5c987ad15b243947c65089949a275466a503f9dea2d6c59990711896328c85e8c0521bb0d945f98c4b189230b461486dd1bfe3cdc3c081ff21ba3382651c36517e63bd45ad8cdb189631246168c291d3a412436e8b51186237fc79b8781162e37a474d8ce11bf214f403488991946306404c4cf599ea40fc77a8c01211133d677a8c010f7a33d479f8e9ca1133b7c32382371e9a307c668503f9dea42e45c58cdb1d3a3f74824903f18023bd4867907917162d6c599907117e6174c8448e9d1fba2aac66d8f3b21a63e32844cc0521120b246f48ebca07f41d481f90d31f1940fe6248be718962aac7328e9d1fba336c6698dcf1dd234dc7c64e6b9bbe3fc279dce9d1fba336c6258e651ba631fc6e78ee91a6e3e32847d08f211933d666d8fdd20923d2467a508ba10e2e4c8454c319862307c87c506597564192883caab1ffa3fec6908d3902423de48174be19cca0e9c2ec8be09f832e3c69a8ee89deb312c6248e51213a2f9c77a8fc119fe43367328195013a42d2885c2a31d29402673286cb0cba42d2801d0a11ba53f067288b5b18923f048018cff20b71c7463786dd1bf5400e7288c4919fe394484e8c4917ce32dc62590031dea3f045f98c8f16b61c7436e8f370f022c5c6fc8de7192e374c7d290a120b53f067288c4919fe3f046f28ef5189239445f38cb71556312c84e8e6520123a7482b8b8b221643346ac812110ca373a804ccdb1fba41247a48b5d16be421c83b8f8c9f83400c6248e5117ce32dc7e08af72012279446e9087220e3f5a804cef51b86400c6248e5117ce32dc5558c4b213a39947e08af720123a7482b8f3b1fae421c5c98e6b207e35646e987e119fd40268018c491ca22f9c65b8cdb1fba412454390c71f193bd68018e51191e33ec21d8b5b18923bd46f290091b56279446e85ed19fe37647288c491dea3794801900911ba2f9c65b8fc115ee3f5c8638f8e9bb3421c5f98dd918922f9c65b8cdb1fba41248638f8ca20f431c7c74dd99d3a3b7c84f86471dc63762804cc491ca233fc5ad9009220e42747288ef51c4a142c1648c4b18922f9c7328cb7200637948488d592142334c6e78dd319662fcc38e8de7213e36d468890d4a123441c8048bf316b635f45e7800d1d421b7479950099ca2312467f910717e6400c6248e5117ce32dc5158c8f19f610ec84e8c4b1cca2d6c637871d20123a7476f9057213e191c84882371e9a3b8c36e8f37162e07fc6fc8c4f1bce2b1c6da82db20e6399a804ccdb1fba31247288be7196e3bd46f2900320922a1c8638f8ca0e721546e751079892394467f8ef518de37948018c491ca22f9c65b8a2b191e33ec21d8c4b213a39945ad8cdb220e3894285834920e62d6c8838e25069231bc0b483ff070d41ce6ac90a11966)) (q (ReplayFast.packedGroup 6 0x3d560148f549c9f3a540068b0f1d56393c7f680291f79405e0b0835f202e2e1278dcf1b1e42198473b4c1d9d323c9a6f7c1511bdd40e65db9038991b00948514ecd9d9a2edc6464c8f991e307c6688f4d1c422f8c74c8dcd1c2639e47ed8dd71f16410c6198ce708fa22845b58bf30a8238a458b80131bfa2a1466f8d550ce6382471b8d610bba3cf467f4d6f962e378c3c08f9d1e4235bc78d51079af63fb2742c3351d093ed66978fb4a0ef184c1c34fb5940a3aa2871cc6f204712d402950f1a1e23d346428cd09df33be47f94ec3972e3b0a7b7c4051ede408a78cce771e3130663398ff0a087410c5978e1e990b300460f50ab9d3a409a711c673205537be6bd8bff17fa06848218e9519ce00343398eab2055435e6008c1ea1e343c46f790d69cd72fcc2a08e6b1c5137be74c8e131cf2300460f8b331a0a2d7c7108be31bca3f6c6eb90431866339c5a6847d1bde2dac5f98a8519be15047008d550ce638a47118781162e004c0ff8de91d4a378c6fe8fc70a7a29045c58e091c6e35846b28d671aee06e42ee80291e7a39547c3903118f632046438b9d155614ec75a8c8d1f2236d46088e4d069a300c1808f20982314947a08cad1822294c5984e4b826a3182711c1511c4539ee5718e7a9ce737847394def97c638e46194ecd996e16142158be71d9a3d446418c8917723b2a646c5851919435e74c9034a0ab10bc82a4e239af633da7a7c7931e9e090a6fdcd5d1bf53d3e2be8da69dbb310c76e8f4e9d7737240128cf29a2f150467450139a2e404a847cc6f211d3ec609d82ab166140d681a8f04a167386c7824f279bae40d47ed4f3d98d2318c7c24e1d95b63d1a5b6c1b51da940c669690229bf70e847484ce39e2e0d1467150f19d32384c73c8fdb1f153b0e77e86591fa630e47614e7b86662cc27d4cbad17663db26e8c1b51b9d42be63783869d471b745f983651e6e37a429e8ea3215e32b2782cfdb19b1422e7fb8f6f8f223fe287acd291a6a382467e5043a086387a79dce991b9a2dac6eb8e131cf23f6a5b5d04319d9420e5998c45187e420a616c6c1210d356e611842896b72ea48085079869a3d8a870cdb520293bd677a8f3f21c21b7483c8b5b1e6a3a7466d90491fba3e345af8b5d21c2356c76c81ff1bda37dc6bd90c319f9371e5f981a10dba3cdc0ff8ded189e33946e38c2ca0f31504870503d975240f2885cd75221543e679a8efb0e6d37fe7a48fdd21f63a72616c19519a9328e6bd85dd1df22f3a847c1690bba0e1a870cef521f6336c74e8fdd21c2412277ccef3070d346e68e8d1b1ed1356e77a8b5b16663b6473c8c45189230fc85c8d5b1bca2e2c77c8b972076363c7418be721be32dc6688aab1e9a08dc323908f0dba2fcc6518ef51ab6423c5f98ef91b1e3a7436e8c4920762f9c65b82ef19b641243b890df191e2ee45db8bb317622eb485c8d4116b630b461483651bfe3cdc6e48b171b9e37e46638db50ba643e483c8b7f16d63db47498d391b663cec8174ca39d86328c6f28dc321ea3dba847cc491df240ec5f38cb715561ef46c78e9d19b641243b88ef5191e423c6228e8317722edc5cb8d5b1bca42e45998c2b185a30fc843908b1b563c1477a90b919b63be46c78e9d2092312481d8be7196e1ef4647908f2116421c6e88dc31f5233fa782cec31982298c8178cff1e0a0ffc637869b0cd639ec7964ef99df22aac65b8d5b21e21b74599907116b615046fd8c6f18093be677a8d5b21e22fcc77c86dd2062300460f8cd11e9a08dc32390b91bca2e2c5ad8ed91cf2328e7fe8d291a5a34d47168ca319f943c68788ef51df23a746008c1f19a23d3411b86471fba3d245b68b5f16ba312c59990711c16356c85c8de51716336c76c8c2b185a421c70e8dab14c63c143358f3d1df23a747ee90311dea356c85c8de519b62aac6f98f8c9e7b161465b8c0518de1a6c79e81a513c239246278f271e5a425c6dd85dd19fa42cc7c64e1da1e23be474e8fdd1e92421c5a4903116da3bd485c8d5b1bca2e2c8458e1d0e8a1eb406b8fb11d763c22818cef91d3a30047ee8f4916da43c46258b3320e2382c77a8d5b21722d6c6158c2d1b8640c41d385d909e2306c711902f0f7a421c84590d71b56298c1238f051bde392a77ccb6d21e2312c59990711c163bd485c8d5b1bca2e2c86c8ef915563ff47fd8d211a3e04848558c8496db3bd485c8d5b1bca336c62490fb1d3a3f745b68c1916da3bd4600908f18962ccc8388e0b1ab642e46f28b8b16b631246168c2921c636ac7da90f11dea43ec6008e9d1fba423c66d90771f193ed684386dd17e637ec6ff8f37170e1e0458b8fa51bf2331c6da8dcb1f6a441c7fe85851a7233ca60cd07517ce32dc5558df31f19372e2958f3b862a3a8a6e8ce9d1fba3bd46ad90b91bca336c5558df31f19438e5b68c011dea356c5ad8b3320e2312c6168c2921c61b745f990dd06ca37ec6ff8f37170e2c5c6fc8cc71b6a174c83c90c91809438e5b68ef51802423c87890b91ab637945c58d41210e422c5a487450f5a2b648718fb11ffa37447fd50c9996e43246e94dd19a3a048409a8c61178e3c225b6cef51802423c5b6908721e23bd460090fb1d3a3f748478cdb1f1a41de5af8b5d20ed3ea677a8d5b18de36ac5a48c01183e33447a682370c8e43ec85c8de517162d6c76c8e791896) (ReplayFast.packedGroup 6 0x31247288be71d9a427477a8d9518963e3c5eb90b520fa35645f98ebd162e37e46f38bcb192e400a7c7cef51b2a3e3c1ff90e49f1f3e3c625909d189239445f38e651d9a3eec77a8d951ab232bc5f98ebd162e37e46f38bcb1b6a3a9c6d990bb171e34d41ec8aab036a3fe45ea8cb4a177373c85d8cd2a0b7416c5a2cb4516823da282dce511d9a2dcc5a9816d19de311461f825f167240447418e74a1cb31bc8724f8f9f76336c7568fdd22063e327ddcfbb1dea336c6258c491f1e42e4680909d1ca22f9c76f8f271d3a391411b8f4d20b641245b4909b1972426c625909d189239445f38e651d9a28ac67d843b1dea36545f98c6f1666427c86e8c4f1dc641f456385ed19660b6c7538dcf1b66425265ccd591b221b741ff8ee4a13731247288be71d9a427477a8d9518962f5c83e90b51ab242846e98bf31d7a325c58b8df9213542d673288650fc242d277ecba91df93e3e5998ded1dea36547988ebc96673bd46ca81ff0dba3cd2798cef51b2a1e0479881a11b793cc66258c49032a02746704fbb9dea36546158c45185230fc5f98d171d4e004c62a8fbb1ae214c479850bb9a8a2eac0128f789d8f264471e8e6d0c623b1c7374e1f9b0631b47ca4caf988a30fc19a907e9c973d6c775825e9beb32a445b81671a8237d47258ff8980330045cb8caf20ba3a0c62090bb1c3d32b66008e1e9d9f32b47674e859d0a2cca726ce4d16653a8e6008ea29d6f300475b4d1998023462602cc051d9d3b467688f8e9d5b32e47564f5798023d5a7accc011eb13e966008fa49f1330047c44fd79da23f5a5c6cc01195d3f667688fd89c17382c7674c1f9802307a67dcc0119f53bae66d8b5d204d3d6e66d8b5f204d416e77a8d9520b543a614490269d873b3c65b8ec319a940e67678e0b1cfa30148048d58a19b43340ca809d20713abe75790e8979b2edc5dc902e9d5f3bd466d808f204d440e77a8cdb1d2f29048134b5396aa2d5c7b650ab99b63bd40c2808f20ae42aa79fced91e7e33f27a2cecf17e63bd46ca8c4b0dba43740d08f37180a07fc7e48ded19c940f6589903ca12b215470150ff8d623f82836cd8d20d93cee6378f3a9ea30a8c7f94efd9a8e0cd41f390109f6b2e247da4ccd999a32f2619d025186530c60e58bce9bc321c47438de11c51304660b865a98a7396c6298cbc9e1b06146f94e778ce638da758cb89066a3ed25e8cc6d158d3ee67dc8bd11cee3ac25b5cbc516d5300e6eb8f4b1cf23f6a846d08d210d387e6578be70cb133b67ed8bff17fa375c5978ced1c3e40a46734feb9fa2310c741507197c6388467390431d323c9a841cb9721063b7475a4ecf88563b3c6208b3320e23ad47e98f009d9f2ccc8388eb51d9e3c02768caf719723b42597cb2d16522b6c5978fea9bdf2f8c7108c2e999b3f842db4f4796be40b681690269e97384c75f8e4496ef2ddc4dd8e86990b3f4432c8e83188233fa76ece571fa243f661c8e8299c7146c6714cad996e370c5b68cad21fa3012865cbab219537367b482291d512db62c28ebb19e631fc5b64c5d99e635246e48ebb095640fa6a6cd4d207d41ce2f68a2b1b8641cc73e4e3197e614941b28f36981315045f98d17181238a2839d0a11d1241cc6e450599a5a41626d7ce311b5d322e69c8ee91ffa00947844df19be232b275aceb51916307c62e4f3997e6150479c4f6f9a5a3dba62eceb518ba33447a68be31c4237346688f4d1c422f8c5938c1d1d32410c673847d1dba2dac66b8bf31d6a321c6448a85190a435a6e6cc3320863a6456d8dcd1e962d746668f469dbb33447a68e38a1e3383c0294c8f8a4a03b479a50d79c26337a66bccd71f1532163398e249d6b3ad47a68c8519a13ad65fe8bff1d6a30cc8218e991e4d3ad66008eb51e9a307c6684ec3832a3012882cd891fc13cee45f83869d6b3ad479d8c1d1d3244145f98ec31c2639e47ed8d0b17fe2ff48218ce709fe2ccc86b8c8f21e215047148781162e004c0ff8e9b1f3a378c6fe8c551dba2c9c6f78cdf150a3e2a76ecea5171e337c3398ecb1c6e36b42ee81b90052313476e8c05196e433c8568c0320aa393275acf3b183a3a648828bf31d86384c73c8fdb17fe2ff48218ce709fe2ccc8788b4f191e15047148781002607fc6f48e9b1bfa3f1c29e8eb51c262c9c6f78cdf150a3e2a75acea51d6a2a147c54eb599be19cc7008e09184238dc7658dad1a5239542ee81b9005231346408edd1d6a3c346088c311df93c366408d0b169e3c3472685e7215a3d4277eccb718093c366d68ff7155614ec66a8f91150e3c3477e51059d9243c2814c1a102a240a2606c08f150e3d9a761ce991e0a384c73c4f3b9c723cea77ecec31df9335e70d8fdaa1ab2ea47b45031971640c2712c5411c49323685b8d391ffa3ba46464d1195de27f47c34c2fa08630ca827cd991a6a42fa814c6731af640a280bd04319cd38967148f55802637a46fe8e3703723d52765cc6918ca11b26eccc6518d235543398f3d0aca11b2708c67310e22fcc38e8e111c0e37643c08e37057a32727a8cd41169e344c5938c811dba3d447658e251756405c7fe4efd9dfa30bc82750919bfa004c6e24e25874e17647654e4f9af6393a6eccdfd0026333e4388e28985f310c7264f0d988239326e2c8711e6930860d68d771fe13c861d385d91e1130d62588e87186a))) (q (q (ReplayFast.packedGroup 6 0x3ad45948b271a6a2e3c5b9816d196e32a445b8fcf135635046f2900d169e3dac5c38bab17523b347848c05190632047748ef51c1639d46c48bf11d6a34d45c78ca9116e3ba46ca816d09f60c2c7fc8fd116da22fc272852b1d9d2fc67b082891fa242242728bf1200d372e75a8b9720d330ec77a906917cd3b1e6858f929beb2ca45938d35171e3f3c84b830b05123d82879d07502da32dc769907d1daa3224656843b1ad63afc3238edf1d3a3f7465d85851b922ca45938fcf195242248798be71bea2f0c75d849316c63d846858b4d1ece11945208f8d1d8e2dac61180ed0a4a372a6facba716522c9c69a8b731be943ce7d98f709d8f36542958aa51d8e0e1a83ed07d1c1532ee63f8c811daa382a769ceb51a6a2e3c65488b702da32dc2c289ab176a2ee46648ee902423bb47698cbb1e4210ec602907d1c1637246798c831dea2f9c7e8849321e541f66238c4317cd43ce83a8d6b1d7e191c76f8e9d1fba370c6ca8f8d154a43cc66e83490c2611948358de91b8a2daa65dcb29164e32a445b8fcf197629047b050f398da2a941c350dd900e23ec8478e0f9c1e38da67fc08f21593f4e8508cb71959369e7be8df918ce226278dc97d05f23c6a68ccc41188634645cb8d59195934364108d0d1e0d346661c8d1897e324343588fe4994b2dac821834b049632927e2cae306663f126facb8b1b3e37d26e3c71d02a2371a772cd911dc93dbe5c58f6e981b2d446828c0c9c3b327c70e501d9766407280fcb57203d406e5d9901aa01f2ecc807501996ae4062809cbf92025319e6338bf11b4d3c067808cff1fa52f9e7808be71fa542ae67f86589deb2f9c32c4ea38a4a3a8a763c3151d8d387e3f08e1ea1cb1c748724d1797e6345a83ccd0d20f1430623290c0a0b32e2c82c4d4d89563532866d0cd0ee132463f08c90a0832f148204e3f90ca2a442f787971c7e39ba83fc7d71ec52fde5fb8bf91d2143f65c690fd1a3130f675a8c3d188641fa61dceb51876310483f505d971a196482e8e831ba631045f34ecd9d6a16147668dc90cb2382c61e8e749da716147694f019e023ad683a8eb4999334e40da8eec98930a240c28fd8a0df35dc8375075a0ea31246648ef51b2a42ac86e90f320fa42e283ad07519922fcc77a8d951ca231240ff8ded1e61394636e8f369893312467f8e51183e33447a6823719b63c9c6c78e9d2206312467f903b20ea33246228f451b1e3a747574f459e8a3932881d1031c8941d66648c4906ca1c7467f8d8f20ea3a7475750f3988a43ca664ccc9185a3a746c78ef517ca38145ef9087117e31bc7dd8ef51b2a2b2c6515087a0ae421c2328a411da24092843cef519b63f5c7ec8651210d33266168e9d188a3324879ce4d20fa43ca6c7cd8f1896312467f8c051ca242f27c7c2db1f1142e674e9103217133267c78cc8a0c72fcc8314eaf9d5e336a855ccdb1dea42ac7c68fd91fba0a2487350df9a723fe286acd1521a93eee7dd90df1ca237fc8438f3f04960d2c72590fb1d39437e7dd90df1f76427483e8f8f1991437e6ff8f3f21be43ec8438cd11d3a3d3471c824b1c953e3e77a8be51c0a2f7c7c7509da13a31245f38c4b16562f5c67f4b2b96562cb476690d919f610ec6228c3f1eb63b7c32382371e9a3ddc2178e35207a3a0c73a4f779dea36546258c49135a3ddc84284e50c62338c7ab4f5b9f763a747ee8f491eb6421a596cb2d1f763b646628f4d046e191c8468edf1d3a33f41a58e4a998b3eec6258cd1183e42746628e851dbe3bac83e909321863ab46808caf207133166688c1f213a36ec6248be71f763bd46258be51c0a2f7c6168ead195e356467f8cc51dea36546258c2b189230a4552852b1c2a41ec45586310e9e1e2478b8e6f0c1a146c7d28cc31b0635e465e4cc5a0fa3e3c6644eeba13a31245f38c4b17ae33fa742d09d18922f9c7dd8c4b1d3a424c83e8bd719fd3e3e04789cb1f1d430e77a8be51c0a2f7c2ac82891f1d2cb67dd8b2d1d5a30b2595cfbb1d5a30b2596cb2d16563eec5f28e0517be092c8618ed120493e3e7eb9024985b3bd466d8fdd20923d246168f8ca1b3336c7dd8ef521b23eec7c750d99d5a3f748248f49210e1b047c64f5b84960d2c7254f8f9dea336c6258f8f207639447058dff210e3d6c7c78e511bfe421c77a89cb19913d6e83a8f5b21b23bd466d865108ca3f6286cd0b903424364625903b1ca23bd46ca90bd180a2b2c7428ef31b79436674e8fdd20921b047c64f5b9dea336c7ad816d21b23a747ee90490d823e327adcde51712336c87d8e9d1fba3d6c7758cc51f193a1681d8c4b188a30fc6dd8e85180a40e40b490ae9f1f3e3c32382371e9a334460f8deb20fa3bd482d8ef5011e332282dcfd7210e272c66450939dea336c7ee90491e92424a664cef519b63f6476890938fae421a6f5c647046e3d346688c1f213a3b341ec8c4917ce37945c48b7319f610ec6258c45187e37ac8498db3085e14ac71a8d591a7a35247918ee11d062f2473a8cc9174e350c82d50938c8e08dc7a68cd1183e42746248be719fe26b46258e651dea36545eb909309ca374c5da8dcf1cc635b47194deb935a42746248be7189632bc6ac8cff221214ac6f54f8f9dea336c8468edf1d3a3f7482486c11f193eee2a08fbb1f1e440c87d8e9ca207336c7ee91031f193e3e6248e5119fe) (ReplayFast.packedGroup 6 0x40543098c6d02da32dc45f8c0498db0e1c602510197d232d46958db322013c2683a816d196e37d4656843b1ad63afc3238edf1ca23c22773c30b05123b4a82fd02d1b0631d414a84e51c761e2c47c85b717f632f44738f8b1fb633f482f906f1dcd308e6118b631da5308e75a907502da161465b8dcb20fa3b5465488b7199233cc6118c05177e33546368df51dea26ac7908fd11b8604845c58cad087635ac75f86471dbe3a747ee8ecd1db641d475a816d0b0a32dc6e5907d1daa32a445b8cc919e6308c6028b611bea3bd44d58f211fa232b421d8d6b1d7e191c76f8e9d1fba3b346ca8a4108ca40b45ff8bfd1f1a36b45b5904319fa20e48488ce69db73ba467a8d291db63e347888c2e9db741d40b68b61196e37d4656843b1ad63afc3238edf1d3a3f747c68f8b16d63f6c41c8cfd1db63fb2848d0911fd9308e0b68585196e372c83e8ed5195222dc6648cf302422e2c77690591ff634a469b8b6318462d846024c23a0ea3ad40b68cb71b9641f476a8bbf19aa37d477a8ed305123f4414a84651b2a360c656843b1ad63afc3238edf1d3a3f747668bff17fa3e346d68b6b208639e467e8ce71c5a3fb427f81ad0f163aac6fe8cf70f12004c6118cbd1b8a1b6c80a4f099d3a3f7466e4ed5a0ea05b465b8dcb1bea32b421d8d6b1d7e191c76f8ecd20fa26ac6a08ed51e1242e465d8b8b1702425c6028f7b1d6a05b45b08df5196e3bd45b480d718ba3f4284bd07502da32dc84b90b91bea32b421d8d6b1d7e191c76f8e9d1fba3372747cdd716d53dee74e8fdd19b9425e75a8b8119762e2c85c816d196e372c4d58f0920fa3b547668df51dea32a47e78d41212e41d475a816d196e42e46e58df5195a10ec6b58ebf0c8e3b7c5c0907d1daa3a747ee8ef5051211947e88315180a2f9c2498a911ef641d40b68cb7170237d476690b9195a10ec6b58ebf0c8e3b7c81683491c9236b47f68cfc9ef71cdc41c8f8d16d5425e6028b6118ba3f4460d90971a42347c7bd8b831ecd2d866fa8cb709262f9a62ed07502da32dc6fa8cad087635ac75f86471dbe317483a8eb5062a05b465b8df5195a10ec6b58ebf0c8e3b7c8168ef5170e31ac73a8d1505b62f9c5b08e8f1952019c0b38dab10722dac5a48c611106390a747c7370692392482f8cfd1d1d31765f38315205a2a4421483491c923e2c7ed8fed19f93a3e7ed8f8a96c33a747ee8f8c970332ec5c5816d196e372c4d58f0920fa32a445b85851f66059c6a08b6d19e6416469c8d45191640647fc8b711da62d945b48f93170238aa769d07502da32dc6fa8cad087635ac75f86471dbe3a7487989ab1da62d8265dceb5217205b465b8dcb13563c2483e8cbb1bea32b421d8ef50b0a3ecc6f28bab1d1e3d3462e8eb502da32dc6e589ab1bea3bd45ab8d4d1e4214ac7e84d4d82da32dc6e589ab1e1237947478f4d16ae37d4656843b1f66353430d8e3498bb2db46798c5d1a72351471a8ecf207e3f446da885f21d23cac2b78eb31ee13cae75a816d196e37d4656843b1e9a38d477a8fd121d210bc7e789af00ae3cac4d683011b621b8c7dc8be913223d766dd816d196e372c83e8c0518de42241c350e9885e05b465b8df51b9641f47e789af1e462f9c6dd8c0502d20c046379089070e264470acc551f72143c70a4b57a0ea05b465b8df5195a10ec6b58ebf0c8e3b7c83a816d196e3b3485c902d1b9641f476a8c871bea2d5c6028c6f10ca085c16d84290692184c4c88e491cda417c65e8d851f0d2d5e85c8ecd19fa3f6c7c5502d9afe2dfe7c58cfd1fb53a3e83a90b91d32335a85cceb502da32dc6e589ab1e1237d477a8e512172352c5f88e74a17305b465b8dcb13563c2465490b91a0a3a3c6828d3702da32dc6e58ca9116e059c4d58d41206237cc80c8bc31f262dfc7b34e8f9bca1a4c5a88f66a17341d40b690f3196e37d4656843b1ad632a445b8fcf21723a3c81650b99d6a41d40b68cb7195222dc69b8dcb20fa30144d58f091daa37d477a90f3195a10ec0b38d411bca3b3c7e890b91fee3ffc5bc8b6d16ae2d848748d091a0e2b6c8388f4d1c6a1e7c7ae50e982ce2d5c45f816d196e31bc6fa8fcf1f26403c2d590e920ea05b465b8df5195a10ec7e7867b1b661e7c1988d091a0e38d456d8f4d20e143a68748be69ca341d40b690f3196e37d4656843b1ad63f3c4ab8a41205b3d848168b2e96af2d545ab8f92a17335040b38d37217205b48798cb71b963ecc4d58f711a2a3e4c5aa8b6316c142e60b690f31f9e26ac5ab900f04422d82767cbab02da32dc6e5907d1f66306c3818e2a9ebb22fc6378df5196e2f9c874c4931c7d3b367668c2f20ea3ad40b68cb71b9637d4656843b1ad63afc3238edf1d3a34d45c78ef520fa43a483a816d196e37d4656843b1ad63afc3238edf1d3a3f7469a8b8f195222dc8248f5d1dd229047c64f5da0ea05b465b8ecd15b6372c6fa8cad087635ac75f86471dbe3a74824906b1fba41f476a851b1eba29047c64f5d82da37d465b8be71a6a2e3c6e5907d195222dc7fe8ff7180a370c5b68d9d152217bc7ae50e99fa243a484b4bf19bea32dc61c8be6a1e741d465b8df5195a10ec6b58f47178930be5ff8bfd185d37d665b8dcb20fa320c6448cd49da7409c5974ecd82da32dc6e58ecd1d6a3b4c0b68cb720fa3b546448ef51bea3f448798c049d9b)) (q (ReplayFast.packedGroup 6 0x2fa65f48b5121e619cc71b8e49069237d465b8cd518ea2f9c60281692045335665b8dcb20fa335465a8c04a20b31d43589104996b05a463782db00a52fa683a90f315b62ca4679843b1ad63afc3238edf1d3a3f745f48dd71fb633f465a8f8c97d341d45f48e991e9a41d46ea8de51daa43cc23e8cb719e610ec6b58ebf0c8e3b7c6fa8cd91fb639e467e904d1f6a1e0471684191d8d33668798adb1652336472e8cb51f15397683a8eb521e62b6c65b8cf3087635ac75f86471dbe37d477a8cfd1b5a397471890f315b622847c54e3196d643cc23e8cb71c6207fc6279089180939767e88e5d196e372c83e8c1b21e62b6c59a8b3717b63794679843b1bea16145f98c090f022c5c7cd8df91f163c3429d8f911b6a0d3406b8e351b920c0463a8f4e9cbb2dac4508f8a97d343cc56d8b291c26435c73c8cb51fb63e2a763ce7b17cd406614a8e3a9bab41d4679843b1ad63afc3238edf1baa41d48798adb165233cc21d8d6b1d7e191c76f8e9d1fba406465a8f8ca03332dc6028dbb21e62f746529019181232926eaccfd21e62b6c65b8fdb1bae36ec7c588a116d6302480c8c04a09b2f74652887117e63c4a6abc71d21c5389e6ab8e26a1ff31cc6c290fe9de70b6c8308ef30851389e3be8e2717f32fd45fc8d729ccf05a487150f3a0ea33cc21d8d6b1d7e191c76f90f316da399c835878a9fbf31cc6c68fdea1e741d4679843b1ad63afc3238edf1d3a3c5c8798fcf209940660ff8c4f0a8232dc6fa90e317cd3f3e83a906b162e3022879d07519e610ec6b58ebf0c8e3b7c74e8fdd1e9243cc1a5824b1c3932d683a8cf3087635ac75f86471dbe3a747ee8f4921e6264c65a4c8b96723872733cb511cce27a471b4e67996e37d45f34ef188ca3eca5a8cdf5196e3b4e0dc8be69ecf0af45f3504da0ea33cc21d8d6b1d7e191c76f8e9d1fba3d245fe8e1f97fe40968128ce6a14f0c2c8535089907232dc6e5907d211237d46378ac7096a2f9a805d07517fe2ff47d64ec3996e372c83e809d1d8533ce6fa8cf29b3741d45ff8bfd1ca63bbc63e8c79072a0e8420c8d9a96f7342c14490ac988f310c6238f00a0d341a475a4bf19d6a30ec65b8bf11dea39d2760d075172e3b7c87e8ec09ca33f5c66e8e1713262a145e28e1c981b264c65aca851c3933ce65b8caca1ef3f6c6eb8f8b11422daa60ac89f11da36f2609cfdd1f1a30ba78bcb5d1f653b067608646995332a478b8c13182a43dc79a4ca98c621ec47508ca89c171dc46e58e0a995341d46e2906aa06f40dc75a5081a1023ad27d7ce8317193b368558b8c97a332dc66a907c9f8741d445f8c6f190632044ea84e5200e38f47e1838718a22f42611cc05176a42aa5b6ccfd1fb62ffc5fe8dd7202d3ece8138b6197fe2ff480b4bbf980a2efc5dacbb9176a320c6238dd2977f41d48558b8d087635ac75f4f6ba04e30ba806d00d1ed53b560b68cb7180a3ad40b68cb71b9641f476a8bbf19aa31d46fa8ef513562d847d98dc31e422db47e88d8309ca22fc80a8613070d3ece83a8eb516c23ecc0b68cb71b9641f476a8bbf19aa308c63a8df5195a10ec6b58ebf0c8e3b3477a8faf09ba32a445b858502ce26ac6a08cf31d6a2d847d98c231bca3b540b68df5196e3bd465488b71f5e32d47e88c0d1a52347c728907502da32dc6e5907d177e33543f08d8318ea32046fa8b7b08ce194c648900b0c2616dc7f1842917f631647de4b7b96f605b465b8dcb20fa2efc66a87e11b0632a443683871c3e184c6d990151b6a41347b38ed29ca33fec27d8ed316a23942606d0751d6a05b46fa8cb71dea32d47e88dcb20fa3b545df8cd50fc2360c5b08fb3184631d46f28cad087635ac75f86471dbe3b34654886d116e3ffc27d8bd91da63034543902d1de2399c6d98dab1f2933ce6798d3919163f3c7ff8b7916f62e4c27d85e717b23b4c80c8dd51bca21b46068a871ece3bc4685856f039937567e884e513aa22fc1c386131baa405456d8d2b1d8d3f3e75a8b611f6605b465b8dcb20fa3b545df8cd5184631d46f28df51dea3f3c4d78ca9116e3ebc4d58d3919163ffc5bd84fb17aa3b4c5f48e5d1a563d946da8a871fa2275445f901520ed375676f83490c2639246ea8e7919fa41bc7164e51950e3d9265ac16d196e372c83e8ed5177e33543f08b6118ea139445f8c910c260e1a5b0d0751d6a3ecc6118de502da32dc6e5907d1daa2efc66a8c811bea32b421d8d6b1d7e191c76f8ecd1dea3f3c4d78ca9116e16147d789ab1b762d845b68cf31a72322c7ff8b7b172613ec5ea8ed317d2397465a8d471eca36cc73a8a87075e3f4467e89d51fb63a8c7474fb39d6a05b465b8dcb20fa3b545df8cd5184631d46f28df51dea3f3c4d78ca9116e16147d98167135635046ca8e511dce3f442728c6d1b7630144ea8b61117e2db46798d3922022f5453e8ff920323dc45be8b791a8e3acc7c983e716262d947974c6d9d6a05b46fa8cb71dea3b9c7e88dcb20fa3b545df8cd518da27546024c6d9d6a05b465b8dcb20fa37d476a8bbf19aa3bd47738fd109ca31d463690751d6a3c245b28b5d02da161465b8dcb20fa3b346fa8cad087635ac75f86471dbe3b545df8cd51ca23bd47738fd120be33cc69c8b6d09ca36547e789af02ce35046958d891cea34547c9900f14fa30145f48e8d117e3d746d98df098db) (ReplayFast.packedGroup 6 0x2ecc755800d1e5f3fcc6058bce967f43bc56d8b291d823a747ee8b3f19fa39447608b3f19fa39e48778adb1a263cbc8518bdd1d3a3f745cb90fd087635ac75f864717e22e547d48d3b1a5e3e34716866718a63e4c6728ca49f273c2c8218f4d173a2e5c87e843b17e20bbc61d8bb1175a00343be8b0f07923e4c5dc8e6d1b662fec83b88771f4a420463890151fca3a4e6da807f1d252cfe8778adb1a263cbc8518b9721fa10ec6b58ebf0c8e2fc47ed90531bae3e2c5ca8fa91a7634c466f8e2d167e314c8778adb169a3c2c5ce8b9717e230ec006877d161e0f247c98bb91cda14ac5fd90771dba21dc7d2808f210231c48708f62967f199c67288a116d53cbe5cb90fd087635ac5f88d5f1fb6414c7c58b95167a3ea47a58d3b19bd3c2e8778adb1a262e5c5f88d291afa35fc7d48d5f172a414a7e2c8a116d52ede5ce8b9718760c5414a8f56977343bc5ce8e0b17722edc6c18d851b9242046e7887703aa3f12749ce931c692ece6be8def1fd943be61b8c3121de2ecc6898b9721fa10ec6b58ec117e23c2c59e8f2f172a3ea469d8b6d167e37bc62b4b3f98062d82797cbb31a262cf47858d7918a640d48518f931ea143be5d98d13172e43f421d8d6b1d7e191c7608e9d17e239e47168d311f522e547d94c379fb6375c5b04c319d823a747ee8eb99f1a2d82717c6bd20993e4e6bc8b0f1dfe39b47c94b3d972e2fc46a08d371f5140d65cb90fd087635ac75f8e452069315e6bc90a318ad3c2e5d990431e9a2e5c87e843b17e20bbc5d88bad1b66186c71a8b391e152ece7608e9d1f663b0474e8c131e2e3f747a48b9721fa10ec6b58ebf0c8e2fc4555872104da2ecc5d78b9516be38745928e79167a3b0474e8e2f2106304c8518d7d1d823a7478b8fdd1e922d7c70e8b251cf22e5c87e843b1ad63afc3238bf10e422ecc5d789930f362db475c8def186200347558c371b2e43bc7168d311e5d2cf66af8f4b1a6e29047d48b3d16f236cc7fe8dc3167e37bc6bf8e2720dd2cfe71683c7167e33aa877c2a321dd3ae67608e9d1fba3d246194e2f9d823a746098f171fba3d245cb90fd087635ac75f864717e21c845d98baf1c5e3ae47b58b5f19fe38746f28b25132639e45b68d7f1c822e5c5f88cff1bca2e5405f8aab1a6e3c347d48497213139067a58e411c5a34c457c8f2f878e33aa75ccec11d3a3ecc7178ec11d3a304c78b8fdd1e922e5c87e843b1ad63afc3238bf104da2d7c0478e1d167a2c946948d371a6239e47a58e411c59315e5ac8e279d5639247134e2f9d823a746098f171fba3d245cb90fd087635ac75f864717e209b46d98f6b16be023c70e8b3d13262c946948d371a622db473c8def1e9638b48518e2f21dd389e3c48f929abf3b045cb90fd087635ac73c8cfd1abe3d2a629c7610d0242026afcb73172e2fc46a08d351f51327e652824b0696327a720d0a3184e0a8c7f98b0f1dfe39047368f931abe314c8408c731c4d357e6af8d850f72420462b8eb89f272e745cb8c3b197a39bc6c1812f1eb136864f78da11e1537be4fe8aef2101410e74c8f2720863a946f78d13172e2fc46a08fa91a6e335a759cb951f51428e5ce8e0b17722edc365865d2145410e74c8e131cf23f6c7c58be31c423c9c8218ce71bde344c5cb8bf120a62e547d48d3b21ae40a474c8f271c2639e487b8dee96fb2e5c61d8f01215630e473a4d8998e61e0458b81ff189e398c7d289d51b1144066318be698db3b0c5558b8b1a6e29047b18bc31ff93b9e68380d7011e2d347b150779af204bc5fd4e5397fe2ff47294d5197fe2ff46a850e5a1ca2daa621cc431f5d36266c484e520292c965928fdb1bae30ba619cadb17fe2ff46194e8f9fb614947474f658d023eba7a7cedf1d8605b473c8cfd1f6a38b2818cec3155640c27efc0851fbd3e4671e900698373f8c4c8508986663782718caa51c7a32fc2148c5b1d0d383e5528e0f070d40fe81f901d1f6d3c667bf8de31e3139761d783869d8f40543c54bc99e462f247704eb59d5640aa761cec91d853fae7f58eb49eab41d47aa4e25a0ea38927a3d0751e8d41c683a90709dbb3b7475a4c85990a3ad2601d07518053d2e83a8f4a9a2341d46884e11a0ea384260ed0751839393e83a8e4e986b41d461a506ba0ea41aa833d07520cd395e72b8eb49f5b41d47d64e53a0ea394a7e8cfd11d693afe83a8ebe993b41d464e4f87a0ea3e1a7ded0751f79313683a8c4c9ceb39d475a4d51a0ea35427c1d0751f053a6683a8e989d4b41d4752504d98ea4052879c1a1113e36f26e3ce131cf2414a5f4c8711dc93b0e7618be9196e372c83e8dc718093b0e83a8ec321e62f74679843b1ad63afc3238edf1d3a3f748268ec321e62a1456d504d9f1a3292761d07517d243cc56d8cf3087635ac75f86471dbe3b0c6bd8cfd1fb6375c7c5904d11422daa826ccb71b9641f45f48dc718093b0e83a8ec3001a3aac7508be921e62b6c679843b1ad63afc3238edf183233f47ed90531bae3c445b5815120c53b0e65b8be903423fcc7618c04a027404c6b94cd99bea32dc76ac80717cd33564af8e8c97d341d4679843b1ad63afc5f48f4b1c8a300c66a4dd5857a381c6efcddf1ced408e58b8df90f25335666b8cb721e62b6c6fa8be718862b8c66a907521e62b6c6fa8f55181222845b54cd5950a337a5a8ca331fc1)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c6408c8717a23d345bf8a8519fa30246d690530f022c5c00990cf1fde3e746f18c5518612dfe621843b1ad62b6c5bf85411e9a3afc3238edf10e22fcc59b8b391d3a32046438bd105de41447f78feb181236a43c08b171f3a378c82a8e35104236bc6a78c3c9d732dac6eb8f8d1fb62a1467e867312ca35fc7f88eab0f123c7c2958feb1fde409a5b6ce45180638645b588711c0140d6621843b1ad63afc3238edf1d3a3f7481a8b6d1d722ebe5428993208140d66a98bfd1afe25947008b5917da3e0c3c54e1999ae2a1486b4c319c6a2fc682a8fea96ff310c21d8d6b1d7e191c76f84a701a62dfa6b9cdc31cdd354e621843b1ad63afc3238edf1d3a3c5c8168fdd1e922ff45ff8ce69fdf310c21d8d6b1d7e191c76f8e9d1902321c5e890eb18263fbc66b4c7d98fa31dc6a98d72a14b40b4621843b1ad63afc3238edf1d3a37947d9902716d62fcc8528feb0a4a32ac6bb8d7f1c4238b2852cc81190e2f4455590a51e19428e3fd8e28a05b40b48518c43087635ac75f86471dbe3a746098fdd1e223372816d0a319ae310c21d8d6b1d7e191c76f8e9d18263204643902d21463e2c7ed8c43087635ac75f86471dbe3a746098d7b069633f2816ce45069640b485b8bf120a1428e450879b2083310c21d8d6b2081382e5a68c81190e2f445558b7b051242946f28f631ff6035c0908e0a97e337046408c8717a22aac75d846516f9376e6ed9081866a30f26edcc81190e2f4481e8c3c9c4332046438bd115563aec82c4c9f993e2daa78ec46516d53b1663b8c7b1e3a3b125cbcd471879389e7938b6096db310c21d8d6b1d7e191c76f8b6ca0833afc3238edf1d3a3f747a48adb1e2e4102617cc43087635ac6018c2e9de33bc45be4ebb9902321c85b8dd11d75405e7168f4b1d8311948184bcd801a43ca877cc831912382e6e78dc89d873b0c5558e651ab233246e750199d6e346480c905c973b3afc323502598fe321c6e9507d98de1c741c350b59f5242d275dcebb20f940e67d49038a0e741f404e819520e53236646907c9e433ea47904be19f522f82864cfa9219142de85b907ca2133ea488450099f5240225d9cfa91f914296852907c9cfb39f483e4bd79f522f5a6e9cfa91ba53986730907c9b93372483e4f719f523dc27e6cfa91f992e667d48b989f2f3ea47cb4bbb9f522eea7bacfa91ee939967d48e64a03f3ea480f4f739f523dca817d02f20f935667d48d58a1d7023c8754dcb8ca240c2803cd8318ea13948034bb78cba3fca7a8cd751ea133566a48cd496fb34e45c98ffca18b1a4c6a290c49f233e442144d199a323a0c5c64fc595b63f6c6eb8fc51f1541767d4905ca0fb3ea43b8907c97a32f447d4cfa916fa2edc5b54b7d96fa372c5d9902515b62e7470590ef179a3b0474e8dd7202e41226e5d02515b6372c5ce8e2716fa43347d48e0b21de2f347608e9d176e2dac6eb90491fb62e5c6948d3d1a7e33f47108fed1bb6391a5dbd0251c4e2df42618bb7069237a40a88dc4a04b40945db900b06912ede6e58b9d1c4e2df486684c3176e201c4869080a02f405c7ed502597fe3ea45fe8ec11d3a3f747a49024a02f2e5c69e8cfc9c433ea47138ec11d3a3f747c6815116d52fbe5f78bed05212f8e5f18e21183a405a5cbcd13172e428c5f84fa99f5230c47608e9d1f523c5c3cd88a11c313ea67608e9d1fba2e5c5f88adb1a262cdc4508cdd172a3c446948fa89c4f2e5c87e843b1ad6389c6018c2f166e2e5c87e843b1ad62e747058e2721de2f3481a8ebf1c8a34fc66b5035972e43f421d8d6b1c4e300c6178d1317e23ea45ca90351c4f2df47138b9d1c1643bc5e68d391a823b0474e8fdd172e2fc45d78b791f522eb47c64baf9c4e375c7ed8b9d1c1643bc5e68d39175e2ecc59f8d5f16aa2cdc70c4baf9c4e2ebc8418b9d1c1643bc5e68d391a823b0474e8fdd172e2fc45558f8d175a3ea46898adb20d6184c7858ffd1b862a945db4f0b9d823a7474b4bad9d823a746829026975f2e7470590ef179a34e47608e9d1fba2e5c5f883d9175e2eb42788e8d01363e326f7ce49096235a259fcec1172e2fc40b68dbb176633bc67e4bb7870e1cdc6358bb69c4f389c6174bb7896a4202713cd41173a382c8778bcd1a722e5c5f88d13166e3ea27f0c0851fc12ece15e83af2101428e5ca8d0b1f512dc65b88ffc9c333b0474e8fdd1e922e5c87e843b1ad6410670e8f4720812dc65b88ff899cf38646734f1d8a9a3c72877d0ef21462cdc56d50a3a1de3b0474e8c311a0a3eca877d0ef15b6344c8518bb3072a389a7f7cb7b1c89389e5cb8e271fde3aac5db8edd07ae3bbc3c590ef15b6344c8518bb308322cfc0d68def1e16410c7a68b9d21fa10ec5f882ef18762ec45d68f251d2226c42258c99064e21dc6ae8f891cd2420464b8c951e323f846d08e349c4f3fbc1eb8eef0f1643bc56d8d1321462ecc20c8b3f035a37bc78590431e9a2e745cb90fd08762fc41778c3b17622eb471390ef15b6344c85183951765389e7138db31e4a09ac43b812f21023e2463890151d263f827f7d0ef167e2b6c68990a3176606b46f78f0b1fdd2ece5cb90fd087635ac75f86471d823a745f88bb3172e43f421d8d6b1d7e2fc459e8f4b1c8a39e472a90531a623aca5d9ccd71f1641447228fdb172a39e47d48d2d1c59428e59f8f0b2146) (ReplayFast.packedGroup 6 0x31dc8668386a0e32b6c8384e8781da3a1a5e8cc771ab22f4463b8d59177a2c9485b4bd19cc2320c77a4e19857a23ec71b8e490692399a83fcc83191231e2676ccb71bca428482e8dc315b63794676907f0fc234645be90571d3a386464189d51d99386675b8b471142414283fcc8321562e32676cc83032a33b25a3ccb7168e2a1c685907e96fb3c7c2ac8b7c99db42ac5c65041980243f2592cc891de92e567328bb7a04a373a760ce130c8e35ec6bb8e451d8238b2830cc77001a41840d08bb71ead42ce5ca90b29daf31dc62084b518de10a43f088651ead2db663b8d7f1aaa31045fd85ef10ee3e246c09012990f360c5fd4f279e4e335c4508b6a9cb72fcc43883651c51311e1ec8cb69cfb28ac65b4c7d85de32da78fcaab196d2ebe0b68cb6990309b465b4b7f8f7a32da693d01f1a4d32de65b8b7f1809327e7c68c9e9bef15046674e479c8e302c7f94cd983aa2b8c5254df59fb63a3c6eb8ce916d52dfe5bf83491bea32dc66c816921c62f9a5bfd00b15b637a47248cf3087635ac75f86471dbe33645bf8df71902375c7ed8c43150a33f2667cbf3199d32066f48b7f02d22dac5f98cce9bef05a4679843b1ad63afc3238edf1d3a3f747c68b6b17e6333a5bfccd915b63924679843b1ad63afc3238edf16fe0d2c56d4b7f9142310c67e8fdb1f1540b623e81a11495310e3398e3698f3300487e50618d96418263bcc7718f2310c21d8d6b1d7e191c76f8e9d1fba40b45bf8c271bee35f46408b6b1bae3e347ed8baf19fa35544b290470f163aac3c48f1f0c3631f2640cb7f1bee37046408e7d188d32066408b7f1bee35f463c8c77179e2c3c7368bfb0a62396a640c15116fd37de6fb8d651902321c85b8b6d1dae2c948208c4308763f6c6eb8ced1c323a647a6902d16d62cdc59a8bd118ee3c147f58b7f1dae3f6c6eb8b61205a2dac0a880ed1b8a07fc6f690f31596311a7f5cfeb011e41e47b18e35060230246da8d6e9bef3b5c7ed8dd7205a2dac62384c316fe40b47ed8dd716d62d840a88df71bba3712676cb7f205a33b476bcc81190e42dc5b68baf16fe310c21d8d6b1d7e191c76f8cfd1af63b5c7bf88710ce639aa7bfcc81190e42dc5b68baf188610ec6b58ebf0c8e3b7c67e8ed716fe35ec6a9cd51001a37da76bcc81190e42dc76b8c81190e42dc5bf8b6d175e310c21d8d6b1d7e191c76f8cfd1af6354c60c8e4909623aac1a7800d07ae3a6c3c58de31efe37e47be8e9d1fba3d248168c330ce62cdc59a8b6b1aaa309c5e88c1718fa412423e81a1060241541488e951fe6196c6658ec91b2a1f6c34d8f6318ce36d46634ed7988e2dfc5b68baf188610ec6b58ebf0c8e3b7c67e8d7b1aa63064724834909623aac006878b1bc639e47098e991e9a35546138c81190e2f4463785dd02d23b5c8478f8518f6014c7718acb0eae06c47f58de51d2a36548394b6d96da335c74c8f4d1f163f6c73c902d188610ec6b58ebf0c8e3b7c74e8fdd1f1a2dac5bf8c03162e07fc6f18ded221638b46998b61034237dc8148ce51aca33f46e19081172e3d3c6d98de51d8a376c71a4b6da05a310c21d8d6b1d7e191c76f8e9d1fba3e345b5815116fd300e8168c43087635ac75f86471dbe3a747ee8f8d20c62daa5bfd02d188610ec6b58ebf0c8e3b7c74e8fdd1902321c5e88aab16fe37946018b8b16da40d46468f8b1f1a38846ca8fdb16d639e47168d9b0f02418a601cc43087640b46b58ebf1c8a300c6178e2716d638645f985411bbe1774623503596fe40b4621843b1ad63afc3238edf1d3a3f745b68f8d16d62fcc7c58fdb1cf2304c59b8b351a2637945c58c81190e2f445558c79206a21c47408d951e661e040098dfd1cda41148288e0b1b363fac7a78e2d0a5636ec6b990589d0339e46f28c43087635ac75f86471dbe40c47168e8121ea366c1eb4e819bca2e2c6a08c81190e2f445558ee91fee3ff46e781351d0237225b6cb7f1bca2e2c6a08c81190e2f445558d3716da2ebc621843b1ad63afc3238edf148236b473c90a519f92db66468df319ea3ba481a81351b9e2b6c6e48d13166a3a065e08f6896ff2dfc7e78d5296ff310c21d8d6b1d7e2b6c5bf8e8115b62dfc59c8c81190e2db485b902d188610ec6b58ebf0c8e3b7c5e882ef1d7634e461e8a8519fa337c7ed8e131bae3a645b58f4d17e621c42a08ccf0f022c5c00981ff1f3a378c62a8fc71d1636ec63d8f4320aa38d46a48d0d20a53d0e6408c8716da3d0c7728c46987b2b6c621843b1ad63afc3238edf1902321c5e88f8b1fb633f477e8c3c9d03391470c4c7b988610ec7a68c7b1b660c4c7408d690a9a38d2745cc81190e2f441ec8c4308763a2c5cb8e3501362fc25bfd02d188610ec6b58ebf0c8e3b7c74e8fdd16fe310c21d8d6b1d7e191c76f8e9d1cee300c75c86731c6e1e2c7558e491efe378c1a784b106923a5c5b68c43087635ac60e8f4d1902321c75f86471dbe3a745e88c4718de05a41c38f4320aa38d486790269cef40b45b58bf310e2150471480131bfa39dc2ee8c4696ff3e345bf8b6a972f32046438bd107b22e5c7914b7f97e6150475c8ddf9bbe333a75cc5dd188d2db68168c43087635ac75f903515b62db48168c43087635ac75f86471dbe3a747ee8c7918ee2b6c75c8adb1b822dfc4388e0096ff386474c8adb188610ec6b58ebf0c8e)) (q (ReplayFast.packedGroup 6 0x3ce67ed8dd71f163ce45b58c09135a3f6c6eb8ce71f163ce45b58bf31d1e379461b8adb1e0a342c5a68ebf2166344c3c08b171d423e6c6fc8631150a337c7a58b8b1b5a33d47b18df3026a36d46e18f691e822e1c0a38c670c213ce661b88a115b5339e61b8adb1d7e3f6c6738e4521ae2a147c54ce7935a3f6c6eb8ce716d63a3c5f98c3709fe3c147ed8f391b521e0458b8f9d1bc641547c58dad219e434c71a843b171a417485589d51f923b92673cc3715b63c146858b4d19ce11947878f63041a2dfa734cfdb1f1630dc56d8f051a162d3469b8dad171631b47748b9499cf2e4c5c88ce6992339d461d8c391e01300683f8cac99cf3d2c66f4f03a15630147e88d592142374a739c5411ce637da658ccb118fe3c0a66bcd3d1a72335a5e6cbcd1d592ffe5ff8bfd19cd38fe45f8c6f11ca401471f8e6f180216dc2728c90a00b124c7d74d6da06233c26b8cc471afe3fb47558e4906923b5c7d74f2d82763cb46b68d7096a336345a84fc9900e3eba779d07f219a32b27bcc3e716b5311e15e8faea027065404e8f889d833e2c7ed8e791d82414275ac1b91f5d2f363398bb31d6a2f326c0cd811aaa35fc6c19012a167350472290b29e4f3c9c5a98e44a05b40b47c14e67900e399a773cc6f02d23d941c34ec39a3231dc0129024a00f3ebc80385ef18f12d4e78f8b5316d53c7e7ee8f8d1be629048134b539716228482884651e2234a47fe4c8ba0ae41646784b459a2a2e2419a8d3d19de2d148088b5319153bc678f8ef098ef31dc7614cb79dce32da5b8cf1f16e133566238cd499e733cc7bc8ecd1b8600947798e44a1bf3c7c86f4d8998ee3622862d0c5196d43ae8758cb69793311c5e450599e3e41627d4cc771f523f248024c1d9cd23072686cc7d1a192d4e5a98cb699933c7c66450a79e3e429a5bdcb7b196d435686a8cb6968b2d1465b50b598ee42d2865d0cb196d2d6e5ad8cb69dfb3bf465b503da07a32da7aacc771ea92ebe5d78eb09e1b3c7c786503998ee40e2866cc7721993ed65d78fb4a09f3c7c8274d1198ee34427b7cf1f1edd41e683c8cb69c9f31dc7274c3598ee30d267acf1f19e93a8e63b8ea297c331dc5f050c998ee4322884cc772211402663b9008976731dc5d94fc19e3e3f0285fcf1f217d41968328cb6a143428465b50ada15a32da860d0c1196d433e8678cb699c331dc6704bd798ee2f5a6f9cf1f1be5434e8698cb6a18f431c65b4dd398ee374a808d011196d3d8e7b18cb69c6b38d460e4eed9e3e3bb2774cf1f1dd13d5e63b8f569eb331dc7ac4f8998ee3e22819cc772065327663b8c9c9f0f31dc7c34fbd98ee3ef2626cc771899399663b8e649edb3db465b4e7d9ef232da7b4cf69196d356663b8d5899833c7c6604ea9975e3aa2677cbaf19dd3ffe78f8ffe9ffb3c7c7fe4ffb9e3e3fea791cc471e453fe678f8ff89fef3c7c7fb4f0798fa3c1a744ce7d1d11320664083309c0739f47014ee1988e3b82746cc471d192dfe5bf8e42a0eb31dc7d4907511dd2dbe78f8cb71bca2dbc5b48ffb1ffa04d468d508981da42227eccd071a163f626eac8711ba93bee0b48e671df6333a5d2cd211a462e9271cc76121fd335e72290d69e9b31dc3408761189930767a68c1c9cb331dc5f08c04983b30746058e58983b3c7c63b8c1d19ae2fcc72c8d9d1c722f8c74c8ea510e2376471c8e991b5a384c73c4dd99fee3ffc5c790d7195635846bf8dd91c2230147328d5900d2374266bce391d32335c1ca8e5899af335c72a4e599c723a6472c8cd71c723a64829907099af40c46d68e131cf1414e8298cd6a0e331dc71c9071183a2f8c74c8ea51cbe2dd472c8c69182e21c45dd8b8f21ae19cc7124bbb9e3e32dc6f28b4f1a262ca45938d411ed23ba47fe8ff7178229141108bbb21a23d7a72ccc77183a38e48388be31d323a9472f8c69182e21c472a83a119ae2a1471290d69c1335dc70450539482414c7098e789cbf307474c8be310e2397c72c8fd11bea364471c8e5b206236b47098e789b230d946c84df5a0e22f8c74c867321ae2a1466b4d919b220a445f98e9b0f02386c6fa4e59983a2f8c43890ab1cb22f8c6ad8ae31d05356e78f8baf1cb638e482c8dc32062365460e8be31d3242ac4388d5b18ee370c60e8be310e238e47c78f1f17c630744388e3919922f4410b8ee49f1f2e545de802517a241143c583d71d36196c78a8f8e9ab7435c7da8dbb1ab612d47414e599cb22b8c7414e5985223a6c3c08e069ab7196c74d8781048e356c7994b9598ee43bc5ca8ef49cb7397c60e8be310e23a6472a83a11cb641c474c8e391cb23c7c5c58e131cf2371c6d68ffc9cb70a4474d87811c0e396c7e890aba15632246114e599e3e3a647098e791c722e2c6d68ff69f2f3e5c3af8e58974b32dc5d78ba5174237326e3ccb7026a2e2c6898d411b8e2d347b48d0b02422f047ba901f1eda2e947e64e5f9e3e32dc8388e991a2638e46a08e5f17163dbc752908b024204d46e38d0b169a2dec1448f691ec63ff45e38f211eea3f9c80f8ba51ed9397e71c90711d3232dc6f28b7b1c2639e48294ea59a6e335a845cf1f211538e671c8ea49f3f3e7c73d8fb11cbd3cde5f9871d18de3cdc58b81ff1f0a37b46b18e949c7330748388be31d3240a486b8a8519ad308e63b8c051846373c7324c1da0e2307471c8b6a964b) (ReplayFast.packedGroup 6 0x3a246bb8db31bdd306e7648c01216a34647f08eb7183633b45a18eb71f6636b48758c1299ab14a44af8cd517a6380a66bcc371cf2300485a8d191fc23adc7798dc31c26335c83f8c01216a34647f08eb71fa6417464b8c93171a2e547798dc31d7e32b474e8ead20ae34f45c78fc1211636742f38bd519e2335467c830118922b6c7e282bf1e3610646b28dfa995b30dc600907f216a34647f08eb71fa62e345ca8dab1de6370c7ee8f49195a306c6768b7d1e2e415c67e8b431721335e3238e4519ae3b7c85f8e9d030a0a248284c4998922d825a1c7d71f652e465c88b4b16fe0d2c1258b42995b30dc6648cad20ae33f260dcfc91fc23adc60d90eb204e3ecc5b58efb1f5d306e7ee8b831f923e345b58efb1f5d3f160b48e3d1f8932b67ee8f491a7a2e2487e8efd066a2b6c5af8cef195936ae85a8fe11de6370c6d58c1b186e3adc2f68d19069239242eb8b09194e346458485d70692392475b89e51b56418474e90571a7238a47e48b6b21fa351c80883351d5a41bc6248cf10bce3ffa830ceb713ca36ac7148b6b1fba3adc82490eb1f19329e6538ebf0c8e3f2476f90fd1a8e404419a8cfd1886402a60dcfc921c63eba714cde917e602bc7144fe197ae30026c6cd8d1fc131ae6358d8d010a306c79d4d059cf234145208b691e96418467c4b839fba3e345b04b5f96be3daa5a1cb431c392dbe6f28cc91716351c6e08c01171a3b0c5ca8ba71cfa2dbc7b54d099cf234e46998d011c593c1e7838d09182533a65f983650a4a33a2656cf171c39343e68781fb20c3353c7834c9f993e30367d38b5f16ba30327d3cf491f4e10ec6b590609e732e747ee4fa79f4e3ce47a4907f195a3f7474e9057170600346a88adb1da22a145e64b839706410483f8cad1e723e9c7a48fdd1d3a415c5d98c1497073ce47d38f491fba3a7482b907f195a2ecc5c190f31e923f7463a889f176641fc8358adb177a2f3c0068e3d133e3b347e48b24a1e71df48794b839e923f747d38e9d20ae3ce483f8cad17662e0c8358adb177a3d247ee8fa71d3a415c79c889f1c192ef66bd8ed1150a3ab25c1c77d21e53e9e7d38d6b087641fc6568b83177a374c7688a4121a52ef679c84e51f4e35ac21d8c75177a3d247ee907f195a2e0c6dc8ecd17ae2efc1a486132016406456d90fd1f5e3bf486e8eac977f3ce47d38d6b087641fc6568bd71f923cea774cd3714823ba27d3d0611e912e0e5c18a411da1418675f86471dbe3a747ee4b839bca3ce47a490311706370c8308d6b087641fc6568ec31fba399474e8edf19e2191c1ca8fa71bca41fc6568ec31f822efc6b88eac9f4f373c28d812f1d9a398c16d8fa7048d41867a48fdd1d3a3b7c75f8646970737946f98ed09e733d2479c8fdd170610ec83f8cad171a3adc1448be120c241fc6568be105122e3474e90ad16f6349468f8adb20ca3ffc7fe8e531d9a2e545c783d70bce3ab46788c4720dd41866f28b8b1a412e0e7a48fdd1d3a3b7c3238d6b1d7d34867fe8ffb1a42347c0908b9501ae3d8c5c18e7c9e733d2479c90571dbe191c75f8d6b08763adc83f8faf195a41847a48fdd20122b8c23e83331da22b6c6858d3f011e026c5428c811d5a364c825902aa01341fc80583491cce3b32830cd191afa41848048e3d1dce3b3279cce9d1fb93c4e6bd89e91fe12e765ce8e9c97db2fb45f58f12a1ef27d45ca4def9bde2d6273cce79186d2e765ce8ede986f30dc56d90f71e72054478290ab1cb240e45e88d7d179e003475090229e0b3ce472c903902a230dc56d8f05169a3f6c7c58d07171a10ec79a808f196e3d8c83c8db51c6a0684672800d0efa3a848118c051ab2374c6c3904c9e6b3f4479a8f391cb240e40a88d590a5603b46544f359e6a301272cce59215630dc27f8e071e7206848558151162e07fc6f68dbd20263104741502397e61c746744f35986e3ce40a88f3503fe37b481181a119c93cd62618dc4a0472c5c79c8acb2026310481b4e599fb63e2c69f8c3709fe2b6c7828b4d1a0e2e3421d8e591fa2023c875809b1ec641e46408db51c6a364c6fb83010f02408c73d8c6318de3c0272ccc3709fe3ce472c8f3517e630dc27f8f3902a23ccc0ff8ded1f513cd6602883902a23cd40ff8ded21e5396679c90d795962ecc6024e698ace11bc7c44fc5a1fa3ebc7e290e299cf21c47994fc587ce36ec2498b5b1a8e2f4279ccf391f8a30da79ccc371e7235ac21d8b8d1f5e42ac7e48efaa04715045f990231bed36b668590ac99bf351c7bc4f39986e3ce46eb90f715b5375e4388e6a9d1f44147c34e6b8ce62fcc7358d610ce637dc6aa8b171e7a3d5279ccf391d1e375c66f8c3715b63f6c5428f8a99bf337c7a58db3186e2b6c7828d0b169a3f6c7c58dad1a6e3d8c6408d9319ce3f6c7c58c3709fe3c147348de521d630243c08e7b206d339e5c68fd108762a1c65b90791c6a379430d8b8b19823ba48174dd79fb6375c6738b6a9d1f3ce461b8adb1d7e3f6c7478f8b21ae3f6c61b8e8f1f163ce456d8f051a162d345428cdf1e9630246d680131ec6433c6da8e5906023ee44448e729cb343ac71a8eb70875435e6f28c0903fe313c86b8fdb1f1630dc56d8f051a162d345c58dad1cd234dc6368ffd1dd23f4472c8be121de399c5f350d79c8a2a1486b4e8f9fb6375c5b58ce7986e2b6c7ed88a11f15))) (q (q (ReplayFast.packedGroup 6 0x21dc03c8f249a1b343471a4d219a4240e47504d219a423eba750c15119ca0034750906297132e245a78d13174a3de27e4d04916d534866b58ebf0c8e348476f8e9c9a433f7462a4ff39ab241a27d7d0391f5e19cc6bd81a11fe600347558ff09c8f00346bd8e469f5f35ac61b8ebf0c8e3b7c67e4d858ec236125aecd6b16b92f165e28d6b9ad63b3621d907fa0fe3ebc7664c55993e3942672c1a119c93ebe7d78e67132231543098d211f9241ac1998b769a4334845cd90fc9a4330dc6d98fc91a42346475a8faf21fa351c63b8de51e4633f47568edf1cce191c1a48ebf1dfe35ac75b8c371d6a3c8c67e8edf0c8e3afc7568c771bca43f46d98cf918ee37946908d1921423ebc73386132082362c82e4cf999f214a45898d4e9d6f3adc2b4842f1cfe33e45898d4f171a12ac63c8b9519e21bec82b81b51d19362e6c58e2e9e47348468c90fd1a8e36cc69e83351e4643dc73c8c771bca348468c90fd1a8e0cd45ad885f207a34f46d98f2317923b845d48fc918de384c83f8569085e33e471a8ebf1cfe191c6008b8d102a39945ca8e2d1b9e00946798d751e9543de75b90f7171931de6d98fc902d231dc61b90fd1f5e36cc69090411a323ad473383491dfe2ebc6908d1921fa351c69e83351e462f245758b9517192ebe67e8c01171a2ebc69c8d3319ad2ebe87b8edf0c8e3afc6b58db3175e348468c8d4720823c8c7468b9f1e1a34848208d19199229f466b4f0d972a39f445180d719f219847868e7f20ae20547a84c779d6e15a42178b8d18de410463c8c7720fe3bd47328d211a3243f46a38faf18de410419a8fd317923c8c5ca8dcf17822a4480884291672419a63bcc77001a38f41c34c77986e41fc77a8d211a3243f47d78c6f20823ad467e8ead1dbe191c75f8d6b19f239fc678905718ee3b0c54890250852432c1a48b6f1bd233a45a94cf198f2348468c90fd1a8e410467890411aea199c77c4cf199e220547708e8d1746353c5e1905d1f86359c44f8bce98f330dc69090411a323ad46948d391a6634f467e905719e2199c77c4cd7a0ae3d467a88cf0a1ef348468c8aeb21ed2ebe6908d191a8e410475a8e9d1d5a34f419a8baf1e4633c42788f5120ad348683f8d2119ae3b32690ce79186e3ad46908c7920ae33f487e907f1f5e34045948b5f1d3a3d2c71f8eb71eca186c67c8f491b6a228c82e8c751c76184c7338ecc9ecb41fc7668faf1eca399c4c88e6d1cde317c76b4f499fba3d246d98d0f1826264c70e4c7998f235f4820907f1d9a31bc0b48fab06923bfc5e78c0b1fe531e67b290411afa31e42db8faf0f1232fc5bb833320d538fe87e907f1d9a3d948208faf0a5631bc71f8e31200d3be663788bf1df13486690852b1a4241fc766900518de335c7d790fd1c7e401c62c8e3d085139467288e17165d348683f8ecd200a05a46908faf21c6402c1a44d21a0fe3b346908e9d1dbe191c75f8eb715b63ebc87e83331dae36cc30d8cf9096a3e4276bcfaf200a2ddc06e8cbf189e3b5a773c0bb1bc9348675b8d2117c23002690cd211d6e41fc766900519ae3b9c5938d950ab20a2481390e4964f2b6c83f8ecd200a3ff45c98b8b1bca2dec8138b271f5d3b9e61b907f1d9a401466b8eb51a6a34b467e8cf107423b9c7d78991096a0ccc43b8fbe964f3bec5b54d219d6e3ecc6908de521d62e0a690cc0117c22e345c58fb3051234826f9d0511be5360e2328fb29c2b26b421785d31c293d1e450879b1c393ad675a8f4720fe360c7248349211e3b326c1ce3713d23eba797d06b0efa3cba63ccfaf1cde32f42f78d8318f133366218b82a0cf419c1a4505194823eca783c60516fd3f4e5c48d3d038a3f4a6a7cd4f1a1e3c1a786cbe11e1a41427c8cd0f200a335c6da88a320ba31d46c18f909b5b43ac6d68c129b0b361463986b10a5633327a3d07f19ae3b327d3ce131cf13dae7b5907f087635ac75f4f6b8c8e3b7a5aecb291d7e191a594cb291dbe3a72594cb2916ba3daa7ebcfa71fad2d7e5af8edf1d392f167a38bc496bf2c9c5af5041a0fe335c7664fd3866a3aa266bccd71fa63f240b48c6f0602410461b8ef31b863f8475b8c01216a335c6f28fd31916429c18081691f92415c7ee8f491a32326c64c9025196a350c6a28613048e3df46fc90fd1f5e2e9c5a28e7d19fa36d44f48cc71f4626046335041a082324c64b8faf21c60d243098e3d1efa37e478d8793198e2fd45f58c671e5a3eb2853cd191802350469c8c77214e3dbc6609025204e3dac6a28b2f178a344c7af901b166e3db2645ccd71bca300485a8d191fc23adc7798dc31d3a415c6458d4118ee330464d90251fae3f240b48c6f00a635141a48e4920de43f47568ba716893f4e66b8de5180242d47f08eb71de6370c7e98e9d1dbe415c3238c771d7e31fc8128cf9114643245d390fc9fa730dc6e18ef31fc23adc60090b519ae379468c8b8d1fa63afc67c8fc91a9234644af8c771982311a6a4d0571a9234f46848cfd20de39241a48e671f5d352661b895f1a9205a47e48f2321fa3a0c19a90e319fa0d244f48e491c6d3f4e73c8e131c8a3c346609050988f40947b590fd1146343a66bccd7188e300483f90b51a323f8475b8fd3171a2e546d58ef31b86306c74e8edf20ae191c69c8ebf02d2335467c830117b2312470c8fae97b33ffc2f38bd919e2) (ReplayFast.packedGroup 6 0x35646418c051daa2fa25e1c3ff17d13a8e2958ea29ec72b6c6b590dd150a327a7e0cde5171e34d45b98fc11fee3d8c773813517863aa47b48f73173e3fa264fcc9f19b93de67a38f4aa1bb3d1c86e8f7917f2381c7fd8ebf1f4e39146e18ed31d7e191c76f8e9d1f4e39148638dc31be62e0a863d0c70f160f5c7248eef1d3635fc5c14ed39ab2320c7698c051a6e39241a48d5717cd34de5c18c831ab23afc3238edf1d3a34dc8288fff180a3d9c8378e2d0bce3ecc869902e9ff7381c7eb8ebf1e8e3de47d38e4517f243746e190b317fa30cc5c98ebf0c8e3b7c74e8d831ffa3fec6948d2d1b3a38b47f88b931b063ff468e8d291ff63c1c7d990c1003e38027f8c2b11fe21e2c82383d69aff35fc75f86471dbe3a746e18d3720a23ffc6ce8bef1a6e3afc3238edf1d3a41447ff82b113d238b470f85e71c6a3ecc86990ef1a223f7c7c34bef97de3e0c5fa8bf71b0238b42f38fb321a643bc6e98f88a18f259486350479dde3a6c5fb8bef1f05380609a8f689c0f3afc7a38f791f4e391486e8dc31bca3afc3238edf1d3a37cc5c14f79a1ba3de47008e069ef343746e18f471d7e191c6f28f79208e21c45f990451e9641647168d771c1232ac7558dfd069e004c2928cb0a08f411c6ac8c831fda3d9c6024feda08e3afc3238dc31bca3d1c7a590591c5a35dc76f8e9d190619cc7f6878b07ae3bbc1ca84191e4a326485b8f1f1fb244148194f799d7e191c76f8cfc9c033d1c7008d5919063de43c58e490692320c6ac8ed3180a32d47338e8f216d42d652689d5216d3de67698c429c0338047a58d7f15b635ac81c878b1ef22ed468890b5221211f472484b107ae43fc8558f871fa20ccc73d8b4716ee364c69b8d07030a36cc6404f279d7e3c9a7bccd7f15b640e43c5847d07ae3a6c3398dc31ef23b2c7c4cf8918093de675f86471dbe3a746b58c0d1ef13e263f088651f1140e63398ff09c0f3afc3238edf19f932c67038cb0a08f25946e18de51e8e3afc7a590590c8e11f482383d71d363bbc3c58d7f0ce638b41ca84191e2a40e471c8f869ef33c7c5b550dda1ba2fe47bc8f111ab2320c7698d59180a2cec724834920f92cee6028bf91aaa2fcc83e8c6f06922d646b08c2516ff38dc3fd8ee49c3f433c7d950c79afe2d62788c9651e2241ac3c54f119afe2d625ffd05117053de65fc8f791ab2320c5ff8f6718092ffe86e8bf91fae3afc5fe86471dbe3a746e78ccd20d61e2a7bccebf0c8e3de476f8e9c9ef343747eb8bf91ef237946198ebf1e8e3e9c7228bff218e3c425fecfd717fa387a863cde5041a2e0c32890c71f653c465c98fd71afe3ecc78884651c3a2cec5bf4f799e8e25947eb8ebf0c8e3b7c7bc8e9d1cf130ce7eb8b4f169630ca783cb4b17163ecc78884651e0e38727bcd06f20d61e2a73ccebf0c8e2ffc73c8fb29c0313fc70050dd9d7e191c86e8f79197a3d1c83f8dcb10e239aa86ecedf19fa35646418be721ba3012607cc0f05213f667a38f4b1d7e191c76f8e9d15b63f647608b6aa0ff2e6c6dd907f19b236ec5d1906299b311f48238eab0f120f5c74d878b0ce635fc7658f8719b2303c73d4cd99d96292c66c8c59190e3e22831d0471c920d248478ebf0c8e3b7c74e8d6b1e96411c3c5847d1bfa004c72484b107ae2e6c6028bb51f0e39ec1998ec10832301c5bb8b6b1c5a418c6d9861b2092341481850639f1a418c5b5507f9d7e191c76f8cfca08b41146fe8013181132f665e907f1edd32f66ac90689ef33de44388ebf0c8e3b7c7358cfc9ef33afc3238f79197a3d1c7a78ebf0c8e3b7c6908cfc9ef33b7c7bc8cfc9b973afc3238edf19f93de66418d5915b63de475f86471dbe3a747ee8adb1e8e3d2c7ec8dcb16d53de66f28ff3207a3de45f38e351a56352c0dc8e61188631d435e8ec69d8319cc7ee8adb1d7e191c4508ec119ba3fc473c847d07ae106473d4dcb981a35dc7608dcb1c593f665c58ebf0c8e3b7c74e8fdd1fb23e348248ee9169a31b48174cbd95b637947b78d7f0ce641fc5cd903d1ef238d46958c190f160f5c7558e9b0f1211f47658d111f0e32f45fd8b6d0bde1f0c8268f88a0ff19cc6bf8ff10f16392471c83491cea423c8554f6f9d7e191c76f8cfc9e9f3d3c7a58ebf0c8e19cc6bf847d173625947f8878b07ae39242588349211e42ac6028bb51f0e0ccc73d8b77083214ac7168f6f1fa13d3e75f86471dbe33f2606cfd71e22373c66e4d218ce635fc4b28ff10f16392487f83491cea423c8554f479d7e191c76f8e9d1e8e34847ee8c0d1705405e54289931c3930366068e509e73264c5428e1c9ad735ac79c4b9d9ad62e748244bff96ba2ffa73cce791ad6405a61bcf4f186d307683f8c1c978b2f148064f4b9ad63d2c73c504fa09e30da80ecb5d203940865e290209c6b3b3471a4ebf9ad63afa67eccfd186d38765e28b5d1c3938b67168e78a01f2d748074f61978a2d747b04dcf96ba2f144508dce97f335ac61b8ebf0c8e3b7c67e4c9399262fe26e7c79b1c3932266028bb51e013d1e61b8d6b1a423f5c75f86471dbe3a7467e8d7b16c140de81b8fd118823bd25b0cbc516ba3f745b08d531f1a3d1c5ff4c839906322485b4b839ad63afc3238b831dbe3a725dace6519122ed46e74d0d9d9a36cc30d8d0d19b92d1e66e8f8d168e2daa652cadb17ba2a147c68ca4a073)) (q (ReplayFast.packedGroup 6 0x3a746f98b829cf339e47a38cc90ce621c45f98b8b004a2edc8778c051baa2f9a5c5cb8b1e8e34e475f864720b23ff47168d951aee33da72ec8bf18de1e2c72483491cba3cec5638c511f0d39e67a38cc91fae37045fe8ef11b8600945db8c050bba367c84783491c9241bc5c18e790ca235b474e4ef19e8e3afc3238ef11dbe3a726e0cf47199219cc6e084f1004a2edc602903718de17746e18e0e9b8319cc5c58f471a72370475f864721be41647fe8d9d1b2a38b46bb8c2107ae37f47778fa108fa10647928e7b16623ca465088891b7d3cb67968b171b12369c7c0910516a240025b0cb6118322fe47a58d551e8e37946e08c271af63cbc8148f7d2202435c62089e91e263d543c58bed20263e0c6498f029efb40a47be4f2f9e5e43347118eab17b943365fe90cd1e2641ac3c550cd9912433463781690bba2f9c6328f6b00a63a741a48e4919993cbe6f28d7b1c8e3cba7becd7b1e5d30665fc8f4b1d9230647be8e9f1af6354a74fcc191efa3f5c5fe8b831d3e228470e51019af6322486685dd098644045f38b5918ca43c2723cf4715b6391c66f8eab1b76441a60ccd7b18323cba5dbcbb71cc930666bd8e471d5630625b0cb611f4e2d847228f4b17ba3aac81c4e459d7e191c76f8cfc9f4f2fe475f8fa71c8a37945ed8d7b1d7e191c76f8e9d1b9e393c73a8d551ce22fcc613878b1bfa3cf40098e691a2e395c6ca8dad1f6539c67898e8297b73afc7d38bdb1c89393e2a08bf3187200a43588e4f1ce237bc1eb8dfd120e3e6400990db1b45373e5fe8fd71b9e2e0a666cfd71b9e33325edcd7b1e5d2f76723800d1af62f745ed90390f160f5c33981a108fa3a6c8168e951e2a326c6038df91f3d2d865b08ec920552d865b08bf89c9f00a45ac4e9f97fa1e6c5c14b619fae3afc7d38e450c8e3b7c74e8d7b16c139c635880290a8239c26fcc195013a3d5a81ccd7b207140ae8158ebf0c8e3b7c7a58cfd1efb19cc6bd8e230f160f5c7558e491efa37e47c08e9b001a068423e8e9f1e2a393c6038e7b1f6232746338c730d6200a46c6910520023d641218c9b182137766fb8ddd19c940ae75f86471dbe3d2c67e8e470ce63aac8154f479d7e191c7a390b321ba3d8c6e18e7d1a6a2e3c8278ff916e23b7c74e8ff316e62b6c80e8b3517a235645a790d5216a43747f98ebf1e8e42cc7b18dc31cfa191c8278edf1d3a2dcc59b8adaa16b40846028f61216a0a247e84b739a6a2e3c7fc8b731f662d9c5b28b69175234d45c78ff916e641647768b9f21aa2ac47548ba11eda3dd45ae903e9eeb407c7ba4b9f96e63b9c09a8b9f1d512ea66f28ba921aa2f148108fcb1a9639442f38ba119de3fd4754501d9d7e3d1c85990dd1cfa3d8c6e18d35171e3fe47f98adb166a2d3c86a901d20422ea45b98bc50c8e3b7c5ba8a851d3a3f748278f1d19ba21c46a58b65207a179c5d08d269ca3352c5b285e71a4d407675f8f472166437473e8f631b8634d45c78ff91fe62b6c59a8b4f026a435259bcf631b8639f482c8ebf1e8e42cc86e8d3516e62e3c7fc8ff3166a2d3c86a8ab1166e3aa45d08f6d203a407c7768ba90c8e3b7c74e8fdd209e39445b48e2b1ee92cd65c78d3516e6379477381351d522cd45cfcb9f1ed13fce7f98ebf0c8e39f47b18dc321ba3b7c74e904f1b4a3ecc14491091db936966d28f9715b63afc3238e7d1ec6370c86e8edf1ee6379474e8fdd1e3a21c48444f739ee63fca884d10920d13dce73e8f631b86437475f864720b238b476f8e9d209e3dcc73e90dd1ec6370c69a8b8f1ff22b6c54283a11d7e191c76f8e9d1fba367464f8f8d10e2302420c8781162e3a6c73d8e391e2a40ca7b9cd831f9e2ff273ecf471e953d8e7b18fcf1fae43745fe834b049638727bcc24b069638727b1cadb1ec62d3c86e8f79171e3afc7a390b31cfa3dcc4388d97173643545ba8541199e1e040ff8c4f18c63a6c5718c0f1cf5318e64e8c6518c62ed45638c049b2f3fcc73e8f7310e235ac7b190dd1ef236947cb9088a07b150466787811d3607fc5cd8bf31d5240f46cb8e351d9611b430d8f4d189a316c6f050898a82333c58b8e390f023a6c0ff8bf3171e34d456d8ea91ca2365c5bd8ecb1cae31347a6852b21113dce73e90dd1ef22e3c75f8f4721662b6c7b18b4f1a6a3dcc86a8c8321ba2b6c7b98fd71ec6405c7bc8b391cfa35ac66e84ff16f62e645d08d0d1b762fcc2a08ee5180a32145da8da91d0e0ccc7804c839ab2320c5f38b891b7630142618871026a12d47fb8d9521f12e665c48ada9ee72b6c86e84a71fe63dcc86e8f791ec62e3c5b98ebf1e8e42cc56d8b4f1cfa191c69a8d9910e241a45cc8f7118763e5c5f08fb51d5230dc76e900f166e08a46bc84190a5603b46478fb71ed21e040ff8d2b170e39ec7a68f951e013dce86e8f791ec62e3c75f8f4721662b6c69a8ff91dda2dcc5a78f971ee63aa45d58ab11ed139f66b58c5521b93dce5cc8f729a972da47b98d4b1cf93c7686e8ebf0c8e413c6b58a8519ba3e3478e4f639ec63b547b18ebf0c8e2b6c6b590dd1ef23d1c8598b4d15b62a1486e4b4d99ba3e345a68d0b19ce3f043c88bc3180a42ac5da8ea31fa1339e56d8b4d171e2fcc4388de51a6a2dcc8278ff920b236541448ee7026a38b47548f691af210645cf8ce71dba41a43c08b171b0a2ed473d90329dab) (q (ReplayFast.packedGroup 5 0x1e0483a8c3b1df632726a0cbfd171e2fcc6a08cfd1e8e3f5c6f28df71992004c0ff8c4f1cce3a0c5cd8d471f7a2d145d390ee9d072e3c5fe8df703fe313c7338e83187631bc73a4b8f95b633f45f98b8f1e8e34f477a8f2d21be3aa47738efd192132766378c9c97fb33f47eb8bfd19fa35ac6524bfd9ef22ff277acbf31dea3d1a5f9cbf318aa3d2c6cc4f2d99fa3d1c19a8c9097e733f47eb8f39170531be38e8c6f17e637dc48686b11e593d2e7a5871d199e2c5c4388c271bba05440d0901318d23cda6cccc551b322b6c67e8f471dfa32426ccccfd1b323d1c75f86471bca21c46fb87812156322461c8e7b1cea106419a8c36a0eb30ec403890d20e932468558c9098ab35ac62a8cfd99fa3f3c5b04cfd96c2375c67e4b6199fa3d1c5b08c051de2370c2788025036a433c81b90ef17ce3d9c4f48e5d1c6d3bc65b08ef1180a35547a38adb1b82337c6dd8e9b176a33f46aa8b9b18861e2c7248f870692399a74dcc0519fa2d8474d8adb16c2367c75f86471dbe3a747934c0596c23d1c77a8b611de22d8475f864715b630148558c891dbe3a746e08b7b1fa20ccc7a38d551b8233f456d8cdf1b76310c5b18e49176a351c68a8b611a723b244d68c351b6615a46198e8d183a1bec5db4ef5a19e3012778cef117f9370667e8b611b82379267ecebf0c8e3b7c67e4d5596c2355477a8df320d61e2a6aacebf0c8e3b7c67e4ef59be62e0c77a8d551b0639e45eb8b589cf339e46f98d831bca3afc3238edf1d3a31cc7d98e569aab42ac73a8c39191131ce6398bf31aaa15040148e4f0d6238dc6b08d671dee3f8c7a981ff21453bd673c8de51dea40dc6f98ebf0c8e3b7c74e8b831f6743ac7d94ef5987639e46f98c051d7e191c76f8e9d1bca3bd41d78b8320a2387c71a8c6b20da29344ea8f569deb3bd473a4df39bae360a867c025036a2eda6c1ce791bca3d1c6c18f47219e370c2788025036a43bc5db8c05206e39746f950cf95b639e46f28ebf0c8e41a45da8edf1d3a2dec8678df3218a3b72867d0ab1cea30e46444d8397fa3bc46e184f1004a06d48778bb7180a40dc75f86471dbe3a747d98d83219e38d42ee908f18d60c0430989911c2a3e1a862cbd71cb930ce6f28c331a823d1c8628bab173a3d845b5902117262e1274dcadb1bca3afc3238edf1d3a19cc6f983d71c923a6c1a4847d1d962dec81b8e5d1cc627546704b7b9e8e2dec5be8fc89be717746214c6b875e31aa73cce791e8e33246f98dc309e200945db90ef180a40dc72e906f1d7e191c76f8e2d1d3a2ffc818506f9ece41ba5accc6f17e635542ee908f16b22dfc1a48d61184937ce75f86471dbe) (ReplayFast.packedGroup 1 0xbfd19fa3f5c79c8b8297fb2ff45c784c317e63afc3238cfd1e8e2b6c6a08efd20d2433c8278d951b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040180049100010000010440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040180049100010000010440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
    exact eq.mpr (j12.mpr trivial)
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
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [9,34,58,66,90,102,106,112,136,152,156,159,162,175,176,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b68,b76,b78,b79,b81,b87,b88,b93,b100,b102]) rfl
