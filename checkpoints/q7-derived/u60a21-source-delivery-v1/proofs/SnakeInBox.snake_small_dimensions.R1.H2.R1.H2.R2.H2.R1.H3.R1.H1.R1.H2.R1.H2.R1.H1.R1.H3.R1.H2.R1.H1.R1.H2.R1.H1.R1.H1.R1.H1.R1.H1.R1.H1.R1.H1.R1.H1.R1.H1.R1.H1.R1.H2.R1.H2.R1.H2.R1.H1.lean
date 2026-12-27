import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 140204578693311)) (.fork (leaf 83022322917507) (leaf 4473257))) (.fork (.fork (leaf 48453926946) (leaf 26)) (leaf 4456927))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 50467438656)) (leaf 4505993)) (.fork (.fork (leaf 575) (leaf 4325715)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 41743278143)) (leaf 123709622493385)) (.fork (.fork (leaf 4374801) (leaf 4227369)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 141303956283609)) (leaf 35737953542169)) (.fork (.fork (leaf 136904298930329) (leaf 836910939368709853920291733522)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1138976170883411369896294056012)) (leaf 37934560485379)) (.fork (.fork (leaf 136905372803241) (leaf 443375084243)) (leaf 4358453))) (.fork (.fork (.fork (leaf 4227425) (leaf 846815668756404478836625522758)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 131403384741935) (leaf 53331750412305)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 55810695)) (leaf 4309361)) (.fork (.fork (leaf 4227437) (leaf 53332287348821)) (leaf 4211047))) (.fork (.fork (.fork (leaf 4309357) (leaf 140204578824415)) (leaf 4210999)) (.fork (.fork (leaf 76425118900227) (leaf 127005338427527)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 91818415939715)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 4538769) (leaf 35736342749209)) (leaf 55056939))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 48933972287513)) (leaf 46732801122309)) (.fork (.fork (leaf 140204578660475) (leaf 4505991)) (leaf 69826975162423)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56335047)) (leaf 72019286728707)) (.fork (.fork (leaf 47834058006599) (leaf 767577834835439091427274276902)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 141303419314385)) (leaf 46843117578)) (.fork (.fork (leaf 4391271) (leaf 119311441666201)) (leaf 4555265))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 132506252353743)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 31339772813353) (leaf 4243829)) (leaf 671))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 1138976170883411369896697168012)) (leaf 443509318355)) (.fork (.fork (leaf 4211071) (leaf 57629541)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1168690358751333830316596068440)) (leaf 135805189939383)) (.fork (.fork (leaf 141304358985951) (leaf 69826975031351)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4473305)) (leaf 114912858317001)) (.fork (.fork (leaf 85214097530891) (leaf 4243805)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 35738221977645)) (leaf 55073325)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 50064736314)) (leaf 4596271))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 4407687)) (leaf 68725718556749)) (.fork (.fork (leaf 48051224604) (leaf 125908377215173)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 57252663)) (leaf 4309265)) (.fork (.fork (leaf 58384665) (leaf 4342039)) (leaf 4358451))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 135805324288227)) (leaf 4456961)) (.fork (.fork (leaf 4325697) (leaf 437468783299)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 1129071441200555326253214793800)) (leaf 458812007165)) (.fork (.fork (leaf 96210421899303) (leaf 807196750615330164414538596358)) (leaf 4210991))) (.fork (.fork (.fork (leaf 475054334761) (leaf 53689057392)) (leaf 70926620958785)) (.fork (.fork (leaf 45636067449) (leaf 118211393151111)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 66528440148023)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 113811198697607) (leaf 457335431929)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 95118293082253)) (leaf 123709622509769)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 871577492225609516479219892256)) (leaf 713101823203226734181224775696))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 451160662759)) (leaf 101716973494325)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 70926621089889)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4276485) (leaf 34638307647519)) (leaf 70926889607285)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 128107668906183)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 476665144109)) (leaf 4522421)) (.fork (.fork (leaf 4358513) (leaf 128107668906181)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 673482904471784551806394269704)) (leaf 4522491)) (.fork (.fork (leaf 437334549187) (leaf 56515293)) (leaf 4374825))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 886434585716887172541300916262)) (leaf 123710025162959)) (.fork (.fork (leaf 123709622493337) (leaf 123709622460617)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 56695539)) (leaf 4587989)) (.fork (.fork (leaf 122609976598687) (leaf 464584073995)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1247918824308831417896466317432)) (leaf 62129453998121)) (.fork (.fork (leaf 55528894341157) (leaf 34636696870927)) (leaf 56351433))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 1109252612881106658073752371264)) (leaf 96214716899343)) (.fork (.fork (leaf 131405532717255) (leaf 4489665)) (leaf 133))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 55990941)) (leaf 56908557)) (.fork (.fork (leaf 58384741) (leaf 4358523)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 134702322327605)) (leaf 66528440279095)) (.fork (.fork (leaf 4440475) (leaf 4342101)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 53328528777233)) (leaf 4391241)) (.fork (.fork (leaf 54663675) (leaf 58384671)) (leaf 4456945))) (.fork (.fork (.fork (leaf 54696447) (leaf 1158785629216065251710269030484)) (leaf 4342049)) (.fork (.fork (leaf 4342091) (leaf 62129454243913)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 470624609051)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 35738356211743) (leaf 4489645)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 54139323) (leaf 945862961526514563876414799934)) (leaf 57088803)) (.fork (.fork (leaf 128107132035271) (leaf 4211031)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1183547452611514839356069363806)) (leaf 141304358772929)) (.fork (.fork (leaf 461496689413) (leaf 70927023808609)) (leaf 55433817))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 132506789388489)) (leaf 141303419347153)) (.fork (.fork (leaf 4538777) (leaf 85218258296859)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4243813)) (leaf 4555201)) (.fork (.fork (leaf 4325685) (leaf 4243717)) (leaf 250))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 62129722662957)) (leaf 58384717)) (.fork (.fork (leaf 117111747322053) (leaf 53332287234073)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4456911)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 623) (leaf 851768033450251791294591041560)) (leaf 54680061))) (.fork (.fork (.fork (leaf 42145980485) (leaf 136904298930391)) (leaf 114912724066449)) (.fork (.fork (leaf 95117218521101) (leaf 62129856897071)) (leaf 4473289))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4243757)) (leaf 100615985488007)) (.fork (.fork (leaf 4424177) (leaf 1267728283084220674327277469824)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4325665) (leaf 123709622395033)) (leaf 136905775440087)) (.fork (.fork (leaf 53823291506) (leaf 4465183)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 47782756376)) (leaf 141304358985975)) (.fork (.fork (leaf 132506789404841) (leaf 577)) (leaf 4243739))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 51132727140421)) (leaf 58383297)) (.fork (.fork (leaf 136901614297269) (leaf 62129722695761)) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 134702322573365)) (leaf 4424105)) (.fork (.fork (leaf 4391269) (leaf 40266702889)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4538781)) (leaf 4587977)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4440501)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 119311039013061)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 4243837) (leaf 4538773)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4325757) (leaf 4440541)) (leaf 4292939)) (.fork (.fork (leaf 130303739076653) (leaf 4571567)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 463107498759)) (leaf 35738356211759)) (.fork (.fork (leaf 135805190037703) (leaf 66524279136309)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1084492905179650891422031331382)) (leaf 4260193)) (.fork (.fork (leaf 136905775308983) (leaf 140202699514015)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4440499)) (leaf 96217938911367)) (.fork (.fork (leaf 100617059377319) (leaf 4374841)) (leaf 4391281))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 57809787)) (leaf 461765157637)) (.fork (.fork (leaf 58399683) (leaf 980510172086854270676569718796)) (leaf 4260185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4522489)) (leaf 4342047)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 56154801)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 62127843434569)) (leaf 98416693764227)) (.fork (.fork (leaf 53330676293663) (leaf 4366867)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4260121)) (leaf 139103053652125)) (.fork (.fork (leaf 141304224751841) (leaf 673482905652448238364382052364)) (leaf 4309293))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 53331750363153)) (leaf 51944013910)) (.fork (.fork (leaf 4506031) (leaf 732911281978543932467369508872)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 55417431)) (leaf 4538783)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 87421577420827)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4292893) (leaf 54712833)) (leaf 43432789811215)) (.fork (.fork (leaf 57613155) (leaf 125909316690019)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 95115071168557)) (leaf 4456887)) (.fork (.fork (leaf 136905641205941) (leaf 46734412161093)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4440523) (leaf 1148880900271092483464258715728)) (leaf 55958169)) (.fork (.fork (leaf 861672762837928402911926845516) (leaf 4506065)) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4407751)) (leaf 4538827)) (.fork (.fork (leaf 450892194535) (leaf 139105067032699)) (leaf 53942691))) (.fork (.fork (.fork (leaf 154) (leaf 116008879808643)) (leaf 29140078370853)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 58384737)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 84122371432583)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4325753)) (leaf 4260129))) (.fork (.fork (.fork (leaf 4227393) (leaf 95118829920301)) (leaf 114912455172233)) (.fork (.fork (leaf 4374813) (leaf 141304224768237)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4391245)) (leaf 48934106505241)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 62127843434573)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 96210421899279)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 141304358969569) (leaf 58039191)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 43354087511)) (leaf 132507192074449)) (.fork (.fork (leaf 4473321) (leaf 96211495673871)) (leaf 4506085))) (.fork (.fork (.fork (leaf 56367819) (leaf 70927023743041)) (leaf 53330676293649)) (.fork (.fork (leaf 69826572574823) (leaf 53332287348761)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 466194883345)) (leaf 4587985)) (.fork (.fork (leaf 4342109) (leaf 4440477)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 70926084087873)) (leaf 132505178546321)) (.fork (.fork (leaf 4522451) (leaf 4260209)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 113810124955783)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 453979579121) (leaf 53328528744465)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489647)) (leaf 4588001)) (.fork (.fork (leaf 56630687948871) (leaf 51129505521691)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 58384657)) (leaf 66527500755017)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4489713)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 57596769)) (leaf 70926621139049)) (.fork (.fork (leaf 127007083520135) (leaf 4588033)) (leaf 121510062301381)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4407707)) (leaf 58186665)) (.fork (.fork (leaf 4391295) (leaf 139104664461493)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 708149458509379421723259224078)) (leaf 62128917192777)) (.fork (.fork (leaf 132506789388457) (leaf 138003542139035)) (leaf 62129856897103))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 442032743119)) (leaf 64327403610181)) (.fork (.fork (leaf 47832447049751) (leaf 85222151577731)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 911196409186092210184164016176)) (leaf 4497955)) (.fork (.fork (leaf 137997233119323) (leaf 4243781)) (leaf 53332555735073)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4587991)) (leaf 4424161)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4260199)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4489723) (leaf 42280214599)) (leaf 4325661)) (.fork (.fork (leaf 123709085556881) (leaf 4292941)) (leaf 140202699579551))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 817101480593356630685620125706)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 69827243728991) (leaf 55630449)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 455858856691)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 443643552467) (leaf 643)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 139104933028021)) (leaf 124801482793059)) (.fork (.fork (leaf 4489679) (leaf 4571575)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 476933612333) (leaf 122609439695047)) (leaf 4358509)) (.fork (.fork (leaf 4473335) (leaf 33538661785629)) (leaf 4243789))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 139105066262651)) (leaf 4276533)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 57730333745221)) (leaf 4555235))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 54155709)) (leaf 57731273482279)) (.fork (.fork (leaf 139103322218653) (leaf 1010224360840251973481320742936)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 96210421866511)) (leaf 615)) (.fork (.fork (leaf 105014032031895) (leaf 4424089)) (leaf 58384669))) (.fork (.fork (.fork (leaf 57285435) (leaf 123709085573325)) (leaf 4358525)) (.fork (.fork (leaf 4227405) (leaf 1188490447982663666200514658400)) (leaf 4342097))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440549)) (leaf 68727329169461)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4211019)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4292929)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 69827109511271) (leaf 47380054034)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 226)) (leaf 4407703)) (.fork (.fork (leaf 69826975162455) (leaf 4522395)) (leaf 5218911))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 990405230067978467210733617168)) (leaf 85214231765019)) (.fork (.fork (leaf 473577759523) (leaf 4407779)) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 871577492225609515379708264480)) (leaf 48856629288)) (.fork (.fork (leaf 4571561) (leaf 124807791796355)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 4391291) (leaf 30239992635415)) (leaf 57645927)) (.fork (.fork (leaf 99515801968661) (leaf 68727732084829)) (leaf 44535120453701)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4334095)) (leaf 86322065793051)) (.fork (.fork (leaf 123709085573265) (leaf 4358445)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 48930482233367)) (leaf 4530727)) (.fork (.fork (leaf 464449839883) (leaf 118207768879239)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 136904298930389)) (leaf 48933703852101)) (.fork (.fork (leaf 4489613) (leaf 66528037642341)) (leaf 4227333))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 118210990497927)) (leaf 105015105675311)) (.fork (.fork (leaf 56187573) (leaf 4260223)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 29140078338053)) (leaf 68726792233005)) (.fork (.fork (leaf 106115691372719) (leaf 48933166964805)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4587983) (leaf 101717107974297)) (leaf 851768033450251791294591041608)) (.fork (.fork (leaf 105015642808479) (leaf 458677773053)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1193447346517305449837751713954)) (leaf 4473315)) (.fork (.fork (leaf 112706183635021) (leaf 66526963769429)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 4489629) (leaf 4292961)) (leaf 4227413)) (.fork (.fork (leaf 50601672770) (leaf 4473303)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1242968575345848894931856703606)) (leaf 55401045)) (.fork (.fork (leaf 92918464454791) (leaf 136903762043093)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 128107668971721)) (leaf 4260177)) (.fork (.fork (leaf 4276535) (leaf 132507057823917)) (leaf 47245819920))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4260119)) (leaf 635)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 119311307448473)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 4506097) (leaf 4309323)) (leaf 4555181)) (.fork (.fork (leaf 641) (leaf 4506057)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 132506252353681)) (leaf 4227353)) (.fork (.fork (leaf 4522423) (leaf 141303956119769)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4407775) (leaf 466060649233)) (leaf 105015105904687)) (.fork (.fork (leaf 112711552868493) (leaf 56924943)) (leaf 4227345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 134702322065461)) (leaf 130)) (.fork (.fork (leaf 55531042021381) (leaf 139103322218709)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4342021)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44) (leaf 5021876)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 812149115899473287231209766920)) (leaf 4227449)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 42334217674757)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4276583) (leaf 713101823203226734181090525200)) (leaf 45631544647683)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 141303419248833)) (leaf 471966950177))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4456929)) (leaf 4555253)) (.fork (.fork (leaf 53332690051161) (leaf 438945358537)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 455724622579) (leaf 66524816023605)) (leaf 69823350956063)) (.fork (.fork (leaf 4235779) (leaf 4440525)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 38521659407)) (leaf 4407759)) (.fork (.fork (leaf 4334095) (leaf 30239724216359)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 39058595863)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (.fork (leaf 53332287348809) (leaf 473711993635)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58384765)) (leaf 121506572230797)) (.fork (.fork (leaf 70926889525313) (leaf 35738356146207)) (leaf 4391261))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (leaf 475188568873)) (leaf 40669405231)) (.fork (.fork (leaf 57105189) (leaf 69823216607263)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 54628696190)) (leaf 35736342732817)) (.fork (.fork (leaf 4210971) (leaf 53331750395921)) (leaf 4325655))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 478275953455)) (leaf 454248047345)) (.fork (.fork (leaf 141303956250817) (leaf 931005867666333557036501762104)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4555189)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 120407060602907) (leaf 127008827564131)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 4243787) (leaf 132506252353741)) (leaf 53332690018385)) (.fork (.fork (leaf 4522497) (leaf 132506252353737)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 70926889607277)) (leaf 645)) (.fork (.fork (leaf 4473267) (leaf 55040553)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4538779) (leaf 1049828770395719859609753681960)) (leaf 53332287299617)) (.fork (.fork (leaf 101716972740661) (leaf 841863304062557166928214392852)) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 70926889590897)) (.fork (leaf 4210975) (leaf 58384767))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 841863304062557166928214507588)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 58384713) (leaf 128108474425541)) (leaf 53778831)) (.fork (.fork (leaf 4530727) (leaf 1049843277800703140339202981928)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 767577834835439091427274178582)) (leaf 51129237069845)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 123709085556937)) (leaf 53582199))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 58384687)) (leaf 140202833862815)) (.fork (.fork (leaf 4432411) (leaf 58384705)) (leaf 66528440164439))))) (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509502063450554376) (leaf 64328208916533)) (leaf 105015105871919)) (.fork (.fork (leaf 136901614280873) (leaf 1143928535577249675704961974350)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 673) (leaf 4465183)) (leaf 35736342749201)) (.fork (.fork (leaf 66526426865689) (leaf 140204310323383)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4473271)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 140204578889967)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4456857) (leaf 135804653068487)) (leaf 110512261111943)) (.fork (.fork (leaf 18143888236565) (leaf 7129)) (leaf 48932092846103))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4587979)) (leaf 140204713140347)) (.fork (.fork (leaf 134702591025205) (leaf 911196409186092210183895384112)) (leaf 4456953))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 141304358969585)) (leaf 54876693)) (.fork (.fork (leaf 95115071037453) (leaf 35736342732825)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 5014111)) (leaf 4227373)) (.fork (.fork (leaf 4473317) (leaf 92919001325703)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4588005) (leaf 1025081454921766890906921844766)) (leaf 4260161)) (.fork (.fork (leaf 52212482138) (leaf 89619258433539)) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4260217)) (leaf 4424149)) (.fork (.fork (leaf 53565813) (leaf 61029271347279)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4555249)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 53332555702301)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1134023806189564056888371396682)) (leaf 99517413531813)) (.fork (.fork (leaf 96214716899367) (leaf 827006209981051255601953849414)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 78624276406403)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 70926621089897) (leaf 585)) (leaf 18143888236557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 112711552966797)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 4292987) (leaf 4588003)) (leaf 4489675))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 53328528793617)) (leaf 99509627953173)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 65427854876743)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 141304224751857)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 130303739125805) (leaf 114912724066501)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 58384681) (leaf 100615985504407)) (leaf 136904298930377)) (.fork (.fork (leaf 4358441) (leaf 66528305913909)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 62129856700463)) (leaf 101716973658265)) (.fork (.fork (leaf 4440533) (leaf 118209782145159)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4506029) (leaf 1005271996146404661023355322390)) (leaf 128106595147973)) (.fork (.fork (leaf 69823216672815) (leaf 66528037642313)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 827006209981051255601953849358)) (leaf 139100905971885)) (.fork (.fork (leaf 444985893593) (leaf 44535522664463)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 441898509007)) (leaf 4342043)) (.fork (.fork (leaf 62127843385361) (leaf 657)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 95110776053773)) (leaf 4325725)) (.fork (.fork (leaf 57056031) (leaf 114912455614661)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 96216999387271)) (leaf 124808194449539)) (.fork (.fork (leaf 53332689936415) (leaf 812149115899509319876720754696)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 141304358985967)) (leaf 69825364418591)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4292973)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 140200686117023)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 68727597867061) (leaf 4260113)) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 51272843340)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 61029808201775)) (leaf 4473301))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 29139004497941)) (leaf 69827243532351)) (.fork (.fork (leaf 128106594902153) (leaf 29139004465157)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 58384719)) (leaf 54494462076)) (.fork (.fork (leaf 4587981) (leaf 4407755)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 881482221023039860632889884708)) (leaf 70927023743073)) (.fork (.fork (leaf 4211023) (leaf 4276581)) (leaf 54483429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 106115288703145)) (leaf 4424129)) (.fork (.fork (leaf 122) (leaf 688339999733990172990103502854)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 4407763) (leaf 69825498701903)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 464852542219) (leaf 4587987)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 130306960662733)) (leaf 132507057627309)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4440571)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4260137) (leaf 4391293)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 120406926319643) (leaf 135805726941411)) (leaf 4211015))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4276531)) (leaf 70926889525345)) (.fork (.fork (leaf 141302345490653) (leaf 4522453)) (leaf 4424093))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 693292364427837482149534138376)) (leaf 4309253)) (.fork (.fork (leaf 68727060930605) (leaf 135804250415303)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 440556167885)) (leaf 4538839)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4342041)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 54352341) (leaf 55974555)) (leaf 4456879)) (.fork (.fork (leaf 53331750035473) (leaf 136904835899561)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55530236715013)) (leaf 55530505150469)) (.fork (.fork (leaf 138003407790235) (leaf 131403384938543)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 4506095) (leaf 460154348287)) (leaf 98)) (.fork (.fork (leaf 61029808365639) (leaf 141304358904033)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 62127843418185)) (leaf 4309317)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 141304224686305)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4374811)) (leaf 4391289)) (.fork (.fork (leaf 631) (leaf 4309321)) (leaf 56711925))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4227453)) (leaf 455456154355)) (.fork (.fork (leaf 67626206978075) (leaf 4374835)) (leaf 4440493))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4342045)) (leaf 58006419)) (.fork (.fork (leaf 53332690018337) (leaf 18144022454287)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 54893079)) (leaf 4325759)) (.fork (.fork (leaf 457201197817) (leaf 99509359386645)) (leaf 4243821))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140203773255855)) (leaf 4399639)) (.fork (.fork (leaf 655) (leaf 112705378295877)) (leaf 56498907))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 39192829977)) (leaf 58384761)) (.fork (.fork (leaf 49796268086) (leaf 4374837)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 467671458581)) (leaf 132507192058031)) (.fork (.fork (leaf 58384725) (leaf 69825364418639)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 901291679798411096616602468428)) (leaf 114912858284177)) (.fork (.fork (leaf 4276503) (leaf 454113813233)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 92919001391241)) (leaf 120407194820635)) (.fork (.fork (leaf 4588027) (leaf 4276569)) (leaf 69827109511255))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4342033)) (leaf 4440461)) (.fork (.fork (leaf 118208171532423) (leaf 140202833862863)) (leaf 56138415))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 42951385169)) (leaf 45501833335)) (.fork (.fork (leaf 58022805) (leaf 53762445)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 51132995575837)) (leaf 54303183)) (.fork (.fork (leaf 58203051) (leaf 85221748859011)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 99517816152117)) (leaf 140200686117039)) (.fork (.fork (leaf 96218744217647) (leaf 53975463)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4456873)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 45099130993)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 136905775440055)) (leaf 53332690001951)) (.fork (.fork (leaf 4571549) (leaf 46173003905)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 66527500509225)) (leaf 4571527)) (.fork (.fork (leaf 123709622509781) (leaf 445120127705)) (leaf 4268551))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 127004935774343)) (leaf 87421443301511)) (.fork (.fork (leaf 4227417) (leaf 123709085573321)) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 24740957921293)) (leaf 4342105)) (.fork (.fork (leaf 130307497500845) (leaf 14844950634499)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4309289)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53332555767837) (leaf 54843921)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4473299)) (leaf 70925010313305)) (.fork (.fork (leaf 57662313) (leaf 990414902064898750246649167888)) (leaf 54335955))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 51133264076869)) (leaf 101717107974313)) (.fork (.fork (leaf 583) (leaf 140204577906811)) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136904835899593)) (leaf 59928820162629)) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 119311441764563)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 452637237995)) (leaf 4506061)) (.fork (.fork (leaf 140203907735727) (leaf 72018481422339)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 53188935)) (leaf 69826572574767)) (.fork (.fork (leaf 4489697) (leaf 141303956299993)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4563499) (leaf 4555259)) (leaf 439079592649)) (.fork (.fork (leaf 4456905) (leaf 1158785629363652716749034913876)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4571551)) (leaf 4432411)) (.fork (.fork (leaf 44964896879) (leaf 57990033)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 122610110881991)) (leaf 4522397)) (.fork (.fork (leaf 4407767) (leaf 4268551)) (leaf 4325717)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4260153)) (leaf 66526426767385)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 135804116164807)) (leaf 4522389))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 85214097530899)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4260169) (leaf 70926889590881)) (leaf 66528037642343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4456897)) (leaf 4243835)) (.fork (.fork (leaf 40132468775) (leaf 57072417)) (leaf 58384743))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 119311039013063)) (leaf 48934106603603)) (.fork (.fork (leaf 70926889607261) (leaf 57219891)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 54319569)) (leaf 4210967)) (.fork (.fork (leaf 42334217707533) (leaf 822053844696854088489839919116)) (leaf 4522465))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 141303956250849)) (leaf 4276521)) (.fork (.fork (leaf 128108608643271) (leaf 1129071441495734758279226654792)) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 95119232573485)) (leaf 52883652708)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 67626072694811)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 68725987057749)) (leaf 53331750412361)) (.fork (.fork (leaf 66527500738601) (leaf 99509896421429)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 59930430972003)) (leaf 4301323)) (.fork (.fork (leaf 4276505) (leaf 861672762837914890463374573596)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4506059)) (leaf 4407799)) (.fork (.fork (leaf 458543538941) (leaf 109410601984131)) (leaf 4276553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(endC h 50 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 57826173)) (leaf 4497955)) (.fork (.fork (leaf 4571585) (leaf 53332690001999)) (leaf 56892171))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 112706183602245)) (leaf 52229017165851)) (.fork (.fork (leaf 4243795) (leaf 117110136348821)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 120406925860891)) (leaf 54532587)) (.fork (.fork (leaf 4292909) (leaf 4555237)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4260151)) (leaf 136904835801289)) (.fork (.fork (leaf 58384693) (leaf 4489631)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 139104127590573)) (leaf 665)) (.fork (.fork (leaf 66527500754985) (leaf 1084509830141125496230477217846)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4538837) (leaf 43433863553039)) (leaf 56171187)) (.fork (.fork (leaf 44535523123217) (leaf 66524279119897)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 472235418401)) (leaf 5014110)) (.fork (.fork (leaf 44535388905489) (leaf 649)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 1238016210762704572061983604852)) (leaf 4473241)) (.fork (.fork (leaf 100617059360903) (leaf 4587999)) (leaf 470356140827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 64327672045637)) (leaf 138003407855771)) (.fork (.fork (leaf 66526426882073) (leaf 136904835670185)) (leaf 4571537))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1143923699357457876775989264462)) (leaf 134705812644067)) (.fork (.fork (leaf 4456839) (leaf 106115557138605)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4358527)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 461630923525)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4407727) (leaf 931005867666333557035696324664)) (leaf 4309351)) (.fork (.fork (leaf 4407711) (leaf 54499815)) (leaf 141303956185305))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4440469)) (leaf 4342093)) (.fork (.fork (leaf 69826438291535) (leaf 1218209169838954549289179250796)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 127008962797667)) (leaf 62129454227497)) (.fork (.fork (leaf 4588017) (leaf 4374849)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4243797)) (leaf 457066963705)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 56875785)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 451026428647)) (leaf 136905372803301)) (.fork (.fork (leaf 99517816021045) (leaf 4456849)) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 44025258081)) (leaf 46734143692805)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 65427989127267)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 123709890863261)) (leaf 4407731)) (.fork (.fork (leaf 64328477483107) (leaf 48934106112023)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 822053845287203942044074016780)) (leaf 56531679)) (.fork (.fork (leaf 4276601) (leaf 4292989)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4358521) (leaf 4358503)) (leaf 53332555767885)) (.fork (.fork (leaf 29138736029701) (leaf 633)) (leaf 70925010329681))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 51129237069837)) (leaf 101715094462601)) (.fork (.fork (leaf 44535523156041) (leaf 53286355050)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 66527500738633)) (leaf 66526426865737)) (.fork (.fork (leaf 4325729) (leaf 693292363247137775041065943048)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4538829)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 70927023349823) (leaf 136904835915945)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 43891023967)) (leaf 141304224555201)) (.fork (.fork (leaf 132505178595533) (leaf 106115288703129)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4424081)) (leaf 4506001)) (.fork (.fork (leaf 4407791) (leaf 1163730740281207899548793618518)) (leaf 4325755))) (.fork (.fork (.fork (leaf 467537224469) (leaf 679)) (leaf 4440531)) (.fork (.fork (leaf 99516339658901) (leaf 86322064891931)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 125906229502117)) (leaf 24740152582149)) (.fork (.fork (leaf 53330676293661) (leaf 4292891)) (leaf 4301323))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4522393)) (leaf 58384685)) (.fork (.fork (leaf 110511187435657) (leaf 87421711769627)) (leaf 4358465))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 1119166712108022117865006071876)) (leaf 35737953558581)) (.fork (.fork (leaf 4325683) (leaf 4243741)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4489709)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 31339638497305) (leaf 120406926254107)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4211027)) (leaf 127008023044231)) (.fork (.fork (leaf 647) (leaf 4563499)) (leaf 4506089))) (.fork (.fork (.fork (leaf 53926305) (leaf 47830836387863)) (leaf 66526426882133)) (.fork (.fork (leaf 53959077) (leaf 47832447000599)) (leaf 140200551833775))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4587993)) (leaf 4555177)) (.fork (.fork (leaf 4506083) (leaf 109411541508227)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 601) (leaf 131404458745903)) (leaf 464718308107)) (.fork (.fork (leaf 4276565) (leaf 121510330736797)) (leaf 122609573945543)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1010224359954776731096469012504)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 51407077454) (leaf 625)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 51809779796) (leaf 53332555735117)) (leaf 4407743)) (.fork (.fork (leaf 70927023825015) (leaf 99517815234611)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 732911281978507899821858521096)) (leaf 473846227747)) (.fork (.fork (leaf 42682916941) (leaf 1138976170440675999679115264076)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 140202699579599)) (leaf 87420906365063)) (.fork (.fork (leaf 96214716899371) (leaf 69827109511223)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 99513654517813)) (leaf 53331750395977)) (.fork (.fork (leaf 4342103) (leaf 131405666967751)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4374809) (leaf 762606125262424593148619816980)) (leaf 445254361817)) (.fork (.fork (leaf 70927023611969) (leaf 103916265447477)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 70925010083873)) (leaf 57039645)) (.fork (.fork (leaf 57729796874309) (leaf 123710025179345)) (leaf 599))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4571565)) (leaf 139103322218701)) (.fork (.fork (leaf 4374789) (leaf 443777786579)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 132506789404873)) (leaf 114912724033613)) (.fork (.fork (leaf 128107132035269) (leaf 58219437)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4325659) (leaf 48934106603545)) (leaf 629)) (.fork (.fork (leaf 123709622509721) (leaf 4555255)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 69825364353055)) (leaf 4243763)) (.fork (.fork (leaf 56548065) (leaf 4538849)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 56679153) (leaf 137997233135739)) (leaf 639)) (.fork (.fork (leaf 99509359501333) (leaf 137997098901595)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 124808731320451)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 68725718556701) (leaf 1148880900271092483464258256976)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 58384753)) (leaf 653)) (.fork (.fork (leaf 4522457) (leaf 4555257)) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23546b84e338fe21afa718c7f1053938be3f8886e9c5b1fc42544e2b9ae2134c3a24e299ae202c43a24d0d9a1a35c2713c65d1ae138961218d709c47114c6b84e21805235c270fcbcf1ae138764058d709c370fa46b84e19939a35c270bc5fb1ae138560f38d709c270cc46b84e119ae224246b94e0f9ae2046c6b94e0d9ae218ec6b94e0b9ae2088c6b94e099ae210c46b94e079ae2004c6b94e059ae22f7c6b94e039ae220646b94e019ae20fdc6b94dff9ae2276c6b94dfd9ae218346b94dfb9ae222bc3a24df99ae2138c3a24df78fe2022a6facb171ae137ce3a98d709be30cbc6b84def8fe22f626f6c7f1008537ae4218d729bd311d46b94de7808e35ca6f2cb931ae5378e3e98d729bc30ecc6b94ddf9ae600bc18e4c6398c635ca6eecd7310220c726edcb571ae537663c98d729baf0dbc6b94dd592ba35ca6e9c5811ae537460b28d729b9f29646b94dcd8cfe35ca6e5c2611ae537262378d729b8f35c440e8d729b8b35c41fe8d729b87277c6b94dc19ae6183c6b84dbf9ae607dc6b84dbd9ae62bac6b84dbb9ae6237c6b84db99ae2144c6b94db79ae6039c6b84db59ae62d9c6b84db39ae61e8c6b84db19ae60dfc6b84daf9ae62e7c6b84dad9ae60bc418e4dab9ae6233418e4c5398a635ca6d4cd73061a35c26d3c5211ae536960798d729b472dcc6b94da1871e35ca6cfc9731ae536763f882349b372d543c881009b3335c46b9877b0a26183c1a888d10fed365e3c685f90cb622841648a39033e272c53684f7010936564aa832c9b2700446c8c4170bad35ae6b5866706d136364928d7318c635d26c7ca4f0f56185c6c5868b0a1a363c6b58d211b060e8c28f83690812199c17d816f036a36326c7c35b08be0da26c6c7691b09362e69086df1b0d362636f8d231b0f246c6c2cc6d08cd360e6b38bc31932325c16d81d50ff635b26c0cae90e5a0c4a6bfc7971afb098c6bdcc09180e32cc65a85a116ea1d841d888869af30d6c22f850c9aef1cec61383109aeb0abc0334d71963a35c26b9c7591ae3228c26b4d6f89e6325445e4d6d89e6351c45e4d6b968a35a655f8d6797860f626b2c8010c51358e4e086289ac307643144d5f958618a26aec7070c51356e17086289ab322cc3144d5789d218a26aac66f0c51354e01b86289aa32e143144d4f8f7a18a26a6c2950c51352e3148321041535263148a050415351e31484230415351634e87449a8709ec3a24d4190ae1d1269fc48b0e8934f602e87449a772eb43a24d3984b223d269bc03f11e934d65c588f49a671f2447a4d31874e23d2697c99111e934b63a888f49a57240c47a4d298a6e23d2693c11511e9349641688f49a4723d407b852a9a4323d45bc852a9a3f23d44bb852a9a3b18a411581049a3718a421b81049a3318a400b81049a2f18a45f281049a2b23d447f841c9a2723d4299841c9a2323d4087841c9a1f23d4506841c9a1b2cdc3a24d0b88c21d12684c745006a0c72683c7450f760c72682c74507320c72681c745130a0c72680c74505260c7267fc74510ce0c7267ec74500ee0c7267dc41d017a23d267cc6dd020933de15a810499eb10f40824cf38a3a0412678c10516de2802677c10507162802676c1050b362802675c10514f22802674c1050d3e2802673c10504fa2802672c105091a2802671c10500be2802670c105175e280266fc105120a107266ec1050a72107266dc105022e107266cc105142a107266bc8130e8933561f6874499a727443a24cd1883a180c0824ccf883a2b6c0824ccd883a1c6c0824ccb82461072664ca1f0839331e322841c998b006420e4cc397ce1072660c821083932fe200841c997b278c20e4cbb883a05dc0004cb9883a015c0004cb7883a2e8c0004cb5883a1f840004cb3883a0f040004cb18ae6082a657c255041532b63e0820a99570e7c1054ca980fa082a653cb0d04153296193820a994723f41054ca18a62082a64fc20b17f618a264ec20b106a18a264dc4130415326610583150c51325e1058b7f0c513256105897f0c51324e266831c992302a418e4c8f8ee60c72646c34b0639322e494831c9913020c2954c87962614aa642c32b0a55320e29a852a990304442954c7f941e14aa63ec6330a5531ee30d852a98f307fc2954c778e7214aa63ac30f0a5531ce473852a98e314ac53e88f498df14ac35188f498db14ac26a88f498d7082c0b88a0098d3082c5338a0098cf082c3468a0098cb082c1358a0098c72f5418e4c61863a01ec3a24c5f8e920c7262ec31d06461d1262dc31d11f21d1262cc31d02121d1262bc31d10661d1262ac31d01fa1d12629c505063931465788a00989f1cc45004c4d8a2e2802625c0eb140131265b58a00988f1e9c5004c45909e2802621c483140131065d28a00987f1f8c5004c3d8786280261dca01112e041261cca01014e041261bca01165e041261ac771140130ce5008139020930c65008655020930be5008023020930b65008bc9020930ae50083e1020930a650089c70209309e50085f502093096500859d0001308e5008181000130865008a7b0001307e18e83a90e8930760d3831c98372a7418e4c198d960c7260bc2a70639305643d831c982712bc18e4c11800202345004c0f88820002606c01f0001302e00086690839302600084a10839301e0008075083930160008b070839) (q (ReplayFast.packedGroup 6 0x26ba7e2c1c91f3d3f0e2b08e790e753f061638fbf9b222fc27dec0250e9e2e9a7ddc1c91f3e2fc428a8c010e023ac27dcc6af063d3dee0f28f7a9e07293c3458f030a193c962918f2508193ede460815c9f6b111c0684f039a963c0a7d9cdf314da1dd2781cf03192a22f41b48e7b1f63117c16d835a9f5f37a45fe4fad8ad6139438189bd1add3eae72c82789f5325a459a4fa7914204fa7d2c3070dc13e8e1ae800919353e8651386169f3f343472889f09d7301ac75c4f9d9ee214343458a4e9f1f178468b8f8e9f3739842104f998e9e3e126c2cd231dee36127cbce6117f93e565ee80e09f27184410b4f918b7a24027c0ce711f013ae66fc87350cae3ae40254f818f8e3e027c7cd1d1a321cd40a584dd07061e641348f6f1562012a7c6ce7311593e2e378892b053d3cb67968a4e9f13284448386209f0f032c2798d670f013e1671b88071dc53e0e43e8e129f031c245114f7f8de2155c40482eb010a03345e68873139628e455b8f11033e19cc194851501b63dba75aceb509b93df63a78d1d1a322a0c7b78b5d16d221745da4f7b86ca01627bcc673082e036a7bbcd890c2d3dd62b588bd1ee726f42724f718bd20b6c1ad845f06d13d762a48f5d0dbd3d5e73f86df0a9210243d5851f0c2e0e8c5138f5711213dbe2c58d0902d53bce31c8ef29de308147784f219e4200726b5cd6b0e4d3a1e1698e869e473c8c1854ef79dee1da275cceb9063135b62f48d6c9ea33d445234f6d96c22f741b44ec19d8221e433c8cb906593d6e7ad8ba69ed70cb433c88789ed3105c3394f679c461dd44fe8f65935e3d8e2c680029ec303344e58a3911422ec44b88af70466027c6a48f5709e60da452788910e06013c51383790c2e27b41fa87ab007a24f424780cb0de2164c2ab8f149ebf137422384949ebb0da4527845f1e593d6e28c8eeb16053d6673b868e9eaf35242798369149e1c0c424856b17ba2d827aac9cb09ed3d4e2ec892a9ea322f47a7c9bd11613d360768f4b830e107a7a4ce5f1a293b067608e869e8f14f437a825e9e8b105c3d44f438ad635b62728703137a35b2771cdfb1dc53d0672c88549e672c447994f3f882e2cb26f7cccd1bdd39fe73f83689e7b39fc1b44f3b91ae254279cc35510293cde0cf80850bb20bac2ab88089e073c0c1b44f358bb2155a799cdfb1c7e27247714ec39286217278ac8091e293b367438ecd1af63b0c4744f3186062db2797c84911213cb6286868a9d7f3afc57e4ec39d623b0c2064eb19bf23ac2795ce9310753ca613b8e5b195e321c5714f27888e0d1a792c18900d22aea6b9ce4d1ae535c65b88bb09ae712dc4418d7302e635c2791cbed1e430cf477bc1b51dee35ac17d4f11819a272c7888a389e3f20244604f099e121bea78ec8091e37123c78cc6f10aad3c5e6c389ed00793c5617580849ad3117c6b480ca9e272bbc4b14f118de22adc2ab819f10123c34175832901093c3e30887e89e1b2e1c70887be9e1723ac4bc4f0980d228440c489070c42148a783c523031201a2782c447036d3c0e6a484f31af3293c6b38d790d153b0676082d29a2b337c68a8d1b04213c060978af69dff36441434efd95fa3bee45380fb0d522eda77cc91b0c2d3bde0b78a4e9dc702245d38ee310e93bd673885449de71cfc778cb7b05121fcc26d8e869ddf067c0428ab709ee28e44e54eed9cca243c58f872e9dd718441064ee99b56392c6e88ee79772320c3554ee59c96181c6e886aa9dc7250c1c34e9f9ca234341268a4917e237bc74f4edd99aa347468b8edc9dc316340b64edf809634241014eab99aa3aaa76ec7b30d0e3a6c1014edb9bf2081a76cc2cd1daf284410d890713ed3b5664e84a49da7189466083189da3304c72183d31d9f071c62482ca9d9b2d6c30285611d97229c5088bb702321aa457e80fa9d9339446868bf7085e2da4181866b00163a7a763ccb30b413b1634188cb06213b0e1698ec1976e1aa407d8afd1d7f04645084ebd92660ab43808cd51bf60f943d98ea9040d3a3e7478c009d7739841948a6d1be6065a754c41f1d52080a75ccea714c93ade57788ce9d6b111c20c4eb38852061c53f4eb19c4627f2757cddd067224942494ea39ca23a8a756c70113f93aae3d982029d532bbc1104ea7882e3002752c94316b93a8e0e489f09d43111c26e4e9f93e217b46854e9d95de10a274dcb5d12862fda74cc6110c6d3a5e6a282649d2b0e1c749c94304a53a463d48e8f882e0042746c42f0b1a002a745cc01082e2fc2744cb5b0d0535fe6be86050ac232dc1004e879d0e29040f78d7e9d0f32dc1004d878dbe361a742c4f306d2359c741c35b08bd3a0673d88bc9cff0b6c1ad845f0a1a1a2c5274e7d8ad61c0c2794e7b97861fea6b3cd6703a935a66b480be9cf3274c6bf4d7d81b235f26bdca5d1af539de05a8b3a9ceb1dec1a84e73925e156a738c143147539be33082469cdb115c0164e6b97a6203a734c3eb139d399e2ff81ea9ccb2b5c38b4e6385de2312730c4fd01a9397e5aa87909cbb0db44ad4e5b8afe058a72cc46d0081395e5c787cc9cab0eac4ca4e538b7e06a2728ca9f0d99393e15488809c9b12d40494e4b823e2862724c63f044d391e5f1881a9c8b0fec4ee4e4395d21cb2720c30111b938fe3048d709c7b07cc6b84e3b95ca35c271cc7251ae138de17c8d709c6b) (ReplayFast.packedGroup 6 0x443e73281b8a21b30e44d1510b9c8626c2884ce4d14ad441e726867aa20b391c4a551039cea178a880ce610b6543fe7148230a1fb39d447850fb9cc2262287cce61032d43de730839ca1eb391c26850f39c8e02b2878ce6b176943be7318a2ea1db398c22450eb9cc604d2874ce630475439e72b8484a1cb395c5d350e39cae09d2870ce5700b1437e7238774a1bb395c34b50db9816150286cce751779435e638887099f733ec07150d59c9a06aa869ce650e5d43467358bd0a19f391c0ac50cd9c8e0d8a865ce6b04894326735865ea18f39ac22a50c59cc2083a861ce7507a1430673a87f6a17f395c05550bd9cae133a85dce57166542e672b82c2a16f371c4eb50b59cb6142a859ce71024d42c67388648a15f39dc23e50ad9cee0142855ce7714d142a6735880ca14f39ac01550a59c860b2a851ce570dd9428672b889ca13f39c448a509d98de27ca84dce431571426661c89e4a12f390c37950959c86071a849cc9f1291424672e89f8a11f396c06f508d9cb61c8a845ce5b15c5422672d82f6a10f396c46950859bf60222841ce5710a14206738804aa0ff390c10150679bba419a7e4cc390b76387c26c81c91f8a268c7e4840aa0fb346473488c89aef39446bb502598c640926c1ce611b05401e72590069f3f387c7cf4fd79ca23f5a7c0c3c51f013ac67258eb09b1b39446c64f0d9cc23c3283dce47204137de66c8df69b3b36ac6ce4ed59bbe3b526b7ce751add40167239004a0f339845018dc10c5541de7388a229d47343475150758c0e3fe2839ce1f1f8941c67308c6518d2103c6d3862aa0df067c55b8a38a0db163437e506b991e2be445584c2a0d3398457c854f17f9419e7288067059e1a92832ce4d12b1418e3d98cd51b014186726857aa0bf390c26283410e7940f677e88790cf240f2756cdf91c960ab4756505d9a7e297a82dcbf120b3105c461505788a20baa82aca3d1fc1414e4878f6ea0a316e451c885911413ade72d814aa04706ec0c689c90e9e028c6a18c1f1a1a408c75b8e711a42306c52f8d4d19a2396454589871286061c344840500961cd44714eb78f32111c35b8d4ca047307c7388d431bf6345c68e90231d6e2d744a186890ffa012a763c761180e3b1a78ec8eb12f2125c78e504f804e41161a68d67838a3d7613f8f239e4603c42048f5d06b6359c2a490450dbd3bce7798a10a09b102428f4efd94223bf46bf5041a0821f5c5275041964e4102825c7eb209302bc823c65b1b2b17e47f7c78d207f40fc2568fee9b170694821d0431b1640046ca5045a0020e8a821cf031b15410621f873702fe1fac057865b0bf21e3481e8a111de611ac256503f88d632e4196503d99720cb281dce4d06a62a8281cc70b05ba25ec81bce4b18a62b746e586aaa06b37941a185e2a067396c331503192661c047f5ce4b1bf2390c7f589f4a04f39c47218735016e012c813873ca05f390c0088a650e7a0d04025502d8eaa1042815cda118ba36ac6eb8d9d14522d1c0c58ee69e7b31740c980731b563b9c6dc8d9ca003326464b90009cf7302460387ed06ba0af461a500d9c9a2a826becd7d062139e672382c6a03731bc6d58dbb203535de6ee814505093b3673a85e318fe1fda760ccb9065a19e443c8e47196e08047608ecd154610326bfccb7040233b467385611afe39e46bb4d89890e1512801cddd138a121c48a82851f973f2c2604d2399760cb4691815d192e326446090031b12403445e8e7b1e79400e80188089de3046477850299cea37046dc8bbc9a2b397c5038d14a04f3c4c1105025986e09ca811cd171a3a25827f2cb891fc9408644f8e091669407e6358c65191e18742e3501d97221b527fbca831fee21d44a1874f070e3fea80dc9f31b7208646ce85eb067d40665a3886918bd405e54085a706ba139c15e8975050a019c6258c3f1869405635785a6a027169c3578974a0233934367500f98be062c35d8868a01b3f446c4500b92e22ec2804c8a11471401e629828a9ad335a41b450058aea36e43c34fe99c963fa275bcd0b12c23adc2b64d8b8dbe152420480f104fe07141a680270e2229544aa88c1065a20246c590038aae185c37887ab091d400673f8d879fa23a026c2c9ff032636b42bb828b05c61512691ccbb1a463614196840902ba230440485570de2123c3d5851f0c2e0e8c7818d869fff22342484ffd8cf20a926b6cc6f1c9636ac5dc818b168e28a44148d9d1b8227ca6c1c56b18ca31a464b8c991b0635b43c0831b019637941074f079e0e1bea7fdce57174e330c34b4ee79c96314c7734ff99c96314c12b8dd905153fde6fd874f01113fd6646844b024d3fce6868e5113e13a0e6c18e8306d135be0368dbb136d359e6a58d4905b6359c73d8d6e9fe3390c0af891313613bf608c8efc9fdf3bcc5084fed8b1a10ba7f5ce8f13f93fa64cd8eb09fcf01944f586e09aeb318c7288dd50aa235d27f0ce511bba3f827f2c8ab0a893f8e4a5874d02b13f865108dd30d493f7e6fc89fd1d1e3602761cec304a53f7654d89009fb70b6c3c04fd983ca26ec5814fd79a1a060c4f84fd587062fd46924fd39c8a254a78ec1cb167d363e7288d0d13e136561d18f2304fe07141a680270e2229546ca88c11b1e3c727e8cd471af313cc6bc83689f9f301c7a04fcd89223f2e44683909f93111c1db4fc79e62))) (q (q (ReplayFast.packedGroup 6 0x307c1268dee9b3730946cd4e2f9ca6343c7174e339ca6343c7194e2d9ca6343c7164e319ca6343c7184fcf98d63f3a94ccc61111a070444d529798c22ce42ea889aa52b318435d86eb11354a4e6308ab311354a4663082c111354a3e6e386bb14c2099a842cc6f030e2a5c842528d98de16343629084a51731bc20b82a321094a26637894310ea4212943cc6f034642126c5ca110436362c3aa88309de32844778821aa05b28446c5902c9e17103478584970bbd3a1e2068e8701f61aa279cc2011e721cea7e1cfc304013c7678e8200a50b08041aa83eea50708042b08604a0830c44474871d0b0d35ee18888e9119635ea7a7c36909e6032c45e8f4f20820544305504192ca41027cac3691f2a2542940c36912a241041fa879c9f633ec41b44ef386d20fd41bc504d88ce00f448d89ec9def119c1d18ef720993ede233803d1dee209277ccef908cd3c067808466a0930e8c2dc904916e20182790c3a3007a3c8428f4fa7874615248264d719ae20e8a825d04b071a0e8a7a9c19f053e3d747a95047a08e0b240cf4f35833e3d7479a4d679ace1ddc14f4d95853e3e9c6ca5045865a21cc82284511f6d413e1968085209e2b440ae4ffd865a24047fe8ef29e3f0cb478f815ca4ff1cec0a48814a4fb00c439d527b89e6032c381893c9ea33d442794f73819622f47b9893c9fb73f6c0654f239e461a842dc527990b216e282bc873010a411482b527790e6021481f8bcd09ed49d64398bcd01993fbe7f783e710e53d560428f55207d35ae52789511ad61a2a797cf2f149d49ce527804f013d49c601e85491049410e01e8a2713d93e468218f9098bf223435c8c5e9b3b22342a58d9ca4df22344b6526d911a12aa935c88d098149a64468048a4cf22345d55265911a25ea931c6af033a435a6e1c6af086a370a930c6af0262367292fc6af051d49763578b9aa4b71abc3a052598d5e1f9a92bc6af010d495635783aca4a71abc17352518d5e0a6a6a6c187130e3532692c1870c6a34927c1c1871f05342e0c3856d1a15493e0c387a0a49b061c5ff524b830e2efa924c1870e25491e2c6821f1a4949162c681531a15436e2c68b2121b5490e2c6812aa4831634377523f8b1a2fe291ec58d13cd48ee2c68038a47316341dc52378b1a140291ac58d0a0d48ce20b842d1a49384e20b808f1c2548c620b875f21b548be20b83d4a45b105c162522b882e2782914c41711f5489e07a8ad9223d489607a8a1b1b8530d607a89ab1869409607a83852049488e07a833f1b39488607a8b76a43f03d43d8521d81ea077a90dc0f50501424e59c88b72125326e59c8a091935486659c898f21ad485e59c86411b85485659c8a8d18bd3b5659c85b51da9484e59c82b0a4232ce40c7520f96721eba906cb390725482e318893f1a15443631888472219482631884bb21b5481e3188ad4a40b18c45cc5203888e1adc6a65201888e0edc8864cf3888e239467951ff888e244486d51fd888e179a8fdc447045d47e622381eca3ef111c08551f5888e2bca8f9c447100947c6223859ea3df111c27a51ed8f0a0d8484951eb8f0a1b0486b50998f0a100c84c51e98f0a0af461a51e78f0a2d228f2c78507e5478e3c28a74a3c31e143c551df8f0a129a8eec78511dd476e3c285c0a3b31e1432851d78d76109c64d51d58d7600546e151d38d761ba461a51d18d760a6476a51cf8d7629bc81251cd8d7628a46ce51cb8d762f828e4c6bb11ed471e35d8316a38b1aec3ea51c38d7605f28e0c6bb162946fe47485030b0d3b1e4748b5b1af540765ba87ad203a3b1a8dec943151635328ddc943001e34928dcc9431632384a8dbc9430cd6342a8dac943061233ca8d9c943133146c64a1852ea35f250c0fc51ad92861f128d5c2e5212546a60619092a34f2d3484951a589d6424a8d1cc03212546864c58ed4a33f2a3c76a519d83323b528cdc86b1da9466641e8ed4a32f043464d51958426326a8c9c62f193546461d090d6a31f2a5486b518d8c4e435a8c5c2291b8546261cb8dc2a30f0a5c62f51858946317a8c1c5af18bd460621c9098a2ff2a2484c517d82f240928bdc595204945e64b59024a2ef1a5481251758d6a40928b9caaf186945c60df8c34a2df174c61a516d923a36728b5c64d1b3945a60398d9ca2cf06546a65165873635328b1c5b11a9945865098d24a2bf12c4709515d9492342a8adc479221945665cb910ca2af0134886515583fa33ca8a9caf519e5454604b90daa29f0cdc86d514d93b22d828a5c23315ed45264e580cca28f05241f74e87976e3a1a7e2ce811cfd406e72187a90a2a004430f502f9ce240ba6b6d01b1ad93ae67258eb89ec33d8481e4edf8d5a390c7388735016e3b7a7dece571f793ea67238fa8a0d337948344fc19c8e38447058fc11f893e6672b8c6f1a863e627f1ce471fc540d673a90349d9f390c7674ff59ce23fd28a2ce6b17693ece7238fb29f5f39847d751439cc615ba8a0ce63128144fe731866ca27b3984002513b9cca03a289cce6511c144de73b826ca26b396c2b151339cb624da898ce5b148544be7238b4ea25b39b42aa512b9c86187a894ce4315f5449e721873ca24b390c4fa512398c229da890ce5d15fd447e6e280d6a23b3974358511b9cba01ba88cce5d093d445e73285cca22b399437151139cca2aa2888ce65056d) (ReplayFast.packedGroup 6 0x4b366eb92cca76b3f4436f533da0021b7a621cc4326794ece71292a2a76321948c1894521294ebe3be9124a75b30b46188f391af94eae6e28e1f1c324e9c6c593a988b24ad29d3cf911f114e96676920299f736bc20b82fd19f54e8e7438e23133640c29d0cd0b04414e7e65b92831f863b1c6708b231af94e763d58c6d1dee3be478186dea7370dd474053998e6a42026c3c9c5047a361a9cbc2ad154646fc80e53959eaa40243d58d71091e40f478c8f14a727304c5f58ecea7233e5c89e93910a4e0eec8ee8c24a7233e5c89e852722214e3e6c892d2a71b3ce46be4eef8c862a0c19490e31e1a25347a44f37a5063f0c6708d7c9ebb3d7410e882b1e6d40fe81f800d0c3a3bba6cbcd97207d4e2e697819127132d2c96753858f96074c5518e2327020f349c253879ed63ff46048cb7270e3afc77d538798263dac94193872506304c7b5938925064c546098dab1bba309c25e8da31f864e2c42d8bb3241e473c95d814502aa48546548c9aa71713646d184bd0e02392c6098dab1bba442c8528ac50be222d44a292bb030a0e442d189752442367462f91cb239e494c63c8ca925321fe45f492c113f620dc9b18ec71c462a8c76085bb26c2106472a8fb527164bc47d1872123214e2e8ea8dc91de20f348838e7323214e266be8ce11f86150c51e815f25760e447ff910aa70f4e1c6098543147a057c95d936f07214e1e7e18ce11afa12f475f8e871ba24af41c8926526e54e167588e0108324e0e7da9064a7031c047118aa325523d9473c5317a50a4c5a9bfd253219e370c20a9374a6fb374495b537ba6be3ac29bccf6d1e5d4dde8048d9502b63d529bac44d258d4dce7ff9371a56e22d4885536f9ffe442a9b6cde926694dae29d90c6a6d341bc7aa53678eae431a9b2cd131edd4d8e6e990cea6c33b042dd935fa3fe10629aed10b116a4d6e6e892b6a6b3335c9705357a50a3b129aacc8f23054d4e78c914924ea4d4499f906ea6a33c648a49275001a41ba9a7d27d1d894d1e9429346a69b3894769534b9f864a0c6138d7ca68f35ec9a38ec6a69338947565347984e3ce2825d00b209640248a4903ca68b293496e534397521f1c84f53419706324c3cf85c5233236ec95e533f9836369c8b4533d983a130a99dc0b722514ce622591989f5b17a47d6533798da3eda99ad13d1f5e149c61253339d7e3bea996cf2f26594cc65c185e9244239f47ed80211bc24682997cc6d1df14cb66368f00a65725348775329a42611da993cf2f264b4bcc7b65323a4ea3f965d48fe4a64332dc9428c31185a4c5a98fd1bf2082338493e531d9c7e020432190f8a63731ac632930124e94c666328c67219620fc86453179d8e35ec6708f38a62b30c498a8c2d19c235f465b9282a62b32dc7e1531399723daa988cdf121bd4c3e65c8cb72375348e6918e8499b730b46be8c31197232dc78f8f390d923c2297acc311d8e3ce465c8f071e3e4bd2667d307186230b461d883b1d4e3d8c00889af224e36046678cd30efa49f48da8d7b19b2336c73c530d9932325c985cfdb1f0e348e6a38e80a28f3e447c48f07186230b474491471df63afc7ee8d2325ef4bdc79c501d996a4072984d27d1af54c1e81689351e3a3c1c982cd2325eb1b247c4527f8abe16ec8928d931cf1451e7448c31185a451c97a927ea607387495453018366317455352ff8ed64bf62848d6ea5f7387416c82cd25f34aa47458ff2a5ef4a1497acce11d894bce64c8c970bd23d0a619cc31186640747448cb71e713d6e72b8df91eb53df668b8f7c9ecf392c6fc8f669dc731bc72b8ee29fc31b5c7218fe11f9a26c27efce4b1fbd3fde6a18c6f1fed3ae67388eb89f0b395c6378f849f77392c70e8fba9e6731bc69d8f329d7b390c7258ebca13b377472884590d493f967388c8f1fc93dee2e18e571ef53b767218d3f1db936b66d686af17e64272978cdaf0d5e212c3ee50b7830e117485b52ef9b5e03d453587dca5db36bc59c86910fb943fe61b8631067643fa975c4470a1e33ea974cdaf0f0a014c3ee52e79b5a1aec414909ca5cb36bc35d847f0fb94b8e4a188d919f54b8661b8943144a43fa96fcdad0432427296ecdad0412427296dcdaf04de1f72891c96f22454b663948cfaa5af30dc32590fea5ab30dc48c90fea5a730dc09690fea5a330dc2a390fea043391c44285bb204140d66ed9034a03f22ac60d901e9d53392c7128cd51bf2390c3e785a9146e3aa418c4fd99bf2392c2e18fd89dcb314c7724fd399b63f4a967ce7303a1344672a8d1103c14b366298e4b09314b2e6298e4b10bd3abe7288eaea593395452852c79ca6044a7a0cc6b1e813eae6358faaa58b319473381f4a58731947338ae6a583319473383f8a57f399c68b86d0984339146108a0aa57b37747288066a57737747288492a573314c7258bb8a56f314c72586aaa56b37747288284a567377472886a49cbf397c68d862ca563393c14152af9cde10ea956ce691a321c62955ce691a3213fa954cdf91c9627f276dce4b1db54a9e6fc8e4b16053b4e7258df91da54a967258df906314a8e7258df90c493aae7218eaaa543399c68b82aa9cb3399c68b81ac9a27344c72c8d1d11c54a7e6898e591a3a0c12612ce5f184a2e026fbcda9128621dc6fb4def983e250c22d8deea53b36a454c8df6a53736a43638df69a1f)) (q (ReplayFast.packedGroup 6 0x41eaa88cda72a2153866b88e6902ce1a046ca904912ae54561ab82a12119547e7b594ff2a3e3afc77d951d1ed63afca7c8cd50efa40f4a7d8d71209632cca8a8f6b1d7e318ca7c8cd50efa40f4a7d8d71072a44a4a7093a300223ff46298dd11b2240846d18c1912d209c49ca9047081e36748e692610722062c9ad92b904a203042788789230e544c95a55159b4630642dd88852a02541c8928e8704423a748398ffd1ba25454a9095150efa221489280111b223afca838e872a0216ec60c8da329f635c488c839124ca367481b840f1de2411c70c8df324fd44666e88c191b464acc95a82af1ba23994a7d8d712a22411c6f981bd1cf2412470c8ef115ba40dc540920d23ba479ca36805b0f6a366c0d0867703e242fc8a091eb14c64462a90d3951b2e1e94a908b830722483c91092652a320abc1bd9178aa333dc479685a919aa1df48928bf71d4a20bc8fa8fed208654647978e7723fe45347248443200e455c63f8c7d04ae39a46ad91ab1ee554866e88e772569547e670950d263e3beaa8ecec7196e4a0aa8dcf7106363e5c6f28d68aa331b7c0ad813b1a2631b452f8d432099545e1b291feaa2b1df44429125105e3ed42dd8e4f08b23bc470c83d729be49faa89cca32525544620791cd03163b9aa87ccb7262d54366be8cb7250552467119490aa174acca84c83f2569541e4428e23206154167ca9272aa0737146e88ead1e49540644290211b264492a7fcf6b29fa3a2475f8efb196e4a0aa7ecc09203953ee7659314a9f31eac2478f191fde49d4804903d1ae24c5477d8f6b1d7d4c7e7b58ebea60f4c1c5ed8c31185a4c7aa7bc357212953d645a9094a67f003499f54f39f1653c64ab9094a9df37646b454ed8be24252a75c94f19224b72a74caf929cf324c28884c2a9cb0dec8ba54e398a6064c8c18251256d53863be90731d1a44a2a57c0a3295d537e7009064a9bb17a47fa90771cfa17cc6a38f74a9b7387c8398fbf1f65536692f9102a9af266c95254d59e1e3ecaa69c4ed159652a490990b2a9a3499438554cf8f3e37845e391d0a99b49ac8ce54cba0f20a8461254c9967a4262a63c677200d53163c48d6ca987375c27892b8a8c33854a3054c19836460aa5fcdd7256d52f606492b8a977033c43f817b216952e66ec88bb257152de8f28853291e3fd44858fa2a96b028486754b39652433aa58cfd7295f06ec7d654ad9b3a45eaa55d2e1107552a62f9844b1f45529e2f984872165529653990b4a9472e7479d54a18992527e2e78faca93b484c42d549ba5c20e1aa4ccdd91fb5525e6328c6b056552566db8db52305524e6db814502aa40646548fa2a923266c7f5548f92ae214c843548d8b064802a45d025016552262ac90a8a80b3bec6e28dd51b9237447ed8ed7280a3c92a43cc1d257a4aec6dd8db9028a40948bb8fa3290b324c8d0547f90b62ecc907947f239d520e7328f0ca903483c8bc547f9b724af2a3ecdd3256551ee46d8da5239d51e65958aab1f5951de4d7907aa8eb2cac55593d6a8e73a047ed54718666214c06790869e8717a411e89c51e8551be2f492bd20ce08f47a1546d847a27147d1546b9eca3ac2a34c34326c54cc664993309a473ec41ef86531a45519e6e89066a8cb3ec40dd80a327d5518e70492e0a8c30b347f9545f9f621db437293eaa8bb242c740545b8666429aa06cf19281a4522a2ccfed22495006a008f6ea8af36449885455a402102aa29cf41184a496c2cc5451942e49e2a27d0ff0ae1513674e92d4a897255c84d54478f3e324c5e39446a8930ccc85a543fa87e3ec2a23cde123315116647872b28673784a1954439d321692a20c27120dd50fe1a282b927d550eea1d8fb0a87b509476b5411983a50426decc1d18c62e0c3958c9322ea36f46dc918302aa4acaa1dcaab16564faaa1ccdd1286f4d6c06092b2a86b2cf425991a2a867200c8cc542fa85e3ec2a18d1491cba26d47c58957212d50be26485cf27d550b6959942b958a442aa14cc1705ae4292a13cf3121c5509681b8f24a847057c885542181ca32348cc541f9cba3dba74dce9b20fd50766f09102a83717cc22593d6a833028c0dd83bd27cd505e1af8c5ea82b0614907877921a242a43ab879f1f45504e6e992bca823369446d9174a81f163c7cb540d9f16159c78a540b9b3e4f827a6cf4d2105416e82d9106a8133684a03cc1b2781501612093b8a807351c95f54018f323a8489953ff9d4a21727bccf791e194ff611e93d6a7f7483c6168d9f1ba6473c95e9067194a326a9fcc5f3089628c498553f790a642ca9facd491a963eb29f9cc8f1de94fbe39593eea7e314446f49198a7df367c60e9174a7b3324c8cc53dd9706352c6a493d927b94fb66a58d491f624fae9f28e84a7d33ce46139356a7cf3e1c7ed93e5992a3a029f1cbdb208246fc613927ca7c330749efcb6322e94f7695d93d91706051495e8e811b7636e473e80e522ea31748cc53db947a4aea9ecc65307be4f5e7408e7ca7ab064c80a93cf12ea4af29e9cc8f10a63bd274ace9521c54f467a588cea79f17a432983df1e854f36006933ea79736849e053c9a50a3e2478353c78666214c85a53c582be426a9e1c4f121614f0630e9168a5d736bc975532da5c22fdc8924d219a424cb29dfcc6d1df14ef689793bba4a625d29dcc2d925454ede6a180812519) (ReplayFast.packedGroup 6 0x4ddc2e1935f2605566e00d9294ab232104ac88264ab3355546a65597937242929b7d037256e308445a936f0d79564e5259592ab2b375c95c8a351fc5564e87c8a07220156462f08d12ab1f373430c912eab1b3cc4873558b98263f847e18ebf1df53f860af8a3d1fc14aae6ad92aaab13103c85e558799ae37d458f92e0ab0b375c81b8619241a2b2c89751119cca35c47338b1f208e26fc8248c25129a44f472990e2ab0755a48245545944218649de55698b52253483f923100214eee6e9905527763f8a9decdd3277a4acaaa0d3bb26c5547ea8f957f2a3e559caa08cb71ed653e4ab48e1f207a32cca7d93332a7635c46f88cd729fa221449995432a924cb489295291de2399c48784b9163e20bc5fb801104422b746e5904723ea3a848fc8ea51b223a74789924f1b4e39e486f8ff31fae39145c68cc91cca393c48f907d2aea4e542079544aad33daca7c8ffd207a53ec999953b1ae237c466b94fd110a24cca83932d224a54a47338b1f0022411c6c89569266637446038c0929f6560c70c8ef108b22b7481b8a810316483480a91db23d225d4a9192b5107e311c86a8d731b6611ec8e48b1f208e369c8885583963e411c6d38dd11be253ec73c8e450f963bc422c8add206e2a040c5920d202a476c8e4847b12ea43546b99523256a36cc41f9110aaf755ec89255819ba240dc809909caaff32dcaac557d99aa55dcabdcfed1c3e002c7f955799cfa00847ed55778b523602a2cd459001555d62d487a5226242ac69f90811562344c52f557394da0ca47fd55719a261a1aab7d52b20f555b66a1874f210955ae32c952b9992438299ad1c91f2e3cb46f586df209955a66d38dd1180e302499994fb1bba103cab48e191de2116456e90371502062c80a91db23ba47a48e491cd12ea405ca918c4721aa35cc6d98cab266a3e8aab4cdd11be24c4473c8e651c8a1f2c778845915ba551681b8a810316476c8e490d51b663e5aab3cf6b196e4e8e9d18ec6aa83547caa08cb72ab15506a8f8cb71ed65504a7c8c071c3e40f465994fb266635c46048df119ae304caa195292ace4cccaa19529182637c4a7d8d711c3e551475f8efb1f8631346258c472ad2550ca948c1319ae37c4a7d904b1c3e4b844878b1f208e369c207952f22d2062c5d98f71206e3b3c77882cd0f960f5c7f98bf120b2441c6ab952aaad3070c4138ff3059a3bc481b8add1b962a040c5920d23b647748f3885b21aa3b3c6d8952f239a411c6cd844d0e1a450c82481bd171a43d2aa2cc132666335c6038c0929f6551497088271fe60b347789037150248348f4885b2845559e9ca81af2a923bc481b8add1b962a040c5920d23b647a48e4885b08f6508c4898c4b188e3b3c6b990d51cba36cc6d891cd1ca6444497090ff0386209c454860110460bcc73c90df1fe63f5c7b78b8d198a33244b4891f1a2641f4898525798f232a41bd87f9258e495c94955659992438aab1c7cb07ae55349249150aac332fc87a555f982a442c8528945137255766d18dab18c6472c8e7952f2032556e65492c0aab3309c7b59402aaaf181c01d92caaaab335c25c8d451a164b52aa9d54f248648e437090db06ca4abaaa8ce531edd553e0ad82d121b555363e59518aa97369ca975111a3ba399c58f904703e214248888c252189552670f82cd0f963fccaa3cfbf1cf155166098b1f208e369c207952f1b3a2ecca119170aa87335c6f88e1f0e0254e441d8ea71ec64b845f884b91fae458aaa0ce77270d4b8e6d792e2aa7f056c16891fea6674ccca86553d9d965432a9dce8927474ccc941552d954644663808eb0aa732a8c75854039d963f0aa94cebf1d0d54766d39537881e45a2a8fcf6b2a3e54dc75f8efb2a3a3daca9494032a523daca7c9539207a53ec6039119039241cca7d8d71182a387c205882723623a4c5f88d9120b23f246d1952d0b76064c9d19169206e39e487a8e53081e3bc466090472a32441c0de8e031ac23d249d2875d220154b67b885bb2096356ca95952d10b62ecc90691cd206e394c2078ef1208e54646f98e0321ea4e940de875d2a6154b66d18c151ae242544ab88b51b2a0dc482486772a5954e6a948f6b1d7e3eec7435403a9f64e54839840b23f22fc482c8d91104e46cc005923d1e6248d474e81c91c3e3afc60a903d1ae2412c6708cb329f216ec26c81af1f923eec6d18fa920f639e4a6d8e691d0e39946cb8ba10f4a380482495191de240dc0c9818b241a487c2f491cd0ef216ac7299403199639dc6ad92ad0bc2420c736953520863cbc73b81f11eda35bc7ed5403a2a2056c4938d13255a500c7b7553799c2543498f8efaaa6b22241bd90c6aa6737cc13890deaa633d24880552b93720f4c821952b037646f2a97c40f239954b6965818b241a473402d840f208e37cc0d090f51cca42faa95cf3b1e5d53de4ab94f6aa5339dc9c35527a6ba2b14060910b26fa4054031552583ba3dd2a91cdc9213945366d18c150722168c7ff8d9d2396473c852840f194a26e4960551987ae419288cd03d1ae2304c7e481671b2a255c1ab90950fda478c8f28fab29c154866b7921f0b553eee5518fbaaa27064c8b492b91ca639b4872535d98263744959839124ca3ffc9ae52bf94da249c09d8d1314be3dbc6a292bea8d72a8ca3553a39b5237cc8b4840f208d51ae2dd870128d6)))) (q (q (ReplayFast.packedGroup 6 0x3a1c6eb84d9183236ac6cf8c63185a53e4a1b81c929f2335426c8d7108d20f5c70a94610016209c5f8840b1fda490482c91f9240244948949519220e1b4c3d983950fea380c6b09395255a46f427083591a8a46ec8969289276e394c82391cd12425632a1bcef1206e2b740c5920d243e472c8e791cd1596394c89790cf17de39944fd90492b3a4e545948acd146a5574960835f194e47543ad9190ab833ff459195811de211a41eb95c1272a570ca978c2916524d8c565920d241e50da86bc155203157166cf8b231ba630646d58c6308b2548c9de83910b4625d46ce91cb239e54bcaae925325820d7c12890cf194e2b3451a95c5111a16dc86b55c58eb64752ae1c18b0b4650da614cc191b5630a463191cb239e4b0465392e523a9570666a85a90da641fc4178bf723ea545ca9f8ea51a2648646a191baa433306452f86871ca6399ca5654e1888a412297ec4c725f956fe73290e2aa2f2f04a8b559d99aa16a4369894d22523a4674890e2ab1b22e4867559b9ed655fc26c8c191b563afc81e8c2d1ae2367c63194f90ec64aac74387012b3637146e98dcd1bb63ff477884692b1a21948ba9169221642944ab89452b3a460c4dc83d3081e20acade558d88d20724380876309b230646168d712b1a11a40e484d9185a35c461587ed23c647947d595bf1b1e4beca70840aab7f367c60c8bb3239a394c3b191cf1cce318c6d58c2b0fda478c7d5806324a6216c90991df0e0230146138c2d1c8e56fc1bd80e5208e48642f88957128a567490a8e57137220ac5949295200a30847318e7720ee39b4769883b08323bac8d88e931f6a207c7a491071e1a2a1c89d521980c6494c3f691df180a486459490051842479c8ee8d9b1f46068408e82f5228148668f287012b3a2d0490c55bfa39a394c7b885e92096410cadf87010b864c0c41d84191f6a54647968e031e2e350c0129288ab7f4e54a97882b208e3e7436f904d1a8638fc7978f6d2b723f6aac6d10b12ae3654a30800b17e2102c7b19059245e4804769910706e22d6469786b3259d566e7b58ebf25563a1c3b18c191b563014abf903d185a35c46cf8c632b361c0426c81c91c3a563465f92f8ab373ff49c3911122164294562894528fa0e442d18c5f1b3a473c63c8ca92b3556f665495bba53210cc96052199f46242c90c55b997963b4ca59ceeb250d444642d94cb241e548aac6c7010ec630646d58d9f18c630b4ac68957128a56748888c191b3e2ecc03194b32ab94446852955f137222e4867844d124245b46ce92150866556c8bd558dab1a1c043b18c191b3e30ac6318c2d22161fb442d8bb300c6478c8f291cf239a494c7d5912f219e2c3c87680e501a62ca412e8fa324325672ac6c7010ec630646028d9f184e30b4a65910b12ae5674aaf88b910da569aa59d253296548660bd9086a1db36ac4fd925d2396470490892c1194e32946548dc320321d6c486835f21da28d45669218a1db4b1c88b8c7721b14aae3b18c191b56367c6318dd7255640dc0c5920d2382473c8e6885b1596442caaf90cf128a27ec8769018a557375c3b18c19180a367c61394cb221622d495b8a81241a477c56595a6a1db31e496354cb9b3e309c3f6806323be494cad355b59ed632dcada5463921e518aac5d58b260556de954958b86e64a8aa31cd811fbe518c5fb55b5ab6a33846be9283263e3beaadad51f266654ecada94f9266653ec81e958b12663684a7c93332b6e532c6e990550722499477354cb9f863afc77d55b7aa521c041568cd71fd6385c77884592a8a3f0c75f8efaab173ff4ac582ad0da6330c65f9529272a56dc6eb8cd712663684a7d8d712996375c6d08cd71ae22b7481b90390c3224c45408fe323b6399449084451ae6411c8248e732b0e2fdc3b78601225243b41ca87f52555532e77882cd1c2a5184005882717e23a747f6958720b244a482395191cba1fd4490840f1c0236547f192d509da1c2c45c8e6723ba499c8e494cb217156de7e18ebf1df5562e999893329f2335c81e912500223a9cac594fb2666335c499912504423a74a308ef11b42301c6049037150247a466b8933224a088474e94611de240dc9068acb1bae53ec6b88bf72b0e411cac28fe32b6e16a46eb8cd7126644940088f4517ee53ec6258c472b1a382470a92e11de22b7481b8a81031648348ed91dd23922b2c86a8fe31b664442ac6cc47189616a46eb8cd7126644941108e9d00223d1441794fb1fae3fcc1668ef115ba40dc540818b241a476c8ee91c9159643547f18db322224cb47078ec91a8a480aadbc9212729562ea948701260556d6a7e95b52b163ff46098da129f240f4323942310b62ecc031920d239a494c6d0958f1de238541eb82cd19ae53ec6b89461104e2fc4205958720b2411c20793952b6e170c65f95292a32441c6eb8e011fc644bc9708b0f0972412405d9202ab6f563c77895b71ca653ec6eb958525723f8c8978ef11cda28d47328b0f28c24e54824800b129a5632adbd2fb2a5156d67e18ebf1df556ce88290bd2b63391472a91fe9ddf120477755af9e4a56b61568e1d206156ae1ca86430d0241fca2190f0ab531c0466a85a90da641fc00882211d4e569476d55a7a19e44bc5878c20ab4b07940128d24ab4704dc95a55a19c3a3faaacfd20d1596433aa70c5c3240253849ca559da72a) (q (ReplayFast.packedGroup 6 0x1b247c48f072baa375c6d0914926e633849ab94fd154a5774aed8acb241a3b9a9b9cdd7091e3c6478f86c91f123c1c8048cdb19c630cc552937326dd477e7ee8ddd1ba6477c6738ced1afa3e2478393571e7253f46098fe0a3bf35c46188c971f123c1c97b94fd0dae304cafd90cf225e2c3cafe90a522162b142f888b5128a51f44ab81850722168c4ba91df23c249b46ce8c5f2ba630849648c79252a4dfc5f4875b23d557f63f6885b23be483c84e8c20a85b21945c1942cabf72b2c385920f1ffe50b2afcc5c31f7a3dec987536599d6059c72f864326c957de6d08ff32b9e209caf6958720dd57d670e81c91fe6002c3808f632b1557468058445165249e4821825b2ba157ce38081c91c3a562c7538bf11fe53e0e66b8ce31a1a131c490906f1bea2c7caaa92d325aa3d3c67d8e391f0557c64dc90a5219657be90d80b2abdb103c83895eba44601e2af4cd4522b9579670e8da120121eac2478d7119ce33b468b8d1b1afe35f477d8f891e0e4d5c79c94fd1856304c3238bb300c6473438092531ca6563c76b8ed9286e3a9c82c8f692606562c65f93952a3254bc7018e01220241baaf3d1492012123c78c8f152bce123c78c8f152292402473295e524f208dc26485cf1e9d579e8828bef24f21744af2c25b0d0233a2829ccd7121e4b8496892d325aa172c91a923d121e335c6729053108234046a18d451a2648cc6a682d1178218542ed86e09cbf39744da94f2a5ef4bdc7444ce999d25764886849516162254878932b0c86397aaf1ce6523823684804900b1e32336c6718c33182642948e6910b1cba255c7c595c719ae243c23892e110ba4512af0c0b9291d577e6eb8f1919b6338cac38c3320de304ca8855dd83263b9aaedc4d91fe6102c41393151df64524804900b264e410caec92791e2244145f78ed70b9e575aaecc25b0d024802788ce651d2646c48a49009091e49e47a489bf20de190c78855d789b211a4900858323794dce0c98ee6a6df402c8a59327208649ccadf8ef2abab375c98a8efb1b4245242478f192baa4dbc0e48ed919b640dc81c8ce3031648348678c3310b6574a9b7d0092b924c9c6eb8da1091e4dbc670935729fa304c26c9373201644bc8678e45161e2ca493c95d120854dbeae493271bae368478c8cdb19c630cc60995cf26e6433aaead1492012402cae493271bae4c5477d8da1091e3c6478a95d50392153448f8ed919b640dc671818b241a30cc8e0885b1596304c852912f219e442c8e68e5d17de39944ab92791f162534ae695c6abab375c61895d519c24d5ca7e8c1309b24dcc6098dd71b423014804848f225e433c7228b0f24f24dbc906885b2216255c7c5837128a957566eb8c31091e3c6466d8ce31866304c9b98c131bae368460290092016123c89790cf1cca2c3c93c936f031648348e091cd10b6442c85289571cba3e2cae3890f1b1e11c475990f0aba7304c852844d239957463409454ab9f335c804900b16522484821906f121e363c6fa944cab9b243c23891452b973d7c89855c99bae064c7735455a8aa363a9b9cacb0e1648349b955c7a08604cc63692c6ab7f326464b85cf09923d42acacda1229240242478f1919ce33b468c8d1b1afe35f477d8f891e0e3c9479c93571bae53f46158c130c8e216c5d980632b0a48348e692531dae3b64aca8fe3225e385478a8e65161e3914a1b92791e7e4caaa70d4fb1ae23b2c6bf52fda4a64d8aac6c2ad19aa40c2a1bcbf11fe54f1e3bf93c69857304c0af86472215566e6099422ab6b15dc84f551faa3e56d465b959aaabb2ca4ae255839d2643e26fecc051646374c6cf8c2726c644bc587892116523084614886cab43374c9de912f01822b2c90692b6ab83219414891692aff429422690ceab173874ac5559ba9f23dac75f8efb25063a24acd94fd19aa55fc26c8c191b56367c6318c2d207a570438082ad2b423ff46e98b231bfa0ab43808cd50b5241fc0088ea71d5a385c7788459277a39145f795829bfb4e546fe8b2926c62b2c38588b9241e36748e78d8d256620ac072929521ad37f65918dd32b8a3bc423482ad0e0237e466a84d9183230146cf8c271de20f3470b8ead107610647538fb523e647fc0089519220e34e483f8dfd0fea4c3c6888d431cc646dc62a955d117221b4610912eab833dac75f8efb25063a24acd94fd2afe32cc26c8c191b3e30b4a7c8e871bae57047b58ebf1d0e375c77d92831d1230acacd94fd183255fc81e8c2d1ae2412c6cf8c2729f250dc04c958d206e064c540818b241a487c7b891e323ca473456585ab1f56394c97e81c919aa13642d486d3225220bc5fb80111e8a3cb4a708e45199256fc88254e19d4a47d426c903d196648046ad94e11d4a350c8de8d531081538678b816704964d9297ed3952a5e411c97e8e4504b6538488252fd8392335426c92fd19aa1364005840b1fda48048948e691cba1fd46ca86c314e6422a97ecea31c12382c7108e7725fa0e543219129105e2fdc9008e93028e43e297ec5e920863cbc33b8f6d25fa3f6aac6c1c91d7e3a1c6eb94f919aa13646028d711de211a41eb8e1528c2002c4138bf108163fb4920905923f2480489291292a32441c36987b3072a1fd47018d61272a4ab48de8e6309c20d646a291bb225a4a249db8e53208e473449088b910da308488254379d7e) (ReplayFast.packedGroup 6 0x545c93c91bb129a507a7a7d00920164c9c64c8c971e323a8c66d95871fae41bc099834320861f6c2e78f4eab5f433c565920d1dcd57de78a95f712663c1c98a8cd52012402c247844512422ca493c906f2b5e4c5466a8df5163e561c9968bf7055a44a479283952b924c9c82155afa75a072479f9043264e5724ad755f7aba23c9470e82ad2061573ea7c91df19aa1eac2478f191e3e1b24a8f9149201235c46738ced1afe35f47c48f071e72573c2478f191e3e1b247c48d7f1a3a346c68c8d1719aa36848a490091cca43ac222892124f241bc87795851e4a38741569030ab9f573c6d08dd71fc62b2c9068ee6ab9f3c9470e82ad206157466d08dd7219e2b2c64ad20d1dcd3cfe66a83952bb220bc894541f8e9e438a731c7012b1557eeac790051dae39141ac9106a1df35fc77d8d1b1a323b5c76c83d71c2a43bc69788271b1d34be68d8d171d2646ec0408f0ca1df294c27784e121de441c92484caa1d739944998cd5229240242478f191e2a1b4c2d4907f1efe20bc5fb8011137e3c9c7528f4524f21a1c4a68d4321d64384697930ea3bf1eac2478f191e3e1b246d08c052a3e452480494e129f2477c6168c2718323e246b88f0719da345c68c8d1b1a3a3ce474494fd0ec657ec3d5848f1e323c7c36491df1f12547c8a49009185a35c46bf8c271e0e33b479c8e8929fa4aac79287010ec63bec6a58d491a3a346c68c8d171832368460294f91c3a398c70e87011b42562c41d84191d4e3a9479394371db23734a0f870b219e44bc7328e45161e4cac93c4e63a72a398c70e87010ec630646d091492012399422284c712422ca493c8f3f01b650dca0f8ed9086645ec6e692c1192a57048a490092016452c9398ef31f5a3db47978f730fb6410a731d595219e40146e68e451dae3b64a1b8ea720b23da49178ed32a32441c7018e011a5e48cc6958bcb22024b3c8378e632a5e5742afdcfdd1ba64444afd910b219e44bc56289571cca3914587947d1f1649e41c88b5121de507c91a80a4aba321b461055958e1622e47ff955e9e7f3a9c79f9303198632fc877541f9ffe36748528e53283d477e3d5848f1e323c7c3648da11b563014a8f9149201253848ef87ab091e3c6478f86c91b42547c8a490092016452ca7c95951bf23874af28c311f123c1c97b94fd1826574455295cf187638746fc8d0d1e3257d466d8cd70e02562c41d8ea717e23fcc7eb85ed236e35148b355cf9e2a573c61d8d0d1b42335cafb9169081e41bc6fa8b1f2b0e4b544138ff31fae17b4acc55f799ae326464b8c3b1a1a3684804900b264e410c48795f70bb60b342f68f832bda41bc6fa92d52aaa3532ae7d3ad03923fcc005840b09b21c0491a8f63247a4c0c7698cbf24e64804ae78865020623cc8b48e531056103c837936520863cbc73690010dbe31ac63390092016123c82683e517963a0c7b68f3b261a0f4c263948f217e3e2c0d0837124f1573e64c8c972012402c99390431de6160c2e78f50aba3304c2478f191e3e1b247c48f07262a3bec64b8e1d1b4236ac8a495d118264c5477d8c971c3a37e478c8f1f0d9236846d5914919ae1c04ae787012b163bac7538bf119ae30ec6fc8d0d2522176c2f695e922c94a4670e8ff2ab9f3c54ae78865052257048b490a5221636d46e68e531056103c72e823f0e1a11341e985f1116a25148c18ed71db241bc8028c6125222c7c72291eb108239cc1799207220d573e60993151df6326464b8c6518ce30ec78c8f1f0d9236848a4900920164c9cae785db059a17b476c8dcd1f0657b4af890cf20de410c3858df51ffe3674a188e5320a5573e6098da12b9e57b48378d8f2b0e209aae8d3ad03921c04af98f152ba22194ae09169214a442c6da8dcd105608fc38683d30be222d44a291831dae4a54234918f1ce6441c7da840b1b1d574638084d90392304c64c8c9718ca319c70e90092016452c99395d12be2410c6c7800b08163d8c9818cbf24e6480477985830b9e3d42acac7ab091e3c6478f86c91b42547c8a49009201653e4aca8d711862325c64c93151f123bec7838f251bae57547048e211c2a3b5c81b819303164834993885b15964bdca7e8c13239a394cae98aa52086397c82993ad03921364af3952f105641bc78086432bc63994222931d24f2576423155e3a20a2fbc93c82bb0d02576424a9144aba730c497b94fd1b424524804848f225e433c7228bef24f2574caf181c91cca47046d091492012402c78c8f152bc633849ab94fd1826429426c91cd221639744ab8f8b06e233a4ae355d5891e3c6478f86c91f123c1c98a8f251bae3becaca8da12292402480595d526e6393c0e485db0a9a247c76c8cdb206e2b746718cd703262a040c5920d18664c9c8ed91e51596304c5529043121e577c804900b154a4c9c8218c6b18ce123c54195bf1932325c4c685cf1ae61f6c2848f4eab7f44145f792790ba22534adf95cd173a3e2caf09280abbf3c54a97906f1bea173c6a692d4a6e7123c78c8f1f0d923e2478395d51bae36848a48ff3104e4dccaef8ce126ae53f46098aa5228621940c99169256e4ae445a823f2129450e26c8ff30816375c98a8efb18d2319c6d0900920164c9c82195d924f211148a18ff30816209c5f78ed70b9e575a8a1d10509da2b2c38591e7241a36748a181e325714dce2478f191e3e))) (q (q (ReplayFast.packedGroup 6 0x3c9496f90371e5e064c7d68f6ca5bf566482155c59fba374cae28dfd185222e2ae7d4f923be33543d5848f1e323c7c3648da12a3e452480494e12016573c96f8cd5091e3c6478f86c91b4245246738ced1a2e346468d8d1d1afe35f47c48f071e7228840928fdd2b6656b47928dd71f063f8c565920d1dcd56ce4998f891df633546d0848f1e323c5487585a9225200441108ea71d3a398ca308f251dae375ca689036a5bf35c480093151f123bec659893325be24cc2478f191e3e1b247c48f07262a30c466a8e431b4245248048e512b5a3c946eb95b3091e3c6478f86c91f124c5466a95ad1e4a375c7288d0d12663bec6188e431b4216a43699129105e2fdc1108e9d28c23b5c81b920d159616243e880c5220a39145f7951724f255a438284431fe6381c9b255b39e2a32543e880c52b6640e481b91050326062c9068e4517de47243bc927920e241bc9798c6518ce33548a490092016452c9398ef3248238848159587275a0724af4929118ca319c72e87b3219228c47ca5291a25220bc9008371281a4a42815ccd517ee44a472e8e77219149066328c6719aa4904ac393ad1d46002c7f691291cba39dc864524197ee44a472e9290ab67123c78c8f1f0d923e2498a8cd52b5a3c944998efb18d2319c804900b22963b5c76c83d71c2a51840058bf108163fb482c9125225232fc3d987f524e654648838f8b1c0639ccad990092016452c9398e5d24823c6478f86c91f124c547928da101760d642709203225a491c6a2928d276e394c837902b1b0641c473b8f951612484c9e155b3a4f20a848a0874305be4bcc90694c31f294b7e7ee8dd303624b7c499848f1e323c7c3648f891e0e4c5466a91492012402c73295b3088a131c490927920de56746e9929508b240dc80a89751cee4ad294ac9331f123c1c98a8efb19aa3b5c7738193264e410c1ca9129105e2fdcac393ad079a5762acecf250e020ab481891251c1238944178bf7261a3a4cac393ad04b647fc2778f6d23763cbc98e9042ab6739946e98933262a123c78c8f1f0d923e246328c6919aa36848a4900920163c542d486d32b5244a47928bf700223d14ad9894d2b3a4384729874f065239b483792b90326062c99391c91e0237ac89e55b3a29240248058f1120864c9c0c98ee4a5bf4b7c6e98933262a123c78c8f1f0d923e2466a8da1201216a436995a922523c944178bf700223d14ad9893319aa16a489480111e8a2fdc749882f23ee1b4c98a8efb18ca31a4804900b252a3b5c81b819303164c9c8e490431dde1744837959d1ca641e2ad9d2792b6640dc5f7920d15964412ad9ce931d4a47dc98a8efb2012402c76b83d72b6647d46e98ddd196631946348da11b563024ad881931502062c9069265264e4ba48e48acb231641e48828deb1ca63914780953f1a86344c52f55b19ba63b9aad9d06f1dde410c99381931dc94b7e78a92df1ba624cc7c48f07262a3bec66a8da12012402c24781930316483480a932723922b2c4ba904320e244141ca906f1c8a44a43218bf72b0e4eb4aeb8ed708b239dc95a52df9dce3c9438082ad2062449470b8e25105e2fdc0088ed723ea3a9475384591db639b496f8da1081e41c43a3807924ce4874ad952dfa0de4b7c72e839520864c9c1488103220a56c485f52dfa5be0a4408191051c8a2fbc8ff92791caa2d4485e8d131ca63dbc52f86431a863c5a96fce6d229649cc75292f3264e410c77986432bd255c49878f0105d220ac6f18f95026e322c96f55cfa9f2477c66a87ab091e3c6478f86c91b42547c8a4900929c2402c8a595cf1fba374caea95d31ba636846738ced1afe35f477d8f891e0e3ce482a8a3d072255149328ed71dce5632ae9cd71262a3e2477d89332ba63e247838933262a3bec6188cd52012402c2478e65088a2484594927920de56ac6e98da1180a5604ad08c212bee2a42ad5cf25055a56ac156893319aa37d458f932cab574eb4ad582ad1c2e40c2ad5ced72a462e0c99395ab2085574e9b195d105222b2c79292f3264e483c156909d257a3b5c70b8ead1d4e0044755907f24e63e541ca8925208557563d5848f1e323c7ca8f914920125384ae78fdd1ba6477c3648da129f23c54aea8ce719da345c68c8d1b1a3a35f47c48f0721d64eec79c55d59ae24c547c48efb2b523c94aea86d312663354ac095a11dae391458783d72ad249e2aead3632bee2b2a96fd2b524424b7aab8cd4301022102aebc93319aa0e548948bf71d4a20bc8fa8cb3079a575c9008d4502ce55c294ac93307ae50c63698cd514a655a2af4c5e91932325c7b98d4724f54a4673b90c8992b32542c45365a36e350c8dd4f83891e3c6478f86c91f1235fc66a95ad1e4a24cc6a58d491a32345c804900b1cca1114490959924f241bc82190ef206e064c7d69378ab3333541ca9145288644a2a68d4d11fc54b567a78d7118623e2478392f69e9f339c7849356ab5f4c347b6558d9e4a385cac655f7a41a3b9aad4c9332b51573ea7c91df19aa1eac2478f191e3e1b24a8f91492b9e4c547c495f70b52123c78c8f1f0d923e2498a8cd51b4224cc369907f00223a9c7318f251bae56bc804848f1e323c7c3648f89262a16a44998cd50da641fc0088ea71cc63c94ae48dd704423a747a28bf7105e3bec6d08e651e9e385476b9037241a2b2c8978e45161e) (ReplayFast.packedGroup 6 0x3b5c22c9037202a25d473b92b4ab3306bc78393152012402c8a595b3264e410c54190ef275a13642dd946b1f523c944d781c3156a3cc48d88e932a2e3bbc8378da718ca31a493992471de63e6477395e9031637948e490c4a073304c78c8f1f0d923e2498a9009201640e4732896914da1e9483795991b4e304c64b8c6518d236ac6dd8db5218a0c6c58487471f724c9c7ff8d9d20864294885821d0ff225149499214ab3356647118e1f1e4a549c7ee5599835e304c78c8f1f0d923e24804900b22964864993904324e6402480593271b4e360c609931518ca31a477995e91bca43145848747241a3ffc6ce90a5221608745a087f9116a47cc78050399e323c7c3648f89035e304c98a903910ca4864852910b1b8a36e472e895722d23e2c729815b21c614647758f931e1e56647ee8dd12a5d40e6804900b25e61b247c481af18264c546358c6722963c6493990391c3e3efc66d8cd72622515c0e183c9097244ec8de50399fba549c7928e230e024aa441d8eeb0a3257e472e818d0bc240e48524c95a9fa33544428933192a123c78c8f1f0d923e24499888519aa4c5477d9009201656a42d4907f105e2fdc0088ea52366364475395a11cca25a4536906f1b4e570caba8fdd2a0657dc95f55c398ca31a4821932703260c6c8628dbb1dcd325689295071e2a20bc0088f251f6a364475395a11cca325466a912504423a745fb93151df63c64abd90731db2336c81b9587031641bc8e49070992b3f74a818c952b860114afb8ed71c321f2c73c8e011be255341e693acab874c5477d95c32b02472476b90711c321f2caf3550988b2542484e55e39be641baaf3d06f1be639e295fced71c324afaafbd581107e404a95fc9691b2247d465987cb07ae54fc73c92311be24afa809c459206e404c95a5575974225a4442893319aa16a483f8221249e3c4c74e80111b222fdc752882f23f23a848fa8fed1966387cabe90731fae247c66d907d1be24b4473c84b9199255d2ad0c885262a3bec364900b2296123c78c902119b64c4483d8e1f1c4e38647228b8d1fba3b5c93c927308b240dc56e8193150256ac8ed88d11ae556aeaf48ef2ab1b52e445d920d00b6068485f55b19b4e57b2914cf63135e43caae9d5d318264024805848f1e324d9494a906f264e37cc821951521be190c83d8e0b171a16ec66d8cd725a648a47b495b0aba73c94aeace230e024aa4a358f6319b626bc98855b19e9243daa8ac1c31e1e3a4cac385a5275a31ac63390092016123c8218643263a3c043c492b91502483480a91e510b625d472f90f11cee059c34092b51f1649e45629514a52b064c773559d889a45a29e1caa31c4643bca3593aca5233994804848f07ba193c93c906f171a40ae6f990f2a4833e24783931518ca31a46888aa3197e3c949208e1f1be643d40e183c92b0e3a7483993aca48341bc2078da726ca36746dd874722794d96aa5818b1dcd55a698a8efb1f1257766e88dc91e4a3b5ca3587cb19b637c49c055b39e0e4c540c995b3035e4c444d78f632bba54baad9d3ad28d63b9479252df8bde49e2877ccd7121e515a688cf191c3e3efc66d8cd72622515c1e48d9109723a747eb9166a3e73e2c7ca92b71a863ae4792552f9e4a4fee38092a8ab3341cc9888cdaa0733e547c587ed23ca523a89dce9d1fad3efe2dd90731f7e41eaa2bcdf128ae4b4a90ccf1f0d923e2498a8865032650b48858fdd116a4adc79290eb9f76550c66d55cf9e3e1b228efc7ab091e3c6478f86c91b42391ca8f91492012538480594f923be3354ae78c2d18323e246b88d171a32346c68e8d491a9635fc77d893321d6486459180991fba56b47928dd7227624cc66a8da10b521b4c83f8bf704423a9474e8f6f28c2394c76b91cd031640da89dd3952a2241bc89d90372072064c8828fad17de3db493c8f2f20860aecacc513b9266335476b8ed907ae3854a30800b104e2fc47f68e9320b248ac8949125072a32fc83291071c06380487b910101024c3c270893b227548663d594f92a3e452480494e123be573c6168d7121d6123c78c8f1f0d923e244998d7f1df6352c6a48d1d1a2e335490c939527f639aca978dc51ba6375c6e68fdd1e4a3b5c76c8701055a3ab476e84191dd63a9c5b2801120fe39743fa8e7721563e2c8f98e4514a6401493c921d142e02cc868552f9afe347468d8d17183233546d090092016433c1488acb0e1622e49068d9d2a5e394c415906f1a223c046a18e3f04ca0bcc06d8eeb1ed24a2c8808e6d1c123ab495c8f24a7f7306478c8f1f1b424fec78c8f1f0d923e246bf8cd521de375cad68f24a1df30646d090cf159622e4906952f185240dcad68f24a7f73f749b18acb27f622e27c1cf451ede3b6c55895f8ab531b2498a8f892b523c92ae2ce8925aa30b46138f891ae23c1c6768f38a3e73ed4883835923e534466a48d4b1f5a3db479751f3a3e63ed48ff91071a72344290cc933183233546d085a90da641fc4178bf71d4a48647b78d431ca64c3c8e695171172391480250eb891e3c6478f8d1d1a36346468b91492012402c73290eb088a2484594927920de57145918f831fb957163648da12b8a3e244998d7f1a96352468c8d17183243bc6e692df1266346c68b8da11c3a1c041568ead10763d2c7498d2f1e1a13bc7299151239a391445c912ea5bf)) (q (ReplayFast.packedGroup 6 0x441c7c593e71bfe380c49d92932066064492387fd1a8654bc94551f398263254a8f91490f56123c78c8f1f0d9230ec8ef94f923e621940c99037278606bc9ca94f71f164a4c72e9095116a19dc96551f3a3e64524804900b18763db46098f891e0e3024603914b0f56123c9398f2f27a24524804900b1826347468d8d170f56123c72b81af2786372c81b95b31502062ca7993ff079656644b48f7f1efa369ca008f00a7ff304c6d58c09180e30ec8058ecf212a47a44a28c631b46222480c91cd2b3231e44b48f7d1e014f469ca8fb928a253dc7c59293206e062caa5906f27a2304c68e8d191a2e368c44491cd2b32394c1388f6f27fe45129e8d1d31fe23b44acc8b9d1f2949067ee93732a4e490479295c715461c049e88eb0a48353f46098f891afe3bec61d87ab091e549c7928aa30e023ac441d8eeb1ec614644d795dd272a490442d8bb3241e552ca91906f1dae37cc3e58e78a483442c9208ac50b4639dc95d55bf855e0ce49c655dfa4262e2483b4c338f56123c72e87f50b523e2c9ca885309e241da9b9c543097a4e32674cfb320dd571e4328c132b36429479c8e5d1afa3dbc6d192bf9ca645a2abac9131112474aae1c7351d6d56a669f851b210144ee7228b8d213214ec93c516b9be6391c1388f66abbb40248058d491a963eb47b68f2f1d4a304c6048c071876347468b87ab091e57747b795f91ca61d3c1948e6512d23c0483795991bd6369c8e68d9d22d62ecc3a3959b1f2e0dec8f4552f81364912949c2d11afe3bec68e8d191dae4f0ca308cc3001641b4899545199da339c80487ab091e397472f8ecf26ca5662a00c21d239953ce72e85e129e54f0e6bf8efb1dae3b64a30954917e2380482c954ca3e745246738ced1afe3bec6098f891e0e1eac2478f1923e621940c9959b2216429481b8f391cba3b5c6be87cb07ae4f0a8f9cc131812301c61d8d1d1a32345c8a487ab091e3c648f98c1318763ee48859241116a062c33b92caa3e73c54aee91f31b9640dc9b895b31502566c88591e91c82255c6d18f8b239a056c7299400a3e735fc77d90091dae0f5c3e58ed918261eac24781af2bba57a488591f3035e0f5c3e58c131a3a345c804848f1766486c05995b31b7247347298f6f05e61e649038f0f2a7e55347c58e771c022d048798e651742514486851f3ab3225a4ae953c39b464f0c78a81af2bd13ee642d920d25bf181c33b92caabd3347468c8e4112ae3e2c0ad9209039a44caad9c85b241a3b9aaeecc13180e30ec804900b22961eac2478e5d150606342f090a52b323e2c3f6885b23c6484c9398fab296e3e52688c91326cb22249c651df996e1eac2478f1923be325478f8ce719da4d92af6c12501324d3aac6d27d16463b12875cd45236d56be789915aa433248483855159bb64a568678b0f225d4d963648f09268d574e70f8ed71db25184ab4cbf11b22416487a8e012a994f0e6098865032645a4852910b047e22d496552419826302460394232abe474aacccd4b1a923eb481cd00b20863db4797537183162ecc9b84c95aa3e452480487ab091e3c6478f86c92b8a477ca7094f91ae2123c78c8f1f0d923e247839321262a3bec6188c2d2292402464a848f1e323c7c3648f891e0e4c8498a8c6518ce4524804900b2296304c81c95991826123c78c8f1f0d923e247839321262a39949208fdd27861714ab495d3091e3c647c48f0726423994ab48c13262a3bec5518cbf1e4a4d948378df3252a4c9ca8a90f51c323b5c22c9037202a25d473b92b4a787123c78c8f1f0d92304c73292411fba3e2478393152012402ca938f251c462a8c38092a91ec626bc94893c320864c9c4329219214a36e4ace5599ab3256c483781bd02ea49e4ad789b92be217147ee90eb1e4a49ccac695ab10ca064c84a88b50cee4b2aad7cf191e3e1b247c48f072642304cad8906f02ea09c46348c672012402c82193270e8606848a08f2f01ba56baacccc1318ca319c2478f191e3e1b249208fdd2b32304c7c48f07262a3bec2478aa3197e3c946e8952726ca4a542e2906f264e37cca8a90f51c323b5c22c9037202a25d473b92b4ab33566498a8efb1f1237146dc8dd11b9257b47928ed720de1c0495487cb1be648a2accd5990b8a57c2accc48f1e323c7c3648c1324823f747c48f072ba64c5281cc48f1e323c7c3648f891e0e4c848a4900920163c5481c9599035e4c5477d848f1e323c7c3648f891cca34447ee85c52bba123c78c8f1f0d923e2498a8efb2b66388c70c8f251dae116481b901512ea39dc95a55b39cca3c1cad990092016452c9398e65035e123c99390431de62a0c87793ad09b216ec7d489af03862ad479891b11d26545c777924720de1d3c7cc90e32bd2253496f5599ab323e247839321035e304c64b8c6518d2319c6d590092016452c70f8d1112d229b43d2906f1b4e360c7dc83cb23e636ec6da90c506362c243a391c91ffe36742ac9095043a43244a29215252e49cc51895e91de547ce6328c672012402c8a591f3160a39dc86451f3a4e6369c6c18c13262a31946348c672012402c9938ef32bd237948628b090e8e47249068fff1b3a156484a821d2192255c45a8f01146247ca7dcd379208556667ee85c52b3225a453687a5208641bc6d38d8326f1566678c8f1f0d923e2498a8efb2ad256647118e191e4a) (ReplayFast.packedGroup 6 0x4ad4620800d1f2e36cc73f8e81195600cc81d4fc59f3a2e0c8008f031ae240248a48f6b1d7e3beca8f8c391d8e50249ca936f1d0e57d47fe8dd3273e419c7e24f7fa0023c0c6b8900922923dfca398f9d2ab257340c987b917063dac75f93331df6334c7e18933110a541c8929529002208846c88e9d2a5e3ff451e8dd1256a4acc7968c4727a2389c70c8ef115ba50946b985651ad151ce7bf90011e0635c480491491f3a064c3dc8b832ab257347b58ebf26663bec6698fc312662214a8391252a5200446c88f7d1ffa28f46e892b52566311c9e88e271c323bc4a7c8add284a35cc2b28cab28e558162dd806509b2388ca8387011d5a33fc20c8f052402358c37056039b4639946cb87a511b60034a8d5601aa3e450c8f08ec6abff1494893537f910a16eca8f8e1f20e62fc46c88e791be64cfc82352c9a72a2e8424d92aca3c3368ca8f8c1d2012452499f91692782411c9ca81af250212f4a6d8ffca503219460e9280a6df064c6eb8ee6abb74b3c883514390ca368c60e876322d24a068ba89e921494f466f88e790f9640dc7784f7d9be2552481b8ef0ab9b2e0c0c98f7f20023c0c6b890092292547caac95671ed63afc9998efb19a63f0c499940920aa4e547fe86d32b5a4494a948221206e3a74a308ef09eff40047818d71201245247bf95cd1f3a55645c18f6b2a763afc99994fd1df637c47be8fc32a524e0438087cb1d823bc47538bf12a5e4f42ae6cf9d1efe40047818d712012452465a95591ed654ec99994fd1c5237c47be95291bf2388c3808ec110764e043e592e32372353c8de53d1a7a23ff2a00cc1705ae3b3a7bed0011e0635c480491492ab23dac75f8efb1f86547c60b93331be2064c4328ecf2b3640dc16b85431de24e547fe81af2a913dfe7ce886520023c0c6b890092292559c7b5953b1d7e53f477d8c2b1f854ffe6499182a7a3150ca914edd9c323b72a97ce1f1fad4a4e7899080a8a3442c62892b299d339943d28f971bca4f9a6c3c23d1b0e39f2662c8851be24b449708fed038644ac6628e78abbb0774809c02127ad3b763e58e78a6bb150c9e24d1597ee3a4c41791f72202345487c52419b42306c3b19169122e45d264acffd273e4fbc7e854f9902e3cb28efce1d1da5547e65b951f229240248ef94e129f21eac2478f19192a339c6768d7f1df63c7c36495c51f123c1c9208dc51c46387c70c8f251fba3b5c22c935d29fa3b740c990369dbb22144998edd1876352c6a491492012402c8a58fad24e63e5481b901328da2a026b6cfad13fe506c2f28d6ca9db42c483b8c5d29d93ace76c8eb2a02f3eb44ff87f9283635b65d49076a84b372ca124eb392d2363c7599144a91f39740c685e11e76523c7c54fe78df23f9aa3acc99192e51d2adac1931dd14d769b9935ca84b2b748034c339992439a8f9c7011d6220ec7528d1d1a2e3dbc3a78c712375490664a951f229240243d5848f1e323c7c3648f891afe3bec8ef94e129f2490466a91f3032630cc4428f891afe40c4a1293c298673f746198933110a335481b935b1dae39243e59125105e2fdc0088fb523fe364473c8e0f1c1a3804aa691090bda34e48db8d43246530cea838f24a3e74024364888512663b7466a8f891e0e352c6a48d191a2e33b467394e123e640248058d491a963eb444289331dba452c9398f951eda3cbc66a8f891afe30ec68e8d191a2e1eac247957b206244949e1891f1e4a20bc5fb90371d423a9490f86d91cee30cc3438eb718c2350c7c58f0110a656d28f9cfdd23e644941108e99249e1694adf9599072a43c41c08f58a3e722144998cd51afe47cc6ee9009201635246a58fad1dba452c9398f951eda3cbc66a8c09180e30ec68e8d171ba235b46e88c3b20120e54acc8925257a3f2c6194d6da0fe2fdc7528f6f0d0e394c6308d431e0215dc6b692b9150251b480b51f3aa0e3c92920cc952a3e45248048ce719da1eac2478f191e3e1b24ae28f891e0e35fc68e8d1723be5384a7c94fd18264904a8f914920121eac2478f19192a339c6768f1f0d925714a7e8c131f123c1c61d8d1d1a32345c8ef94f923e62a8c3808eb1107610647538f631d4a3a845f889af2bba21947f9854d123e33a44328c130f56123c72e94f31d9e42549ca8f3912ae35f47c58da3206645a4664840f2bcd33a67b78eb71ca63e2c8b494f71b4e33a478a55dda292402455187011d623d8c4d78ea717e23bac28c84191d4220ec7528c131f123c1c68e8d190f56123c78c95dd1fe6153448f9451182630246038c3b1a3a345c8a490090f56123c78c95752b3254cc8378da72a96473478a8e5315063dbaa28cbb328a23adc7c5895729ee425478a83cb2bf225a4acc55dda012402c8a592731a92352c7d68aa30e023ac4775851908323a8441d8c131876347468c87ab091e57749ca92932012402c6a48d4b1f5a3db47978aa30e023ac47b189af10763a4c6098d1b1a2e1eac2478bb300c6552c92c906f1be645acacc92912a5e394c41591011c7e3c02a97c9b92176320485c5293a2164294a7b8e411cba0f4c7c595c31f2947ce6868c951afe3bec61d8d4b1a92347468c951f229240248ef94f90f56123c78c8f1f0d9257147c494fd1e4a304c8f98fad10ca064c81b8ed71db21f2c1eb93c328c2574c0d78cc3197a002c5f8939520da4164a7b94b92a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x48bc8378fb3135e0f2474e8ff31c9e110c86d8e45171a35cc0f89278ac7b3f74b1e961b1be24524804900b2296394c21593511e0229b471f92731de63d4404a8d4121f2292c0ab8f31251a493c87189c9100e2eec857561bac7641bc536950508ee483481b937d1dae3924b205631ac623c92af2cd87229240243d5848f1e323c7c364951f1ae2339c6be8f891e0e3ce4af29149201235c46a48fad229240246b8900b229649cc3d5848f1e323c7c36495c529fa547c60d94e12c36452480487ab091e3c6478f86c92b8a53f46b88f891afe3bec68d8d172a3e53845d98063245e41bcb0c8bb3245e216c90680630d92306c7e690371fba3b5cb0b861d1cf63b9ab0ccf25201235c43d5848f1e323c7c36495c524b253f4a8f9619272a187416b8aa31c4640243d587012a7245ac7b19599135e4a4485d8c812171586e73f8ff11d9e3f74acc81cf2c3557968a490091ae2339c6be86c91f123c1c79c93472292402436495c529fa35c47c48d7f183653847f08c2b1fba216c90693a32bca3c92ad8d5b120dd591e30e8c6b18ca306c8e28f47154d531630e82d71be240248058c1b2296531478092730c0e19dc77992cb1ea2062c9068e3b238a552c02d8aa720de42ec66b808109723994b22d0ff0ae243e2b21d269072158c60d78c6518d2306c78c963120de00346d38d9d0e8e41e473295d4ac8338643e5923aaa0b452c4478aa7191e324472e8f011e665412b1fcc1b239a062c772563d983653c47c5815b035e37c466b94f32c7641bc5368329163e438c87f8518ac7748bc0c58ee4ac73452480487ab091e3c6478f86c91e2a3e2498a951f29c22eccb168f25245e3c6478a914920de58c60d78a6d2ba958b642d920d035e1b2498a8efb206e3b5cb1b8ee51fb958de6f89548ac5736848a487ab091e3c6478f86c91f124c9c97993151932325c6188c3b2a3e306cb1596370f56123c8048f191e3e5384805914b2c5a1b5c5528fdd2c62410ab16c7ab091e547c60d8da120123c6478f8c0529c2402c8a590a5157a073c821962d239a168c45c886d2c623f746e99632ac6f3c5416b861d24c22e547a3931aac6b0094a595633aa46569ab18c5cf1ea23bcc939562fa06e569ab16d0092016452c729800d085641bc7808df50902048471f90f924e6055c7ca8aab1a9958ae6d08c1b22924024805914b1e32216c5d9920d245e47348378e530c3a10ac6fa8f151e0238fc9d192731e4a3bcc0128f51012a3504b14d0850e96055ca7c5627ac263bac769562587be194c7d15623950658864b490f0a19714ec56090caac3f25a4878561da016452c9398abd039e5664b0dcb9d1f2958665518e231fb226bc7d94e7b9b724982b0bc7cb1c3e45248378df31e323c540d78a6d21e6070c1e48e93249243dc7018ed92a994e8e6eb8ee69b0f32d46c393a31ed640f4a7e951f2c2e3d1ca8f5617ac163ff4a7d8d712c1254a47118aa30e024aa47b189af1c624e54b0b861d1836216c5d9920f239a36e4a398e7aac2f39fc7e18ebf1df5585677596138a3243847bd9611804a4582b07cabd21353f667b18fd91da60094923560d9fe648ce0058bf11ec63f64769802524653aee3f6885b241e419c7d154c58c3a306c64894c4a89f335c6f88b1f289e3aea628cc51280538c67188e7f1f863afc77d4e31976648bc7d99046a45f306c0068da7239958267e68fc31d7e3bea91dc1af2a7e2ad473c54f1829a53c2b05d3331c3e37c4714960b29f635c460d923b26ee4e5430e960928023f0c75f8efaa4774ccc70f8df129f635c460d96071de21f2c1eb9549059a51840d7800b104e2fc47c99395247646c47498d9120b248bc16b90f52a9a441c8528e0317664594aa5904702ea06f404a92cf1e92347c718560baa5237e4551870125f64aa441d8f6325c6457c6a79162ac13216c5d9920d239a36e47735377a666387c6f894fb183630246038e57035e55247788dcb15ba40dc540920d23b647a442d8931188e3b3c86a8e5d029a36c49bb916d1ca600348238d971f663f1e7e390e29c6338c488056079812301c81b8a81241a47a442d959aa7a3377460d8dab191e249480c85a3257543ae41d90eb2c0557364b490ee9cff150cacd5473947a47862a192b29f9b374451e854325663f34acd4d879ed654ea9d1cf6b27463dfca7e8d871df63dac75f4d879ed653ec6d0951f18363f0c61586471fc22ecc0318ffd239a494c30e958f272a3bc47e295290b864bea7e8c61d1b39580e7539166a9f343e488086e71e9132567b58ebeac0342948858407116a461c80a92b69f8b30ac42d920d1bae3b9a7bfcf6b2a7540068008f031ae240248a48f7f19c23dac75f8efb250654347448fc51f3a5804a7e8c952a3e30747ce8f2d110a16ec4ff94f900ca351c26c8da320023c0c6b8900922924f049ca960320423efc4d78ab51ffa3fb4900912716b239742928d951fa235ac6498d8727ed32568008f031ae240248a48f9d2a3e3b1ca0493951f3a30746318f6b1d7e3bec61c8c951f3a375ca718c931fa1325674395f519293f168008f031ae240248a48e8919c23dac75f8efb2a1a547c7ce8fc523c253f49bf8ffd0b763e7418d8b830f72338475f8efb2a1a368c8008f031ae251cc6e88e771f3a2e0c6bb8e811cfd51ce743938528d64e047788e651be61164a918dc9208e) (q (ReplayFast.packedGroup 6 0x48bc8378df5012a4cb2b3dcf251c463ab2b3ccc9324294f4664786ff27a20d7c8595677971a25349045675ac8659ce83f961180223a647538edb03ca5842b21ce5d0a4a3e546478925292e590ca0956719ba6587473b94129fa3368460d8fd0acdf49cc73686571f2a323ca368ba9213d59a672289ef2cd5534e7328bc52c26253493c55859b4224cc8a49009091e3c646eb95d12b0a3c5476b86d307ae59b48979295219e391493c94d3129a59a2b36cdd71596483477354d39cca2f1493c8a53265559966d090092016452c9398c1b0f56599472e9009091e149424d8f951f16323c42994d3225e4a54722966ba4f225348ff5669a4122252b33ce650ba243344f79278accb4e5430e8b291b3a1c2c86755d196525742b01cdd3256d592e38082ad126633543d98ebd1d56592c4178edb05d23f529bcd3792085593e6c3964f2c05598e0088f5eacc313c495c921f0db23f92b2fcc8f0dfe00ec858565d87be194c7a8565b991e1bfc859545b8cca516ab2ccdd125660e449328ee6ac9f3dac999903d29f635c4a8f8cd3110a24cc89295072c9e54a27bec61d19a6221460d89332af6449472780111b223df4ad695289efb387c6f88e791c8a3b747788f7d1502062c8ed91cd15ba372c6d890d4acaf483c8b7565599a6221470f96551c3e37c466988850b5203fc4999125265a2fdc00891b31b223ecc6a98e58acab3d7c6628d5317ee00448d98d9126223ecc4b48f471cb1594e6699506aca33dc48218f2f1eda3cec7ba8c8f1e8629144298d771f9642ca9c7cdf1298a243c9c7564f9be220bc5fb801125c2364476e8ef1206e062c9179047012a480ab0bcdd1110a412c07f8933224a00446c88edd1de240dcafb8a81243e410c36c96171e5d583670e960cac9b033c1999098ac973a9c0089649926641fab0bce5d0a4a126c79d8d95191e51b49fb55e999a656b2b01d5672c063daca8f8d872bd24ccc669961726663684a7d8c1b2c324e5430e91cd03164e8ab0bd5ad2a5157a67fe8a21273e3afc77d4f5f9266449a88bc1d31c2e56dab0cd6190da6395c6eb8cd31b4204946258c4728b23bc481b8add1502062c90691db245e2b2c23d8d731fc614240f89116ac0736847b594fb2a3e306c6c3933319a64b949ca861d239a168ca6a8ffd2c06368460d861d239a062c9d15603ab5a54a2972cf6b2666368481e94fb1ae2547c60d8c09180e4b9466995ad222254a2972cffd1bba374ca6a81850722168c4ba92651b3a48bc9298e53208e433c73293a32a524b94ac791e8a5cb37d46d58c091de24b9470b81d323aa56dc6e3883b2c063a4c04a90f8a9ab41547658fc2ac3b0e449328ee6a22358643698cd31b425614a2c8ef0ac333f0c75f8efaa8b324cca2c94609b0f361c6169619229240246b88d491f5a452480487ab091e3c6478f86c92b8a53f4b0d8c2d229240246b8904b229649cc3d5848f1e323c7c3648f891e0e53846d1951f183a30dc88882d70c3a47349308bb3172a1664a7b90a51f9e4dcc4448c410b8e3f74acc8c8f173a3e52888cc2d229240246b88c270f56123c78c8f1f0d923e247838d1d1a36346468b94e11f86368ca8f8c1d186e3c540d7911126e622247ee95991c3e58744b494d5176653c484a8f8b1c82056c5dd91331ebe43c2888c7ab091e3c6478a81af185a45248048d711a3a346c68c8d171e3e1b247c48efb1b46547c60e91110f56123c78c8f15035e452480494e1185a35c43648c1d2bd21eac2478c2d229240246b88d1b1a2e3074b0e90a510b62ecc906922f206e585c76b55e99fba3744ac08ed70f960f5c75d90a522163974af451119e4a1c047118eb11fb210645258ea122222ecca7890a522163e2c72e8e412c615866aac8d86a90739dc85454d5a45e444483794d50ae158c60ad9132a22348bc8e6906f1ca629b47864ebb9b4630746168bb31d761cac8e7561ba0121eac2478f191e3e1b24ae294fd1f123c1c6d1951f183a30dc61693470ec6586ca8f8c2720121eac2478f191e3e1b24ae294fd1f123c1c61b93470ec630b46b88fc32c563c943808d1d1a36346468b94e11df6368c6028c1d0b86444438087ab091e3c6478f86c91f123c1c9a3951f1c3a58e47318fd91db2153448f84191496373475096311766018c91791cd24a641bc7299483219d58c6a7896311f1544467ee8dd3222242948858e5d158a57a472293bcac374e54a14c61d285258f69308062ac63056c819564783163b9aa62c1af12d241eab1cce1d2b163a9ca1b54ad9b463074a5690a51766473448b91ceaac73864ab1562b9b4636ac60e8c630ec6375cb158dd7180a216ca65920d206d58ae88588b5128a4adcb00d6012bcb47340c554ad9b4630741168beb2959361e6c3914920121eac2478f191e3e1b24ae294fd2bca1eac2478f1919b630c48a48f1f0d923e247838f392c563b1c6f893151df64c9c64c8c9718d63194a8f8c1b2c720b5c30e94c51e4a591c4cb8bb3212a3d1c98d8ac5116a4e045ca8e450f96498476b8db11b724352b1ccc31229240243d5848f1e323c7c3648f891e0e3ce466d962b1d8e4c54a70951f1e2a58e4b18848f1e323c540d78df12292402480593151df64c9c9798c99192e31ac63286c9183653c47c5815b2c7a056c0d78df1262a3bec804848f1c3e55241688ed715ba40dc540818b23b6) (ReplayFast.packedGroup 6 0x318c60d8dab18122d8c8be917b239e45dc7e894170b46156478a8f9529d214947ee92511e4a398c20c8eeb1d42534cae18f8b0cca520a928d01524a649446028dd72c5d3a367468ff2a5f30ab43808e1d25f153a66e98c6320ce504ca918f510e5632848be92f11b854f466e98c1b1b563014b36961d2b024a54897906728fa30847a881550d7a324c62f5417a4d6323c37f94a9282e42cab33c7a51f3241ec8b08cc90e1e4382b27cd872c9e452480487ab091e3c6478f96672016452ca8f93d1192e326466d92731de63d446f88cd3262a3bec3648f89110a452460d848f1e8e24cca839125265a3c9400880951b2241bc9a88edd1b4e59f476b53d1acce593c8a490090f56123c78c8f1f0d92547c6c38d7119ce35f47c48f071e724f448048d712016452c9398ef30d923e246bf8d491a32345c44294e118361eac2478f47126653a48048d712016452c9398f891a923eb46bf8d191a2e22143d5848f1c3e4f0cb4e888512d203fcb44569da72a5a7430e89311c3e39447a38e6b2012402c8a592731de63eb44428e471836390c72e828d11da3e2c7ca80cf10a6323cb4b8f250e023ab48b58f6320de26bc73b86f72d06577c859907b0a2216243b38e451ea2267443f9098ad3b3d7c0088ea71d5a3c945ce96971f2953a67ee8a3d2d1a4e54a7490092016452c9398ef31f5a221472e828d11da3e2c7ca96611e4a388c7568f63135e54cc837969d138a5a62b4ecda710a6187460d95df22d953a67af882f0022088474c8ea11d4e493c2d2950321e20e041df82711cee3d6493c906f256a570c0c283911f164794934824f054253a4a5d8f50a7a3593c8a490091ae2339c6be87ab091e3c6478f86c91f123c1c79c900b229649cc7798d491f5a361cb3394e12a3e56649e8964f229240246b88ce71afa1eac2478f191e3e1b247c48f071e7235fc6c396672d3a361cb279149201235c4acc8ce71afa1eac2478f191e3e1b247c48f071e72599ca8f8e1f229240246b88d491a3a34644428c1b0f564f0c4988add1b96599456e893112663d1c70f91492012402c8a592731de63eb44428c1b0bd2123cb408f5f105e00441108ea11b223a747d98ff320de4d4473b8443123e163c75b8f8b0cca0ccca2d8c472d063e541de96711ea249ec0bd8b5f1ae649548d4545b819e24c4a2d81412c9a44ec10a966aaccb4e5430e84df206e59f4540920d1b62476c02d900d0cee5992b4ecf251bf2387c6869149201235c4acc900b229649cc7798d491f5a221465a87ab091e3c6478f86c92a3e306c7a389332a0e4bec9e18ead1a1224c441d84191dd63a9c7b192e31d4210945b2801117e226bc7af8ff31cba39dc48f9585272a18749489691077a1ab47c583332d2641bc6f9915f1c7e31c48b053d19fba56fcb2e93db072249ac0c28a3d201235c4805914b24e635fc3d5848f27a23e54b4e8e5d0a4a1ab4a0a93951f16193cb2c80cf20de3c9489d9694ad3b24cc0c288852012123c7af882f00223a846c895c31f16199406794152276399483d569ba63a3b0e76190f0ad3308f47a856619ba25982b46c88512d25a32b4bcdcb2cc15a566f99380ab87347468c95c2ad2717a42c7967121923d4493d814102f62d7c8f65691a35a352468e8d19212242ac8198cc9018e4e0483d930f1c2237cc3db968f9c664a22ac2ce5d2292306c7d98525093641bc9a88f951f16163cb415665990e4282b38cc9329ce37a4934919cad07323c42984c3265242cab3ed5e5206d5a06804900b229649cc72e852509363e547c58c8f10a6598c01d9424acc72a0490f94a90db242cab33d64f229240243d5848f1e323c7c36494e12a3e361cb33964f229240243d5848f1e323c7c36494e12016452c6c3951f192e326498a92f319b64bd47c492731de63d44b319149201253843d5848f1e323c7c364951f2d023f74b3e87ab091e3c6478f914920125384a8f86c92d023f7436981b119a64524804900b229649cc3d5848f1e323c7c3648f8925e64c54a8f8c1b1e8e24ccb4181b12ce159f678a8fd11652137c1a79318acc74de419a966319a63bec7c491491e3256b4792967d2c8e1b4c78a56639fba5a1cb4256679ae2339c68b8d191a9235fc6be8fad1f123c1c79c93471b425a1cb3387ab091e3c64a8f9149201235c46bf8f1f0d923e24b438d191a2e598c3d5848f1e32547c78f86c9024a1eac2478f19229240246b88d7f1f125a1c77d8d1b1a3224ccb3281252b095996792870125f64c0c76b84191d4e373400896651ebd598eacc96631b42375cb23966d1e2a3f8c07f8e652d11598e7928e1d2d163a9c75656679fba374c5109055072225d47e892531e2a599ca8f90092016452c6b88d491f5a1eac2478f191e3e1b247c48d7f1ba64154b0e8f25072249ac0c2966f144228f49398ef32cba1c049e88edb1f2a3a9c2929662accf5664b33968d81fe510e87894431ebd5a2e6d090092016452c9398c1b0f56123c0088f5f1cba03fc14688ed1cee4e547c58f950c3a214caef916cad133d7ca219144ad0f0ab43698f252c8e3c52b42c93319a645249968e091bea40c4837963b1e495a0e79287012ce95a066d08cd3262a3bec7c4914918363c647a395ad1e4a59f43698f150c3a137cb3f56478c3a368460d8dd7239a591ab3fd31b24462112b3ec93319a6516476b90370316))) (q (q (ReplayFast.packedGroup 6 0x598460d819310ca1eac2478ce71be235c498a8f891df63c9481b94f11dae36f47c5566199b635c46bf8efb1f123c9481b94f126a63b5c7c58df31b793df678a82d70c3a500498d91691ae2368c6738d7d1f123c1c79c4c519cee4de48218e7d1e5e3a0479d817b28322d7c8d151238b92448c89080251a5a06bc5388c33298936f670c87cb07ae48eaaa9ced71df537deb0594e10f56123c78c94832c3637dc3d5848f1e32582ca708f6b2a3e520c6738f1f0d923e24783934728123c546bf8efb1a92346c68b961b18362e0c7a395531e4a36f48f78c509b7b1eac2478f191e3e1b247c48d7f2906547c60d960b29c23dacb0d8ce71a2e346c77d8f07268e502478a8f472aa63c943698da11a922e0c6de960b0f56123c78c8f1f0d923e246bf94832a3e306ca708f6b2c36339c68b8d1b1df63c1c9a394091e2a3d1caa98f250e0224cc3698e631c3a20ec20c8e931ef936f67ee8dd320aa42748338f391dae3a046be91171b7a4f847538e7d0022598481c4df79ae24c5466d92f52b331eac2478f191ed6547ca048f1519a63c7c3648f892b9256647924fd39df63e24ad694591e4a40dc76b51ef9bf21b4c65a8d0d1cc6387497d883b08323bac7538f6325c63a4c8f78519000e2d940088f5f01fe14948558a371fa646b46fb915f130238dc7168fd506ca439ab30c0ff1ebd3f4eb2086931c723f4c78690fd162215a47ea53f7991e4fdab41c5190da6149432b96130336420ab20ce930e0224cc36991ff2a2e46ec71f802516224a247868d09124e41faaedc6931c7243da7bed1fd1f6a3684148848f22d24d4c7298f0d1efa399437386931b9a401476b8ed91c8a545caed555392661b4c6d086c91f123c1c5c181930522123c6eb9037297e45a49a98ed71c92394c7be8c5112661b4c76c946128b2002c4138cff1fda3a4c7af8f0d0a4a3994aa98e45220931467ee8b2320aa4e327bed12f219e4a547228e6524f23c344a68e93229d586ea708f6b22921eac2478f191e3e1b24ae2886529fa586c7be94e11ed645243d5848f1e323c7c805951f183621948008ce71ae24c5497a8da128124f3478a906f29e245a47c5842b0d922e0c4328c5102b636848b48e531bea3bec7c48e29196a0a4436f8d871e4a37e42e187011cc6387441d84191dd63d8c8f7953f0a32391497d8ed725c63f4c6e6915f0dce44148978e3f21c603145dd904c98a33f7436b942b28f93df66be8f891e0e4d1c6158f389b0f064c9d1560bac1640248a48d872ace55647b5933329f6520ca8f8f7d1ffa5954b299528a2d7474c342565583263b92a01ca3d28053df67be96552729582e80491492ab23dfca7e8f6b2666361cab38df129f6547c60d94830f72064c432960b1ffa45ac9ca82d7212a4f046d88db91dca54a462888b5270239143e590d51de145ae5c1819310ca37c48b58c1b26b640dca788e491de259046ca516baa524e043e58ef12a46150c7658fc2a5cb0b5c85255e99b724acaa81c1af2a7e1064a9c544b829a512ab05d009229240f465a8f472c15361e80491491efe3daca418d8729fa2e0ca8195591ed653eca8f948328124e5499995e92a52586497255039ffa41547e18ebf1df556663698933224a00441108ea70e02569476d4d87a01245247b5886518563f0c75f8efaac9f374495e546d985a473c8bb85a328da4af2a41d4832c9e1eac2478f191e3e547c6c39559185a45248048d712096452c9398d491f5a346468b8c271f863bec75f86c91f12221460d87ab091e5664b4693952a0618747a38f89110a368c60d8e1f27864f4479287011d5a45ac753906f0022236c7af8e5d051a23b473b8f8b2d063e52a81cfdd2a0618747a38c2d2096452c93988851836397414688ed1f163e54b308f251c463ab47b189af2a6641bc46d906b2d0651b41da55039ebe004474c8ea70b4a540c878827120de5444b3d5599985a45248048d712096452c9398ef31a921b247c48f07184e3f0c77d8ebf1b4630dc60d959916c659748a490091ae256644998f472096452c9398ef31a923eb468e8d191f12221460d85e90f56123c70f93c32b0a387c4998f472096452c9398ef31f5a45244428c1b0bd23c649e88f152d023d7c417801104423a846c88e9d1f663fcc83793511cee393c48f8eb71f161994b4196711f2a3d441de890b24f628b4b4955859e4a541c75692f91a1220ec20c8eeb1d4e3d8c727891f1d4210945b28011135e3d7c72e8e772b0a4e54b48861d25221ab41de8f8b1ee649a42618c931ea249ec485817b16be00cc361846524c646a2b2ecfdd2b7e59748e785a3290d3dce1a790c912163d447b98c931bc24672a44d1cf29114f4660d861d2cf9520eb2787ab091e3c6478f86c9186e309c7e18d87290655647c48f07268e1eac2478f192a3e30b48258d711e3e1b247c49687229649cc7798d491f5a346468b94e11b46309c6318c1b1b5630249e88099282d4f46acc93d10f56123c78c8f892d0e452477d968b1e8e306c78c96471e2a03fc7af82211d323a742d29461228a3b5c24093512cf95a2e792870126063a9cb4553d19fba2c8c9e894e91e4a06141c8870124d63f4478a80ff2cde534aa41d64f20124524aac54d39ebe3a3c76d541792661eac2478f192a3e30b48258d711e3e1b247c49687229649cc7798d491f5a4524a708da3184e) (ReplayFast.packedGroup 6 0x49cc5ce85cf1f5a3e528c5cc1b0c3a45b490692dea5b7306c6d58c091f523ecc83d90470f4a4de40068fdb2cfa36746ec8de525b6462ab1bd2832a1a1d8c7634f7d9cda4a22972cc1b25c959068d88cc9129a3d24b204e8d9c2a3a346c04df78c9e3e5aa41c15b05a21784899544fab0e070c0d7944f1c163ecab39c5a92ce5582e3d5848f1e32582ca708f6b2292520c0818df71efa2214b1b8e232d1a3ab441d8ea71ec646b400889af1ebe336ca9980ff051a41bc9a88e331e2a3e2c4428e230e023ab441d95071a1210647b189af1d4e00447af8e5d1c8e1bdc7b3907b1c222e3493c81d70542428c73692892d25336e7be96372c161eac2478f191e3e1b246fb8e2329c25a347568f63135e10648fe8fb5107646b4a838d091e961c044998cdb1f123c1c6bf8efb19ce2214a418b831a0e3f74b4891f12b7e548c76b8edd221237cc71951f1aa3e1eac2478f192c1653847b594831bee3df4b1b8f1f0d92336cb468d071fba5a4478a861d1836388c7568f63135e3a9c008841923fa47c47da8f052a0e342467f8f4b10761c046bf8efb1a9222148a4900b0a522e0c81c904327da3cbcaee88851ebe39748d689331cc2539c7198e7d1d02442476b92b11b921b846bb89c503ba3cec9f3905f0a364e2c8dd55dda0de37cc76e90df1dae05d422c8dc927ce577495a538b9c6e4a22884c7cb1dba41ec8a88e111c0244249c58d39251246eab48c7ab091e22147118ead1ec626bca708f6b1f664d4a683c8851c463ab475380111ebe39747b189af1dd62d9421284191d42541c6838d09107624cc6a48df9196a53847b591492016452c3d5848f1e323c7c364951f18364f0c97d92f925c6393c48f8e772d22388c7568ea7110a4bec0088f5f1ec626bc7758b65000e146420c91fd107646b47d98525215628dc3d2907b21be2e346648e1121ce43f47168d1f1f195a4678a96910c3a1ab41de8f8b28724a44628861d18362c1418d85291b4e539c2c79069219249cc779890b24f531468378df3237238fcb4954399ce239dc6a4900b083614a43d5848f20724fb4a0c8dcf287237cc83794e70a9e37946288e7d195e4302a1ccdcf1cf2437c8dc8b8d1cca371ca1c9278ad2731c47ea527b9d0249ea657ccaf1d0150e646890c0ad1b3d1ca8f4cdb9c4622143d5848f1e3235c466d8cd32061404e9f38dd5257a419c809506b97962b3c8dd56379bee582c3d5848f1e323c7c3648f7d29c23daca8f8c1b2906064cb1b8df72c161eac2478f191e3e1b247be888529c23dac8a4900b2a3e520c3dc90010dbe24cc8358cdb1ae2345c68c8d1b1a9235fcb468efb1f123c1c79294392d2650e4b0587ab091e3c6466d8d711afe3bec7be8f1f0d9237dc68b8d192d1a3524a708f6b2292547ca41800d1e4e369c0068d711afe3bec68b8d192d1a35244998f47110a538480586c90f56123c6238c4b2ce2369c0068d711cae306c18d87b90f56372c56e90d51ae636ccab78e6517423e5c93c858f0a222b844688e811ec155be0c994251cda35c468b8d192d1a2214ab78e731ae2352468d888511e614a43d5848f1cba126ca738f8b2d0239f47408ae1297649e472a8b8d21d2561483d56818f56123cb4056719dae1f2c1eb9671189631346248885063623cc5c18dd106724ad49bc8ce9126626bc7f690db2a9e3d7c72a8f8b1cba5292674d07b0f4a33a49f3851103ba4f5ab38ce1927863f72793cdbd18c631049f68f270636369c2478f191e3e1b247c48f0719b6395c442900b03263744adf9379208633a47979671063624cc72b88851c8e064c3e583d720f626bc55a8fed21b6545c7af9125069228cc7ea8d09251a41d46e39390ace33b5c56e942508b259c483d89af1fda3d7c292803b1e753c9e7ee8e1f2a3e003418d8da71ae2345c68c968d1a92346c72b888529c23dac8a487ab091e3c6478f86c90f72064c9e18e4d1b962b74a128e6d1e4e36ac60d8d711a921eac2478e4f02aa0d4c7f991831d02002c6498fed1cfa5a047af4f27ace23c9c7328ba11f2e49e46d9900d00fe4352793c933110a41ec4d783c9156a3fb4925924d249e3c9ca8b8f5f26563f547c685252cf55a4e8378df314da5a4c6f988852cb95a4e7ee8dd12b7e4de482193ed1e5e5a4c4d781c31fda3a4c7af8f0d1cba14945888f3b209a323c6c256939dba3ecc83d8ed71c4e39145c68add08b24f9c6b988d124f158de78a963719b635c46bf8f891e4a4f046dc8ee6ac6f2214a7086c90326339c6b893151f123bec79290371dae58dc7728fdcace30c6c72387b91c8a2e3486a8d7324f236cc468939115823e5aac2cf0f11295a06b409038a873582c3d5848f1e32336c6b88d7f1df63df478f8df72a3e3d1c44294e11ed650e4a41565d9c3e3ecc4d781c307923fb4749924f1ebe576c29290aaaadf449c0088d911e8a55bab3dd0ab1c6e43f2a1cc6c91706064c9a990371be63b5caa494391fb941ae44286c90326339c6698df11ae2449498a80111f123bec6c88f251dba40dc76b4dbd9afa3c2479c54adab3652b49c656618ae23c3c8794f7d8f56123c78c8f1f0d92582cae294fd29c23daca8f8c1b290614a44328f471efa547c7a387ab091e3c6478f86c92c165714a7e8df729c23daca4181af2cc2388c3808eb11ec626bc7d99352acc33d1c8a48c1b032621943d5848f1e32)) (q (ReplayFast.packedGroup 6 0x4a7c89a550598ca319c9d1920d0ef239dc86455c99bae395c6d08f471932325c6358c652012402c8a58c1b18724944ae490cf172a4bcc9938e6502660284939906f2b563bcca828e211c723d44729842b1d463c044138d41100e4a22af2d5f301fe3d7c41782212bb23a7493c9461252a3b5c3e895dd206d580e6eb8da1180a06c4afb9295225e4acc61080c12c062a42aeed26502d151eeb05947b2451361e71d928899f32af4adac5c5214957ae8398bf11b22387c2dd8c1b035e536c7df8e7920de39946d4800d2bd557ce8f8932503263b9aa3dc7ab091e3c6478f86c919da45248048d711f123c1c616931529c230e4a8f947b2a3e3d1c3d5848f1e323c7c3648ced229240246b88f891e0e4c546168c1b187257cc7a38f192b6a3d1c7c48f07185a31946349149183630e467c8c99192e4524804900b229630e46c3932724e63bcc7a893350b9e410a67cd50f035e3efca6d9038ab6b3c5416b861d263611dc90692deabe73c947dd950f1b4257ccb3f547b9fba51ec7a38c2d18723c646e8937f2a1e59442dd91492c7641bc7a39009201606bc5369491181e56d472b8c6b18ca306c97993272a0a3ba480a8b94a8f73c94a3d8c99192e4524804900b2296306c6028da11ba61b5ca16932525e649cc7798f512bfa429455e81cf23e22aac7ca547baa1e3df626c85bb0e022a8ca9c841923fe39547a38c6b18ce452460d8f19211a3e2c0ad8f1505ae187498d8b9524c236a49c0508d829a255ca78908d2a4347943f655fd9ba6018c92992952bfa44bab28cf1505ae187498d8f1788ee48347735361957a171498d90a524362112a13d1f1264a064c7725491ac7641bc53681af1bba40248058c1b2c7e394ca4894f126fa3e2c2e2815b20f64dbc4d78bbb284d524642d920d1dd14dbe8f8965526494dfe6ee8da10dae4df49288062acff3c5416b861d2cfd40e6732906f26a2369caf5d5eb20f14cd66d08c1b154a2af49288063214958ce6028ec7273e374cb195481a9024aca703ce071c1e49fab01d20d2c055a4e6d18c1b0c3a45b490692dea45348a4a8f960b1ed65a4c75f8efb2506368ca7090091836400499a8b8320724be47fe909d1eaa502476393851de2372422c8e77256940e699a92292c163dacb498ebf1df64a0c6d194fb20965384a8f8c1b18723a1c9e093950da640e47b594e126fe4dbc76350399ffa3744a3396251d8e16ec9648dd10da62e0c0c991f126f240e47d88e811cee35da81cd0391ebe20bc00893a51b22327481090750f4a4c2c73b8d76a13b0ab43808e4b1706157ca7d904b213a3b1c2dd949127024e14a3593611d8234247088ef112d22cc409d883b1b9254249448f16a13b0ab43808b830abe374c59191752822427473390471de211a488b883b08323a9c8ff80112c814b2607f94c51b263d7a81cce5d0a4a126c79d8d9513fe323c429803b1de94cd6914951f1e8e582c7b596931d7e3bec9418da30abe538480494fb209640047b893351ee217a47b594fb2096538461c8ced2a3e40e46d194fb0392341c76385bb110a387c8398fc91f7e002c5f8840b1fda364482c91f91ebe39e451f8e012a9a3bc49e892c8a0733ff46e894671d8e16ec442962520724e54b288f5f0022364481094c51cca1e945d0904926f23dd47ed82f503ba41d412b9520a66b3a1c38082ad25f23ff499a8da3201253ec60d8c051872374c59196251efa0ab4380855f29f6412cb288f5f105e004474c8ea70b4a3ab476d91171c12382c0128ef11e2e42742d1947b239e411c7338d150902154c8788cf923fd3df6b198f54a66b3b1c2dd949127024e14a3593611d8234247088df31de2399472a883b1d4e411c6e48459235a004400688db2c4a3d7c72e96511eaa38cc37b8e77256a0e442d19267266a3df485156339fa21af438583912c654be60e492f8a07337446d18c1b0c3a47340c58ee6aca303fc292849b2ca23652b12cda318360abc5b1917922ee483cb1292bca8cf37446d18c1b164658749289467256645f4060872b297e3e8c5404d0783923d1c6d1855f29c24024a7d8c1b19c2341c81c90091b46375ca7d904b183657746d19009183657946478e5d093636544299691013a00ec77a55e59eaa1874af294c2abbb57746d18c1b01fe1494b488f3b221247c2aeecf550c3a47340c58ee6a0733d7c4178bf7044247dc74991b31d3a51847f98ef11c12382c9e8967d272a394c00690471a2a354c95084812bb23d2487d510981322d8c8be51f19e5e410ab48cdd7202a3b9a683c6d32c8e3d52b49d60b1ed63384a868ebf1df53d9e765928299b736848b45229ac1653fc7b594e129f6547c60d922918c6368c75f962b0b76462c7fe84bd1d7653c49728d95272a4df4b008e86a453582c7b58ce12a1a3afc77d56018e02540a9becc1b2216251445a8dab1ba258049be4ebb9b46306c5d98ebb245e47346e28dd1208e18747438df3272a365c5518701245256da8c5c5bb1d7e368ca7090092a3e306c70f8fbb20e607247438bf11b224164afa818b176640dca788ef11b2a0f5caa68e012476462c7aa55f5983648bc8e690470c3a37cc6cb90f4ac573dac75f8efb2506368c63194fb2a3e306c6d58ce12c6e3b1cb158e8728524e54afa8ffd1ba63aec8858ac5128a51f41c885a318be367409491cea853306ca14568da296) (ReplayFast.packedGroup 6 0x33846a390011ece36848c58ffd1ba63afc77d92832a1a4e7cb1993950da6519c7e896250e024274b0896929d973384765950cad2717a4b498e7d26f203fc89356939bba306c6d58c930e5652048bd815518bd462e80491491efe58aca7e8f6b2a3e32548c596932a3e582c8048c9522923dfcb1594fd2316318c4d98f6b1836351cb068fd11bae341c7b894e319263a12b49cf552d2638c28c5d14919c2543498f8efa9c634be47e8562ba01245247b594fb2a3e306c64a962b0b7638c47fe8ddd2316368c25e8ebf1d76512c9be92e51b2a3f44b009394a31740248a48c9519c2543498f8efa9c63325480491492c563dac8c58e30ac5740248a48c9519c258aca86931f1df5594e69f818d0cae3b4c77583771ab242027e8cebf1d0d38c6670950d263e3bea7b3cf671d8d325680491492ab23dac9998f7f192a53f471895292b5a3ff46cb95671ba653eca8f8fd11ed6556499995ad1ffa500c38082ad126653ec6048c072ca6559c6d09609030a25d49298c71209228848f45049ac16352c9de92951c8a41244a691ff22a2106469280251db53f469ca9009229255647b593332b5a3ff47e8839129a9365e6699506ac133dacaac93332b5a3ff482a8ecb1f8538c6b05900922923dfc64a94fd126655647b5933319a6547c8008e312c1240248a48f7f192a53f471895591ed64ccca8f8dd71b2e3684669961928b23d549e88ef09b2f3ff4b0e90551f863afc77d5609aace37c48889125002208846c88e9d1dba54bc7788ffd08b22b746e593331be2334ca7d904b1836302460386df2bee560481b81931502062c80a8f7123b647a49178975188e411c86a81211b6258249e8967d272a365c21596171e664132718d1492a3e306c44286d32ace3d546d08dd70c3a47340c58ee6a0b7518470a905aa6ef1e947c24e8ba5664ad441f8e8aac134ad4a848e8aabd3364476e52338a224db2888ccd3110a4cb2ad6ccd32b595866b0c9110992b40248a48f6b2a3e32547aa92331ffa500caf485431f863afc77d4e8b9ee247c49bc8f431e7557a630e8c1b25ca216c5d9920f2bd24732a14cda10dae50a2919d009192a3d548a4960b2ab23daca7d951f2466547c8048c951eaa45247b58e8b0c3a306c42d8bb3241a47346dc8ee69d1750047e18ebf1df548cea9487012466559ca978e8b2a7148ce6048c071b423f44a14864722e1325680491492c163daca8f8c952ace06bc9199009229255647b59333192a559c6f881af29f6547cb048ffd26ee5524b038ef0a46754a471192331fb23ff44d78e30992b3dac64a95291f8a582ca8f8c1b1fc23ff42ed960c9f8b3f0c75f8efa992b325477d8fc51f8548ce71192332a5d3bfe83d8eff21e1333e7088e789de739540ad908d1f153f1e0d78c1b10ca4cfca7894f320de3e2c53683291f66056c7e3547b83763ceaae2d1f1264a064c7735229a5f23c92b05d51f1e8e582c3d5848f1e323c7c364922922924024ae2947b29fa33b46b88f891e0e4c5461694e1201630e4779951f1e8e582c3d5848f1e323c7c364922922924024ae2947b29fa33b46b88f89262a31ac632900b2296306c6d09687199e1eac2478f192a3e48a4b058f1f0d92452480495c519da35c47c4931528f653f4b438da11e8e326474094e12002579479287012b4a1eac2478f191e3e582c91491492012538436495c528f653f46768d71262a3e24a8f95e51e4a4be47ee8dd31b423d1c60d81b126de1eac2478f191e3e582c91491492012538436495c528f653f46768d71262a3e24a8f95e51e4a4be47ee81b11ba6377438096871b423d1c26c8c972016306c6d58c09180a30e4729800d08564d44b3a829117064a54867912f2a1230840508a9110da4a3c9769188aceb06c48a592f3264e3c04b3a9272a6df488c9308d9d108a25d4385931b282607a486755a599d603fc7af801104423a9cad28eda999f3c5430e96472796488c79292f3264e2114939901f2636223c7ca8e5d049e31846488f8b26523c02779d50f0b76221477988851e8e1b247c4931518ca31a48a48f192bd63f746678f252c764dbc8378c0f14da40844d78fed1ebe397498d8477241a3b929b7c8850b763d1c26c93151df64524804900b1ba258fc9a88a6d204254044d78ab519fe3fb491c92432a2e3d7c07f852509364dbc95795f71dae0f341eb86e09de73c5430e8ef31b5236e46d3938120de3c94aa38fdd1e2e4c6c72e84df1ebe509c00882711b224082779c61d1932325c8a490092016452c60d8f192782488c99292f3108a49cc80f931b1de63e5426f8f51155647c2aa3c1c91f3e387caa34ccf910a16ec26c87011c463fa4a358419199e249c8ff5329a04e4c5477d8ebf262649d48a490092016452c939802507ca3c547ca901f26524c8ab3ac0251c7e59d476d8d09296533ae64b91492012402c60d86df23e24de49928e7d22d24d4c71e8e53085641340128d4129663b6aaf2c48f1e321b247c493152d0e36847a391492012402c61c8dd72cda5794b1f961d1ca64d44b01936f01fe12047af882f17ee00448fb8e931e8a438c4a68f491e1a28749d255e5acda375c2478f190d923e2498a96871b42136477d8c2d229240248058c391fba0724af2966d1bae36847a384d9229233acae480c5220a3914a828e5d0cca3d7c7c5882f02b647d4750953f1456)))) (q (q (ReplayFast.packedGroup 6 0x53847b5951f18363bec805914b24e63a0c6358c65200258448938e5d01fe149497982910a520acc6478f3b23e206c48978e4526bd4bce07f8da1183617a49798ceb0362590a9e5cf150c3a4f2c93092f3264e2e5480f931b111e3e5472e824f18c232447c593291e0158ee7a3951ea6bf374c1488b83252a548c93c8ed7129a4d7c88b4c0baa3e582c6058d4b192a35c43d5848f1e323c7c3648f891e0e36f461692d525ea53f47be8dd10abe53847b591492016351cb1d906f1e2e37442af931518623684b4395812c8e06c478a95f30b0603fc240963f00ca394c893882f002248047a295649e2f4c842dd88851f3e3c5430e8f171e8e4c6c0328e5d09be449cae2948d105d3e7e6f988850b76157c6708a6d204226bc0e183c9156a3fb474991b32256545c9648d2525422c4471f90f8a25733542d4912a9efb3254b0587ab091e3c646a58d71185a3c7c36492d525ea53f46de8f89262a53847ee8f7d192a582c3d5848f1e32352c6b88c2d1e3e1b2496a92f529fa53847ee8dbd13663e247838f6b2292547c60d8c6518d23e7c64a960b0f56123c78c8d4b1ae230b478f86c925aa4bd4a7e94e11fba36f44d98f890abe3dac98a8efb1862402ca8f96872cda591c78a8f472c56375c6d08e4508d244bc8828ed7018a40dcaee87d0ac5758ac72e9127105e356c900562b983658aca4b81932745525e8a5927325e63e54647949708ee48349d14f9fa64216ec4428e1f1f3e2fc46c890211cf257ac7328df32b623c527bed2f91e494bd66de960b1a9632546b887ab091e3c6478f86c91f123c1ca708f6b2292547c60d931518d630c4633900b18164bd426c80651efa1eac247951f2c16325480594e11a9635c478c8f1f1ed61b247c48f071b7a452460d931518d631946348c672b563c948468c31266a375c26495f2a11b4c847e495eb0f2a2d6478a92791f160a848464f7d9fba3df46188f1926fe374499096510b764524b1d906f00ca136460d8f19035e52445368c0f20f64d8455a948d284d3df67928f7d26423684a1486d72bfa3c54852910b29e23bcc72e8ac51f164ef45ac89eb226239148369156a5eb3d1ca8f55ab9b7a582c6a58c951ae21eac2478f191e3e1b247c48f0729c23dac8a4951f1836402c8a592731366583470e8f151fae0b5c005882717e23d8c6c88ed31cda41acad593210b762a8c73c907b1be63994ad855ab8c3a306c6d093cb239a56ac1e384c7217556661839081139222fc8dd55099b925422b0dc9330e0258448924dbd992a1eac2478f192c16352c6b88f1f0d9230c46168dbd2c3653847b591492a3e566497a8df1110a334c3648f89262a3bec805848f1266365c8928f25002208846c88e9d1dba5684a978ed71fba372cafb963b2882509aac0cdd31b4259b4ac0912f252a3084548920d1dcd56663d5848f1e32547cb058c9529c2352c6b88f6b1e3e1b247c493152d0e36848a48c1b2016452c9398c6b18ca3d1cacc92f3264e580cb058d4b192a35c480594e10f56123c78c8f1f0d923e2498a959925e64c94499951f1ed65a1c669912523163c6498a86c91f125a1c669914918625a148a592731fa6487c73b80a309921b647ca965f23e15a167ee96852c7658748378121284d462e79287012c21580e78a861d2c8e49847928b95203e4c6c4478f951cba093c6308c911f163c041f29026ac3b374cb36961d2c05586ea8f960b192a1eac2478f191a9635c478f94e11ed61b246188c2d1b7a4b54a7e961b25ea462c7c4914918364c548058f472c5a3c945518e230e0254e47b189af2b96582c6a58c951ae24c543d5848f1e323c7c3648f892a3e402ca708f6b185a4b546188dbd29fa586c97a918b2c5a3c9438095391ec626bc7118aa31e8e452460d8c6518d257547d99038ab973c5416b861d26364d842948b95264a49848f88da72a6641bab16cf4722923c646e896512c7641bc60d8c6b18ce58b47798a6d29e233e47c5942714b62eec4f582d10242572c878518b9be2352c6b886c929c21eac2478fdd1c3e3e2498a85db1fe6002c5f88f631b22462c7a38c1b262a3bec78c8e7b1c3e45240d78fb32a9241bc9a88ed71b4e59f273dcf1505ae187498d8b951cf63c5a8c5d52d1e49586e3d5848f1e32582c6a58c951ae236847238c2d1e3e1b2496a94fd18623e24a708f6b2292547c60d900b229649cc98a8c6b18ce302cb0d92f3264e462c79290432c16352c64a8d71262a1eac2478f191e3e1b247c4951f201653848c58f250f56123c78c960b1a9632546b88da129c23daca8f8c1b1e8e176cb06967ea0873f74a1486d71e2a57f438085c31de653c467c90a522163e2c8218e5d039e390452d89eb1f2a44c432b81cd1dd63b6a8c5cc31266a410c264937f1fb958ae032855f0a4a449c4178d5b2401325680491492c163dfc64a962b29fa3daca7d951f1836351c8c58ecb2012452444285bb1ed626cc70f952f17e2364482c8e7925f236a47008fd12bea55340c590371de13b2e7fe96051fa23b2c6d196331b4637446ee88850b76157c8258c1b1b565894964965526f217a473e8c931d1603040aa900f26b53a2e745839124ca3b92745d6550bd24de46e88ddd256a3a2cabc85251c4e449c6c992daac673d5430e91cd03163b928c5d0092292582c7bf8c952c5653f42af8f6b29f6412ca8f8c1b1872) (q (ReplayFast.packedGroup 6 0x44bc7f192951c8a43ac7aa900924f231b41668fa1258e0d0c7978f6d1fb60d6482d53f59de23dac78a882b098e4c9aafdcda12b1e473472986df1e323c7c364960b1f423f447438f6b1dae3b648a48f151c2a0f5c804954b105641bc77c8df5163e38fc7978f6d2bf6399487c85711f26363aafdcfe3200a376c4f78fdb24f22ab4afd90f91d2613e2ac5d3332a1a3dac77d8f251e2a3b6441590eb2b164c9aa94cfdd1ffa54a478a882b264e376c2638fe2ab17376c7f153278dbe3e8477c8d431e5e3db47ed91f19c6e2f2ca59934ca1d73874b058fa1098e363c7978f6d0016209c7ed8f6320d64d327bed6691ed23c647e18efb2c8a3c6478f86c91f8653f46098da11b56395cb058f7d1e323c7c3648fc319ae339c6868f891e4a37e470e8e631d4e2fc47f98fd70bda43aa7becf7d1b9a47c463195590ec63e248a48f2520124c9c70e85191e8a3bacac55327a64e1d8c6318dcd182636846d58e5727ea219414891752216429486780d3128a27ec8c18ca918f2523a9face5320121d8c6318dcd182636846d58e571f4217a47ce86df27ea318c6e68da11cae216c5d980632382473c929912f252a433c876810718da4b1a9fad4f3221642944ab89451f1631b477c80251e5e3db49fa8fa720022b2c45c9215239e32a492b8e7d0b9e49c2993d169239a45b46ce85e91f3a2ecc45c85ad22f61b7ca79910b214a433c0698957128a44747c592151916323477c8f570e9e009480051f1ab9e35f2a47d2c12c874b1c9368432a0034a5486792791cca437633a90dcab1750dc221958a9efb3f0c77d8f892c723c92b34d4fd0c8e309c7b48f192c163e846d08c1318563c7c4328bb300c617a47ce91cd24a61b7c729958f2cd253f46d086471856018c929958f1e323c7c3648f89184e582c7be9149200240246098da118562ecc8e68e5310ca3e7436f806324a647043f691e523c63dc42f486471cae301c7d08ce71f4e31b49638ef91f563cbc7b696431fc640146ed89ef189e3f6c93c948f100e38dc4a687df2ada03b486e5001aa1a3becb1c8f24acd33f747fe952926663bc48a48df919ce38a466b82d920123e9c2e1911710761064775958720de087477c8d43004a3cbc8db92871eda0f6c71b96691fb6376c89756399dae3b6416c9638ac774a2c06d4f4d86ca170cac581e51e994d7e3f691e510ca3dc42f0948f06663e2a7becf6b2a523bc42e192fa9ed33c647b48f191efa4d7c78c963b2292400477d91f1264e59129afcec72ace452478f8f670d923f749e491bf29fa4d7c6868ec725063bec78c8f1f0d92582c613815f1e0235ec6258c47189a244c6738cd718264bcc0c9920d1f3a216c36f94f324e2243c6368ef91bf6350c3a7884120a60bcc7048f93241617b47f952f399ce343481b8ed728c2002c413958720de4bcc6d38f311826335c43289830e8645a4a798e53043a181c9658e6d18fa320463f8ffb0472399462a913f26524e747db85d124f14bce7ce86df24e2173c26491bc9ed33da478c92f31d124c747448f192c163dfc9418f1f22923c5477d86c927925a1c9af531dac8a3bec9414f699d8e559c78a8f1f0d924f248df94fd2b9e4524b058c271af6335c60992df0326062c9068f9d2a96216c36f906f1d9e37d458f8e5d21fe0bcc63695711df15a1e6d08dd7184e3b1466b968703262a040c5920d1f3a476c56586df1fc639944908b2920de49c46fa8b1f25a64b847b48827263a518477c8ed70f1220ac30c8add21aa59f46d98c5d25cd5a1e6eb8ee69e2f51346c752f3980e53f460492ab1bae4bcc77353299bf6350c9224f019f42057c609910b10ca216c7b8920d2aae3cbc7b68f3b0376028c7d64c5398a631dc63c92cb04a240627cac85b241a3b9ab22cebf1e3e3f72ae7d5cf26bd4c9e7448dd71e32582c7d08da11e3e1b249938193241a17a47ce935f15961b7c6138fe31f123994783935719ae31b477c874f1e5e3db4b21906f1bea2c7c71f9644a64f375c773564382660d0c93887db1fb533ae7ee8ebea6bf3ce47c48f06ab231d3cac851f1980e53f49558c0925e64e8a86ac93121a94bce540920d10b630ac8f45001a5063f0c74494fd0c8e566c42d920d274558ee7b5963b279654ec7e194fd2b36216c90693a29efb40248a49567201245247b5963b1bae54ec7e194fd0c8e566c42d920d1dcd4f2ea9d8fc30c8e53f2b1dcebf1df5582e65b960aa4e737cc8dc55a3a62a3bec70b8e251dae4c3422c95a2a2970e0483d4fa580ca3e92831cc1d1b464f02706ce0d1cf14e866a28e2b19aa4e84831534faa3e4f749ed934eac3f346468b961eaa3f0ce4157934ea7e3324c9f855258bd255e47ed8d472a4951763328b051cee5174a0c54e18b064562605ccd5072a44a2abbccd52aed5176a2390d128ba39f29fed06727fa4af2a31ccd328c54bd6a5490b0a75337249d452d59a9e3eb26dec9231f5935c66ea9067257a00847d154c98eae532264acc1b1b4612f464a54518a86514264ad28122d1582e3d5848f1e32582c6a58c951ae23c7c3648f891e0e36f461692d525ea53f498a8c0b1e4a58149908da1055a53847b591492a3e306c805914b24e631ac632963b2796582c6a58c951ae24c543d5848f1e323c7c3648f8918163c9461692d51e0e58ec3808f7d1b7a4bd4a7e96052642374c6d082ad0abe) (ReplayFast.packedGroup 6 0x517479593271e7644dc69090eb2c163c0c36f8ef928ba3cac70981931eda4fb49059271264e3ceca0c90751a3638fc68b90d5149643dc6f9931d1a763c346958e091d5a0ab4753902ea26f57cc9f385f7226d58fe78f904f0ace359aaf9cd211eda384c20d8d4b1a9239d4780904f208a11943b594471cfa3a041ba8ac91add3c067818cbb1dfa33b467386c91fba3c047c48f072b7d4c768168f03197633b46738f0b263a4d1a993d03d264e1bfc2f29056a1ab34846738f03197651747f6960b0dbe3be479589332c8e33b486a8d212c163c0c36f8ef928ba3cac499906d241649c48758f6d27da384c0818f1f209e411426f861d264e3ceca0c95c308ca1dacaf98d66a1ab1b247c48f07268e3d8c905927121d63db470981931cee506486a90751d5a4c72af9c6c32145591e44291269e57346c68b80811a863de48a2545d9a42582c78186df241649c477c8e3f1eda4fb470989ff1a96352468e8d1b1a2e3974a2e8cd50102350c3d98f0d1e76292ca0d9235276e09947368c8f216151766908e5d2c163c0c36f920b24e23be471f90eb1eda4fb4709841b0326352c6a493271e761ab473b89a1226e506483a945d1e563e24364904f208a1dac23294471ade56069cd8e7c9e573c0c65d8d7f1a36345c6768ce71e0e3c949a38e1d1be6535c79590f6a8bb34847818f6d27da4c9c79d94191cee384c20d88f3197640f46a58d4919da339c6ed80a11d9a378473e8e8106ea35bc2328c81209e3c5482b86c91ace3e24a2e94bb1e0e3e3604c938ca26f348473b960b1e061b7c905927121d63db489b9687227d44de905960b1e061b7c77c8e3f18e2352c6a48d1b1a2e37cc87b857102ae3c3c925924d249e221489b8e2721fa43cc5c687cb1f194c767098d7f1e4a3e2498e86c8a1ab384c20d87b9032635fc6a58d491b8a38747108e1527ce41d40508f251d9a362c6d98de10066142481d93d6a7bb41d49f3513fa60a384c5c18f03197633b467393471e0e4e9c89f93dd27b64c2289fd30519da339c157913ead0f384c5c18efd26523f7498ed04f28124112994c1b1282544fe19c9308a64f352c6a4941b20a5482e69090eb27da482c72e839511da3cec73b9052a417346468b920b2c163c0c36f8ef9264e394c71f8fed1266384c68d8d191a2e43c4894885d183e3a4c8b48da921ed482e35390f0a0a72ea470989ff207a41dc8598b89191e415a979cc8d1cf93c067098b831a9635248095001855a1c0476d4c75910a3d7a993cd1b1a32345c7868e9310ba43c28a2cd1d1a2e33544b050ebac163c0c36f8d1b1a32345c87580ff18da3be45888f0d1d2621748a250eb9a423c0cb058f6d27da384c4ff86df207a352c6a4927121d639742d4849b0a4a3ceca0d9327191642c4a5390b318ea3a044298e7d1ace46643cf9274a64f34846a48d4b1e063db4a0d8e1313fe1b7c68d8d171df22ea471f8b11264e41dc7868c611cda4fd2875ce130da6582c78186df24e23ccc5888c6d1df14fd69468a4aa2f73a247818cbb19da339c9f44e139a42352c6a48fad1ed94d166458de326893cce690841b13fe395c7818cbb207a45246a58d491a36345c7868e951496056c1b2894d1e62491c7fd8f331cda201c9f68f6d27ce3cec5188cfb1f163c8c3ff80dd1add33ee3bf90ff8fca41da9fbca4527ed3a5668d8d171d2a3c32a26c803268550de74496451df64a0a993cd211a962ea47b68fad283627fc85953139f4e3cb436f501d9f864a0c7448c0925f24072617cc27185e4a0ca868e892b5a4072825cda12b1d402666a8cd324ea3e86aac8f6b26653cbe70e92e1104e3f5a690d00b1a42582c7978fa09e3b2f6c982c9351e0e4c148168f1ca017402c8049149209653ee98994fa9eef3cb465dccbb1eee582a672cd4319ae33948d78ea5264e21027becd43163e335c67291af1d4a55c4993c2650e66344a7cec4ed23b60a447ce85e900664c9c2848d72aa5354a47be8f691e323f0c77d96451e3253f4a1b8fc3180e3024a268e4d186e335c6718ce71a1a3c6478f86c91df6304c6d091731d7e3e249308f6b1e4a452478a8df91c3a103c8378df5163e561c87f92d3104e33ec7eb8e131a9e4592a26cc0718123f0c77d8c3719ae3c6478f86c9182636848b98ebf1dae49847b591491e2a103c8378df5163e5132a1bd0ed1e323c7c3648fc31df6304c6d08dab2c163afc7c48ed71db23dac7838f251c2a0b64a1b8f151e723a9c82c8d7d26064ee46318763197e39b48838e7322f61d8c6098c051ca620aca65955f2216429445a85f10e1a463a8bdd1cd22da36745d9917b22164294636894507a657ec90a50ed9b9a3c7c3648fc31df6304c6d08dab1d7e3e247b58f071e2a3ce46be8c630ec656548678b29124255fc8e6916d1b3a2ecc219917b22164b044a28ca9242955fe6d08dcd0ec656548678b29252a44bc6318c132afe216c5d9806321da473aafdcca9252d532e43294cb0bd23e746ed9326aaff304c6d0957eab1747a43f6544da89a5182a94cf7d29fa3da478c960b1b42304c6158f1f10ca2ecc03185e91f3a47349298e532a5253f46d086471856018c929958f18262ecc8e68e531e323c7c3648f8910ca3e742f48c272c16562c6d0958f239a394c36f91c11e32582c6738fa72bf64fd47298ddb18da4c9a9facfe327ea0b343808da12c16))) (q (q (ReplayFast.packedGroup 6 0x589eb278f24a7873484781962b1e7a41143648f891e0e43ac81e92751e6a3db4709841b032632ec6bf8d4b1a9233b467393e71e0241d46f28a2d1e4a0ab470e8e771d9a376c6e793c3268d593e3648f891e0e384c5c18f0319763bf46768ce71cee50647ee95bf2c9d3cf6759960b1e061b7c6368ef91a7658ac68e8d1719aa1ecc34382f31d3244dab15cd2121d63accb1585252c163c0c36f88ed24e23db4709903d1a96352479e96271a423accb1585250f6643acb058f030dbe23b49388f5d1a9635247b68f3d27ce31b477c8e371a765a3c41d90011cba304433b8d21205a3c0c7b68e13160a32ec6bf8ced19ce3c2c7928f890d9239dca0c8f1f274e3cd4adf858f0c9e42a2608d0eb1d6658acb058f030dbe23b493887b30c3a1ab472e8e13020640f48a48c110c9e3d4c36190a09823384c18d8529020640f48a48c3b214606843618f530b1e4c0483c8c1128a5589e78a904f1e6a39dca0c93f12c4e4f5ab47d1ad2d1d3cf6b058f030dbe3accb1588ed24e21ab42928e5d21d6384c18d8103207a45247958f351ea63c54361861d0ed611948514f5d9a423c0cb058f6d1c26106c0c986df1afe352c6a48e6d18da3be41f285f727ce4354a2390751cfa3c947408f8906ea1b246b7876b209d59b6747907eac5739dcb158eb3173a348470981931a9635247b68eb3134e4f9c83a966d21d635fc9ef8f25055a510e68c8d1728854f7e709841b1f124e9c3648dd51e3e413c79a854f1bca3b32b15d60b1e061b7cb15927121d64f7c7ae8f34a7bf348460d8e751cee3acc7818f6d1c262e0c65d8d7f1df633b46738f1f0d923e2478394192c8a56fc9ed8f39257a35f46dc93deac4f384c5c18f0319763bf46768ce70d923f747c481451e0e56fc95d562b9a42582c78186df24e231b477c8e771d6643ac7b68e1308360c6c81e8d4b1a924f9ca238e7d1d020dd47958f352c5639b44e48d6f0ed63c52b15cd211e0643ac709831b2c161b7c9388d4b1a923db49f38e77288e39f474083751e563cd478f86c91f123c1c81e914920de32ec6bf8ced19ce58ac7818f1f0d923e247838e13083632ec81e8d7f19da339c6e08db91b4240a4766934708ca095c3ff88851e2a3c947918e23129a589ab15d62b1dd6146479e562bac56384c20d8d7f014235bc12b90011e4958ae9a3962b1c26064c83a562b910a3c94952ce2325493cf660d8e13207a45a49e08e531ff63c52795cda7001a3caa86ace131a963524564944727ad414ea048f149ebb4cfc7094f2b9bca28b4a074eb39d6643ac7958f35267e384a759cd211e06582c9f68f3b1d663d7463686df1df2414c6a18cd51a3a345c34382f31d3244da795cd211e06582c9f68f3b1d663d7463686df1df2414c6a18cd5207a347468b8f1f0d923e247c28f1517123cac6908e77207a3acc7ae960b1e061b7c6368ef927da3cec8298f851e2a22ac69093ed1e763acc7ae8c8f1e3e1b247c4903d1afe24cc86a803b17123cf479250d59c2627fc8584f2b8d0e24cc1798eeb1d324d2483f88851e553e163698f989e7b3aa478a50539a423354781960b1eda1b7c81e8d4b1a920e542d487f524e2414c78a8b891ad9414e6908d491a963db4a0d8e1313fe35fc6b38cfb00762e2482786c91f123c9471282ad20613d766368f5ca64f34846a48d4b1eda506c70989ff1e3e411479a86ff27e2529c9eb4f5d9a423c0cb0593ed1e763db470989ff11e61b7c81e8d4b1a922ea47ae8e6d0076320463f93271a423c0cb0593ed1e763d7401d8e6d1d661b7c77c8e3721d635fc73b90531a423d749f68f3b171259b482750538d923e247928e2512663b4c156883b1dd63a9c8d680112cda414c7198e5d1e7a4a1a993d271264e506cb2d904524ea1b247c48f851cba126c7fa8d671cfa3a0448591a3158a42d27c2cd7f1e4a3acc71287cf254a3a9c0088f5e9e7b342483f566d81fe346468b90f10d4e3fb43698f5e9ebb34849f68f3b1752384c4ff8f5d1a424fb479d8ba91c2627fcb368d211cba3accb058f030dbe3be471b93ed1e7643ac709903d1afe31746308c8f208a49d43648f351f123cf48758f351b4e582c78186df1df23acc70986d31f0a394c8b44f3da0ae103c79e8f251c4a4d2486a95b8acdb39dc84f4f5d9cee41da86ac83b235a38ca759cd211e06582c9f68f3b21d63db4709841b13fe064c65d86df1afe3bec77e903d1a96352468c8d1719da339c9f38eb31a4233546a58d491e06582c7b693e727da3cec8758e1313fe1b7c68e8d1721aa3354709903d1a3a345c9a28e5308563d742d48e9aa1ab3be43e38d4321aa59b41798e99226d59b63438c8f2cda323c3e38e1313fe1c241e2909eacdb3a0473e88031bc2466411690b09d671f1c83a9565191e323482292751cfa1b2479a8e811f1237947c083750e123c1c7928e5d1ade436481a93471c4628b42a78dd51b9e49c482b8eb31fb952363848487213d571670989ff1a96352437f94471f024f5aab2c7c71c2627fc6a58d491752513484f931d9cfa1c2474050d59a421f1c7818f6d1c2627fc36f8d4b1a9239741ca927128362ea483b4e9b8da624cc74d8f6ea26f44a465e8d809e57384c0c98f03197635fc6768ce71e0e3c949a38dd725715176a049346a41715dc95c50eb98da34848758f032c163db49f686df1a96352477c920b24e2) (ReplayFast.packedGroup 6 0x3af46908f031a9635247b6968727ce339c65d94431e0e33b49a38ddb1d663994709841b297e371c73b8ecca97f3484a218f0720023a9c00882ad1e064fb4a078f3b1dd60ddc76f883b19ce32ec67693471b42352c6a48f6d2d0e4f9c7598e651c2640f49448e53297e384c081903d08ca42f2a5fd057183645a28f7cc6d1df15a1eb438d211e06582c8f78c8327da503c79d94431e0e3acc7098193197635fc6768ce71e4a19dc7c6904f297e348473a8f031eda1b7cb2754bfa97e4d1a8f7cd212c163c0c36f93ed281e3cec73a94431e0e3acc7b68d7f23de5a1c7928f8d209e593ca218f071afe5a1c7928f031c26064c65d8ced19ce4d1c30392ccac9f0e04b2792709f1b399470982911e0632ec36f8ced19ce164c3d29271268e36846eb90cf1fc63e32b43cd211e06582c9f6940f1e761b7c6368ef90bee0ab47128ed31d4e0044b4385251ebd5a1e6908f032c164fb4a078f3b0dbe31b477c85f728863c1c7128ed31d7a20ec71b8d3b1cea3acc7b68cbb19da339cb47884d02ea49c49a38e7728325a1a8f7cd212c163c0c36f8c6d1df238dc9f6940f1e7617dc69d94431e0e3acc7328e13020632ec81e8d7f19da339c72b91ef1c26064c96f51ef9e4a0ab47128ed32b7220ec7758ea71ca60ddc0088ebd2d1e3b7c0ba9347217b502493a90bd0d86359a754cda122d14b766d5819325724b2c6dd8db504a24b746069182a81f35fca21940f1e4a384c0c99556a81f3484a078eb31cca3c0cb058f6d1c26106c36f8d4b1a923aa493891ef191a39f47408e9b27864f9a8f7d40f1c2627fc5d48e77213d3aa66908f6d1d52323c79e4ea99a4235246a58f6d28360ab4a0789330e0235b49938e5d0efe3aa48f78d21281e35246a58f031eda506c6b693271cba1dfc754870112660ab47388cbb1a3a3464676961120fe335480491451ace3c040ad8e631d6a44ca8f7d04f23de3c040088ea726053aa649982ad207a347468c934908323a9c750801123de3aa493a96311acd4c9e70989ff175241da8f7ce1313fe40f482b8f1519aa41fc72e87f520ee214c6b3540f9a42510c7b68d7f1a963524a078cd50f8e4f9c01d8f25055a389481853c395da3acaa07cd211e06582c5c48e711d663db470986df207a352c6a490eb27ce503c6908b891eda40f49e18d211a92352c7818f6d28363acc5c48e7121d64f9c8f7960b1e061b7c82790450b261a4c6479326a3df510c7838e13170632ec77e8d7f1a36345c6768ce70f4a4d1c9948fdd007647bc79253c3a0ae323c79e540fa4e2164c42690571e2a4cfc79a4f3d9a92352ca0d8dab1c2627fc60d86ff2cb6529c1af8e812306377c73e54439a423acc781960b1eda4fb436f8d4b1a923e2436494431e763cf48228c8f281e2e2482790eb27ce164c3499326a81f510c7c486c91e7a39dc8a25327a64e49c2875cd2127da1f1c79d51459a424fb479d9045191e384c4ff8ba9213d44fe2c993e69e7b34849f694431e76384c4ff8f3d227e34847818f890d924514827960b0dbe31b477c8d4321d633549f694431e763c7c68e8d191a2e22ac49c86871ace0bcc3cc80b71d323a8483f8cc3226544fe73b8ba920ed4ffe709841b1a9635248178e7d1d023a6e38495c586ea35ba817c9ff191a51328a2cd211e7a582c78186df18da3be46a190eb27da510c79d8f890d923c7c78c8eb31cca3db4709841b1a9635243a7914501b640bc9f395c524e2174474d8f22a05f165c71b928a9e7b3484b058f030dbe31b477c8d4321d64fb4a218f3b1f121b247b68d4b1a9239b43e38b8927ce413c71b874f1e7943ae6908f032c164fb4a218f3b1f121b2478f8f6d1c2627fc36f8d4b1a921fd41ca85a91ace49c4827941b171233ea74dc0dd1ade4c76401931cab8b348466a93ed28863cec7c486c91c26347468b95c5268a20ac2158e9b209d57166908d491a963c0cb058f6d28363c7c70989ff0dbe347468c8d171df257143e38d430d0e33ec6b687991ace413c7509482a8873e243648f1f1d66399470981032886397429286ad0f66413c6b390450c3a1b0c85c54439f121b2468e8d1728863484b058f030dbe43ac9388f890d923c7c78c848f1eda30ec6a58d49205e348460d960b1e061b7c87592711b563e243648f1f1d6639947b68e1306362e0c73a8e7728324e9c99493ff1b7636e489f81751e6a0034a07502fa7ce4e746908d4b1eda352470994471cfa3a0478f831b1e563cd486a8eb31cca106c69d8e3f06ea35bc7368465209e2c44369928b205d510e8228cd51a7e1a1c1798e99226d3cf6b1d9144ac5730ecb1550eb934e34847598e651eda384c20d8b831a9635249f38e77173a4e9c6ea8d771d0239f46f08eccaaf3352c6a493e71baa4ffc0ee8e812af14ffe6ee8e131706352c6a48d77256a3a040aa93ff1cf94f7e04093deac5717dc9ce4eb39e06582c36f8d1d1a2e3accb1590eb24e223b479e8f890d92411466a8d3f0d0e0bcc74c91369e7b3accb058f030dbe43ac93888ed1e7a0ab4a214f3d9e0e3c0c7098193197635fc6768ce71e4a3cf444293a3268d3cf6759960b1e061b7c875927111da510a875cd212c563acc8758f032c163db436f8d7f18da3be479e90450d923e249e18e13032635fc6a58d4907ca17dc9ee8f24a7874f0c73a96271c6e34ec80082ad10763a9cb478525205d)) (q (ReplayFast.packedGroup 6 0x4afc7fd53c3a786347468c815b05a244ca9e1cd671682269c9384f8da09e3de47c78f8d137249c27a7d02d2b0249cc785917b1afe3c94a2194fd1cba3e3e6908f031eda304c7098865197633b467390a526e650649d35581a05a3484781960b27da3db49398f0b288645eca7e95811cba35fc7928f890d923e3c8278f4f1e76304c709886519761b7c6768ce7214a3b3c79c8d7d20c62224822897d24e13d3e6098e1313fe21947818cbb1a9635246768ce71da23e0479c90a51d0235f473e8c4128673234a194f8fa05a3484ac08e5d2c163c0c36f8c6d1df235fc9398f251f121b2478f8f19091e510c785917b29fa5a1c9f68d1b1a2e3e3c938940f1e6a38fc5888f0d14964b3479d87c7202d4b367a792cc9f1f34847b693ed15062df48228f3b191e5592a07cda71826384c7818cbb19da339ca078d7d19de244c79c5581a05a582c78186df18da3be46bf92731e4a3e243649581209e3e3c93893c31e1645eca2194fd18263c7cb438e13052232ec6768ce722d2394c7998c131c2621947818cbb19da339ca0790d51af93cce79a8f33035e4d1ca5acddb154a52d29e1d02d24e63c2c7818d7f1e4a3e243648f1f2d0e384c65d8ced19ce36846d393471e6a06bc5888f329f1f40b47818d7f24e63c947c486c92b02413cb0586df18da3be478f8f0b2d0e408c7c78f031976346468b8ced19ce36846d393471e6a06bc5888e9519923bfa7c7d02d24e63c2c8bd944329fa304c70991691ca649cc6bf8f251f121b2478f96871c26347468d8d170d4e217491a8e931e1a3cd499f8f6f2089408e68c8d1721e156068168d211e06582c9398f0b22f6510ca7e8c131afe3c947b693ed1c26219465d86df19da339c7bc91691b72368c6be8f39217a3b449388f8d1e7542f623290bd0ed656027bcd2731afe3c947c486c91e3e5a1c68e8d1b1a2e394c30e840f208a3cd47bc8f6e9f1b304c7098b8310ca3c0c65d8ced19ce45a46dc8da31afa3ce4a288b9d274d49ce6908f6d1a9635249398d212d0e3c0cb0593ed1c26064c65d86df1afe3bec77e8ced19ce3e3472992dd1df238dc77393a31b96374430392cb1cda00ec33b8f3b077a34ec9d38f911fba4a1c7838ed7209e3c3c9a387cb035e41ea939d27327cd3d3e61d89c927394b7663b8c7925b93e3669094431e06582c9f68e13032632ec36f8c6d1df23e3460d8c13183253f47a792df2aae3b94364904f1e763e4481190449f1b3e347098db922d13e3670981931dcd59867138d1b1a2e37ccb3095daa59b34ec946564f9a36345c6d48da721ee3cd2af9ce131e061b7c71c8e371e6a3be46d3821d22d1405e6908f6d1a96352480b56879a423db46a58d492d0e4f9caf98db92c9e375c96686772886582c70988651e0632ec36f903d19da339c7c693052886582c70988651e061b7c6768ce71e3e413c2c986930f4a49c479a93e329fa304ca078ff126113e363648f891e0e45ec7c6934729fa3c541c08175182649c479a940f21aa35f2966ce130326181c965564f9a4240b4af98db91a9635247b6968727ce35fc7928f0b1f121b248bd944329fa304c7818f1f2c16384c65d86df19da339c8b4964f268e4b34b058e131e061b7c9e6840f1f1e413c2c99270a59b3cd4349884d209e49c4a048f8ea1ab3fc479c564f9e063c7cb058e130dbe0e040ba92711e6a4cfc7c755f3abe640b470981931dce3c2aaf9cd211a9635247818f6d2d0e4f9c7098cbb1afe33b467395f31c26064c77355f39e4a3e243648f1f2be64cfc79a869302ea5176a2e904ead0f40b4a21960b1c260c6c7818cbb0dbe33b467396871f121b2478f964f1b7237646ed8f0b268e45eca7e8c13297e49c47c78f2b1e6a29b49e0904eac9f34848168f031cca5a1c7c486c91e3e3c64a21960b1eda384c1488cbb0dbe33b4673964f1c26064c83a564f9e1645eca7e95f31d66593c9388dc11bca435479a958108ca413c53686e7268e3c8c5529294ac9f34847818e652c163db4709841b0dbe3acc93890d51d9942f66a58d4915922f1c9eb52739bb2384c0c98ee6abe7510c8bd94fd1cca582c70982911e0632ec36f8ced19ce3e3c93894bf268e36848f790cea97f304c78f8e1312d209c4827951d1e6947be70988651e0632ec6768ce70ec630ac9c64f8f9e0641148bd944329fa3c7c9f68cbb19da339c9b2904f1f1e3444677cc131c2621948524f8f9a421fe45a08f3b1ace0b4472d8d3f1f1d503e44494e4a6cb304c70988651e0632ec6768ce713723fc49b290a49d673c7c7098eb31c263c0c65d8ced19ce502499f934704e23cd2759d04f09024f3479a55819c26106c6a58d492b015a1e70981931afe3c946ec8ee6a88734847b68e13032635fc6a58d4928865a1c9f38eb31a424fb4a078f3b19de47bc29282ad1d4e00447af51ef9a423c0cb0593ed281e3cec99790009d6741d479255819d9a35bc6f0958099df3484781960b27da503c79d932f19de0ab46fc8d4b1a923db4b4393e71d661b7c8f792a51c4620ec7b18ea7135e0ffc00894bf1a763af463a88ed24e257cc68692fb25c649cc869968f171a333aa5fcd211e06582c9f6940f1e764cbc15691ef254a32ec41d8c71237549ce71f9272a65f1b7c1f2932ea3df3484781960b27da503c79d86df23de34ec6368ef8a3df3c0cb0586df23de34849f6940f1e76) (ReplayFast.packedGroup 6 0x348479e8f0726824e9c781960b27da3cec93986df2af249c473b94bf279a2fc4a3052e59b16373c61d90bd209d30ee61d8d1d1a2e06347b7874f27394d066908f032c164fb479d92731e7a3c1c36f957924e239dca5f93cd14ca4cbc78f8f6d1c262e0c4328d4b1a92377495e92bb1b6e05147408e7d268241149728ac51a7e317484d8e5d16823d669cc8d66a97f384c5c18dc51c3a4e9c2e292bc9d67304c1e990a4a63b352c6a4931ca79b3c0cb059273265e3a9c76955799a4255e479e8f071eda384c5c18d4b1a924f345ce89a720264e9a9e6cd211cee4fb479d93cd1a424fb479d8e772af23cf47838f6d1c262e0c6a58d491d661f1c9f387db274e37749fe92bb1b6e05147408e7d191a4b92759cd2127da3cec73b8f3d1e0e3c7c78c8f6d1a9635249938e5d039e02e48228d671d66002c353837d297e39dc709841b1a96352473a8f592bf2408aa5fd5c727cd4f368278b8907a64c9a972ce1302aa304c8c155799a423cf4783927327da55e49828f3d1e0e346468b8ced19ce4b949e694bf260a3c0cb059273265e33b46738f631da62e7471193fea97f1a9c87894bf173a4ffa9e6cd2127da3cec9728f3d1e0e3c7c9e6904f1a42582c9f68f3b1e323db4709841b1a96352473b94a30172359cae393e70f8e3acc00586a706fa408cafc8f58a94734846098f031eda384c4ff88650dbe352c6a48d191a2e42542f89077216639b43e38c8b27ce3be42c995f321e255b453f5579aaf21a9c7b187012a72528c9828ced19ce4c22a51d3a71cc6413c9e694a2aaf334846098dab1e7a3c1c78f93ed1c262194abc8d2f1e7a3c1c6d58c132af239dc8754d2f9e762df4430904f228b53dc6b350eb9cba411478f8e1313fe4c9c9fb8b891ace2eec82755799a4241147b68d4b1a92346468b90f115da39dc9f39579274e2e748759144a7ff4e9c984c6d70a8612f49844fbd9a423db46a58d491f7a39942c993e70f8e4ffa7decf0319761a9c798885d24e63ef47bd91baabf339942e894611ade3c8c4688d8a9d67347468c906d2905571e9398f031976346468b8e250b2643c47ec86a6a79b2e241e98e77264d4b966098f1f1c26219454189b5209e53dc6b34f3d9a4249cc781960b27da32ec36f8d191a2e33b46738f3d1e764cbc97293cd271a4d1c55192a51ec61a9c6889271297e25f487853cd9a424b949f68f3d1e763c7c9e68cef1cba304c70988651e0632ec68e8d1719da339cae3910b0f3239045698ea12b86359a688cf03197633b46738d10a79b3c0c9e6960b0dbe3acc9388abd1826384c43290a4a79b3484781960b24e64fb479e8f3b265e384c65d8ced19ce4f349728f1f1c26346c68b883b1d2657e425f8f0d267e3cd2afccd212c163c0c36f95f91a423bac1bb883b1e06582c9f68f3d1e764b9469f9273265e3c7c7098cbb12fa420499f8f350a3634baafcd271157a3bac1bb851910764fb479e8f3b25ca34fc939932f1e3e384c4328cbb19da339cafc9081209e418c84b933f1afa3cd479c8d2f0af203bc6b353cd9da64f3471185c328b94f3669092e51e06582c93993ed1e7a3cec9978c131e3e384c65d8ced19ce4a9476d93471996502466d93cd209e394c79a818d1d294b966908f032c1649cc9f68f3d1e764cbc6098f1f1c26219465d86df208a1c0497292730e023c0c822960b19761b7c6768ce7271a4d1c5518eb11ec626bcb0a8eb31ef158569398ce71e0632ec676938d268e388c5518f1f1c26437c6f9933f1e694b9667792e52896397455e904f1ace49c42e1815b1d66585476d4f3d9a42304c7818f1f24e6582c7b68e1313fe14a465d86df1a9635246768ce71e7a3c7c9398d1d1a32345cb43960b1e0632ec36f8ced19ce3de46098f1f1c26219477f8a83136a413ca7b8d669dff339c7818cbb19da4e349a394bf24e6388c5518d191a2e43c477f86a7198e3d8c9545687ad0e39741e981cf0172413c6b385c30e02520c0e688a905aa3bac7528f82ad0f304c709886521493cf68228701039e323c6778f3d271a49c49a38aa31c463ac47b189af2a663cd473b800d29ce42cc73e84871d013de66889270a71b3c0c65d8ced19ce191c3b1938ca4e740b4a21960b1afe49cc7928f0b1f1245ec36494fd1e3e3de4b438d21205a3de472e944324e63c2c8bd94fd1e06582c9f68f4f1e76304c6bf8f251f121b2478f8e1310ca32ec36f8ced19ce3b448528f391afa418c444904524e253dc4da8d66ad0f413c72e8c131c2621947818cbb0dbe33b46739095214a3b3c79c8d7d111249c45dd958192ae359a7bcd02d1a423c0c9f68f4f1e7649cc785917b288653f46098d7f1e4a3e243648e1310ca32ec6768ce71ef240b46bf92731e4a3e243648f1f1e32123c785917b288653f46098e1318764e74ac08e53162245a46d38f34ab0340b46908d4b1a92582c7b6958127ce35fc9398f251f121b2478f8f19091e30ecb438f0b288645eca7e939d100e304caf98e131a36345c7fd838701da3a4cab68f0d1f1a41127bcd04f1ef23b448b48f391b4635f27c6d33f1e693d3e8168f4f2b0249cc785917b1e0635fc7928f890d92510ca7e960b0dbe3e348168d211e9e582c6a58d491e063db4ac093e71afe49cc7928f890d923c7c78c848f2c563c2c8bd944329fa304cb4386df2be63e3c9e18e1311520b547498f452c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cf43648f891e0e45ec7318eeb0a3220ec752870123e6170c70e944329fa392c70982911e0632ec6bf8efb207a347468b8ced19ce3d347b791bb24ea00948418f5b02b639946b396391e0632ec9398e1d1e7a1b247c48f0722f63f64353944329fa582c36f8d191a2e588453692711e6a2d04a075639a68e58e46d091ef1b9a433a8f9cd211e0632ec9398e1d1e7a1b247c48f0722f63f6435385c3288653f4609960b27da384c36f903d1a32345c6768ce71ca6336c9a391f319ce3c0c65d8f3d0d923e247838ced288645eca7e8cf11826384c7298cdb268e49cc70e8fd9135e170c6fc82bf15263b4c41d8ea7235a3ecc74f8d2d1c5947ceb1091f319ce3c0c65d8f3d0d923e247838ced288645eca7e8c131c26394c66d934724e638747ec86a72c161b7c68c8d172c4249c46888abd19dd47ce93891f31a22398c93a8cef08321fe45a08ea11e76359cae1c2d12b8557ce6a18c3b8e9e4a2279ecd21260a510c79e8c3b183653f47818f1f24e6582c7b68e130dbe352c6a48ced19ce4cfc79a95f327ce42f469093051a963524781960b1eda57cc9f38f1f1c2630eca218f3d267e3cd4a7e8f1905221b7c6768ce72022120453686e724e24f8c79195ed1b425452808cd21260a49cca218f3d0b86352c6a48f6d2be64f9c78f8e131876306ca7e917b1e0e3c643dc8ced19ce40446908d4b1a923c0cb058f6d2be64f9c78f8e1318764cfc79a8f19091e49cc9f686df1a36345c729842b1e1a3be452580251c7e4a349668c612aca3cea808d1691b5236c46dc8da11b464f8c7628e2324fa40449398f0319763f62808c9af21e639143e58b8d1b163c8c4689010a17b413c30e940927824f8c6e08da91b72388c55190bd29d63be471f958d2c9d42f66908f031eda1b7c13890bd24e140464989010a76f38fc9db55f3a60a3c0c78f8e131876510c79e933f1e6a306ca7e92732c1632ec68d8d1719da339c71295f31ada4c147128c1b1c26346c68b8ced19ce50249e093e31b522a8c0ba958d21ed35b682786931ada28dc34985c31c4a346c68b8df32cc2576c663931d149535b69f18da122d2394c7868fd914954c767b192a6ab1b292c2b88f631e1e43cc6639538987739dc6908f030dbe582c9398f3d208a30ec8278d4b1a923db49f6958d1e764c749f395c71a42510cb058f031712352c6a48f6d263a4f9c36f8d6d24e253f48bd8f070fb64e9c9ef8b891c2627fc8b48c5d1752427aae3ce5310563be46a195b8a7bf4c147098b8319da339c6dc8da3256a3b1451e927ca63b34845c48f6d1c26106c6a58d49263a4c9cab28c5d191a39f47408e9b06ea11348149168ab1b34849828f031876413ca218f3d24e61c04a7e917b1e0e582c7b68e1317060a446a58d4919da339c997958d1a423c0c8228d3f2c1649cc9978c3b28863cf4a7e917b1e0e3db465d86df1a96352468e8d1710763bac752837727be348477583771e06411469f960b24e64cbc61d904f1e3e3db46a58d492b8e3cf469093051cea510ca7e917b1e0e3db47098b8319da339c9a755c7a7ce1dacae38e5d273258faae3ce130206571c39a94831acd571e77583771a7e384c0819081079e520c6b353dfa4e225f47b790810a3639dc5ce89a723764f7c9f3558d9da654e49a68dc51c3a4f8c9f393a71b42131c82a958d219d520e3618465217d51260679448a69f39dca0c934f274d56e67128e372b7130ee69092730e023c0c8228f1f1e32123cb0593ed0b8630ec69094431e7a49cc3808f03208a53f48bd8f071e3e582c7b68e1313fe1b7c6a58d491a3a3464a418d211ce249cca218f3d0b863c0c82294fd1e3e582c7b686df1a963524ae3930524e6510c2e194fd22f63c1c7818cbb1a9635246768ce71cd6547caf693a727c638747318fd91dd626bc1be8519215628dc3d2966720f62a4c61955c7a4e22a0c73b95c727ce1f1c7de93051c26106c68c8d1719da339cb0f90f127c6120481a8f34a907520c69092731eda384c5c18d4b1a92371470e93fd274d520eadb883b08323bac75085192906359c42995791a423a949398f032c163db47098cbb0dbe352c6a48d1d1a2e2a0c7b78e530e9e3be48dd9345227e3deaabcd27128361dfc99390b30f8e318464593e71df238dc3a795b898773cec9978edb10763a9461d4f3d9a424c1478192732c163db465d86df1a9635246768ce71e7a3c1cabc92712682506c3fc9017297e39b43e38b8927ce413c8a28d211e06582c36f92711a92352c7b6941b202e384c4ff8c7d2cb5451682291451c2627fc62e8c7d216545168a28aa51112244c93e8d7b1da62a8c7ec87a523e63bac4d7907b1526146461951459c26219485253419a424c14b058f030dbe55e49388f3d1e0e3c7c78c92731eda4fb4709841b063633b46738f3b265e39dca5f93410b8a2a944448913274e49f4a0c8d7b1da62a8c6098f63135e45147958f351f6637cc8278e791dba1dac5c68d8b2782366479151459a42582c78186df2af249c49a08c1324e64fb479d8f3d1e0e39dca5f93cd17e217149d38ff314ca036c9978f1f1e32123c7098865208a247c69f8c3b2102413c1e79144a6833484781960b27da3cec9398f3d1e0e1b7cabc92711cee52fc9e680db1e3e3c642478f6d26824e9ca0c92e51e06582c36f957924e2384c4328c17157a4292972d04525ca) (q (ReplayFast.packedGroup 6 0x367e60e8d9f2211535e71194d6a5b336bc96c4c2398464bc2974cc2325d1337666e92e299a3334494f4d1399a2344a612cc691849366e6348d9a9ad735ac36f4f2d9e5a1b7a93cd279208d52de5a094b6a80b3e24a024f5b9c963d6aaaace2b2aa955ae227956aa65b334c99650278d5a409a77ecb891df9518e1ca94629f0b16a47c251119be244429c7ccd7271d46f667391bc998b334c66252519b424942aa6ce192a9954062af9500aa87339caa1554584925512a38c77f28e14f1e06793c6a5ff119497f4e9b8f8e3a6a677c6d719dd53966d294e4aafb0ebcabe54f1982e53c2a25cc172895531e30394c6a843112ca1053ed9bae3b9a99ccc8d2671336e6098cdaa69732dc9a54d17982a039468ec88922e9537ea6f90f2a7d34fa474453599be212e49ac4d799f4e35e436f4d7f9afe54347c48f249aff309c7c48f251f855136646944ca4e7123c837560b9972582a9e6cdd503ba35da6f7cdef236d4dce869907aa60b46fc78e8ce126094ee670b93b8a93f3f5ca4f4f4d869e432277ec9390d8642fa9d7ccd5275d45ee0e48cd50efa55eaa21cdd52569422653986c32111384e0e790b09c9338647244ced9ac24802724d0591b22264c87a8e011c924192785d2b50182401a9f5cfb11246224c9f5535f8c0e4b2a724ce4925954c4e67393129a434d7c6904f2199ce30c419c8f20a4fb339c3d58f21267a49c277bcce71ded3cee79d8d20a64b4c94690515399ce454a679cce719e54c16982927ca05b40b47854d4d99ce35328b1cce722c5459e6739166a2cb339c8b2520399ce480a820cce7237945566739154a36b339c8da4fa799ce3e9a78ecf1d20813db67b68d209e7b339c2ee53c198364f0265dcdd1257151ee6908f7128f63eb2781cd211eda506479d945f1ad152f66ec94bca9df53bc7b88193297a35a2673ccb919ce3c0c65d8f3d0d923e247838ced1c26510c8bd94fd1dfa3d347ee9373279a33bc9a38c1324e621946bf8efb1a3a345c8528e5d27da36e46e491691dae394c5f581d31ede0bcc7759538a7db510c79e86c91f123c1c8bd94fd1dfa3d347ee8ced19ce3c0c65d9373182650b47094cef9826374ca1653cda8863cf43648f891e0e45eca7e8efd1e9a3f746768ce71e0632ec9b98c131c264f346908d7f1df63cf43648e1317063bf47a68fdd28863e24783917b29fa33b46738f0319764dcca918ed719de49cc38093ed10ca40f43e595031a423c0c7b68d4919da3cf43648f891e0e339ca21917b29fa32ec77e8f4d1fba4dcc6a58e131706404c93987012a723d8c4d784191d4235fc77d95231dae1f2c5518cef1cba40f4ae18cf10f4a41eaa81cf3b1d66073c05c905724ea540c6b353cda68e374ca164f4d9a423d3472e8f3d0d923e24783917b288653f4781960b27da1b7c9e68d1124e22e749938f3aa79b3d3479e86c91f123c1c8bd944329fa39746774f4d9a423d346738f0319763cf43648f891e0e33b49e693472502510c8bd94fd1826384c66d8e53271a49cc70e93ed10ca40f468e8d191a2e52b4677910b1ede4cbc7208ad30e020bcc3cc8f3b1dd63a8475992a91e2a330c8998d66a503510c79e86c91f123c1c8bd94fd271a304c7098cdb1b4236ac4328f03197640f46768ce71856442c79c89451afa318c94091752306415c63c8ca926ca3acc20795baa79b3d349398f3d0d923e24783917b288653f4b058f030dbe40f49e68d211e7a1b247c48f0722f6510ca7e8f032c164fb436f8e9f1a423d349398e1d1e7a1b247c48f0722f6510ca7e93ed207a347468c932f1e760f4c05c8f151ace1c04168953908323d8c750800b1d6e247c6c74e9f9d3e34449388b9d264e3cea74fcf3d0d923e24783917b288633bca7e53cd8e0254e420c8ea71d424f34ae18cf119de34445ce927099e333c40a6835720ad33c66b38f1505ae49d29e6cd2128863cf43648f891e0e45eca7e8f4d27da384c432903d1e764f346908f032c164fb479d94431e7a1b247c48f0722f653f49398e1d19e2304c6fc8f6d1c2627fc36f8d4b1a92339c6888e9f24e2318473b87db26864f9a9e6ccef1d66073c82b53279a423db46a58d490fb64f9c73b87c7264d4cbe7a692731c3a510c79e86c91f123c1c8bd94fd2c163c0c36f903d265e4f3469f8a65173a49c44dc8b411eb23c527a6d2731c3a3cf43648f891e0e45eca2194fd1e06582c65d86df1a32345c7ec86a71e9a58e48f9962124e2344455e8ceea3e758e47a691f31e0632ec9398e1d1e7a1b247c48f0722f63f64005944329fa304cb058e1305221b7c6bf8efb19da339c9a38ff31b42336c9c6842b1df200947698eeb0a323fec73290cf1b9a3b62b1cd4431e7a1b247c48f0722f653f47818cbb19da339c72e96391a4239747a68f03197649cc70e8f3d0d923e24783917b1fb21a9ca2194fd2c163db49f68e1313fe1b7c6a58d491a32345c8919623031a49c479d8c8f2836405c63e90b2a24739747818cbb24e638746788f3d0d923e24783917b1fb226bca2194fd182637e4b0586df1a92339c7318cef1dd63a9c6888519084a3a7c9388bbb224558e69a3938d19dd3d367818cbb24e638746788f3d0d923e24783917b1fb226bca2194fd182637e4b0586df1a9233b46738e631dd63a9c28c84251e9a3974677938d1a224d1c9388a831776448c74f4f4da4e6) (ReplayFast.packedGroup 6 0x2514562927125760e44b118c5f1cfa322c77c92fd1c763f6c4039468a59b53f43698cd52aee2fdc75292cd1b4630647b685e90722168cb118d9d239e39f47298e671a8a2102966d2bd282637547638fdb0f4a5402876cf3b18ee3f6c9df8c6f25f94b2625e82af273e53f493885bb259131de7b6892311263eb2a34c5931fed51fe60c947ea5ab32e461c8f71295a123c78c8f1f0d923e247b68f7725e23c9474392831e6e3afc7448c191ed6452493a92d5031a16a479d94fd1e8612f4a3f94f2a5ab582c7368e5718723dc47968f6d0bd24b54b058da3183239b46028f711e5a374c59194691df231dc8e685a3117221b4a9195a6a5ab3b1c0d785bb277e31bc6a1874f26ee3f6ca9287c71e764b544d792fd055e5314938547f90b6483ca3f52fd9baa368c60c92bd0722168c4ba926d1b3a473c92f92c7106e27ec76654699cae31bc3a7946918760e1c73b94131ff625d473292fca8d33db42f48fdb2a4a504c1c8897524da36749299469258d5636b058f7100763cec0c68d3f1e5a3db42f48c6d04ae3be47ed874f26ed4bc66b88ee4a5ab063469f8f711eda3b8484093bf060e4b549784f0b997232d46598f71295a123c78c8f1f0d923db47bb8fa12696454c8aa92751df63b84b228f0b2b1a32e47858cb3196a3dc48a98f6326963beca56848f1e323c7c3648f891e0e3ddc380900127723b6ca9c946f1dae170c9a38c131fc243b2ac6cd7f2b1a00ec79d8d3f0cee3c540c69081277e0c1c96a956c9e1732e46598cb51ee2454c7b194ad091e3c647bb8fa11e3e1b247c48f0718123db460393250bd239b4785897524a656346bf870127c6506ca9c8fdb1e2a4d1c6ea84c71b424d8c7f18b231e793c2e65c8d71295a123c78c8f711eee39dc78f86c91e1632e47b894ad091e3c6478f86c926963bec7bb8cb3196a454c73b93a91dae0f5c7b18f891e0e385ca9c8ead268e51bc36b94129e1735fc6e88f0aab1b35c46e892b8a71b112c646809d1752427aad4c7b32b5153ae4018f3aac9f3dc47b685e92c9e53ac7ed938d1e76121c645958cac9f582c7b88f2d1eda17a477c86992c9e52b42478f191ee23db49c68807259a3ceab27cfdb15925712ac6c5f3213d53ae0508ac91bc6440aae2c0a12b8955966eb92b8ab3f375cacf92b8a59b3c542f294dc9a373dc401d8e9f1e7554567b8803b03763ceaaf6cf6d0eda1b947d64c3b9a8638dc61d53e39ee22f2c9df5011a3b6373c99280330a1243646d98de120763e8a716cc8b1bc6427c71690d8a17b344c7b74e2da4be02728f7d23d246a099442087331a25503e6a18e3f250d405e65c82211e262fdc2d48f711eda3ddc69f9599277e3eb471d956ca8373dc4a49c025277d4b061f293be982b368c25e8c151eda472caa5955f239e51fc65293cf258151fe5d987ed1bba4c9495e92bb292651fa86bc3911ffe557c2d14c3f9bba310461f91d11b7e435c62c5623872249ac7b68f43191a2ea484f512386724f6ab10d2e923a950767b693cf0bd23eb41839081271a3f6c6ea92bd283a497c4ba541d9eda17a47d68e7d060e4204736938d1fb61daca0e51f3a8f23db2b1ccba920ed3d6669f8a651ee242043fe93bf1bf645726dec8931b793a7e7388f6d014651eaaddcf711eee22244898f36a6cb16ecaa3532f928a495c8c153e19b460abc9f055ff9972157c1568c391c4640747568ffd1d4e3c5400895fea95b3dc499293129a331b4c7af5337a66e582a77bce8318da3bdaa37d4fd196e4fa2757cf3b1ad63a0c7d34f099e124fa289ac823039a334489a53bfa77e582a622cc9f1f5a3db29eacc09180e326419c82af22dd46865b191789ae339dcb0581930bd23dc47b68d71202a25d49e68fdb028a327c7d68f2d25764684b058d71028a40544ba92bb03263dc47b68c9f1f5a17a49e68fdb1e5a0ce415c9270a3434a0415782b924e155866f89561262135c60c98f711eda3dd46b891a103264c945408fa327aa32a46528f6d202a25d40c58ddd188a582c80a897503263dc46b88f6d1eea3cb451e8eaf068a49c2622d2811882311495d946f1b6e435a8d0c9231e754f560c98f71264a2a047d18f6d202a25d493293d5250228f462c91a1032635c47b689231ee9468679d8f43191a46729ead60b1ae2064c7b8932515023e8c7b68f751e5a405493293d52c16064c7b88f2d055e468493853d5868a49c49e793d51b7636e48ce8c5d22f94e36b058f711e5a17dc6368ef8aaa7554c94151a183263db47ba83451ae131666dd8ca1256935c60c9932515023e8c7b6901512ea17a490f818b1bba54947ed93a91baa37846b892e9256a312c9408c3d1882475462c91a0a503064c9928c07150230248f453279d8e3c949414d11831a3e62678cdab1b4247529dfcf2d277d570e6a38f751ed9352e7f894fc9a9302649f05503992e511c7b89312a7af325c64c93d6a07b39945168ffb06523cd2823c3671bb24ae2b24c6d32c9153e6525832529f14a7e6338c6521914b8e6b4930d2625369646d8da51f2d4bc64e4874f251944260dd9040a63736ec77355c198265702614cda318513cfe2af8f3ea4ff221493f50039ca239c48015233992e48ca82dc2cd20b54b2644292c8a4af26e44f49256a6db325c9b65031855a40c26c4ce711b11381e4428e0699f3305c67c55279826549aa7dd31b29f5))) (q (q (ReplayFast.packedGroup 6 0x40449008de508d23b5c7788efb1ed64a0c9cf8f151d8e55046144cedab863dd473e8de12c424ea495e939f1df63b5c2348ced220d565e769960b1baa37747b88f2d1eda17a46368ef907ca3cecacb8c6d1baa37740a293cd20060e442d189752c423174935926d24be37046f291cd2c724dd474d5597ab8639f46f0944d191a5884a0e81552569452e6ee815503b6507484f56219b5630246039325030a168c4ba91e924be368c8089620a8ff582c9788f0b19761c046fc8ddd09b232d47b88f2d1eda38949f18ed308323d8c7a58fb51e0a36f479d8f4328fe452cacb8e2b2b8638d40a28487229a3be4adc915d19fe17b4a158081057249c48af8d471c4a3b4c7b189af083247e441d8ea50e02136455185bb20f647fc9008055255a1c7c4ea8d530d0d457e94e915f25d611a488392011ce639a48f69093030a4f5495d515d99723dc47858cbb1b7a3cec6ee870125e24f8c7128ed308323a9c7b68f432296565cae18487028a38ac782947f1ec626bc7da8df909b252b42478f190dc2457467b83cd2b8e49d46878f6b055a3bc461f91ff00661c849108e55232150ae65c94ad091e3c6493a9387206253fa8a6cf711e1632ec6de8f3b1bba1c0497893e31c4a3b4c20c8ea71eda3d0c8a595972b86121c0a28e2b1e0a51fc6fc8c39295a123c78c8c8b2006427c6dd8b25283a4b9c62a882b22ba571c93b55979e0a136461c8f6d0bd23eb473e8065191a1b8462a941d1752427aa0ecdab1812301c9928767164a47a460c9018a2973db48a58cb90ffa39bc7858cbb25e238949f18ed308323c147b88dbd1e7651fc7b68f431d4e00447b189af1f6a37e426c94ad091e3c6471595c322ba0514ae392751a1e3dac1568c3f072249acb1c8e5d224d452e6ac8fac987f3afc77d8c3927524aec7788c5f273d571e65c8c1f1ee23db47858dbd1e763d0ca56848f1e323354ae38f152911571eb058f711eda3d0c65d8c3918123cb460393252b8e30fc1e995df22de368c8b64c3f99723dc465d8f77295a123c78c8f1f0d923e2478394fd26ae368c7b68f4327c638947698f63135e30fc65c960b18123dc47bb94ad091e3c6478f86c91f123c1c9428f2d055e2c8c9389397229646fa61fd2bb1b3a0e428a5c5bb229551fe65c8f6d1e861c046ee84d9187236ac60494ad091e3c6460393250bd231846808d0928fe1b84737909f0ece2c9436c91e92442306480c8155257612f461f903129fe39f46a29274a8ff32e468494ad091e3c647b680651f5a40c46a2927529134e1ca7f52f1997252b42478f191ee23db42f492f11df63afc7b58f1517123cec2328dbd1fb54bc6b058e6d1e1630e4a56848f1e323dc47968f6d1eee4a0c79b92f124ea3c545c48f3b2912368c60c8e891eda4f3c157947f2a823b1ca0e959729f95226a3c9270a5e332e4b058f0b18723dc47bb8f371b4630649418e6d19761364a56848f1e5a3db49788b891e76522465c8f6b1e1630e47b88f771e6e4a0c65d9387097a4534a1595231ba63bc49c28ec6a91353fc80082ad1ec63bac75389af06ee004476f8eab1fde3e2c9669271279e0abc2b395411d8e16ec711929129120decaf352f199723dc47bb92831d1252b42478f1924ee4bc426c9001055a3354753801122494bc6a7e8e77270d36f66de8f6caa832ca4aa09328a59b23b47af4cbb997232ec96692f118723dc47bb95db1e6e368c60c92832cc239b4a56848f1e32452493a8f15171219dc79d8e871a7e4bf465c960b18321364a56848f1e323c7c3648f711e5a12f4a1590d71ba6372460a8ec71dae2ecc2dd83cd214a53dc72e89b91f1649c40b395af27314bf6a7e941d1d8e4e7c6e992fd072225d46ce9253146a4d8a978cf6b25e23f42966ccb91ee252b42478f191e3e1b247c48f77259a3a2494192d51e494b3665c8cbb259a30e47b894ad091e3c6478f86c91f123ddc9d08f6b22923c5496a8f251d0e4a0c79b8c192aba37146e98dc91d8e3b5c9c194fd097a435c60a8bb322162b1473b92baaabb30e47b88f771e6e368c941955d285653f466a95012c163dc47968f6d263a32e46d18c1909b252b42478f191e3e1b247b685e919aa2214892882f00223ed46c88c5f1cee3b5c22c93a9290206144ba8fdb24be404298ed4fd097a435c95e93cf2a4a0e04938555d9d8e4e7c97e897524a64d8caae8dfca74335c47e88dd125715076b0587b319aa34fc26c8f711e5a3db44428e07224e0884a3c8f1324e24204157941d0ffa4e82aedccb9295a123c78c8f1f0d923e2477d8f251d7e19dc78a8f6aacc332e47b894ad091e3c6478f86c91f123ddc7448f7f25063c5433b8f24a7070f5c1e685bb19aa22149c193ae9adb3354a8052fd9cee4af2a15cc19097a435c60a92b3176650aaa40d60b295a123c7b88f2d070205d4938906f055e0deca404c5f879a3b74700954ca5ab35c496a5383a4fe20bc7009382a59b32e46b894ad091e3c6493a8f6b1fa24b566e892b899774b5465d50ed8b765312964d60b18724b2265dccb92c1635c461c8f71295a123c78c8f1f0d923e247968f7719763c9474392831e6e3afc7448f6b229249d49648e7718323a2472b8f711eda17a487694ad091e3dc472e818d0b523ceca7e9639293a53ca876d0ed1d123db42f492cd2c1651fc60c8e571bba36ac7b88f2d1eda17a4852910b0ff2) (ReplayFast.packedGroup 6 0x2a8c7118e47295a123c1e98ba9231e552c8378df31cf1463e5c48f6d078e2c943ec918f214242fca6e850903e2103c8894e6f9e7636f41f28e6f229252b42478f19180e39743d9818d079e53f478a8f8b182653dc4ab87ed23c647947d590889cdf42049cc8fdb1cde0c1c73b94791f1611942848f7524e2498c1a9890b2351479e74386771f725094b3e8a810316499490f8e531056103c8ee91e7150a122477c8d9b20de38fc6f9955f29fa335493f95011c4e399413881bd1fb649c48288509202206848a0878f217d397e7b88f771ece4efc6e68c391ee23ddc77d8f371cbe582c7618d2b1a8637ec6e68c391ee23ddc77d8f371b463cb47b685e92322582c66a8da318321364a56848f1ee23cb4b3e840f20de44e493883951816190c8f551919d0e2f2c8c88fdb1e76131c5d4914d24e202642f293f9219e577c5654ec3ac1630e47b88f771df63cdc6d18c1909b252b42478f2d1d86582c6e68c391ee23ddc79b84d9295a123c7968f6d23223cec5c48ba92afe53f466a9001055a3a9c0088c0b20fe49c472e87f529ba2ca47c5809d24b23bf2761ce87255659f4a7e8e53081e41bca078e99181644e49384e5fa9fa4aacabf8e8723223ceaaafd60b1be6306460494ad091e3dc47968c07264a53dcaaf8f8b2aea49c472f816704e2190c76190f899ef3dc49df509399aa541a8afc2ad05d23aac747900099db36f47ed514d99aa13641ca8c0b105e2fdc110903123ea3a847528e0514be342c68985ed0ffa059c9008cc9226147ae5fb8ea5108144e604c95d0aaff368c60c8f711eee0f4cb1b957f2c7a42928c8cda31ee23db47bb85e91b7a3af47ed94fd098e58dcaca90cea29f30e47b88f771df63cdc7b6914f1ece464489c941b1d0e40dc540901524ca02745429596a27344e48f58cb9229e46443a78d4318723dc47bb8efb1e6e368c60c94ad091e3db42f491391d0e1c042e196112b723b6ca5b8fdb10763baca7e8d87281e58dc73e906f289a0bfc8e78b24a3d73a1c79d87010b863b6c41d8eeb1b0e0ddc8ae8faca2731d3c6a18c6f1cae368c60c8f6d206e4aac0c5967d29fa470496386d30b523354a5b8e61105e2fdc00891f51d423a946c38c3b1e8a48ac52f8fad2106344c1f882d11ff6056c8419131035e296c4af9138a3233dc49df51198b863b6aa5bc6d32aed53ae7b88f772c6e442a8a7cf71229e39b4a0d8e87284a2a0480a9265013a2a14acb93bea29f582c0d794ad091e3dc47968c07264a453c6658701277e3a1cac694251502405493291e3013a2a147d594eb031a16a42f08a831e7653f47c594b724e153ae3a78d43035e3dc47b685e921064ddc1c380ed1fb6361c78990111f5a39f48ae94eaa29f3dc49df85bb035e1364a56848f229e00cc3a78d430b7606bc26c94ad091e3db42f48d8718764a247d68e7d1fb6371c7058e111c7e373c284906f223206bca56848f1ee247fca9f8e55129a3e2c8288a730bde46440d7849d23d656349c08e86a3233b3486188032b1a3cecb298e86a2332ad473c514f9076453c72a815b129a3e2c8288a7303e2446401981af206e56348c85119a2323a1aacbce6d1ee23db499285e9100e27247ed8f3b202251343848fa2a323487c8c85489a4ea4084a44562196224a22b11cf0b19764bc4a0d87010b863b6c775837710763dc4b1196211b0e4efab10ce7718723dc47b685e91f5a39f48ae8f3b191a452cb108c3b277d58867b685e91fb65884a21562399723c2c65d92f118723dc47bb94ad091e3c647968f6d0bd249d47b58f7f1d7e3bec79b92c92c4632eca0d87010b863b6c7b189af08323ed47b88f6d1eee17a46e28dd31baa37247b38fdb1de216ec3d283cd29bd588eb118f711eda565ca928f4311263ceaacbccb91ee23cb47bb94ad091e3c6493a8f7f18723dac75f8efb1e6e4b24ae1906712ea497c1c8926b1b46168c0c28fef28361c042e18edb1d4e004441d8ddd1b563db42f4938729fe30a47ed88931e7658e472e8f5eac4739f473b92bd2c463cec6de9620a85732e4a56848f1e323c7c3648f711eee374c6e49553aaa63b1a6c3cd450e9e361a8aec18d1a7e0c1c8404c29ac163dc4ae194ad091e3cb46148dc71bca378c8378ef9162251fe6a09288a5e33c2c61c8cbb25e251fc8ae8f6d28563c2c61c8cbb25e217a47b6947f1fb654948ae95971ec626bc9e6897524be0dd46b78e65229a2a8c2dd907aa29b4bc42f48f6d28fe3f6c9e681852a4a25d492f8c071e1630e4604932523d240449298cbb22ba45341e68ceca29b32e4a56848f1e323c7c3648f711eee4532a15cf7500ca33b28aeccb90bd23dc47b68fdb2a4a3024a56848f1e323c7c3648f77180e4c9470b8e2326ea06144ba91e924a6497c808914d9dae3bc477d8f6b25063c546fe8ec6a6eb32e42f48f6d1fb63754a9294ad091e3c6478f86c927524af476b8efb273d58862f48f6d1fb639f46f08dd52a4a3774b104c29a3aa43645af92e899db30e465d85e91eda3f6ca9295971ec60ffc4d784190e0213646768aa30b7641ec9c091ff240237cc4a3814721a533b62f48f6d1fb6549465c8fb51baa32ec3808ddd09b230e4a56848f1e323c7c3648f6d0bd233b465c8dd509b230e460494ad091e3c6478f86c91ee23ddc6039325028a4f341ba8699030a168c4ba91e923da497c6d18e6921b2)) (q (ReplayFast.packedGroup 6 0x2ca42078f9b081e3db42f4926b1b3a31747ce8cb91ee23ddcae1964b1e762e242f28d889f3b39f46f48cb918ba3dc47bb932512ce3ebc2968b092c963b54a548f3a9f371c2c5808747219e40146dd89ef184a3e6ab34d06f2cd249ac7ce8081277d3e76b058df519c23dc47bb893322223d9c75f8efb1f860494ae88fd1055a1c045948cd7264a3e747b685e91b8a376c7568fdb107638e48d88e93299a43e27cecfe309da3e74b05893319ae3dc4796932510763a9c7be80111df23aac83f8f3b1cba2e2497a4f9da0024aa47368e0b1c2e34547788eab20fe24c430c8f3b1cba4bd47ce56699eda52b42f4870b219e412c8028dc51bb63bc44f78ead1fb641447b193e306b238e45569668a3e749c44878395222244dc7b38bf725c2561c704906f23e640c44908f3b1d0e375ca6894c2a5eb322c97a54cda2022ab47a45669907243f2978d60b19723dc4a56848f1e3249d466b91491e5a3db47bb85e925e2350c3a7966912661b4c2d4907f105e2fdc008822123ea3a947be8ce51e8a3c4c52f906f1cce243c25c8d1324e23eb473e815b2b3237a48418f3b1cda201c5d493f9191a533484f5669ac1652b42478f1924ea4bc43a78d4319ae33847b88f2d1eee59a47b38df12c463dc47bb8ce11d7e3bec7e1953b29fa304c6a58f711eee54eca7e8ebf1df656ec67094ad091e3c6493a96691ece06bc978874f1a863f0c66b91491c523db460385e90fda216c7ff91e3241a0d3c7d58d2126ee3f6c83a8fd10e02506c71195391eb620ec7538ba114da339465d905120de399c8655623a4e2243c8f792d0a5e33dc49df4cbb9ee239743fc8f591e7559a665c8f711eee54eca7e8c131d7e3bec7e194ad091e4c947238fe12cd159ce65c85c31ee23ddc4999672a29f52b42478f711eee36846d38f6720de2c7c8884c539826216c5d995b3241a47346da8c529e1732e47b88f77295a123c78c8f1f1e1630e48a7960b19723c2c26c8f71295a123c78c8f2d1eda17a465d870125e2506c2e18edb107610647b18eeb135e588ca158cb928361c042e18edb1d4e00447758377083247f48fd8f051f6a20ec26c8f711eee0f342348e172a32441c8ff953f2a2e380c4a693bf259232e47b893bf079a1364a56848f1e323db42f48e711e861f1c7ed814f18763eb495792751a821b849c3928919fe53fc5199648a5933cec69d9289146656646de92cea85750ac2dd8e2323fe3ea49df9271279e4b2465c94ad091e3c643a7813b29114b269648cb906ee3dc47b68f771a764a1c7088e3b21e63eb44939598a5933cec3e38fdb18761e94a44542bac16588c7858cbb25e2506c38085c31db63d8c41c86a7083220ec6fc8c39181232d47b88f2d1eda301c99285e925d650ac9648cb91e1632ec978941b0e02170c76d8ea700223bac1bb84191e0a1364a56848f1e323db494d8cb9285632d465d941b0e02170c76d841925d63d2c41d8df9187252b42478f191ee23db47bb85e9188a38ac69e93bf1c764a246c38b1124ea3fbc94e906f1ed646e47b38e251fb654949ba8de5068625d492f8ecca5373dd40328e7722ba0c1c93a86e1270e33fca7f85252c914b2679d8f430f8e3f6c71292c9188a05142438d771c5638d40c28391241e46e48f4926b1b524a6c60c869321fa0ae46a88e7324e247b49ea946d0cfa42cc63996211df14b26a56848f1e323dc4964927518764efa964ccb92c1617a47b88f6d2b8639f47ba8f4318723ddc7968f6b1efe4e1c75f8f6729fe3bec6d08f3725923064a368e6701ca49c42c980ff0b0643c28a7cffd2c8a3f74a1b914924ea3bec79b8c631832368c8a78ef1079a11a48f394fd180a57cc61c8f711eee3bec79b8cf72b2a368c60c94ad091e3ee496f818b239a552c729906f1c7e557aacad3851d0d57ce78a95f31d0e56349df4c05ac16453c7b88ef123ce53f423483cd18723ddc77d8f371b463064a56848f1e3249d48a48c051e5a3db42f48f672c6e4aac74395f31e2a5654ad3960b180a3dc46378ced2c16385c6d18c19295a123c7b88f2d1eda17a441d84191f6a546470194cb1ca602048e6926120de2ecc8be82ff1d660dec73e8f3b155649c2a65d60b1a8631bc60294cb25123acc7374ceda77234ac1f294cb1d663ceaad3cef9105647345d9886d1d66569c79d8ddb19d956360d78dab295a123c7b685e918de350c3a786072b1a4b2c540818b202a4ba48e091cd00c64b1ca7993771fb637946ec91d4a6f72a8c9bd4e6f87ca3ceaaf9ce1707ae3dc4a0d95b7107610647da9519277e380caf951e788d20f5ca56848f1e3249d48a48f711eee33549c18f6723ce335461c8f711eee3bec79b8e6f2c1630e47b88f771df63cdc6d18c1909b252b42478f2d1c12382c6e28e171d0e19dc30390072272062c93891cd2a96302c729906f0c863452737ce6f2c1611a460c8f71295a123c7968dd70cee181c8039139031649c4aa5906f0c86339caeb4e6fa0623a1a8f3cf150da616a4a5b882f17ee47d4a9f8ea5277e344c6a1874f14bd397ea6e921300b54e0e70c9382a29f582c61c8f711eee3bec79b8da3183252b42478f1924ea45247968f6d0bd2453c78a8e5f23ce582c2dd94ad091e3c6478a9275229213647b88f2d1eda17a43808aa32a72106477591ff06ee395484994fd19ee350c0198e6f00661c04a9c8f63135e) (ReplayFast.packedGroup 6 0x34fc84d8cb92c1634fc0c68d7119ae38a47b894ad091e3c6478f86c91f123cb47b685e909722c7c7d68e7d20de369c9b68e53043a3be477289c91e4a3d649458e0b2ca5426e84d94ad091e3c6493a8d3f19ae45247b88f2d1eda32747d683072c76582c69f818d1b4e4db4729821d10823be446789c9252558ee8378df5065247bca7c8e3f277d426e73e909b20de58ec65c8f6d279e52b42478f191e3e1b242f482f31dd65014ac58a2d1bca3b32ac5cdbd1fb558ee420874f277d51c679d94711f1658ec646958b1752427c01d87c71e4a3f6c9a6883b18764efab1dccb91eda4f3c19c93db2442061451e8d7119ae52b42478f191e3e1b247c493250bd239f47d184b90eae121c8d5963b1cda506c7928dd11912401ab1dcd450bc23dc4b1d93bea29749c48a5960b1ee23cb493896731f96582c7b88f2d24e259cca0f8f3b283639b44878cb90bd23dc47b68fdb1baa54946b88ce1295a123c78c8f1f0d923e247bb9325277e350c5d490751e4a3f0c51e92b52cae06144ba8c8d24be39f47d1909b06ea41bc6f290d8a2973c547b88f6d229651e479d514b9eda17a45c4914b17523db47a18b89264a17a40c2839124d6427cb1c8c5d191a39f47d192f312ea497c1c88f6d1e862e248a78375089a40a46ce52f385723f6a8a5d14b1baa3f6c15c83451f59452e7b68f430bd24ad46bb8a3d2b864bcc8a55185910a53f27e5c807277d507e7b889c9277d59ce7b88f6d2ce62a0c4878cd719c230dc7b88f6d1eee17a47a1941f1f964a0c7e18e89147a2ea4b2b8fdb0b2646141c88fff21de3b1c61594fd1f0a4efab39d4791e7543be2c981af1c4e43ba8c2ca3d20aa4ad47638dc5035e43ba7e5ca83283e3f2c65c8efb1ee23db47a18ddd1b563024a56848f1e323c7c3648f891e0e3ddc603932502aa116451e8ed723d24bdc8a583d7230a00ec6098f252ce653f27e5cba919723db47a194ad091e3c6478f86c91f1217a4b2b8fdb1f964d3463b883a9f973c946e8803b1f95507eb058f711e5a3db42f48c61191a322c73e963b1df131de7b88c3b277d595e7b68f431baa1f1c7e5d2b51f96427aac5ccb91ae252b42478f191e3e1b247c48e6d2836427c79282e31ba2401ab1dc74f1c7658ec420509b99ae37d41948e3d23de53e2888ccb92b6a3dc47b693cf295a123c78c927519ae452461b8f770bd23a248888c372136562c7b693cf1812301c9928c2b2cae4ca284dc5c5182630dcac58cd71c5252b42478f711eda17a4763909b278a39743fc8b411e763e2c69f8c771fb6507c38293bf1bf627248db8f9aa83f52b42478b411f16056c1688f711cba06bca0f8f6d279e17149ed920f02be28f429d87ff2302453c7228e6d246232eaa0fd0511742507c0d79676a83f1464a0f93bea13732e42e29527182630dcac58f711eda4f3c66b8ce11c523024a56848f1e323c7c3648f891eee301c9928fc323a63c942d18701283654e495d8ea7158a32ec84d5111a9fa24cc36985a92c922fdc00882211d3236447a28f13222200447a2882f1d4252b42478f1924ea16a436989331ee23db49e791491812301c9928dd303624ca40c2839112ea483c8f191e523d249ac92f8fab147a599c65c82211e262fdca56848f1e3249d42d48f711eda3ddc69f90172b3239b4b278f74accf3ceca388f8b02b6599c8a494ad091e301c8f18fab23ca51c47c58f6d264a39b4b278f751f4627ac6469131213e39a44af85f1299a4602b33d0830e9e4efa888d1111d8e399c25c8b1f1f5a39f48378de92cce3f6c6ea8a2d29b23cec69f9598a9b332343e394d9233d53364f790509f371a249cc55b5997230dcac58f711eda4f3ca56848f1e3249d48a48ce118123ddc60393251e2a56d47b693cf06724f6c1c8926b1ee23db49e785e91f365744a668f3b0ed659a2a66c39124d63dc47b693cf0bd2453c7ed95d11b7a3ceaadad5cf23a630d42d18079265237dc7ce8c13137256d2aa0cda12a81592e609815f137242527cece8929fa24cc8884f9b9ee23db42f48b8908ca3cecb34cdbd1fb557462f29638a43b4c9496193671f45453e4ba925f030a4c946ea8d6f220637841ba8fa2a2233a24763911129f94db62d191c9030a47744b3936c9bef52b42478f6d0bd2399c25c8b1f1cfa41bc6f4840f1b4e37daac5cf6d279e3024603932510b6562c9079122a5e3582ca56848f1e3249d48a48ce11ee23cb47bb8ebf2a763bec7e192f11e2a453ca7e8c13243a243c58f95d124e14876670921d2c1652b42478f1925e23c547b88f772a76453ca7e8ce11d7e3bec7e18c131e5a3db47dc8ff11da249c4a3c8f3aa43b3f4438094ad091e3c6493a914f1fc254e47b18df119ae4b42ae8d06f1fe2552c5d951939ee23db499285e929523cec6de8fdb178e2b248c94fe199723dc47bb953b29fa304c75f8efb1f8652b424793251ece3f84a9451f39be252aca9c514fac1652b42478f1925e23c547b88f7719c23afc77d8fc324ea335c8a48f2d1266453c8f99149295a123c78c92751266453c9788f151ee23ddc6708ebf1df63f0cae89149295a123c78c92751266453c9788f151ee23ddc6708ebf1df63f0c66b8f6d0bd2399c25c8b1f1cfa41bc207864f1f5e2c2403c921d2cd2483433b935eacd33f446cb90311ece371409290ceaba344447b38b29024a57447e89669024a)))) (q (q (ReplayFast.packedGroup 6 0x3ffc9089259232635bc64390beaa9749c4aa5960b19723dc4796927122963944a56848f1e323c7c3648f891e0e3ddc9928da12a52131c6ed8e8927d2573c61b8ec11fc6209c56588b92b0e48448e491cb20de103c6f29035258a3e5aaa5d3471d8e4e5c76095cf1826209cac3906f2a962ecc76884c92d1a402aa6cccb92c1652b42478f1925e23dac93a914b196a32cc7b88f771e3e1b247c48f07250a3cb47b685e90016454c61b95ad2a863b0493894d92c1632e47b88f2d001632cc65a91531d8249c4a56848f1e324bc47b592752296550cad68c371ca23c7c3648f891e0e3ddc99295291d124bdc9418efb197204946d0914b1c3a52b42478f191e3e1b247b685e91fe63f5c73b95ed1c9e3b647ba947b1fb6563c3ab8b5f090e4e1aa6cd317237e53f460989131cee3a7caf68f3b1fb61fe43e3949d27893c5e6bf8f251d0e335c9418fc31d123c5c93894d9197252b42478f1924ea335c8a4914b1ca23c7c3648f711eda3ddc99285e91c8e3684a948125126652c449994ad091e3c6493a8cd722923dc47b6800b104e3fb4ac39125226e41bc3698e5d0f661fd40998f151e763e2c5c4840f10a6397c85d54b1a8c252c476b8e091b8a388430c89311fb6028486684ed1172494c8ee964d239224b47c587f522522fdcac392e120de399c25c8de5218a39f46128bc726d552c665c81251b42452ca56848f1e323c7c3648f711eda17a4a588ff31fae3cec73b95ed1c9e3b647ba8fdb1b9a18643ab848716be02849c390cca9b33b1c70f8df12aaa209c5f8958726b24b846c8906f1f5a39f473395611bd253643d28f151bee14b45848ed52952527a76aced5191a028c79d54d9997252b42478f1924ea55548a58e1f17e23644ab08e6519ae37c441392e11cce17a47b693591cfa3eb48a4958720de48ac78f86c91fb62f1ca6c8dcf1dae0f5c3e58edd20b606bc05d8eeca9b337a48a58f7129b23a7c79d549f9d3e3ceaaaaccb92c1637c48a58e1f295a123c78c8f1f0d923dc47968f6d0bd25184a978ff31dae39dcaf6947b1f5a3dd42f68fdb0f8e121c5af95551b9e38b46fd8ef89e2f32e47448cd7229639447b894ad091e3db47bb9325121e3c5c763952912660e548948bf704424b8474e8e09293d3c5e8a58f6d1c3e37c478b85db0b9e3eb2962cca525895276a4e9638a70f47b42764ec1a2963874a4f8f6ca5e3452c7b88f771d7e3f4477d8e1d26963f0c97895ad185e3b0441d8f63135e002c9c393cb1856018c929904b1de20b346c7538799724d2c8a58e1d1bf234347b695671be254bc5518edd1f5a33746a791b89d8332e47b88f771d7e3bec8a58fd11f8630bc9a592f10e0238747b685e91d824a8c9c3956727c636846158fdb00c6376c2638d70a70f32e47e8914b1ee23afc77d934b2b5a4bc43808f772a763944a56848f1e324c947608e632ace54a493b4d71a4a63f8a8a5ccb9229635c473b93869ae332e48a58ffd1ae23dc47bb8f7f1ed63c2c67094ad091e3c64a7e893320124b546d48da12ace365c4428fd1224a40dc00895e91de14b5665c8f711eee452c7bf94fd1972452c7fe8f6b25aa3f446b88ee4a22337d4090932ca5ab32e4b058f71295a123c78c8f771e163384804893325aa3cb438082ad222232e48a58f0b19c2365cab382ad1ee252b42478f191eee402449992d51eda17a4b3680a102663f6c9a48ea7002241fc67a906f19723dc47bb8f0b19c2452c7b58ebf1df63f0c7fe8d972ace41544ba92531442374c6fc8e291eda17a47308df52a8a32e47b88f771e1633848a58f6b1d7e3bec7e18ffd1b2e559c82a85a3030a374c15694ad091e3c6480489331bba36ac7b685e91c9a385c9748ead23aa3d8c7538dc71072004483f8e5d194e02847ed93e32a81329e65c914b1ffa3dc47b693cf1eee3c2c6708f6b1d7e3bec7e19055244202cc2d191cb030a288461b921d194e42a2aa2cef10c3243340508fdb1c4a4d2471c8fe1107533d67aa85a91fdd59b665c914b1ffa3dc47b693cf1eee3c2c6708f6b1d7e3bec7e18d972ace415491080b312ea494c5108dd3055a52b42478f19201224cc8668619189e3bc48688e171cba59b47565111a4e2518c89292770022506c75390009fc333748dc55419cca2f1487e835920a14b56b058cb91ee23ddc7858ce122963dac75f8efb1f863ff47bf8f2d1eda4b547e8954119723c2c670914b1ed63ff496a8fd11ee23ddc75f8efb1f863dfca56848f1fc23fbc888812119ea41bc6d395451972369c2078f711eee3c2c670914b1ed63afc77d8fc31ffa304cb1e8e7eaa8b53f4a8390312ace385caa28ef0a22332e47f08fef1e1633848a58f6b1ffa4b547e88f711eee3afc77d8fc325063dfca56848f1eda44446d0905527760e444908fff20de30ac6fa94fd12660ab499651119f3a4e1ca928f431b7a3ceaaa0d271279e0ce49c394fd1b2e5504ab34fe199723c2c670914b1ed63ff496a8fd10e02335c48791f31fc256d61569462a5ab19dc96a514b9972582c78594ad091e3c6478f8f711e5a452493a92f11fba452c65c94ad091e3c6493a914919c23dc478f86c91f123db47bb8c070bd24f3cada91112506573c19c93db030a0e448f191e524d63eaca388cb91ee23db49e794ad091e3c646708f772222573c19c93db12ea497c94195b524ea335c8a485e9031a) (q (ReplayFast.packedGroup 6 0x473aac6d58d18a63be2b03ccb9182653ac8a58f711eee52b42478f191eda4c942f48f6b1f42556475f8df11df63f0cadd94232c0e3ee47ca8ef11bb20f5c3e5954928c2416c7ed81af104e053c93b93591f593da665c94eb22963944a56848f1e323dc47bb93251ed232e46d58f711eee52b42478f191e3e1b247c48f07250a3384ab38cb918723384a758c091ee252b42478f191e3e1b247c48f071eee301c992940d1b42452c61c94eb1eda17a460c809924a245f40728e7d245253ac6d0914b01425454acf5229abda3f6aa06d35722e653f45529250aacf35ec8df8c631832368ca7e888925e2062c80a91cf239a018c88590a5128a49b27b4cf6924ea3dac7bf95671d7e53f46eb8efb182656cc6a58fc2a4db495c80c52f1a9d63db42f4952120ea3f6aa90d5ed22955286a508f6ca9d7582c7b8914b1e5a3db4a758cb90bd23dc47b6914b2a4238847ed94ad091e3c6470e92f1295e3cec61c8f771e3e1b247c48f251e6e306470f92831d8e02649fc926ca9d7528493855219972582c9788ce122963dc4a56848f1e323c7c3648f891e0e3cb47bb952124e253aca068099154a54349ab9228a81b32e4b0594eb1ee23cb4a909271281a4bc4670914b1eee52b42478f191e3e1b247c48f07250a35ec76391bf11124a0c914d22929f953aeb058cb929d6002c7b18f711e5a5484938940d25e233848a58c091eee52b42478f191e3e1b247c48f07250a3db42f492371da6398c9fd8e6d27c63f6c7ff8c391812301c9928da10142376c86784ed159622e48f492111832473c0728fa31e2e57127ffcf671af64e5c7b58c191e2a1dac4dc90a50fda216c0318fff242249648c99455217d48deb058cb929d62fc482c800b246e3fb474e8827293a3dc4796952124e250348a592f10392136461c94ad091e3c6478f86c91f123db47bb93251e4a3a1c9418f371d7e3a247638f6b22924a5465f94dd198232fc6d1914b1eda17a47218d9d1bda485465c94ad091e3c6478f86c91ee23db42f48ddb1b9a3f6c76b9107029e3eb49df88071b0d485686780a12bda3f6aa6ed4fd295e3354a5b913722b63cec78a8e5d0fea39a45948b891f16214ca6e876724d652a41a790d0a52b582c65c8f711d7e3dac6d18f311fda3cb493894ad091e3c6478f86c91eda17a49d794fd1b3a4a5466583d7277e3b5c6e690cf1cca2ca40508f15242a3f6a94ad60b19723dc475f8f6b1e5a49c48a584d9295a3db42f492951bb657b47ed5455990e35ba90ac8070e9e439a94ad149091e3c648679295225e2ca48288e451e2a25348a84d9d9b4630646318dab15961c2c45c8fff1b3a473c852910b24ae251490a54eba2964bc40e48ff2a4db376c0508da10f8e433c565870b242648449368d9d2ba240d48818de3258d5276b058cb91ee23cb4a909271281a452c9788c39295a123c78c8f6d1eee17a493a8f6b1d7e3d9c7e88efb1e6e407460c80991cee3a7caf68f3b1fb61fe43e3949d2149548665c914b25e2072426c8d8f00163d8ca90914b25e207246c7800b1ec63fb4205940d09b252b42478f191eda452493a8c0b29d61c049548cbf28aa160c2e78facaa433dac7e88701255232fca909454a9d732e4a56914b25e2072426c95d920a230e46708f71091e3c6478f86c91f123db47bb85e91e4a3a1c9418f371d123b1c60c8da329fa58dca9092011c8a11a476b8dcd252a13b438591db1ffe53ac45a8ac51ae657b44688fdaaa43452c7b685830b9e3eb2a06ccb92c16452c97881c909b230e47b894ad091e3c6478f86c91f123cb47b68f771f763f248398f251d0e002c5f8840b25063cdc75f8fed1b223a2460c8f6b24ea503493885831eea4524734848f1e3243b460595d902ce3c54a7e90511f160a84a7b835712ae05eca90540d9ee23ddc9418e8918723cdc60c940d2c1652b42478f1924ea45248a5907317e236440058fed08163f2473481c909b23dc47968f6d293e3dd46568f1724e243b460595d902ce3c54a7e90511f160a84a7b835712ae5482a06d4ad091e3c6493a9149229641cc5f88d911f9239a42dd940d18723dc47bb8f371b4630649418e89229641cc5f88d911f9239a40e494ad091e55f40d78fb329fa3efc83795bb1cca0deca459534a81b3c54a068c391ee23ddc79b8c1925063a248a58fc91cd20f74af8888529b226e4a7e540da0a20dc4a06929129b2399432795e321e94a468a5907317e23644a5692912be330e47b88f771e6e30649418e8922963f2473494ad091e45ec9b294fd1be656ec837837b2be153667b88f7725063a2444294fd2b764294af790d0aa43548485a4f17a2963dc42f98e9f1e75527eb05914b1ee23cb47b685e91a8e160c73e92710896527a978ccb92c16452c7b894ad091e3c6478f86c91f123cb47b68f77264a17a49788f6b229249d478b960b197252b42478f1925e23dac93a9149229630247b88f771e3e1b247c48f07250a3cb47b685e91c3a1c04a6c8f6325463ab4a9c92a91cc639b49f18f151fb6552c65c914b1ca23dc4a56848f1e323c7c3648f891e0e3ddc992876b2c963684a948ddb1d124fa4ae78c371fc613b456588b924a648448e5892d243a2f1c5648fa2a43b04946ed90352206378490e564b99721dac6048f711eee52b42478f191e3e1b247c48f07250a3b1c9cb95cf1372592c3f6885b00c6) (ReplayFast.packedGroup 6 0x301c9928125188545b630e8b29217536268a58c8f1ee252b42478f191e3e1b247c48f771e4a3a1c9418ebf18363b1c7b58da11e2a22ac30e8d89242645b289cd4ad091e3c647108e252c8a3a1a621c09923d158a641c8f631f964d327a6d14b191e52b42478f711e5a39942c986930fbe49c483790510be61bfca53858f023a49ac7a64fcb9ee23f2a61ed21b2296306c603932528023acc8f48c3d2445400e0a29002ac7f32e4b1f561199725842a94ccb92a513e8665c8fa0ac1732e4b0d5437997250dab22ccb92c8941ae65c906aad0732e4b414f7f99723dfab06ccb92c193f6665c8fd8ac2732e4b0955599972556298fccb9263d3ede7db960aa08b32e48225271a4e2582a78fccb91e3d458665c91609fab32e47ea51bb997246ea923ccb9248d349665c8d249df33be4b05504f9972413a6d6ccb918d6319498090449ed732e47b54ffd99723ff281fd14b295a123c3d28175207d478e65c960b1c6a3da47b895c3090e452c64794ad091e3c647968e772bda0ae46a98d51213e49c43b38b25013a1b648e292211aee3ff4b2291491df63a1c9f191e32c16452c60d93e31c6a52b42478f711e5a48bc837817529d63be42158dad1b82488a8f1d1e31ca610ac30e93511df23c546f99628a3c7452c8f186ff1c8e323c8a58c1b1ee23ddc941921b24461b6c6218fcf2a1a53c47ce53f5ac16452c7b88f2d1ca610ac87c93f51df153ae6f993b70102292c87c4f69ac1617a47b88f6d2b863da47ed84872296323c79694eb1dea1bfc15c9270a9d7027480a92b89ed3121c8a58c8f0e12427c04e90152571452eb058f711e5a452c7b494a124e154867e48a3f1f7d3da67b490152a4253ac8a58f7100763a7c79d4f699ee253ac8a58f6900763a7c79d4f69aa4232e404e8f71295a123c78c8f771ed244e480489332296302460393251502487ca578f71293232e4b0594ad091e3c6493a8a81013a3dc47bb8f692272402465a8cb31e5a3db499285e929524e34b1c95d11cfa3e8c72e8f151a8a121cb24909f105e2fdc64591f519e63a9477c84b92b21526679d8e9f229552be7b5955923d252bc79d94a9271a58e47d18e5d090e2cf43ab91292356088474e94610e423bc2a90d4eb1eda17a4a909499257152be74f914aa27332e4b058f6929d6452ca56848f1e323dc47968f6d264a17a489c8f6b229249d4a578f3b007645dc7f78a810316405493294a9271a475c04e8a851cfa121cae89639213e3c5472e877f0bfa322c36994b71f163be45fb801102b63a6c3a78d871e8a438c2cb8fda9fdf53ac7b8914b1eda52bc79d85e92a4252f47ed5177997245dc65c8f711eee3fbc9408ec725063bec67094ad091e3c6478f86c91f123c1c9428d7b1b463064a75914b1eda3da489c8f6b24ea52bc79d803b19aa17a473380e51cfa35148be8b25013a4054a128ed728c2002c8f78e53239945f665c8f7122963db47b494ad091e3c6489c8f6b24ea52bc79d85e91fde33847bb8f1f0d923e247839285250235ec0728e7d2b8617cc6a2914906f641bc73394eb00763354ae896391e2a3974a5b832923d545de7b88f771fde4a0476392831df63384a56848f1e323c7c3648f891e0e4a146bd8da3183253ac8a58f6d1ed244e47b59275295e3cec01d8cd5264a45dc8be90252952405436c94252ba23b5c78a86d328b14a06a758f7122963db4a578f3b007630e49928da11bae5594540818b202a499494094a9013a1c2c60c80992c72433c06991cea2733fbc61c94eb1ee23ddc9928ebf1ece3bec6d08f3718c6306489c809924a245f41bd80e5232a59f4778846922963dc4a758f771fde3d9c61c8ebf1df63cdc6318c19227202649288da122fa0dec99280e5232a59f4778946117e241641eb8e151bae07246d590651b5e48347b685e9014257b47ed520da19e2b2c906931b242d59f66eb8da11b5640dcb3e83530316499490f91c10e164b1c89790cf18f631e412e84fb19e2461c3ad835f23553fbe65c914b03923da449994eb1ee252b42478f19110a16ec839917b26ca3efc7e0957b00162fc493a8fef1c0237cc6848c1f1fda41647b5906f2a9a591c7788dcb2a2249dc44c89ad251a4efa7b4d4eb22963db42f48f691bb257b47ed4f699972582c7b4914b2c0e41cca56848f1e323dc47bb95b31efe49d468d926d2b863c5c74492831df6351478f86c91f123c1c67093571b4630645f88d9120b23e4c2dd8f2d25e22a040c5901524ca473404e8a851ca6565c74f914aab2f3cec24395d1213e3c5464581af1df23f0462f92872b2e3b5a978cee729d549b6a75914b1ee200ec74f8f3aab67581c61c94eb29fa56cc936928125e1346e2f48f711eda39f48a594eb1a364ae480a938d1d3e3ceab03ccb91ed253ac8a58f71295a123c78c8f1f0d923e247838f6d1eee17a4b038e891efe4fa494192751df6555441393591f5a39f468d8c532572452ca758d1b1ee240549c680a31e75581e7b494eb1812301c99294fd1826581c9b8960b295a123c78c92752292304ca758f711e5a3ee47ca8f151b6a36e46e5958ca6e3352c9b8914b29d63db42f48dd92bda3f6a9b8d26d23a64a049b892b7079653d2629ccb929d6452ca56848f1e323c7c3648f6d0bd237646e58fdb1dae0f5c3e5814f20b549b66098dab18c6368c444910b214a4dc44a291cd24da))) (q (q (ReplayFast.packedGroup 6 0x476424391c52386301c59e8757214e46946248c89190e42d411c8f411e8e315c1594de79bce452c37f8c8f23a22ea485986d91b8240fc8a58c1b0c3a488a81fd14b0dfe323c8e88ba9216649ac1a7809d24ba1d9c6f48de12386301c81f90a923ca3024a248333074a429c6219114a07f3d047a3903e9bcf452c64791d11b76379c99286ff1752598c7e5914b0dfe323c8e88de7175242cc935834f0ece47949098f711e5a3be42f48f6d1bc23f6c6f48dc71b8232747d691c3232e3024a56848f180e4c94736803b1712320489c917923a64f1c7a0903f1a8642a473293cf1072188c910928c9f97401c859926b069e484c36c85e91eda37847ed8de91b8e370464e9197181252b42478f19180e474c7e58c0718124c948e9914b183a18749114fcba2f23f2c9f18f151d0e3dac75f50078c0e401a854d0a9189a432281fd1c518360aca8bcd1391ee23cb477c8f6d1f5a39ac8e291c3295a123c8a58c07186e30748bc8099207e3d047aa848f1cca432450b92790fbe2ab49b44f55a79e20e400386231f263a4c8d98f551ee23db47d694ad091e3c6478f8f7722964edc95084c31ca643e46f98fd725cd3d5683791491eaa3dacb148fd0a07f3dc47968ef9238a3ddca56848f1e323c7c8a582b30b8e350c729928d10724f3c81f8f672bda3f7293cd27920a21a4c7aa53cf9aae43f28cbcf711eda452c8cb93cf28aa0e44a438dbd1ee9521e9358f3b1752596aa2acf6d232e4f3ca2a8c09180e4c94891948723a5488661d808126d13dd67b69197279e5154604914b180e4c942f48fdb1eea48848e791d3147a4cc43cf91d70eae5492998d1971eda4f3c2f48fdb18123dd451e922128aa4cc43ab95258d320dd48d553319eda452c99295c32662475a8e7d19728aa452c60e8b63055e368c8e751979eda465c7b88f2d2cf249c28cbd525232d45be0068da72465465e7b88f2d24e23dc48cb8f3b28f23db27bac5e91eda3f6c6ea94552296301c9928f75279a4af451e91d723a6324c6f08c4123a1465ea2a8f6d2296301c99285e9191e465c36c926b244259e47ed8f75279a28f48eb8de1233a1cac60491d2a32f3db42f491970f8e59e47ed5197a296323c5d4909ea8ab3dc47969455232e452c5928f711eda45bc79d8f431752596a8cbd2712cf33db41a282b91f5945be6de9455a8aa30242d1914b180e4c947ba8a3d186a45bc6d58c1b1bba452c992814502aa59e48cb4f759eda17a47ed95252885515673b8b250b463dc47968f6d0bd2521c93894551aee570c7ba8e7d25de3dc47b6944d28f23cea977c3451fb55216a4292ef244951567b685e91baa3f6ca2a85e91eda375415c8fdaa8ab0d147d65487a2964c945b182af290d3f3e41780111f6a364462f5267910a24cc6699124a4d311948a585e91eda3114ae18e7d19261874937926924ce306c7e78f711e5a452c30e945524e211949359267214217a47b88f6d188a570c73e8ca508ca321483b91e31e753f3e2e38fcf0d86428287fc80321fd478ea3c8f6ca8ab17a47b68c452b8639f46f0914b192611945e3876b09be1e7c8e883c710c651548514c4588ca452c7b88c451e76323ca46809d24be478c74d4c45988a362462752e79fba3d9a8f1cf711e5a1dac9388c4508ca395ca56848f1e32478c6ec8dd51b9e4b9c74394a12c8936267b88f2d0ed649c4a3c8f6c989f11948a5861d1ee2570c1ba8f2d1eda39dca3c8d6f24e22a1426f92672175478e7b88f691e76570c8a58f2d1eda478c30e83751cee51e46b79271150a137c93390ba9957440c65590c2a3c73dc47b68f691e763cb43b5947924e1400e6f88fa0aaa752b42478f191e3e1b247b88f771c3e3854aa94f699ee2570c8a594ad091e3c6478f86c91e5a3db42f48c8f090e3da480191e31fb61c2484f809d24be49649388c4f1b123dc4ae18f2d24b249c48a58c8f2006574c7b895c30bd23db48f18fdb1e5a4964938914b191e121c384909f013a497c592876720063da4a56848f1e32494c63183751c5a43648148ef91b8e37948378dbf294259126dfcb11143a3504ae18dbf1d0e506c614928d0b8620eca7c8e0927f5494eae185e91eda478c7ed92592296323c2438709213e1d9c6039325181247a459e837524a5574e8a494a11ff9362674d8e6525ce3a1c6c496451dae1f2cae952e7a296323c7b895c3090e1c2484f86d90ece52b42478f191e3e3ddc97394a11ffa3f74a1b8f151de230f4263854f1c2e53f47b3906f133654cc4d78f6303a63fa261ed14b1812187461e52e7a29252847fe4de39bc610ac9734c4fa296323c2438709213e027492f90110ecd494e72b95c30e12452c647909f013a497c92e925324d635bc86c9029234a37942598c4f189a44bc8875259a296323cae184870bd23db48f18fdb0e12427c3b38c07264a4964ae185e91eda478c7ed914b16c630746138c63191e121c384909f013a497c3b38b251b4650748e783751d360dac0aa91eca4b330248f48b3d0eae0dd48f64dbf9b7e0dd486c51e39ee2570c8a58c8f20063da424394ad091e3c6478f8f2d1eee38d48f191391cee57b415c909f1ffa59147ee92710ece027490991491df63a1c7b38c090dfe49646d08c1b22da3c547a68c4323424f8c7b88f771e6e2cf43ab962923da39cc87e5009a2963dc47bb90a921a22d8c3ab8f369887) (ReplayFast.packedGroup 6 0x3cac9418e2320de3b1c05093252c8253f2992d197295a123c78c96451df630248a58c07264a55d455e95bb2bde4022b20c5c31ee23ddcb2085c31ee23ddc74c961119965a0ab20c7011db620ec20c8eeb2d06354c65c9640a83f170c7b88f771ebe1c04b08502b9ee23db46f394791e7549ae7b895c3188a379c79d8d3d232e52b42478f191e3e3cb47b6914b24d6324477c902b2c8a3f747fe8efb22923c54a0f94a1264e497c84254a1a95a123c78c8f711eee465c8158f1f1fba570c6228f2d0316218c5d990751fa252847b88de71e7651e47b654a1a4e252847b38e232c7131d64768c74a0573dc46f38e9f1e7549ae9358de39ee2379c74f8f3aa4d749ac7b895c3188a379c79d8d3d232e52b42478f191e3e3cb47b6914b2c8a3f747fe8efb22923c54a0f93271bc63be492f9085a8f249c292fd1c91ee2570ca56848f1eee452c795906f1c7a497c7b381af14da2c4484283c901da439c664902aa4bf2b24604914b180e4c9492f53279ee2570c62294ad091e3c648cb8ffd1e2a4524b228efb1eee3c7c7ee8de71e763024796914b180e4c947048e0b264e37147058e091ee2379c79d95c3188a52b42478f19232e3ff478a941f2296306c8a48f1f1fba591469e8f2d1c32388c7788e8716be2b74a128a8124ca476c542903b1b6636c465590d91cca2b24938922f239a41bc50e93f4a64f3d9c99392711592497ea5080a1093a497c621892d1b3e40248e9899f26cd4c9e6d0941f1a7a452c60d94ad091e48bc8e6906f143a12049fa526b9ee2570c8cb94ad091e3c6478f8f2d1eee062c431926b24e2528499395532c8a3f747b38e191c463bc4a128e86a64f3dc4ae188631e5a49ac93894a11766062c62290752c71554e7b894ad091e3c6478f86c91f123ddcaa98e1d1c3e509499356399ee2379c79d9197295a123c78c8f1f1eee59e48a48f151d3e354cb228fdd286e3bec7438f672c7256eca7e95ff198a4d2aaddd14b232e306ca56848f1e32591477d8abd2b764292b1ccf711bce3ceca56848f2296149403594fd1f1656eca2554a195925712b3ccf711bce3cec8cb8e9f1ff949ae7b88de71e7651e47b64de79eda452c2f48c8f1bce2c9493595c32cf23f6c3e3948cacf339dc9358f712b86121c6f38b2522963cb4b2d967924e149ae6f38b2522963dc47968f6d0bd239f493588030f8e5282935cfdb2cf249c437f8ba91fe952866f38b252296323c5d4909e9bcf3dc47968de724e2528473b8de72296323c8cb94ad091e3c647b685e92c8a36ac60d926b1fb61f1cb1c90150bd23db49358fdb0f8e452c8cb8c1b1b5652b42478f191e3e3f7473b8c8f23a2371470b8f691de239f46ef9019187a1d9c04e925f202147468cb8ffd295a123c78c96391e2a17a47b88f6d24d63f6c3e38f772c8a3bec941914b183636ac8a48f1f1fba39dc7968de724e2323c8e8941b0b863dc47bb8ddb1b9e3d9c77887cb03a64a9c7b189af1f5147467b48e7d1bbe406461e8767013a497ca56848f229637848e88e670a221cac8378d7d1bea506c2e18f71277e2c4471f901129f23bc47b191d6a02b3a1c6ec8f691cfa377c6f0901923a2144461e809d202a497492f956521b2440c3c1910e987b323c1af909ea3af074c95356398bd23dc47b6926b1fb61f1c7bb9197295a123c78c96451df64a0ca1b8f1f1fba39dc8a58c8f264a22ac62292692c72475c5428767013a1b646f09011187a40548e88ef129fa4d7c3958e871afa385c6699030a4d73dc47968de72cf249c26f3d3251bce17cc22591d69bcf452c37f8c8f18123db460393250bd2379c3cf8b631cfa475c8e994a7090e2cf43ab86d924d6598c8d2834f24362e247b49457188a465c3909557244d486e8a586ff1bce4c943cf91d7180e30245b191d3090e323ca53875724d62cf48d2834f0bd23db473e921b024a434492c8c0718124c948a58b6323a6049437f879f23ae323ca53876723b236dc6da87c320322514a64525998fe496290dd14b0dfe301c60493251bce2d8c8e98c8f0f3e475ca5386d9243647647158c09180e4c94aba93c49c5730e42f48f6d1cfa38ac2c78e67232e52b42478f19183a452478a906f1c7a4cca60ed14b0dfe4c947b8879f23ae301c6048b6323a6323ca5391d90db2486c61c8e671eee3dac7d08ebf1df64a0c60e8f9ca8af049459490d0a6673dc47bb94ad091e3c6478f86c91f123c1c942933328de53f46fa91bf286e387c53681af1f66515c0e18d032a923f82999d4ad091e3c6478f8f711eee4ccc3698cb519663dc47bb94ad091e3c6478f86c91f123c1c942932d1af646d470f81c31f654cceb228fdd1df64ccc9418f9ca65b1b4c6fa893326593076add93c4a3b3306c8a54de7a2961bfc64793251bce475ca5386d91812301c8ec91d3183a40948a58c0718124c948ec91d318c61bfc6478de723ae529ca0e8c0718124c948ec91d32296307437f8c8f1bce475ca538767090e47148e191e51892321c485815523d931267a08f47056547966038c09264a47648e9809922961bfc6478de723ae529c935876723ca121cb3186d90bd23db473e91c3232e31247a0890b216a19c48d283750e4231fc7b49557244d31268a58c8f0dfe47146038c09264a47648e98c1d1e8e0aca812cda3204947668a586ff191e4c946f391d7294e49ac1a7876723ca)) (q (ReplayFast.packedGroup 6 0x45ac2395207a1a231048645563a2923c64837935124ea37946d252ad834242fa62fcf2d24e131162478f192c89396e1ed870523fd3db677d8de717063ec47408d771f123b5c6e893851e49329665284c2ac83323c52284c2a2ff379c5c18fb11ad24f347404ca58d36223a9edccb71836379c9ed8ca5147a3cdc6d1872b22e9329665b93db2a464a0c60d8de717064aeca3e92b3194a3b1c6e28db91ba245d4a868f37019e22146f88ce124ce47240088e871b2239e476e8e45171a3b5c8bf86c901223c7c7918f18a7b74f6c65b96412a46306c6f38b83184e4f846d194111f8645d47b68cb72506396c98a8dc51baa37446e98c451d8d3db695991691bba306c6d58de7025205548c153db996e3cdc6f38b831cee4f6a622c8850b76157c62288850b763db2622cf5f224a33fc62289af03860f2455a8f632472490c92491f929ae3a1c62f848f1e323c7c3648ed707ae0f3488390db24021b846af89c31a7241049568aab255d317e93e92e3057235e2622c8850b76157c8108e791c0237cc62285bb07ae0f3462f956305da481c82c923917ae45643708a3f1ac6251c9564c459de23dac8a4906f091e49f41c092e29edb00447e78d911d4e39e4a6b8df31d0e3cd476b93259e3e1b22b20cc1b1bce59049928da322ea27a48b45641996e39b46f38b8327a659046f393e11eda3114a0f90131e5a49c2b20cf371cee4f6a992ccb71bce2e0c79b8e7727b5507e7968b2b24e13116b3c8de71706404c7d88e81279a31146b456799a8e3a12622c5f7266d404e5c189a71556404a7b6cde717063cec7d88e851a8e3a040a28e7725754f4e6f389ff27a5360e6c18f6ca7af4f5c7b655a39eda3714ad15013a0263db2a3ad4751ed94f9e9f38f6ca7f34fe47b64f879f0e3db2985d30b1ed94c369868f6caa1f0abca87540b8132502a9c8cdd525794d9e3ab9367133e43429ecc72b1bc24f628c2d2f7230a4c5a934cde710ca32dc9418fc31d1249a47635273a4fa4e4493955c3835e3b72617c93322494076617901caa3b2c7c9685101810244027b2cf652a39378e0409288a39354b46cb8f6322a556ee7b18ed298974af462592b4a86f224c4919040a4d330aca7e526b9826244ca11560f9be2221486f4d318f964e02699cd331a6247fa60bcc171226583aab4c7cb059a55a4a30519d9bce2e0c82a4c43905e2cac5559202a90b3e9c7ab93b51f023a028cdd271240606ec6b5519f9bce064c95b543d9df6379c0c98f89287951e66f381931bb24adaa0ccde703263db483a94189eef379c5c18dd3164645d465292bca2974c547d392e31e5a4fac6b5502b9b42039404c8c1922e933666f3819327d943ee1ba841b0f7200cc6e7903b1b664362971d2e31ed9454e6598cb522a5337e66f8cd921f552b678c848f1eda52b473289a905763cd46c193131ad240ac64e902f27ca2cac757502b9e6a3c642478e651eda360c9898fa7276a50ec8154e7d9baa00847664ceb84ae1194743904f19d540aea56841b27ca32747578f6d1b064c4c7ab8d691d363a026c1cda71b053f6e6fa8df31af5533e72980811e6a153c83c4e9f85720d149f252eb8bca17cc83b53e59eda4f5c9898d7927ca3ec277bcef7277d36f64038ef7277d548e6f38b832a45547665a8cb3262241eca8685bb198e3c948da883b255147866e4824923c13e366f38fdd2c8a3e3482251f399ae243c8f95197996e4a0c6708fc3262a304c4328fa7091e465c9388c2b1cfe3b3c763951d1ffa3dac6718fd0aa3b37c478c8c131e2a0b5c93a951d1b79338e70f8df119c638a46fc8701154654e4aa4883b08323d8c975800b237254bc6a791bc9b7b243c66b8f191e3e4b840e18dbd229241bc13895611c46387c7ee8fd0a32f32dc6708fc3182621947f84dbd9ffa3dacaa18fd09bcf3dc46f38f3b1b7a3dc46f38f3b232e3a7ca6788b910c636ac2f48f6d1fb640ac73e8de12296324c6ef8c091eee376c6d094790f3e2f1c050919f23364304a428dc318861d6c86654799ee23cb4a3c92709d3f3a7c7fe54799ee23db46f394791e753dde8a494cf1766452c2f48f711eda3f6c8158e7d1bc2324c6f38f3b232e3ddca56848f1e323cb48ce8f711eda379ca3c8f3aa33b49c43cf8bc7233a49ac72e92691e2a14940358f8b29e253f474f9436a4d73dc46f38f3b232e52b42478f191eee49ac9418efb1d3e5912935cec71d1249aca678bb31ee2379c79d919718123ddca56848f1e323c7c3648f891e0e4a1474f96452b763a1c9cb94fd23924a9475380111ebd49aea67818b0bd23db483a8fdaa3933dc496054cfa29617a47b88f6d1fb640ac73e8de71e763cb4a67947924e145be040940ea38f471c8e4916ea99f324ca67502b9ee252b42478f1920562ecc6f38f3b232e3cb47b68f7724d6378c7b88de71d3e3cea6f1d43729fa56eca3c9270a4d73dc4a56848f1e3249ac12b8de71e76465c6f18f712b863114a56848f1e3259e478a8de71e761494a0f4de39d0e06ecb22502ba4d6095c7368f712b8631146f38f3b1a7a465ca56848f1e323cb48a591c9205649c46f1967922923c549928f711bce3a7c79d5325ac8a3a1c7958ed320de20ec71e9621277d378e6f18f712b863cb481592711592472493582571cda31146f38f3b232e52b42478f191eee452cb2294371ffa3bec74391491e2a) (ReplayFast.packedGroup 6 0x56b47e88d350016209c5f8840b1f263fb491c923d20da48fc82c9267224a33447b38585198232fc6618dd7206e4ae47788e6d1c2a0b3488390651bfe380c70092e123f235845a18d5f206646ec37090911a020484b4751f9996e48f466891f9247e41b49018d55066a025492290912d1e1ff4819916109c241f269ad2652b5a3f44a3090371de1307e9328cb71efe24cc7b58c1f1f42334cad691291fa2088474e9461206e3bc260fcde724ca32dc49992f903923f449d1800b104e2fc47f6923920b2591c89b8f5f1ece33fc6848c1f198232fc6eb90370dc23aa495c8ef11ca639b470a910720ca34d4701928d23754e8e93293a29afb32dc9328f7f12663dac66a8d7d24ca32dc7bf8cd512663dac95b926525f23f449d18cb725f23f440058fed275e221466c8f66a56f3e84ad68fd1256e002c4138bf11f263fb482c9267224a3d9c6608cbf1bae40dc95c8ef11cda3854166910720ca380c70092e1111612e43b29041251a2d0c8b052b7a4ca3dac7bf95ad1fa2518481b8ef09afb35f49328cd5126656b47e8912904423a74a3090371de135f67d092f922523f4411090371d3a518477853a3a8c240dc7784f7f9ed63dfc9d18fd09eff32dc6e192651bce3dfca7e8d7d1826429488588b5128a4adca3c92cb26b652547fe8be91e054e8e65b8d7d1ed64e8c8018ef12a463ff47dd8ce31f414bee6d892b3257637546da927107be194c9855003996e4e8ca968f63135e2a8c9c290031db935f665b8f7f1ed64e8c6be8ffd1a1a387c97d92651b8632dc6f38f7f29fa4e8c7b58d7d1ffa40dc77883d70f96416ca30800b104e0b345f890592a9a4b746098ebf1df630747018e1f2ad236ac8128e6d19ba499465b93a31efe3daca7e8d7d1ffa40dc7788c131d7e3bec60e83d70f96416ca30800b104e0b3491c8bf11b224164aa68e011dba32f4701840b24ca304c8128e6d18aa2fa499994651ad650bc9384c5598aa3b9a66ececf212a3cdc45a894518c6368ca3c918322d23184729928d1df23edc1c08db4a5f73f446fc952d15463eec41d8f631d4e4bec7d0800b19ba37c4a9791b91a9e459a96eccb71bce49946098c6f25ba411c9239169168624ec6dc91091ad2482c79d4c559bce32dca4a8db918aa45a43708e531abe34d4901947f23754096932935ea667317c5ce8f3a983b370c65b8ff111123cda6beccb729fa12f42a18f371d7e3bea9d1cf6b1d7e3bec9348cb71b8636c47b58f671efe53f475f8efb29364a0c80a8e5327463f443808c1319c213646be932f1ac6318463c910b158a51f47fe81c92c863074adc87db1f6d30766b48c1d18bd590eb1c8de7228636846098dab1bb6570486783432c86495a60ece1d1b1e002c413840b1ec64c0c65f92010b06173c82053a3a4ca32dc7b593a31ecd4cbe6e18de71b4630648b48dab18c622248ba90a5265e442a715cdb524e1532665b8e271c4a40b498b55e1a39a3c646b3848f1f4e319c63595e09b6b35a47964db7a7ea3ebc7cb8de526154766655861d2145515e65b8c2d18624bda92cc9c91932327c9f28d411a9e4c4c92c943b24fa4fac9718fb11d0639dc69d83772a0635e4b3c8d4f1d024a1c1ba9227209e515c0359398a4b34a1c3a79044a44f57fc3b584651add515e6f395ff0d320dd478f8d670cca242c8d18ac52aca32043618d6f209e28b45888f34a4374fac9894e7dabfe378473e4ccb9db6332c8414ee3abfe35bc86c8e651b8e3b8a7b2caa31c463d949fd54b5ac723684a5a51a5aaa6521268ecde718262d8c6d18d1cacc736c42e29390a20338fc880510f9b86073c767551d99ae37d4a8e50539bce414c93a5565a39a359c53990b4aa37369ca8d525da0c6379a8ebce37100e55b2953d0191f613f96aa98fe4a8374fd417f8faea023379c5d48b89231930f6aff8fb11cda0f946b78d6b0e12200c80cd6791d01404e75f86c91c3a385c7ee90131dad3da63b686e522c554f6631953c9e1332dc78451d1996e3e9c7c48f072759405665b8de72a763d9c66d94fc998b3354499839520fd57fe20d8de6aaa727fc6f34d9f960a379a9fac31b1bcd47364798de6a45f14a46f34cab8206379a6d8cb831bcd476e3dc8de6a4cb064c6f356398522379a6e1c8651bcd308e6118dc2a4bf16a492f5085996e4a0c744913729f9497e66a9648a2331c0488c4cb1830a05048538cb125753dc66b58f2d20ee27fc7b8559b996e379c432959b19b64c5a993cd2b19c944868908cb7264e20ec3b686e520814c9e9a68bcb159e3f52890c419269a2f2ca2f93bea1cf47e475091351d6e2d4483e4f5b884a14647ad90e702b64482ab5cdd11dcd556e3809462ab1f3684092958ea53332a494c525798c62194852910b22ea25148c192572ab5526e65b86470ec63cdaa9bcda7182654da935d26b29f94e3e0d78cd71be257349c7890f293655aaa50ce1f262241ec2dd934a9c27323c70954ed93fe21941e994ecad074d2c6f88d30a5a7335c96955ef82b6402639a9134aaeb3b5cb229013897a548aa0fcce1287a358e65b8dab1bce2194a86928318c6306474494fd2c6e460c4a2910a9bdf32dc7f684d919c2434ca8b9247251a226409d8d191cb637ba8b5cde7160a1364839800b1fda3f245f88d912042591c51f8e5d1cca390c6048c071cd230e47238e5124fa39dc868929f240e))))) (q (q (q (ReplayFast.packedGroup 6 0x555aa3ecdb128f9544ea898de6a9874994a6154bba39a52eaa73d22f29cd531e93294c6a9c7538c6f35407a80e379aa04d4091bcd529eaa994a6a727370c9c953ab9b624eaaa22d4451bcd4f1e8e693c6a7634ec46f354239b86508aa10d4211bcd4f166e193c4a88f511c6f35411a822379a9d6ccb727594fb693293eca82736c4a0953efa7de379a9add26526b54bfeaff92fe9d73499481b5169a2d2379a8b3d33f1bcd41a69fa9068a6734ce46f35175a2ea379a7a9cf531c0941868378e049aef36c46bb50679b62419a698d2751efd415e82b8f7e9f8732dc7e14fd5996e3f528ddccb72375349665b8d24a31b46346f351a3a346379a81dd26520e94c8eaa993231efd476e8ed903a9f173e2c70254fb9e2a3dfa79cccb71e713d6e65b9282a50b32dc94253b3996e4d5a98bccb7262d4d0eaa99342a06b57fc81a5363ac724d8a7f1d6391fc54c666cf9318a0e34fd48384dada45e36b28ccd1991bcd460e8c18de6a6a34d447bf53539efe4d4c6f34ff19b863fc2767cdc31d9d3b9e9328ee6983f49947734ecdabfe3b32814d5ff205135d66d88d749feb554c7fa4ff9a4ca3fe280fd22f203d3e06aa98f809f5f4fd47d74ee9a4ca3ba26b9d1db1ae536366d88d8ca57b36c495e4d279b624aea885cdc322154ae693292b8a20b58e48825103abfe440a95acdb1256934b691782b2a60348bc9804fe7a45e223a806d1db201935beaff8d6ea1b357fc86c4f97a7ea3e5a868cd9f21a14016b1c9004a60758e486750cdac7243329f8cd9f2191431e6cf90c6a18b4fd48625079a7ea41e2861d5ff21854306aff90c0a17f32ac85f50bb995642ea85cccab217142d68e690b4a167554c85950b1aaa642c2853cd9f214d42966e190a4a76b48bc26150a39956428a83bd55320ed427eaa9909e9deb554c77a50959b864252847d1cd211d422e8e6908a9da3370c768520597121b0c49c9553239a3bd46468d7918ce31ac8455007a4ca00ec80354199b621b247438fd128323b5a680cd011a863bda680d0450d92340490293b52629481682286c91a02481465b8f891d124fc49415205a6aa4f9490287f929fa3dfc49992751a1239742f2877f20ae359cb2489eb02b63a6489a5205aaa64d546bc8ba91fe94ed67c493f1a7e23c92680cf7f196e41143648f891e0e4a1493a93551a12340438093b51cba17943fc877f20ae359c2e1961127ca27ac168815b20fe44d4a7e8eeb240a3a24a9d953926063f9c8df8fdd233a3ce29dad553208a39c49aa93b52aa63dfc38090450d923e247838e6b1ce24d546308e4318263bdc6968d2717523fd477a90b31af22e249fc8c1f20ae38949d98aa30f4a3bac7ad53b5a76a35e45d48ff4a76b1b247c48f07192e4c549eb9457276a3beca7e8ebf2c0a4c847418fdd25f256b48e84e839b6237249945605ac0a472260fcc1f26414d566a08ef6983f370c55290a4a27b554c24389c5213d4fc69329556a7b3379c73a917f2cf200849ec54c19b623754a2181551c9e35dc9d48ddd2982379c73a93f11bca44f460f54c1a982379c9328cb71e3e1b247c48f07250a37746d58c1b26aa460c9538ef71d5e31847d39075262a3a0c7928efb25821c0476b93b91c2e20ec20c8ea71f6a53ec7bf93b9107630b471f962120a63f6c6989320a9f753ec7018e3b20c2355c8b354fba45e4a24b478e530b8653ec75c947522c153066f38c931b56530260fcd792626351c8bf513da7ea31a46328da7001a44f28b0ce0520de45847a95239996e34ec8dd5243860e459a9d1cf191ace4586247866524f93c766d08da31e3944262dd8aa322a134f669e93a4a0cb0ab47af4ccb804a332c76983871c164a22957cea71e8a332a8afc93322bd332e2e18ccaa2033d248805419a7523f727d0c807187555667ee8fd0a56732546f35403996e1c3c4038d24982f370c60b4e05a2923dfa6e4cd23124a3cea82ace231546070c41d8e79198e4c0a7fed5531cee42cc79d8d6b285e49c27bfcf7f1ffa3dac6e49054a6ab379c6ee93549afb385c7564dc99b9235f47784ccf9c16333a706ce051c1941566d890551ffa39dc9d452a7a54e3cb282acf6b1ffa415465b8db124ca3bc40608a3d28063afc77d8e77257a4e7c9c2935b1fa141566d88cb71ffa3dac7788f7f1d7e3bec82a8db1196e3dac75f8efb1ffa4acc7788c272ab24e7c9c28fd124ca4ae4641919ea0ab3cdca8690551ece57a644292671be257a40084d7d996e374c6e88f671fa24e148e4550b9b62542a7feccb724ca3dfc7b58ffd1afa3e8497c94191fa13e867d08cd32b5a3f449579265196e56b47e88cd3110a1b4c6608cbf206e3d9c7788dd71c2a0b34a30905b2572002c4138bf108163e4c7368fed20b244dc83287b31c063804970910922c234ecb4780950146480a957d459206e3bc26bed2651ffa3dfc7b58d7d25f23f449578f6b1afa3dfc97c8fd127462fc482c800b248648e474e81c9183e24cc1eb84691c2a441c8ad8d611bde33fc07c86e11a6e436a6f7ccb707ae35f42348e1503923dac7bf92f91fa24e8c5f8905920ca380493f8cd91ecd4abe81b8ef0aaf72214abd51fba3f6545ca9f92aea2132d0c8844d0d9a1a1e9440f85bb20e6536c7df8fc10016209c2058ba1135a37ba69bcd3715be4aba6bed265196e307c6be8d0d1efe24cc7b58fa119a6) (q (ReplayFast.packedGroup 6 0x17148f886e50eda4f5a8f4d27d18264f149978f371df63afc8378c09180e3e9c8f48d791962304c93e93c518124cbc6038c350c7a3e9c95391d322e641bc73a92c31b4e46ac41b9168a357369c6098dab214a2a942e2816123560d4c61188c7223d32c695386e523e2171465854b598262a9485251f19fba4e9c82790451e4a1d3c8f8506fa4fa4b8c83792e3207649f4a5a8e5d13720f2c55e8b411cee598c867927d2cc6304cae2927d18263fc47b58d3f2cc640ecacd8f1f1ace056c39a82d127320ddc53282691dd63d147509119207a44c473490c718ca4c4c9978f371e4a51949d355c5a09e3fc4acd50cfa08a415c6988f6b1ace056c16890091dd644647e892731fb952d673b8c1324fa4f149978f3725c640ecb319273274e3c94acd94b525063c1c98b8c71219d41be75787f927f23cae5d487c720ed35266d38de52189433e65292a510763c7c9718ef72472452482790cf208a37bc79a96219c7e5882867cd872ca646f28a4c4650ed6489c64390be9ed7272477b5273a8ca06ec05193d7262536a61f291df1b5220ea941d32f18264f149418e1d1c2a387c93993171b1640dc81652839e6e4e9c7c88f07262e388c70c943cab371b247c48f07296a4cbc79b93171df63afc7ee959b254a40ec79252739e0e387c9979316a54b2a8c9528ca587ca3bdaacdc83b1b5306ec0519040a78b244c9e25013a6424c4c9718dd524ea51cc95e84bd262d3d9e7638f5b1df63d9c6e28e1d20263f74a399316ab1f009477b4ccb986e309c78c8f1f1826170c3808e432c8a3f7477d8fc309b258d47b390151ac658dc7298c6118f2442ca79964312ae3e2c0ad8ccb08323bac8ff85191c8a438c7329004999756dc6658e251b6a3be2b1acda31826170c711952d0b7620ec7b1932f22d226bc7298fa9266e350c0128ccf251154ee6098da322ea318c6d5910b128a460c6548c7918c2255c2f888b5214a39749978e531cce30b49898fa724fa3bdc6068d79254e38ecb218375279a54ec11f870d231954eea17953b2c6a332aa9dcc2729f6413c6b38fdd1d7e3d9c77d952d1f8620ec7b1816725121a9c8788e6518794a666d1916918c636aca7d9645105649ac25e925722ea442c7598433128a4a648c14c0d9dee56e49714c0f9e5e303c60685c3209e1b24a7d8f19091e3e247839285055a30249cb94fd2a76515c7ee8fa71ba6467497b8f771646419c9534f2f8b86413c3648f891e0e4a1455182ad1812405479785c329f63c6424782ad209e1b247c48f071546563c9899285181236a460d91691b42368c9cb959b262e244ca17927c9b53170ca7d8f19091e0ab482786c91f123c1c551958f26264a1460490571b5245a46098c19272e53f497b912125c6376c7f180a1285e49f2797cfdd28a2304c60c939725af53f48ce92f6a8a34a145518c0922d236e46d08da3272e514498b4da98b86413c36494fb1e32123c7c48f07250a2a8c6048da91b4e36846d18f35272e35ecacd931719ae2c7c48992d71e5e49f42e79202aa7b37747ee953ca193170ca8b5275a5c6367e8bf80212cf1554e11e89c5254d504e94291bf233a504c59192f6ab1f4c84a2b8cdb29f9414e9d393a91b153dfe8298f7eaad7170c7b189af1c464c42932d2652ad558e6b1c958ea4af495c6f351e19b624782935d5371bcd370e6e1926a9c27554c70954bda4ca52f2a76d4ed1bcd481e6cf9206aac73dfc6f38df3160a0c6cab1848f24fa49d493e8b0516c639dc8645275a4ea3cd41bd8e7721914ab67bf93f52ac532ae65592aca45f48bc6525641a45e59029f9d55327e54d9e6cf9366a153367c85453919b624e42a67d3f5299d381670293f524e540ae8158de6989736c4625535d9b864d72a21cdb1288543feaa990feab3b56746f35185996e4612a05d40b1bcd4baeaa992eaa1f743ec6f3558999563c6473289a9109a3c8c79a81a12b115236aa9948ca90b554ca425075996e368c78c8f1f0d923e246f38291032641d47438f251d7e3b5c9418f6b1b9e4524867831b1b4635247958ec720de37ccaa350cfa4ea45ec76380990142433a6bfccb71afd345e68b8de6a75336c49d44e49a4ca3922828d0511c093bf66558efc9b4b4fd46d24c599b6231626a5cdc31a9550cea198de6abff57fcae24f37996e3cda9afd26526bd4f366d893cca53f367c94f51239b62448a9f0d3e11bcd48ce9fa92329d533aa46f3502fa05e379a6f7d3f51e55596eaa9965aa0c7418c6f35611996e584280eccb72039456e6d89328ac3732dc65c961aaa5332dca944e9babfe3a6aaccccb7197256629e4ccb72791568e6d895a299f7554c67d54839956520aa26d5532899582e65b960aa8a336c46e19450992b32546f34eb39b863aca677ccef1bcd3d9e65b8f66aa7732dca9d5425a4ca5092835ccb720d54fdeaa993f6aa1336c4a8455bf996e56faa72d4e51bcd40de9329036a5bf499496f54b9a4ca52e26fed6391bf958de65b9636ac1b32dcb064f119e223dfa9e0d3c11bcd3f6665b8fd899f3370c67c54739b6251ca73fcdc31cfd30ae6e18c2aa803370ca0054f79b8653daa78cdc329e153ce7028dc329e5584e65b9612a68f32dc9a34cdb99b6379a920d2411bcd450e8a18de69f8f38147e38de6a5ef32dc97b544b9b86512aae0d5c11bcd50b6a168de6a2c350b46f35557a4ca) (ReplayFast.packedGroup 6 0x304c723934b1e3e4c54a39935d1b7637146dc8c351cba08b4ae693111c0a26bc79895729f8f3f747e88eb91d9e3bc472e8e191f8e4e3c837848e9b873d6c74494fd1826370c76792711cba4e3a9c8c5432722419c01092a69a973c7c7e192d91cda3d6c74494fd1cfe3f749af8fd0a6233f0c7ad8e8925b253f4609934b215a06bcae693110f4a36d46a59270a5b34d2c8568df11c8e38a465a8f5b1c86334c442893324ce3e74af4882f17ee00441108fed1cce4b648fa8ea1235a3a946c8922b245a566c856934b24ce00446c88bf72366391c7218f5b1f3a3d1c8348e272c1e05d41c08d531cb141a67a390ad2696499c1108e471c863d6c7ce8e671d3220bc499888519a638a47e18c271e3e41a481e95c5091e342c78f8fc3269642b444289331c8e390c7ad8f9d1e8e41a481e95e90d9230d481d8e872c8a3b5c62593cd2a120084b204d0b9b6a49c46858c1b192210ac9da922f1cba137c7c595ef29f5342e77c8dfb1a76342c3fe90cf23ea334475089330d5a3adc6ad90e6a19f3e2c0678665066629cc85a8e55074a433c72d559b9a6212e44878b1f2b363d049018fe71c5e480c64f959b1d4247d47828933110a4c542d48c23091e41846d38d2d1992331c5c69051216e33246fd874f1a523a4432c8fe0a16f42dc6db8ea50cb22ac48dc8cfd1a0a1b8452f8d6524b536de7488e531b6e17bc5608e2a9c5f44b469f87b31ab638bc52f8d1322622d4466493729fcf4d2c933882f110a24cc5fb80111b223d041108fe71cae4d2c7148cd324ce20bc5fb82211c8e390c7ad8f9d0972566c58f890f1e2600449158d911cce22146f893152406327c92795a925d6123c830840f1b4e36dc2a7864f1c55493e9278f132376350c9198d43171a434c86f8e0b25121d9484090aea467333c9448765210242ba7f3d4fb0b523f9c7a28cc921061d3c638930e9fcf545c667956d237538be6958e2ea4b744c46894d2daa2e41ec8dd8b311cb634b27a0d34b1c52334c9338bf7044257a46f88e271e8233f47f08e3718e24c3a7a0d34b1c5234b4638930ea5d73e9c75792eb24f9566e3fe920303f646ec696cdfb1a86342ab20d2a724e15716971927d20123f7481d8fd0a07b3d1c7238e431eb63e7498a812126a6123ca1d9312a0d3306c733931520d240f4ae2964127a6123c0909350a07b306c73393151ad63cec7d3848f207a048419a93511d0a324c91750699836399c721931520d24c54ae2848f191e399c6038d2d1b6a50ccacd92a69a5b34b47a083890b32496c7f393152b8a123c6478121066a41849a88da724663e1cacd8c9a9fcf49c437f93f9216631f48584d2d991e306c6968fe70dfe4d448889270a0d335ac79d8fa71ad2123c81e8e6b02420cd483093511d0a369c83491c70b5a446ca73503d9e7635a46b59271288e37bc04a9060ab374f34a468fdd01923f42ae2ce671f4e4b8ca198d79254e0cd438484872cb649f29e9ca4527a64fdc1f193f91c55433e5c69050a23f4c549718ead1d5d44b68968d1f1cda04f2611cfa725c635e47b594331ad546ae52293d2a587591474351739b9249c4aa98d6aa88f35ac79d92711ad2511c74250ad9f863d6c76390ad1d0e4674b2250ad9eb633647634e918da616a4748925ea15f42bc6a390ac986b37646ea9558a80f49cca0351db88ca32866e78509006635bc8618ca11b66476c9534cb19ade3a6c40192a6a80f501c7d393131d5e4baca17927ca80f501c8f8c5cf09924f5aa03ceaf24fa319c632948f27e136b683591dea7e34fc4971559d98ba40a4ace52eb9712179490d8c8d254e1a64975521ba94e42c4a93c44b254d316e9718ead9f4e2e24a2692a7290a523474d870906ea3174226902922d14fc62f293f0a5f332d46598e1d25f256b47568f4b22a9523e3b686e527ad4fc63b593f927e1321ea2f92e2a14711943b5944721464a9c6438ac91add507e98a9313283e4b8c73b942f28ca49f475785e51e55322e6d08ddb2b83131c7f1541fa62a517c98950859eb63a24a7e8cd5210953266d385111f5d3ba62fb8ef6a2cb3d8c41c8eeb22c950f61c0952d10763d8c775906b1072459615c9165279e38dc77b53b1982636ac0e78c8f2761386e6098dc51c4e389470d8e21287a269c837543d9d5e50f47c894731dd25324a16543da0de39ac6098e43287a3d6c9348ec719c2507c6d08cdb29364c0cae0950d191e3234645917513f6523aa64c4bd0dae5322837d06f18b63abc8cfc89312464f92a1bcca51c4a3b4ca1b883aa50730c49415009a62a3cdc941d3131a46448a67cccf918b63abc837927d1a6241143648f89250639744dc83cb1682415c6b38dbd02b60b448048eeb269a467ca938f25262a4c4c691932f22463cda8cfccf924fa4a0c62d8eaf079641146099423265e3cdc77d8ebf24e63f72941ccf9208a316c757927d18264f149978f371df63afc9418c130b8a4292941d2731fb933e693e8cf918b63abc939927d157a52d49418d1d18264f1479b8efb1d7e3d1c62d8eaf20de3f749d38f912c8a3c1c98b919f1dee34ec90d95b91ca636b28cfcf25212a53c47c6943d116a359c6f983d70f96467c91d8db9280e413a62dce7718b547a60ba906098b749f43fc8c13278a4cbc79b8efb1d7e41bc77b8ba920ee3fd4b2d90b300762e2463f8d0118b647a46338c65214e))) (q (q (ReplayFast.packedGroup 6 0x35aaa5bd4b71bae3d6c7638ce12a1a368c60c8c39273e3b846e98f77257a419c93885511b92348c9858d11277d375e7ee8fd11bae3aa26c9c6d30abe40846c9912aa9e73d6c74494fd24823b1c0d792c3215a3384a868f5b1d1253f4997927d091e4e4c60c94f3215a3384a868f5b1d1253f496193931e3e4cbc93893371e5a307c7cc8c351ad149069c990ad19c2543492092aa983f42b4670950d1832307c7439645097a4582961d393215a136496185bb28fa2a0c0d7896921da0f2455a92492496545c81b8e19079a0f5c90091072bb2160c9678f991a4940de7ad8e89215a4b0c9c9947d12d235b4a7e90ed135e3cc40d78a8319c254346d18c191e3e1b24aba8e87206e544c7788dd11fb951f678f86c929f651f47ee92651d0e4ae478f90ad19c2543460c93ef29f64e4c961947d1fba49947438f5b1d124e0c94c94fca5733b5c73b93a89e230194900547da5be3f42961d3ef215a3c7c7ad8ec725863d6c74493ef1d8e4aaca7e93930da655dc7ad8e8927de3b1c95594fd215a3384a868c191d522fdc9c98a831cae3d6c76393ef215a3384a868da318323c7ca9e8c39262a375c7439645273e3b846e9947d26063e9c7278f3f1e214b0ea7d8dfd1fba33647e84dfd9eb63b1c670950d187237f49cf845928f94aae8568ce12a1a33bc95592c29baf33543698e5300223d145fb8ea5105e47d46eb92b929c639b4630908314be056c68953ef9e3e3d6c9f78fdd1fa24fb48568ce12a1a368c78f93ef1fba3f449e094fb27264cfc60c81af12d243b44d781c31e6246c47498eef22ce45a4a8990611ca630d424790e51b7a4b8a9f6d3ed1d8d4fbe8568ce12a1a4e4c99f8f5b1d124fbc670950d267e3d6c74494f119c2418ca8654f1a9f653c42c98ce12a1a30e498a855f0da63354895901b105e2fdc00891f71d2636447779021273e5044830848f287e4c4aa78d2b329f94fbe64a94fd27de418ca7d51a5891e3c8c971846519554fbe66a855f19c254346d18c1918723d6c98a86d32256406c4178bf7002247dc7498d911dde43b4763939f22ea50449f7822d20c2123c7d392e3234a35e45558d6a992b42b46708c952a194cfe541925d29f54e4e8568ce12a1a34c49c9906329f54f86670950d27c249f4247817520c24cfc6f353939a6242b4670950d1e3e3d6c74493931d8e450ca7e94f101fe3d6c74490ad19c2543469893931d8e450ca7e86d309b230e498a8f5f105e47d47508cd12c6233647439645273e3b849ed8fa727b153c6670950d1eb63b1ca0592711dc23f7466c8fd0a7b3123c7c54ee19eb63b1c670950d1b46306461c8dd3273e3ddc83392a6a72742b426c8d311e3e3384a9e8f5b1d1216ec0d7939321da26bc0e18ab51b223fb4770923d20da545c66893d929e24e4c6988f1f215a3384a9e8f5b1d1203fc5dd8b7d29fa3f3c9d88d6aa9e33464b1894fd1f9e53c49d88f8b1ad6123c7748893248648e484053d9a72634c49ec8e5d01fe2eec5be8fcf1ad636d464787c717523bd29ecd0ad272643b44d7923d19a213648368fed1a623384a868d192c623f3c6da903b1d0e4f64b224fcf9eb63a24a7e8d31262a3e9c24794f11f1558c60b39630a72706bc69890ad19c23c7ca9e86c91eb63a249c98d311e3e42b4670953d2a1a3f3c64a8fdc9f9f543468e92711fa24ec462f8d6b20764fac6b45393a9fa4e4c0d78ce12a1a4f8493e9271091e3f3c73b93a89f9f3f3c24d85251f1635ac73b93f69f9f3d7c0088fcf1b223b5c81092d91d0d4e4e7ee8fd127264c54670950d183246ac60b8fa7091e126c2928f8b2a024c54670950d183246ac60b8fa7091e126c7c585251cba06bc2dd84d919fe539c73b93f6a9cf3ceca7385251e7646ac71a903b1ad1539ea128ef11c320f341eb94e70f4a38e48108e49135e0f2455a89a521b649343708349279e47eaa80d5010f4a4f4ca7353939ebe3f3c75c8ef0a9cf3cec81d8d689c6b39b42928f3b1f62126c7c58e5d1c4e1e9481083c9249a38e487e93cf1ce639dc740817b1216468c6408ac5216938e671c8e3520c24d44a738e84982f06bc6d58c171ebe39742928d6b191e529c8c192a706be3fd28d5c1af24fa49c42478c171ebe126c2928f8b1ad600ec8d54c178022364481092d9a0761e946da53d9a7b23cb2856cf1f0d923d6c7448fc3269642b46f892d929fa305c7ad8e8925b253f47e18f1f2726352c856934b1f8e2a0c9c74fc7a15a06bc7e38d4b1eb63a2496c94fd18264d2c7e18f1f0d9241bc2478dc31fba150ca3991e11f9a4d7451e8dc5186a3a1c72e92fb26223b5c3d28f99135e1f2c1eb954f1f162d0499b4dc399ae3d6c74494fd182637c47e88eb91b863b3ca798ef11c321f2c1eb944f2b8648ec83089af1f16369c91a923d017245a46898d6b1ca641729c9d4fb1cfe3f7496f8fd0982f34c40af9401182e53ec9c98f5b1d1253f48878e7f1fb9443e7ad8e8929fa304c6f88fd11d72443ca788ef11c321f2c1eb923b1f16123c81d92e3134e3aba9c9d06f24e2123c9c981af1826150c8f08fcd26ba512c7438e5d039e3e2c76b8d6b05a2056c39a87cb07ae482489a53939fba3f4475c94f11de23e2c70c87cb07ae48ea7e3cd4b1eb63a2496c94fd182642b49a58fc31e3e5004a7d8fc71f863d6c74492d929fa057c60b90ad280253ec0d793931a96) (ReplayFast.packedGroup 6 0x42b48f494fd262a4bec7d3848f19de332a97dd0ad1eb64becb1c8c3d2c724bec8568df91e3e391c6d08cc51c8e58e48568f5b1d1247a48ce926929fa3384a4d8cdb2a1a54ec2478cca998b53eca048701233a3f74afd82ad19aa33144999463206220bc0088221269654346e28e251d4e30646da900122d2131c7299105229a39146a18d331a4930f67638e23154630f44b495cd28d64d2a61ecf5b1d12424ca7e8c131546388c98a94fb24d61c04a9691f310763d8c9a5950d135e16ec6d1953320f6333c8b490611cca0e041df8e53091e36d479193131dee03746a18c3d251157eea048da11c8e36ac7ad8e8929fa49a480a8c131856526c9358eb319c220ac79b917524ae358cafd8224ac734bec8568f5b1d1234c4b1c90ad0e0234c497d8f5b1d1239747d48e5d215a1c047ad82ad1ebe004475395391d8e58447bf4fa9a9fa0b5c0e794fb1ad6170c32b8edb1ec63bac4d7851922863b1c4b48e2321c233247d45639ac7253f415693f31eb63a24b1c94fd12660ab43808d312a5a4724ab58ea71e9651ac88494fb002239941c08e55259a47646da8b531ad54fce7638f7f01fe3d7c0088ea7200239b432b8d6b17524fcab1ccd311eb6450c763956b29f64974a008f36aad754b47b189af1546388c4b4956b0b763ea2ab5d52d2ad64d2a8a1cc2b22863cda97dd0ad1eb63a2497d96391a62508c68e94fd184e58e47ad8e8925f634c468e94fd126642b4a1185c30e02543466996112249309e49985c30e023d6c613940b1f863b1c2dd946b2a5a4dec753892700223d7a68ecc1b1a3a2af49e254239a62306c7ad8e8929f63dfc26f8ec7284654b47b189af107646b47a58aa30c3a137c60d87011b2e24cc8e4950d0b76541ca359109199e2d8c9c08d091cca39549da8df323b2323c6498e331cda35ac9539289204e3bdc2478f8b121639dc9035423a9fa4cbc9e2d3c51e6d58e697d90ad1eb63a24b1c8ce12a1a508c849932f29f9508e670950d215a3d6c7448ec7284647a499794fca8473384a8680991b463d6c74494fb16524cbc98194fd1b8a33548185639a15a1c0497d8f1f1eb64c547e1934b19ae58e47e18f5b1d124724a7e8913284558e6763919d24d204947ee82ad126647a4a7d8b292c7240147788e451afa106475391ff00223954755907f25d635ac3fa848f278e3e2a8f4c2ad0e02584492f52fba15a3c7c97d8fdd23d24aa4ae0968329f5508e6099422ad074d2c7e1927d091e1c0493495391be255ac7328ba114da1e9482890611b6a3794b4193811de239144988dcf11a2430c6418d72ab833d6c74492a929fa3f0cae0934b24fa123c7ad8e8929fa49ac8308df519ae2c7c9a5870124d252aca9c55c1a80234c2954d34b1f863d6c1568cd31b2e3b1c6d0870112664aa4499870119a60ab4b089124a55353ec7bf94bb20fe004475392a926923714ae08db4a97749f42478e5d0fea1ecc7c58d6b10a61b0c5c494bb1ee23bd465192a6a3d33d6c670950d23d24ab4670950d1b4630648b48e5327c23384a86927d266e369462f8d411a76350c7428d6b288a34c26d2c7010abe0ab42478da5004a584476d9577107658849a94da5a9f63dfc2638cd523b63fac70b8ef0a7c336d49f095b9266d4ab6763946b1cca16ec2af82ad24fa123c380952d2a0e424c9bd938110763a9c6848d311be646b4008906126a24ab47af8da51b6a249c6f58e3326c547a6670950d1eb63a24a7e91e919c254346d18c1924fa123c8b48e5328d639949c98d312a5a58d477594fb24d620ac8308c5f1f6e05d40de8e3f1a864a1c6da8d9320a147a67639637202a358c7298c6118f23edcb2195b91b694f867128d092061364e06e8c3ca72749748b394fb14da418297dd0ad25f64e4c97d8f5b1d12364c73292fb24fa123c9cf85bb1cca3384a869093270234c46f992ad27c236d26c9d4fd233a5324670950d183249f42478d931a6250b4b1a8dd529f636d493591e8a72751ac8ce5363ab723eda97dd34b1f863d6c744919d1b2e39fca7e519d9eb63b1c770919d1f85532625e85431e6d364e732927d091e364c830800d29923d6c74494111e6e54346cb94fd24d653ec95387a50aba4bea9cfcf5b1d8e374c6d08fe3273e4d8a856cf1f0d9242b4670950d1832368c9c992c32a7a39949208f991eb652dc85692412a7a4b0c9c98f1f27063ae4a798ef11fba4d6c6e88c94a96f33647634f999d0e59148b48f9919c254346d18f5b055e4d8ca9194b71d8d3e6693e9271091e3c7c3648ee127063b5c9d48f2d1b3e05d43d29061081e53eaa5bd3831dad364e938927d1cca29b40ba81bd29f636d48288e7d08ca037495381dd1add367e6cf8db4992b0304a8552419eb63a24a7e92411d8e54f496190ad19c2543499794f31d0e591464a90ad19c254347ad9645097a4b0c997927124823b1ca9e8c191e3e4a643d29161186a36d2a79cc5f25be40ec6b487a529f554f68568ce12a1a30647ad8e892a7a53eca799393215a54f4a7d8f1f1eb63d1c6b68ec71bfa3f7466c8fd0a9e753f492e929925be3a1aa9ed2c3272642b4670950d18323c7ca9e8f5b29e61b4c2d48d931d8e52dc856939329e64b0c78f85a90da6157c670950d1b46306461c8f5b22d2394c48b9175225600446c88f4520423fec763939f28163f7499b927118be3f447cc89c929de)) (q (ReplayFast.packedGroup 6 0x3fde7328e690afa21fc791927d1ace253419a8ff705a243c4353923d20da334489952079ad634ec9038c9d27ca0c1c840837714ca3c3c74c8f452c9253f4934906f035e53144b4952aa40f3e9c98992a7167a1a641ba943b24fa1d5c56491a2ac93334cb244d1da11e4e7c61b8f37262a42b478c848f1f4e201cac789c91a5634746da8d6b175251349538d79290a2cf41ba87091d3612e48d18e6519ca39a42be885d21e249f2847d39f262a42b478c848f1f4e459c79a908f1cda201c4e48db51ad65134903508f962237d478c848f186e3cdc8478ce11eb63a24ada8b110da6334c84185191d325922adad4fd24d241bc0d7812121063cc4ada5207991e42d6a4692a6a11f3c6472a815b129a359c79180cf14e60244847869b21694e7e98a90ad1e32123c7d3950d1eb63a249a5939f1fda481ca7e8f3120de3e346378969035e368c60c8d2d1ff6394c8b44d2da62a42b478c848f1f4e54347ad8e8926964e7c7f6920729fa3cc48378f8d18de25a40d78d2d079255ac3a791d721fd55ae98a90ad1e32123c7d3950d1eb63a249a5939f1fda481ca7e8f3120de3e3463789690b7606bc6968ab520da48f49898fb119a255ac26c96311a3a359c87089571caa2534ab28f231cd22c6c90080651d013fee7fd90e31392056c6b580b91acd43fe7fd90e31b6a39b44e4815b1ad6359c87f948498df42b478c848f20de306472e8bbb1ace255c84a52079e32123c369855f224e397407f849b0a4a49f46b38d6b0fca3fd4953890b0be63dc46408c7f2aca2b148d1539fa6964c548568f19091e3e9c7ad8e89135e4e7c90389af269654346379315215a3c642478fa71eb63a2481590ed1d8e3a7c6da9637262a42b478c848f1f4e4d2c8158e9f1b6a292c19289af0da603fc68c80111e8a46bc736958f139234746b58eef2c723cd28d7d02b01fe34640088f450da63a948d78a4b064a54346d190ad1e32123c98a8c271a861d3c66a8d871dde3fec8418d791e6a39940ad82ff1f5e344c0068a5e984f4d2c8159315215a3c642478fa71d3e36d47ad89af21da3b1c9cf9313200233647438fd1184e5134a1d8d6aac6f53f4b1b964319b5481e5fb83871a5a49f483794fd0da6157c90391269a5b4d2c8768f8d0da6157c07f91269f1b3d6c763950d183231bc74494fd2c6e336c7299643214a36d472e88070b263fea815d39f135e543460c9315215a3c642478fa71eb63a2493e906f29fa481c68c822120563d6c74490ad1e32123ca86906f29fa26bc93e86d326964e7c9038d19044220bc2af93151f4e16ec83d952d1c1a333c53687a51b6a40ec6ba8e871fa23e3466a8d2d2ad940ae7638099205653949538d791e6a4d54b108e771cda500caff8db4a40f3974a86934b262a42b478c848f1f4e16a424d85251ace35ac5398ff5254e5214a53890b0be636d464792071ee24d248228e65007640847e88ee11fb94e7e4d7950d18324d2c98a90ad1e32123c7d38f5b1d1220ec7758ea706ee00449cf883b262a3c642478fa72b1e503c6a1874f1876361c9448db51af24f94705902f2ca635aaa07d50d1e32123c7ad8e89281e3c64247958f0b863a9c008883b2a1a30649a593151f4e3d6cb0d8f5f1a12397407f849b0a4a588493e8d671ad63cd453994e51fea0264a428ec71b6a1e94a35540fa9fa33e4ab58ec72c6e54ec66d539fa73e26bc9a59315215a3c642478fa70e9e503c7368807139236d46b596391e6a51347d38d6b1b6a0df43538a4b064a4a9ca428d791d3639743ae8e651e1a42bc7a4868121e1503e3a78ea700223bac41d950d1b4630649a593151e32123c7d38f5b1d1230ec6c3940f1b6a35e479a902f05fe35ac8ba818d1a3253f468b92fb2c6d4e7e68e939f215a3c6424793151f4e347468f93131eb63a2481d8e871fa2309c64e944d27ca35ac91c9599287614948cb539f9b6a38dc9cf93151f4e36d48a58ba91d3e3d6c744906f24fa53f47fa8e5d1a314e7e6bc93552c424a2479a8e53273e3d6c74490ed1d8e336ca7e80ff1a314e7e837927d29fa539468c8099113240847635197a0de53f2613d315215a3c642478fa7254e35e49e693552c423e3268ece6d100e27246da8d6b207651347e892a7279a52347ee8e4b991e4112b1cd3151f4e3d6c81792a70e123a6c81a8a2d1d8e4bee876927ca15b3d6c74490ad25f658e46988e4b29f6170c68e8ec7228653f44998c271ebe449407f8cd324e2502ca8655b59c7e2c44a7c4c278b861c04b084d1d9eb63a24ab592711a3a53f46cb8c272a19392e7258f5b1d12502476395b5232e365ca7e55b5a4ba5432b1cd0ad25f63c7c7ad963924e256d47638da1273e3d6c85692fb2c7256d476391e919963384934539fa9f62ca49cf8fdd2bf60ab461e8cd51652368461b8f371fc637148184c3daa1a306404c91692606394c4158dc51df24fec6a18ebd1ec656e41be90aeab6b49c47ad8e89212653f49978f3718263fc28cbce57232e379ab1cd0ad0e024c5497d8fa7091e3d6c744963929f656d49a58c3d215a1c04b1c94fb2b6a54346d18c1926964bec6fc8f1f1c8e50246fe91691fba394c41595fb229a350c77c4c3d9d8e424c2dd94fd270249ac6f99060ab6b33848f995b524d158e6856870123d258e467091f324d158e68568f5b2696332c763896928d5332ea868f5b1d12) (ReplayFast.packedGroup 6 0x3d6caac8ec728163cdc09293671b6a4c4c68e93eb1ad5428e4999124aab342b478c848f262a3e9caac8db5214649f475c93131a3a4fac6b54d1d8dfe2ea468e8c8f0dfe529aaacd0ad1e32123c98a939d214649f475c939f1f4e3d6c74495031bde4a9c6bc8f351be6556473693b719f24f34a7e8ceb110a388ca6b91c91ec616ec4d78e78aab342b475c8f19091e428c93e8def1e6a37cc98a8fa72a064a9c1ba8ac91ade39943ff8f23171a556470c8e23207642b478c848f214649f498a8fa71d72540c9538ac9273e381c8279418aab343d48568eb91e32123c851927d262a540c7d392a7273e381c82789af1ec654b481d93cd2ab14ede6f98e3b0eba4edca758325149606f4880511f9b4645a2851ceb9262a42b478c848f1f4e4c4c8518d6b191e39dca1f93431b69428e8568f19091e4c54a1d93129c0f3ae498a90ad1e32123c7d38f5b1d12187470394fd214642b478c848f262a3e9c989911f1fca3ae288fd3eb1ad5428e6da90a324fa447c78c848f262a3e9c30e8db5214649f49898e65295a4694a1d88ab1ad5447e88f8c750022364481091112695447e78c911f091d428e26f90a29c0f3ae460d925d05ae3b3c79b4eb99eb63a2475c94fd215a3c64247906f273e381c82b8c132a66411498a8fa725be3f447ee94c91d6645846b58c35134e36d275cd39f1c0e415c98a90ad1e32123c7d393131d7244449a58faf04e240844d78fed18ea35aca1f8c5a9f5f42b49cf8e0720ae3ae4888950d1b46306479a840f22d144467218933110a391c98a8f19091e3e9c7ad92671f3a44440088e67066a3cd46c88d791b4e103c7d78e650a9e583c7138db49d7342b4703939f20ae54cc8228f19091e49f475c9315215a3c64247939f1c0e415c975927d2a6641147d3931319c254349f58db51aea3f74a5c8fd09d733f0c9a592832bd23f747e88eb91de154ce78c848f1eb63a2498a952d1c462a8c7b189af2a6653f48e4960520424f949c0838111264baa9c0cf5b1d12388c551952d1ec626bca9994fd2392408473285bb27023a9c0088d971ebe397478c848f262a4c4c7d896051d02543477583771f4e36d462d8d6b11da329476f927d1ace242cab155339e32123c935906f2a663cd2703d315215a3c642478fa726263d6c7448e070e0254b4711909315463d8c77594fd135e304c83791f3287a4d2ca868db50b76368c83d8ccf22d23994a568e531e463bdc6a18d93250d381e9cf90ad1c0e413c98a8f19091e3e9c7ad8e89212a30dc6f88cd71e6e402448792d325c236445fb926729fa4e446da83811c365582804d095186e4e7c8568e07209e3c642478f5b1d1249f4837900929fa3f74af48fd11d723bc29c8d315215a3c642478fa7207630d49c88fd0a12b4e7c8568e07209e4c5478c848f1f4e4c4c7ad8e892696543460c90952a1a368c9a584d90b764e7c8568e07209e4c5478c848f1f4e3d6c7448d6d273e42b4703904f262a3c642478fa726265544732838104e236d479a903b186a37947e88d9f1d995546856950d269613642dd8f19091e55449a5950d0b764e7c8568e07209e3c642478d9120f656042c193e526aa3bdc8568f19091e543460c8da322d2394c9a5858302ce4f946b38e3b12ae4a2c8858e6d29924d7caac5581a15a3064ac08c191b4645a47298cc309b24c548568f19091e3e9c8368e670a7e45d49f294c91fba3f44aab8b2b1ad5554606d8613050e554429f93e500ca5382aa8cc192b0243c4aa881671a2555466d18c1922d25604aa84d6da9fa22146b68c0b1cca0e0413894ad002236d479a8f231b2230d46f28ccf283600449168e531dee350c621912d2515506ea0d92a70f3639dc8605095a4fa41bca7e8d6d270642546ba8fdd20763f4284acdb527d605d46b58f3529ca0abc7ee8fd11de200eca124d9f9b3e3f72ac0ce5d136a560484a506da1e21a9c2d29235247a41b48868f6f123e496a703cf19091e381c72393151e32123c7d393131eb63e5c61b8f3719ae37c498a8f19091e3e9c9898f5b1d12243c9708bf724ce53f4768943b1ad53e5e975906f1f3a4fac7338b1f1b6a3cd42a78de51b4e103c7cb4e07a696543460c8e071e2649aca7b8f351ace37cc321827102ce26d4b4d8ef69e27136498a8fa71eb63a24a7e8d6d18160e041108c5b1ad62cac5558d4c9c0f13642dd9315091e3e9c9898f5b1d124bac8378d3f29fa22146b68cd51c0e1ecc7558e6527d620bc5fb8011044236d46c88f131c1a46dc2f687fd1cb6480484089471cda39dca3bcf2301ba35ba9cfd0ad1e32123c9cf8ef6a7234e447ee50db8b76136486d947698f33d6c74494fd1d8e49a466d8ce118f2358a68ecff5254d4d9ea8180a1254e2b249b351eb8b5233548f5925ea73f3d6c74490ad262a3c642478fa7273e30dc79b8d1d278e53f46098e5d1d9d4f1e72e8f19091e03fc24d852524fa359c6b593c714e632047b88ff50be64a9a68ed39f262a42b478c848f1f4e34749038db51fee59249cf90ad1e32123c68e93151f4e423c9038db51fee1b4c669960b1eb62fdc0088c3b1b22411486f8ec7233a3364aac50df9be2389c3d290de9fef3d6c74494fd1d3e41ba903cc371e6e338498a8f19091e3e9c7ad8e89240e30dc79b93151e32123c7d38ba9289a4a9c6bc9485167a0dd43848e9b1c76468c7fb94351bcd)))) (q (q (q (ReplayFast.packedGroup 6 0x42ac8288c9d21a242e42478f191e3e1b24a5e8de51d0e430476b50d19f0e1fe4489853b21a143066e788d1218132c69a58f5b1d124d44a7e8c132172123c78c9559196254347ad8e8926a253f4aac8e472936336ca5a8c791ac6590c6468f870fb6517c62f4cb19d8e387c2dd90731f922fc46c88cb129f649aca7b83d320c23e2c6f9837121ea41447328b89195532c69a5955920e62fc46c88f5b1d124d44a7e950d265e42e40d790ed1f7e49c473287a5174236d482887c701ba32c27c3cdb51f0e173c9385351a172123c78c8e712ab236ac7ad893326a23b1c968934b2a1a318c60c94c30da644ac6988c8f2816460c1af94452172123c78c912b1a62530c36992d1269624cc07f8f5f105e47d47508cd12c6239dca085445a88a3884751800b1fda449c72e8ffca88b323c9388db5288a4a9c3849342a257530c36992d12a1a3064aac934b1eb64d4476389332172123c895882f17ee00441108fed23ee3d1474e8ea31cee38247058e21206a3a4c60c8da11dde0ca4a7c8e671aa645d48208099286540d68309459206a0264a7254598b9e13248205433993e50caa61d2d12a1a30649a58f5b26a23b1c6d095591c86407485c848f1e323c7c36494fb1efe530c66a91691d0e394c207906128b250242478f191e3e1b2471e9461091e3c6478f86c9281238f465f8cd52ab207246d089330016209c5f8840b1fda48d491e9059240244a43fa8d131a8a32fc6609559039238549d2905a9a8b3b5c6a2875d1d2d3516820879520a211146a25459a14651641108ed71d3a3734a30d5312ab207242478f191e3e1b2475194611c423b5c8ed8445098e41446da8f3f24e1476e6d0910517de414479f927123b636d2a98cb291a3935165f791049c7b32fc6608cd52ab207244998dc51b9a3a8c76b8bf10816416c82c9201274b54646b08e01274a1d7471e8d452a6238f46a291ef2b2554c68f78325149654c2968cf5b26a23b1c49995591c86407485c848f1e324b443698cc1197e53ec7bf94c31d0e520c2478f191e3e1b2466995591b8a373476b8ed928c2416c4138bf11aae416482095191aa638049705483986e3cdc6698da129063f8c8308b292a3a3fb48429129297649c2968ccd32ab2428c5fb82211fda3a749688cd321463a6466990a3044224ccaac957b1cba399c4178ea1044242e42478f192ab2354c6a68c9f1ab635643b694330efe3e2c89885e502b653ea74cce671d323fb41108c371e6e3d6c9a88ec7126642e42478f192ab255ec73b8d531a9a327c6ac876d2866049485490a7165204cc19994fb20c23e2c0ad951d093644d2968d2d11c12383c7eb90411aa23b22842ce43210940d69388db50f8e40d2a08d3f71f1550ce9388db528664a9aabdc335099235329a8c9332ab2390c7ad8e4726a2334c9338f9d2af62fdc6a98d5d20814d4644290b9091e3c64aac934b2a1a45ec83993651a62002c6f98c8f1fda41849a893b5282142e6aac8f5b262a4c4c85c8ec7216a321c44289331882591caac931526263d6c85c90b5190e390c7ce8e671aa650cc6bc5647a69654348398fc91f7e4d940058e691cca3fb4b238e5d2a42558a85acf5b1d1253f460990b5262a4c4c85287f9215a49f2a5ac7f9296942e66d090b5262a3e9c9899559217249f4a2f8db51bb6028498150b9aab24c54a179312a16b4c549899559216a42e4a17927ca16b42d4aac941f273e415c98a93131eb63a2476390ad24fa41bc68094fd233a24cc0d7955900162fc47c98fed1b22499c892964729424d2c6818d0ca33b41cca97934b27ca354c7ce50ada85e55629cfd559262a4c4c7ad8e89273e556498a93131eb6310476390b9285e49f29cfd4fd285e41ba85cc1252171310666a89332ab22214abd90a322f6176c5fb934b26b24f9285acc8f262a3e9c9899559190e1f1ca2690b4a76b3d7c72e8c1b276a428c6208cd32a19549e2f99526aab33d6caac8ec7273e4c548568f19091e3e9c8ce8eb9209e3f7466c94851ca642b478c848f262a3e9c9b38db51eb655647638e891dee56e4a9d4cd999b23f42adcce252b7234248185485a62a42b478c848f1f4e55648ce939f1d72413c7ee9485202a3f42a42cf5b2ab233647635367a62a42b478c848f1f4e55648ce939f1d72413c7ee936724fa3d6c7638e8919b23f4480a953b262a3e9c989943b1ad61f1ca2692a7290a1c2472e90fb1de24192a9dd4fd1856526ca9d8f36a02b4c548568f19091e3e9caac919d273e3ae48278fdd26ce49f47ad8ec71b4240548b48f2f1836306482b955b2a193bc677880111d4e35f275cd0ad1e32123c9b3927d262a3e9c75c90ad1e32123c9b3927d262a50fc9894eb99b6a3ab46b590ad1e32123c98a943b2625520e6d08921081e3f8c8b48c191e6d42161ca9084a6cf4c548568f19091e3e9caac919d1eb63b1c9cf93131cd64d9c7ee904f16524bac68e8ddb27d636d29b3d3671eb63a248568f19091e39ac83794fd2ab23b1c9cf93151f4e520c7ad955919b23b1aa41cfd12906415c75c80111d4e40049a48d7d1cda36d477880a119413ae666a82ad214534766d093031fc642e604c8f36a90742b478c848f1dee3d6c7448e6b20de53f415695591d8e4c5459492eb1a7632948008eeb1d4e0ddc0088edf1ace159c36194832172394c6065367a62a42b478c848f1f4e) (ReplayFast.packedGroup 6 0xf4cad1945705b23f7ca7e54cfa08a1b247ee916b299e3d6c7c48f0717124f3409b92a7275241dc7d38ed71cba0f4ca2b94fd1afa3a3c83254cf9d3e4b8a7efccd5055a3f7a6e4d2eb1b923c64757958922d64bac5d48b891dee37549e68137256a4a9c83b8e4f01823e9c72e893918d231946b394cf1d5a3cd48088e3f0c86350c15d847121e21a9c42e849523de3a4c6728ccd19be33cc16895d8a0233c8c0d080dd2021372674f92e29d5b37942a78eccab134bac75795891d5a3a7c97155899eb6501c9d38f07250a59149758eaf17124b7c77b8c69185a3194ac492e3299e372479a86431c7e560c7ad8ef7280e59146348c6525be3abc5c492eb2b124b8c6e48f351c7e190ca678c9719324a9c8a38f191f22350c6fd8da1098e376c77e91051ace39144da82d11a2a37d48e8914d02ce53f41e98cab217e3c8c72a82bb20d934563218d1522f653f473b94ecab074c847ed952d04e2560c41d4dc98a9e3522ac4ce2517964d34ac49164a5d73d6c75792df1dee501c75f927d25d637246338c652c8a3f749f890451c4a2f2c79b8ed2a5bf501c96f93a7298e40b49a59353280e4b7c9d394c7205a4a147c486c9208a3c7c77b8d471c7641c464e8d472696501c96f93a7298e40b47c486c9208a3c7c70f8e811eae515c73b8c9d1a8e387c7408f5718ca31a47388dc924fa14fc5d48b891dee350c83b8e5d07a653f466a913717ee3a944208e9f299e4b8a838ceaf233e4b8c8bf931318d230b46329457299e2aac93e906f0ed61544a7e907122b6335449987b31e6a44a43ae8fdb1a294d4e9f2935327ca3e2436490451e3e395c5958eaf17122ea49028d671d4239dca764ea185a2296c4f589b528ae53f48bd882f1d4244c46648f111862515ca7e917b1fda454c79c951d121e3e7479a93f52431395ea2b8c2d250a3e2436490451e3e501c9d38e5724fa41bca848dc929fa362c8cf8cd50f664b8c3b5855120e24c648ad8f352c7e4c847ed933b275649fcaf49364a6a74c4c6bc916b1d5e2cac8cf927d25c649d43b58de11d9945ae5c48ba91d8d4d967f69152a2f733541ca91369c3f27146bb534ba80e4b7c9d38dd525c6467c6e48e9f24f93b1e11e8c8d213d4b7e9a892df1e49531e6e894c69fe305149534f37907638dc93e8d43233e4a249758e53010231a479a864f20f137267578dc917122ea42f29076aab314246b75155996632d48aa5325a64a4a12833cdd31646419a992d3251e0d3a267c893c89eb73bec9a85325a64a3e229a8d3511eb63a24aac94fd265e3cdc6098ff0aab3556476388852696387c9338ec6a6974d2c8bd93651be645ac24793529c3f3b1caac8e1f105e2fdc1108e9d2a5e3fcc615934b1be2334c9708d53240530ae0e49558a6a34d4461592711ad6502c98a8c2b26a249c46b58ec7110a55647af92671e3639749a5950d26ca3f247df8e691cca558c7815315aab24c54a6d848f262650bc93e54db9eb63a24a7e94db269655647638e1f1e32459c78c8f5b1d1253f4a6d8fc32802513c615941ea89f513caac8ec7035e387c7d99352a8035004a7d51679a62459ca6d934b1e3234c466b95591f86304c7638e1f24d6418476795872a3a2c7c72e81c3246a5584ab88271266d459ea7d81af2b9a4d449388d6b2ab2519462f544f9d8e3d6c74494fd29b64d2ca27916720c1507eaac93511d8e0f2455a8e9d2a5e466aa6dd4db1d8e55647e48c1326a2507ca7b848f1f16059c9388c5f28ca35aaa6dd4db1d8e55648398bf11b22002c6098ce12a1a447c72985bb26a249ac10e90ed2ab23b1c839882728b241ba876c48f1e3253ec0d790ed1f8249c47db8d6b1a76272494654db9d8e5564839882729b6123ca2c906ea9b73b1caac8f1920c253ec0d794da9d8f4d446d58f5b1d123b1c6d08cb12a1a3064a4d93512ab2390c781549ba9fa526c66d914322ea4cbc852910b1ac631e44ab8ca9252e1ed4112911d24d6495a721d5591eb63b1c9a88e431ad64b347ad8ec71bb6028468e52cda59a1b4ca058f1b1efe3c64939848e9e3733543d99136a59b32c49a58f5b1d8e502c2af8f5f1d564b34292927d1e363dfaa05c82f26a255645ce80a32335390e7ad8ec71bb632c49a595591c8654346d093151f4e123c78c8c2b24e20264a0595310142433469894fb1c8a40740e48cd50b521b4c746907498574d44996955899633d6c7638e89186e3cdc6588c371e6e3d6c6158ec6996353f46588c8b26a255646b594651e59322e6458da11bb63f8a996cb9d285e3cea645d3151f4e123c78c8c371e6e322ca7d8343014241849388121265932c6aac8f0326a34d446588ce124d242e42478f191eb63a249a894fd196230dc79b8ed129f6552482a8e77191a304c6d58ddf23063c6486f8df119ae513c97090611cce37a48cc50df9a620d7c86f5055a0aa552485c848f1e323d6c744935129fa32c473b8c9f2172123c78c8f5b1d124d44a7e8cb1186e3cdc76894fb035e556470f95cd12d234c4a5093f71c2626bc7c58e6d1e622eec0ad90e0993f49c49538c9f21564d6482050ab9a62121c64790df839e42ca82accb1186e3cdc7ad8e8926a253f460987f91d9d5526aac90b9091e3c647ad8e8926a253f46588c371e6e3b44a7d81af1be2552470f8e710386209c2c8905529423ecc86f952f1cca2e844b490611cee)) (q (ReplayFast.packedGroup 6 0x37548038f2519de404c4b48f64a97b4e9ca5e94fd23d237647924fd99c9647cc82290570d923f746ea93a928864ad48038ed71c9e318477b8f2507ae563cad191171fb220ec17696211bcb39cc79a8de521b1392e3e38f89274e1b2472592b49bb3376480354bda6a22a0c64b8c99254e4b8ca5e95e11e4a056cac785c30e023b6c41d8eeb23623a4c28c96131dde39946c18f349cd747a4a7e51f3a4e63abc73b8c8f26853f7e7ad935124e63abc8f892e31cee3afc3648fdd1f1237549d48f071dae515c8038f252b46074c7ef94fd19de404c9c291f327593f7e1ca8fdea18b4b8c73b92731d5e1f1c8628f351cd63c6485d91031f121b24827955921763e24364904f1cee49cc75787c7218a3cd478c8cfb1b723cac81d93431dee359c37f8c611c7e2c4482294b3205a515c1eb815b05a253f474894311cca51daaaccd8b20a65564a128e6501421ffc7918fdb205a563c7af9045065243749398eaf1cee4d0a7edd0bb1f121b248278c2d250a515c9908fdb20de53f44428b8d27563ecc4d78fed2a8e499c9d65103a6a24b8c7839457207642bc79250dda4e63abc3e38e7718c23bdc67d8f2b2c42359c72e838721b93d7e64786ff216152ce70b802505b252ccadb50af9cd641bca7e82ad24e63abc9718e771e56397497c90af06fa3fb47af4db98ff23caa862cc6518d2379451690c51b72440a939ce7724e651d493e93eb18d231948cf92e3230a49cc60793a71cee51d493e915b20a642ec7c486c9209e598c9f58c311ded46168c28ef71a763cd46f28a2d218a36e47664d3b9eb64d4469d8f6b1e3e5914364966329823e240c6874f1e0e515ca7e86d319aa3fe479292af002236027fccdd504ae3fe46448ee2a9835304698518598ca31a485d94fb1e6a28b46a44c319ed630c46168d3b2c42070c41d903b277240b49429321230a3f6c76e4c0fa6a23d6c9f58f0728ae30c4616947524fa49cc73b90bb1d7e41bca7e903b1e4a329460793d727d651d49aa8d4f194a31ac63290bb1266400441d8eeb1d4e0ddc0088edf1d563bdcb10928929f6415c72993a326014f5e9eb8933200258147758ea7262e0ddc00880a122b63b7c755929f2c8a3f749d19044a7d73d6ca3a927d24e639dc85d8ebf26264faca81943b1ab235d47ee904f27ca3d6c85d92731d7e39dca3a927d26264faca81943b1ab235d47ee904f208a34fc7b5915d0d12588477b53e5a7ca353c6a98ef713923504822874f1b0e0634ab686892732233c20290bc9aeb4d44971931321763754b31917f2246456c6ba8d472a164af497b9317018253f4b0294791e4a3e2482986c92bd2413cadf8cb719723e7a6acd43b2a064c4c9f5927321763c1c7c493a70d9245fc82790451ab23dac0c68d3f21021a24b108ef6a8774c4c9f592e328ea49f49398e7728763c1c7c493a70d9237548bf8f1f2cf23cd46f08a2d1d9950ee9a88e7724e651d493e931327d6540ca1d8d3f25c63ec485d8f3d1e3e413c79a8f6b031a501c9718a2d1bca37547665407a74e501c6ec8dcf1e4a4ee441d8eeb06ee566477b92591d01501e5168de51d993cf67ad8ebf0d923f74b31912322b654246ba92f7262e3b5c6048c0729fa32cc65a95e927063cf2a1dcf5b25c63afc69890451e6a3f746f28a2d1baa3b32a81cf5b26264fac9718fa728ea49f49398ebf2a064a9ca1d93cd2c8a3f74a0390bb209e3294971927d2a0635e49aa91191076588477b54079bde3cd2a1dd31327d64b8ca3a927d2a063e9c953927326a24f3481d93a71e4951d6a3a943b2625378e71f8de29aef448c8ad8d77028a3744693902d055e4c5a85dd0bb1d5e39dca038b891156323c85850bba33e42ec93e901f262650eca038fe51d5d407ea03901f28ea3aba85dd4070c3a4b8c232876b09be42ea95acdd5026e4ad40ed909ea80f3d6c75f94071dee4b7c9758d3b07ca533c97184652a46385c16c93b908323bac7da837725fe3d6c96f8ef725d60f94a9193b91dd60ddc20c8fb505b2385ca6792e31a76501c8b78d6f1dee4b7c97583e52a464ee4775916f06ee10647da82d91c2e533c97184651a76375473b8ead2886418472780c103b639cc913918d24fa1b0c4be93991ea535beb228f191e6a153c6b783751ce61fbc48f93e51d0239dc8408c9d155639747ab929f24f935be971854f08ca39dc6b752ff9a62411478c8fdd25fe393cac452ff9ce639dca2192270182076c93e918d0d86359c4309398ab1339dca214e739ce603748838a531e45548e7ad94cf25c64b7c77b92eb07ca501ca918eeb2b1245bc97f8dcf1cee3ab297fcf351e3e59143648ed71cee4ea2ac4cf5b280e3afc82286c91fba3b5c73b93a8aa473d6ca0394cf25c6373c23292eb25be3afca918f5b280e533c9718dcf08ca4b7c77b92eb07ca562493e876b1cee4bfc75690531ade440c76b8f0706ea37843648f91254e3c7c73e915b1f4e3cd49db9320aa4741143648fdd1f123b5c78385092a464ea422c803324ea40346b993131b66311c61690c3254a131c98b4e7daa1239f42a88d8b1af2456c78392a5264156269758aab25d62cac9f24dcf9eb637546e78f911dad533e8cf92eb9eb64b7ca038ebf1d5e2ea497594cf1eb63abc5d48b8925be56248b58dc91e3e1b247c48f071d1e3a7c9754e8fa5c64f3409b92a7275241dc7d38ed71cba) (ReplayFast.packedGroup 6 0x36d47c48e210fb6517c7838f2518be36b43fc946f03923fca784cef91f123c1c7928f091e323c0c0e48f691f0e1794b0694faab773c649a88f1f0d924be47c48f249ed338747b48bcb2b753c268a98f091ec654b2784cf1923e63c7c3648f092a524d1a6d6c00b104e3d8c6d64f199e3247ce24791f326a23bdc8628e9f274e3c948cf95571d5d3bde77b92731d5d3bde77b935121763a7c803803b1e4a3e24364904f205a39b461d9313287e4d448038e6d1d3e00ec81690bb1e4a3e24364904f18763e9caa993131fbe49f49418d8d1d124bdc3d2906f1f0a53f261dcfdf18762fdca34925ea00f4d4474f8fdf2176401c792902d1f121b248278dbd1d8e3e9c77b8c3b28d22fdc92fd25f232d3b1e5d493511d3e554c85d90071e4a3e24364904f1fbe3b1c84f9077254e318472e8ef70e9e35dc0d793769aef4d4485d8e9f1e4a3e24364904f1b7a3f7c6bb946924f9401e6e89006a2ab4e147a591549d3f47cc74f90c528ae4e9c7838fdd1f4e42ec75f904f1e3e329493e8fdf2232170c41d8eeb0a3249cc7578d792a4e39743bf8d6702b6420c3a78ef69af33f7c6468d791b0e3bdaa93d527243631f48595457a1763afc8278ca528ae49f4a848e6b1e0e362c9dc92731d5e3f7c73b915b1812301c7a5841905b23c7c862906f0b8647a4a7e91d318ce31ac98387cb2a7e359c3bf8853210e422c7208e5522a1421e8e69086a3a7456c9418fa71b1a474c8b8930524de1f2c7d5953f1ace1dfc4298ff5254e05148d391cd1e51469e48591a69cd749f494190bb1d7e413c7ef8e7724e63abc7ee8fa71b1a4bdc8378e6a9fbb42ec75f904f1fbe47a48cb4ebf9eb649f48628ebf1fba424c9898d231f4e3f6497186c92a123b5c7c48f0725063f7c83794371d5e363497b8e8929fa4e0c8e44d8d9b1a0abc6dd8d2728423fc2849cf5b1fb24b8c3648f891e0e431475f8fdd24fa3f7c8cb9093286e3a0c9904fd99eb61b247c48f0724fa431475f8fdd1fbe15447ec90571e7932967ad927d218a3f7c75f90bb1cda3294ac78f5f1d5e413c97186c91fba3f648bf8f8926263c1c82bd3212126465aa2bcf471fbd465ea2b91969ebf2f2c77b4fdfa18a4d447ad8fdf24e63abc75f90bb1ebe31846478ef720ae34c48228f190d923f747c48f252b1e392c7ad935124e63abc7af8c8f1fbe41143648f891e4a3c1c75f8fdd191a3c847ad93511fbe49cc7578f5f191e41143648f891e4a389473a90bb20ae563c7838ebf1fba34c477b8c6118d230b46329119181a45947298b1124fa3cd47419079264239947b24f21a6263e9c6bc96792aa64a9c9d48e1f028a374c69382b91e4249f42e282af25ee4c5ca7e8f6d2391392e97187c7026e510c6ea8e4b22fe4ea4727883b08324c4c76b96211f6a568c16c8de49c974d449398eaf1c9640ec88c8f249ebf3d6c9a88fdf24e63afc85d8f5f20ae34c482286c91fba3e2495a8f071e4a4b8cac78e2518b24d447ad92b525c63f7c7c48f251c4a563c78392731d5e554c9d48ed72772459493e912322b644f43d28693262e3cd41578c1929c944f69398eaf256a4b8cac78e252772459493e913d1ec620e47968fb12aa64cf49ce8f1898b33e9c616911922ca49f474193210f4a3d9289ed553227a427c90d92a703b6316499c87151a4d4e769398eaf273a2ea463f8e3721fa4f3c1ac8e811e46051408e91a2a2cb164c8b252b5a4e63abc3e392b49fbf49ccaab8eae9fb315448ad4e89a506348c8ad9316a60b4c148df92831d1151a671b94689ebf47cc9398eaf1cee3a7c7af50c5a3e6517ca4793129ebf49f47af8c7d2cb547ce97191f326a2431478f86c91f123c1c7ec9457217653ec9718d311fbe41bc81d94fd23d23c927eccf5b26a2431478f86c91f1242eca7d92731d5e4b8c3e38e771f4e3f648f892e29fb334c47ec94bca18b4d448628fa7262649cc75792e30f8e39dc7c8942f24fa52f462e8c8d254e3a6c1e283751f0240ec06985fd0afa40a48ba91a3215e4d4478c92731d5e3e9ca5e8c8d254e3a6c3ff8f23145a3cd4732903b1dee47c485d904f208a43747d391f1208a42ec82792731d5e1f1c73b8c5d18c232346bc92a71dee353c6a98e9b078a43ec1ba8f811b7240ec3a780d30bfa15f46c5902922ea468ca598b3d205a4bdc8f594fca1bb1d3c792958f21b942be59e86c91f123c1c79292f7215d3e467ad92e3218a47c498992731d5e1f1c85d8ebf22fe3f747c8904f208a4e9c7ad93511f4e49cc75787c71cee3f649398eaf1cee4d0aa5ed2731d5e39dc9a14fd998c232346bc92a71dee353c87d903b0e9e3b5ca598f24a3e349cc7578e77191e4d0a8bfd17f256a3234b3c50c59eb64d4478c92731d5e4b8c3e38e7721763afc862927d23e23f6497190c524fa47c478c8e7721763f7c82794bd1e0e4e9c8298e7724e63abca218e4f1baa1f1c80392b51dee40b4630874f2b1e0b6470b94b32772371c20c90d91f6a39caa5ed3512176431493e92e31fbe413c8f892731d5e515ca5e92e3218a49f48f9945721763f7c82791f1192e32649538c65185a31a49398eaf0f8e39dc95a8ef718c21d3c6ec905307ae57841eb8f19126647aca1886431e463cd42f78d48abc353f4af08cef02b6404c4b481af2756573486d93ac9bb34d449398eaf25c637548038f251cd64d449398eaf25c6))) (q (q (ReplayFast.packedGroup 6 0x3f5c2e79162a8b3516441d4db5a24231b46da8ef91b523cec6bd8ba91f0e41de2f293f920ed524ea4993510d923e24b228f251cea31c4731883b1c5237e4a1791bb1b52009473b9343288e4cb46a096209bf331c47148e63107646ec6d48f3b1cee4d0a714ce292b7a398c41d8df91a62335c8dd8d43236e17b4b065493a9264d443648c711f1259147928657223210646d48fd4a927524c9a886c91f12591479291211ad23cec5d4965b1f0d524e69893510d9231c47c496451e4a3874731912110763d8c6b491bb0016524c6c38fd7237930de61b95bc9c5338a4aded5bd20764d7aaded5bd21924d443648f891e493af601081dd1f61457e156915f1d7a57fc75550c99cee432449987011b56377466a8c1b055a32d4659935f279a39d49a886c928864ea488b8dd51c9e055476b94fb19fe3f948c18e171afa31c4649883b08323ec48da8fb51e0a47f479d84692402441c7d291ff13864b3a66ac2ad26be4f346988701126633546ea813700423ec479d8ebd277d37569a886c927523b5c70b8feaa1934324a7d935f1baa4d4436491551836187473b93a91f124c9476b8f0728123ab40e9945123e637cc76e89af1ec654e28aad0c91cee39449a886c927523e2476b93251e0e4552864ce77222f1c042e18cb519664d7c73a93510d92510c9d48e4f1dae385c88b883b08323a9c8da8fb523fa13642349107219247fc8ac8d61129a4b3aadecc6d2b794cb6996927118be51946b54fb1a0323ec2aded6452b7a4d443648f89264a3c9470e8cb5196656dc41d8f63236a002c0e48ff2abff46ec5fb4ddb9bb61dac79d8fb108ca57fc7668e811bc259e2b10d6211bde47ca647ce77191e39d46d48d6b1e763ec4a17944724e2351c9cd9226991f323c4558b5321614d0e6479342ab6f3874adb55bd9cee4d443648f892c8a4c947838f252b7a53ec97c935f1d8a56f4a7d92f91c3a4d7c60c932f1b464be470e935f1b52318ca378fbb039213646ed84c7013244147f98e45104e102c90094591ab6317c8cd8fb11d363a02997d32f28de3eec0e480991fe63edca2c88269d8b3b14a7e94ed22923be46b594651e5945266d48d6b1e7650bc93889b9229153b65a994eca65f4cbc6318b9d1f6d318e997846529da3cec6b5942f24e1306660c8da318c636ac9af917526063eec9358eb3265e442a7ddd2f929fa51bc7dd91bea607376c98155bd996a32cc731883b236a0724b06510ba21656f44a29182a607131c981535fa6be4994711535fa6be591270fce1f2615388e711906b1ece24cc38082ad26be504cb228d69196a32cc73b93510d923d1c9d48ed71c2e35f441d84191d2646d47da91fd079a11a49fb8d5d220e54648ff8f3b27ce34f469c92cf1c0638049608d53237625345a58ac721ee5a3a711ce7726be4d443648d311c464d3466a964527523b5c70b9030a69b32d46598e7726be4d44364934d1ad259149d48ed71da6524c92e952d10764e148da4ed3a69a4d443648e7726be59149d48ed71c2e1c046988cb519663b4c41d8419236a3ed41e68469220e355c9f3938524ba3c746c3930e9c474d443648f891e493d9e380935f2826591465a8cb31cee4d4436493a91ece3b5c7118aa32a5a1f2c41d84191ec646d47da91fd135e13641e6937b29be441c6ab8d39271135766ab8d5d220d504eb229413055a389465a8cb30e024d2441d84191ec646d44d78fb526a21b247c48f071cee4ea476b83cd08d24acc88393f72082355c79d8d6b1f6250fc9388e81028a36c461c93292a1e4aeaa09d4132c894fde9fb8f8b114a47fc0ad8fe529f5504e6598cb51c4a4c94adb883b236a3d8c4d784191f6a1c0473b93510d92504c55185bb25664ea476b54139cee504a959c3cd220e2a1ca6f5413a6a21b247c48f07264a4acca0950419126248c82055b78e0254b4adb940929f541ae9a886c91f123c929a6ce7726a24d7c3649645269a28dc7c4932520d63c1c41d952d18254d3673b935f26a259149d48d31196a32cc364934d107646d49a684191f6a3bac41d8e251dae0f3423495bb23763e8471b515598264554a964c139826504ea0994fc9e3b4d7cb2293510d923e247838f1d250a53f27b3d32526be591478e92b329f94976992935f2c8a3c7460994fc9af72e2479d530b847a4c2aa04d40924ba35ea942d6450e024a149a886c91e8e33bc6098f671af64d1cadb957509b2106423490c89e3b4d443648f891e0e4a1478e91bf2766419c60c8f7726154ace60d92b31af6374c36b942c982733bc60992991af538de71b8d4322de4a248f98e53196e369c60c9168a6bf4d7ca47930cacb74fe4b2d53259e324c9294ccf1925323d6aabacf5b1e3255d265bcf19196e379c78f86c91f123c1c670950d26ae3beca7e931f2a6e3c529cbcf191efd591678c96451eb530266049396a3e747cc8304d319e3234c29a8cf191e3d4c8e78c93229e4b3c949a84f8ba3e63e2aa7dcf1929f53b5e76b8f5a9f0f36d47c39271193a13249f3535fa6be39b401d8f029cdb4d7c736915326a23c649af8e6d1e3e1b240e48f891e4a38747698f630016363a8a9cf191e3e1b248a98d7f1ec6477aaddc93b00e2441a9afd35f2b763c646988e771e06323c5d4909eab7756ec7a38f1926a231b47288f1f0d9239dc7818ba9213e41dc6468f091e324d447818f1f0d92) (ReplayFast.packedGroup 4 0x30de7c48f249e8f3d1cade8c372c224d443648f891e0e0ab466993172b7a0ab4380893319a637147f55317a62e586c9cb4dc5ac8a37147128ebd189558467a395bd186e4d443648f891e0e0ab43808cd32c225914ade82ad0e0224cc6698a3d18be5914ade8e51055a334c617903117ee00447048dc51c4a4b847538c4b066a400470f92c11eb63cec7428d691d5e00846224c5f98be542c6e28feaac234c5c9cb96111e323dfc36990a29c3f591409b8e1e9d7b3af46b453c9a7924d443648f891e4a56f4b22952d1ec626bc5518df126a21b2473b93a91dba3b5a8b9d1732c894f269a886c927923e2478353c9986e59149a886c927924b5c8df93171cfe53f296bd645186e33bc96b4e519ca25916b22949320763c0caab9493ac8a524ca7d93510d923e24792912118da4efc6b4944d1df244846b48c8f2b7a36a48908d69289a38749a886c9279234c46a18e67264e20ec9fd8e7722924cb46ed8c089a8756f46a195431b5235acad693510d924f248ef883b28b2378c93891f324d639dca7e8ddb237d3be677c94651ad54efe6da93be9ccf56f46b48e67163e47cc2a7840f2a355136232944d1f621c24a4683751f02567474d4db5ab7a36d42328e1d224236a479d93231fca2ea466b8d4320ee317c487945923be4c9c695882723de)) (q (ReplayFast.packedGroup 1 0x59129e4d3c926a21b2461b95bd2792365c9a886c91f123c9261bcc372b7a5914156870126a21b244998cd31e8e34c4a31915f22e64ea476b8e171fd5) (ReplayFast.packedGroup 0 0xdd11dce4f226e8d3c91ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040000000000040180010000008000040480000000040401800400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040000000000040180010000008000040480000000040401800400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
    exact eq.mpr (j16.mpr trivial)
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
    exact eq.mpr (j4.mpr trivial)
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ _s 23 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [5,8,34,47,48,58,66,103,106,114,135,160,175,176,186,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b23,b24,b29,b33,b51,b53,b57,b67,b80,b87,b88,b93,b117,b121,b128]) rfl
