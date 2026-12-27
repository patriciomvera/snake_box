import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 64328208916533)) (leaf 138003407855771)) (.fork (.fork (leaf 95111044505613) (leaf 140202833862863)) (leaf 599))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 43433863553039)) (leaf 55253571)) (.fork (.fork (leaf 4522451) (leaf 4440525)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53332555800609)) (leaf 55401045)) (.fork (.fork (leaf 453979579121) (leaf 4538775)) (leaf 4268551))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1238016210762704572061983604852)) (leaf 4309351)) (.fork (.fork (leaf 4588027) (leaf 473711993635)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 41743278143)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 31339772813353) (leaf 767577834835439091427274276902)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 42817151055) (leaf 100615985504407)) (leaf 639)) (.fork (.fork (leaf 53332690018391) (leaf 4571567)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 452637237995)) (leaf 4407703)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 5021876)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4587983) (leaf 134702859460661)) (leaf 101717107974313)) (.fork (leaf 458543538941) (leaf 4522487))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 732911281978507899821858521096)) (leaf 665)) (.fork (.fork (leaf 136901614280873) (leaf 46574649350)) (leaf 54122937))) (.fork (.fork (.fork (leaf 673) (leaf 29139004497941)) (leaf 45501833335)) (.fork (.fork (leaf 141304358969569) (leaf 132506252353737)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1134023806189564056888371396682)) (leaf 4424169)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4522395)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1148880900271092483464258715728)) (leaf 123709622509769)) (.fork (leaf 69826572574823) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4456937)) (leaf 4309265)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4424089)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4522393)) (leaf 45631544647683)) (.fork (.fork (leaf 4588017) (leaf 123709085573321)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 62129722662957)) (leaf 132507192058031)) (.fork (.fork (leaf 4530727) (leaf 113810124972175)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 56154801)) (leaf 42336097181701)) (.fork (leaf 48856629288) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62129856700463)) (leaf 85214231748619)) (.fork (.fork (leaf 138003407790235) (leaf 107212249784323)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4489629) (leaf 4555249)) (leaf 4522397)) (.fork (.fork (leaf 53008689) (leaf 4506057)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 827006209981051255601953849358)) (leaf 35736342732817)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 827006209981051255601953849414)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 51132727140421)) (leaf 436126442177)) (.fork (.fork (leaf 437334549187) (leaf 4456849)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 57252663)) (leaf 123709622493385)) (.fork (.fork (leaf 107211712913411) (leaf 141304224686305)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424193) (leaf 53332555735117)) (leaf 53332555767885)) (.fork (.fork (leaf 53332690018337) (leaf 4309321)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4538781)) (leaf 66528440279095)) (.fork (.fork (leaf 4587981) (leaf 86322064891931)) (leaf 4522391))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4440477)) (leaf 103915996995637)) (.fork (leaf 583) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1119166712108022117865006071876)) (leaf 4424149)) (.fork (.fork (leaf 139105067245789) (leaf 4358445)) (leaf 4473301))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 72019286777859)) (leaf 61026049810447)) (.fork (.fork (leaf 69823216672815) (leaf 62129454243913)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 226)) (leaf 99517413531813)) (.fork (.fork (leaf 58203051) (leaf 68727732084829)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4358523)) (leaf 62128917192777)) (.fork (leaf 4473335) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 141304358985967)) (leaf 72019286728707)) (.fork (.fork (leaf 58384665) (leaf 127005338443943)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 85214097530899)) (leaf 4260177)) (.fork (.fork (leaf 120406926319643) (leaf 106115288703129)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4571565)) (leaf 58384717)) (.fork (.fork (leaf 127008828317795) (leaf 66528037642313)) (leaf 4538755))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4522453)) (leaf 95115071070253)) (.fork (leaf 4555177) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 136904298930389)) (leaf 105015105871919)) (.fork (.fork (leaf 49796268086) (leaf 4489713)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 119310501748873)) (leaf 52822711)) (.fork (.fork (leaf 14844279480323) (leaf 4588033)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 440556167885)) (leaf 615)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 649)) (leaf 4506085))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 762606125262424593148619816980)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 118208171548823) (leaf 86322065875085)) (leaf 48932092846103))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 130306960662733)) (leaf 4538783)) (.fork (.fork (leaf 4424177) (leaf 822053844696854088489839919116)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4440541)) (leaf 439079592649)) (.fork (.fork (leaf 66527500738601) (leaf 119311441666201)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 123709890863261)) (leaf 4505993)) (.fork (.fork (leaf 647) (leaf 4260209)) (leaf 4325657))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 52642485)) (leaf 111610833232003)) (.fork (leaf 53959077) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 58384657)) (leaf 4391247)) (.fork (.fork (leaf 141302345490653) (leaf 4325753)) (leaf 4440493))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4309289)) (leaf 53331750412361)) (.fork (.fork (leaf 68727060930605) (leaf 130304812884013)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 132506252353681)) (leaf 5014110)) (.fork (.fork (leaf 444985893593) (leaf 55040553)) (leaf 4243739))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 26)) (leaf 140200686117039)) (.fork (leaf 105015642808479) (leaf 62129856897103))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 54319569)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 445120127705)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 54696447) (leaf 931005867666333557035696324664)) (leaf 114908697059469)) (.fork (.fork (leaf 136904298930329) (leaf 53332287348761)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 34638307647519)) (leaf 54876693)) (.fork (.fork (leaf 464852542219) (leaf 124806046703747)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4538779) (leaf 62127843434573)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4497955) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4342033)) (leaf 458812007165)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1218209169838954549289179250796)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4309295) (leaf 4342045)) (leaf 66526426865737)) (.fork (.fork (leaf 57105189) (leaf 47380054034)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 51132995575837)) (leaf 141304358772929)) (.fork (.fork (leaf 123709622509781) (leaf 141303956119769)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 1109252612881106658073752371264)) (leaf 141303419347153)) (.fork (.fork (leaf 4210951) (leaf 4473257)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4587991)) (leaf 4391241)) (.fork (.fork (leaf 130307497500845) (leaf 4292973)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4292893) (leaf 4489647)) (leaf 4325661)) (.fork (.fork (leaf 128106594902153) (leaf 4260113)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 48933972287513)) (leaf 99509627953173)) (.fork (.fork (leaf 4473267) (leaf 106115557138605)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 53926305) (leaf 66526963769429)) (leaf 62129856913457)) (.fork (leaf 59928820162629) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 55417431)) (leaf 455456154355)) (.fork (.fork (leaf 66527500754985) (leaf 4555237)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4391293)) (leaf 127008023060679)) (.fork (.fork (leaf 136905775308983) (leaf 437468783299)) (leaf 44532435656717)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 65428391780451)) (leaf 4325759)) (.fork (.fork (leaf 141304358985951) (leaf 4243781)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 50064736314)) (leaf 85214231765019)) (.fork (leaf 85214097530891) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 54628696190)) (leaf 4210967)) (.fork (.fork (leaf 4243837) (leaf 96211495673871)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4374829) (leaf 101717107974297)) (leaf 4522491)) (.fork (.fork (leaf 4358441) (leaf 980510172086854270676569718796)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 693292364427837482149534138376)) (leaf 57731273482279)) (.fork (.fork (leaf 58384725) (leaf 66524279119897)) (leaf 4489627))) (.fork (.fork (.fork (leaf 58384741) (leaf 127008828350631)) (leaf 4555235)) (.fork (leaf 4506001) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 470624609051)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4292987) (leaf 438945358537)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 42951385169)) (leaf 40669405231)) (.fork (.fork (leaf 50601672770) (leaf 57629541)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1183547452611514839356069363806)) (leaf 4522421)) (.fork (.fork (leaf 4571573) (leaf 44535522664463)) (leaf 4211047))) (.fork (.fork (.fork (leaf 4588005) (leaf 861672761804897222335639683100)) (leaf 47833655336967)) (.fork (.fork (leaf 4424133) (leaf 585)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53188935)) (leaf 68727329169461)) (.fork (.fork (leaf 53565813) (leaf 53328528744465)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4211039)) (leaf 140202833862815)) (.fork (.fork (leaf 4211071) (leaf 141303419248833)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 69825498701903)) (leaf 4456887)) (.fork (.fork (leaf 457201197817) (leaf 53025075)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 40266702889)) (leaf 653)) (.fork (leaf 655) (leaf 131403384971311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4260217)) (leaf 4440461)) (.fork (.fork (leaf 44964896879) (leaf 4227369)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 127008962797667)) (leaf 443509318355)) (.fork (.fork (leaf 4407767) (leaf 836910939368709853920291733522)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 47782756376)) (leaf 139100905971885)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 46734412161093)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 1049828770395719859609753681960)) (leaf 461765157637)) (.fork (leaf 4538777) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56335047)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4489697) (leaf 673482905652448238364382052364)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4227393) (leaf 140200686117023)) (leaf 4260161)) (.fork (.fork (leaf 4522497) (leaf 7129)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4292961)) (leaf 464718308107)) (.fork (.fork (leaf 140203907735727) (leaf 66528440164409)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4571523) (leaf 35738356146207)) (leaf 55056939)) (.fork (leaf 55073325) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139104127590573)) (leaf 48933703852101)) (.fork (.fork (leaf 112706183635021) (leaf 61029808201775)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4276485) (leaf 123709622395033)) (leaf 4309253)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 464584073995)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 472235418401)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 141304224751841) (leaf 577)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 435992208065) (leaf 466060649233)) (leaf 130306960629957)) (.fork (.fork (leaf 68727597867061) (leaf 140204577906811)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 141304224751857)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 136903762043093)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1025081454921766890906921844766)) (leaf 136904298930377)) (.fork (.fork (leaf 31339638497305) (leaf 87421711769627)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4342021)) (leaf 57645927)) (.fork (.fork (leaf 136905641205941) (leaf 1208304440598833875863278780520)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4407775) (leaf 4243717)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 51272843340)) (leaf 66527500755017)) (.fork (.fork (leaf 4440533) (leaf 114912724066501)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4555259)) (leaf 69827243532351)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4358455)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 688339999733882083300511727622)) (leaf 105015105904807)) (.fork (.fork (leaf 131403384971431) (leaf 125908377215173)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4456857) (leaf 124807791796355)) (leaf 105015105904687)) (.fork (leaf 96218744217647) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4260121)) (leaf 134705007239381)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 53332287348821)) (leaf 4301323))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 132506789388489)) (leaf 4407719)) (.fork (.fork (leaf 29138736029701) (leaf 657)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 96210421899279)) (leaf 4440531)) (.fork (.fork (leaf 137997233119323) (leaf 43433863536647)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 450892194535) (leaf 66528037642341)) (leaf 61029942616163)) (.fork (leaf 4243835) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 51129237069837)) (leaf 4432411)) (.fork (.fork (leaf 134702591025205) (leaf 1267728283084220674327277469824)) (leaf 4424093))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 4374817)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 53332689936415) (leaf 4465183)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4538829)) (leaf 139103053652125)) (.fork (.fork (leaf 53330676293661) (leaf 85221748859011)) (leaf 55433817))) (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 708149458509379421723259224078)) (leaf 4210999)) (.fork (.fork (leaf 631) (leaf 47832447000599)) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 141303419363537)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 105014032031887)) (leaf 4456945))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53385567)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1129071441495734758279226654792)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 53328528793617)) (leaf 29140078370853)) (.fork (.fork (leaf 53795217) (leaf 141304358904033)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4374809) (leaf 130306960629963)) (leaf 56628003282983)) (.fork (leaf 99517816021045) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4243757)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 72019286745091)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 137997233135739)) (leaf 58006419)) (.fork (.fork (leaf 4325729) (leaf 34637770743847)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1247918824308831417896466317432)) (leaf 4407759)) (.fork (.fork (leaf 44535388905489) (leaf 58384737)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4325659) (leaf 139105067032699)) (leaf 114912858317001)) (.fork (leaf 931005867408065628105368862776) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 62127843418185)) (leaf 4227449)) (.fork (.fork (leaf 4276601) (leaf 53331750395921)) (leaf 4522465))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 478275953455)) (leaf 114912724066449)) (.fork (.fork (leaf 4374813) (leaf 136904835899561)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1143923699357457876775989264462)) (leaf 48934106603603)) (.fork (.fork (leaf 64328477483107) (leaf 4268551)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4489645)) (leaf 250)) (.fork (leaf 58384761) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 792339658304644129070137147424)) (leaf 101716973658265)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 14844950634499)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4489709)) (leaf 56171187)) (.fork (.fork (leaf 131403384741935) (leaf 125909316690019)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 99513654517813)) (leaf 68726792233005)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 34636696870927)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 990405230067978467210733617168)) (leaf 851768033450251791294591041608)) (.fork (leaf 141303956250817) (leaf 4276487))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 901291679798411096616602468428)) (leaf 86322065793051)) (.fork (.fork (leaf 56548065) (leaf 53332287299657)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4243787) (leaf 128107668971721)) (leaf 4440557)) (.fork (.fork (leaf 123709890896077) (leaf 54499815)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 26941189365801)) (leaf 52229017165851)) (.fork (.fork (leaf 99509896388629) (leaf 69823216607263)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 57730333745221)) (leaf 56892171)) (.fork (leaf 30238247673863) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4555189)) (leaf 35737953558581)) (.fork (.fork (leaf 17043571204103) (leaf 42334217674757)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4358503)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 58022805) (leaf 4489631)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 128108474425541)) (leaf 62129453998121)) (.fork (.fork (leaf 4391295) (leaf 117110136348821)) (leaf 4506063))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 85222151577731)) (leaf 136905372803301)) (.fork (leaf 16079734143533146123) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 55810695)) (leaf 4309317)) (.fork (.fork (leaf 47834058006599) (leaf 15971647750865510403)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4325757) (leaf 95118293082253)) (leaf 4358525)) (.fork (.fork (leaf 136905641238745) (leaf 30239724199943)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53689057392)) (leaf 134705812644067)) (.fork (.fork (leaf 140204578660475) (leaf 4456841)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4571561) (leaf 1084509830141125496230477217846)) (leaf 452368769771)) (.fork (leaf 4325725) (leaf 437737251523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4391245)) (leaf 4342047)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 970595771292620742025836265480)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 601) (leaf 1084492905179650891422031331382)) (leaf 134702322458677)) (.fork (.fork (leaf 117111747322053) (leaf 69827109511223)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 43354087511)) (leaf 24740152582149)) (.fork (.fork (leaf 42334217707533) (leaf 457335431929)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 99517816152117)) (leaf 51944013910)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4243805)) (leaf 103915459813421))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 767577834835439091427274178582)) (leaf 437603017411)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 53221707)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 100617327796375)) (leaf 35737953542169)) (.fork (.fork (leaf 96214716899371) (leaf 4276569)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 134702322327605)) (leaf 457066963705)) (.fork (.fork (leaf 4473239) (leaf 121510330736797)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53332690001999)) (leaf 53332287299617)) (.fork (leaf 136901614297269) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 132506252353743)) (leaf 35738356211759)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4538849)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4292929)) (leaf 69823350956063)) (.fork (.fork (leaf 35737416622125) (leaf 137997098901595)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4407707)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 461496689413) (leaf 56875785)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4407727) (leaf 51133264076869)) (leaf 4473241)) (.fork (leaf 4260169) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1010224359954776731096469012504)) (leaf 80814775779332)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 461630923525)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 673482904471784551806394269704)) (leaf 46843117578)) (.fork (.fork (leaf 53332555767837) (leaf 931005867666333557036501762104)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 460154348287)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 443777786579)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 45099130993)) (leaf 990414901474535384244131266576)) (.fork (leaf 46734143692805) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 817101480593356630685620125706)) (leaf 4506055)) (.fork (.fork (leaf 4374815) (leaf 4243741)) (leaf 4210991))) (.fork (.fork (.fork (leaf 467537224469) (leaf 68725987057749)) (leaf 57088803)) (.fork (.fork (leaf 53330676293663) (leaf 120406926254107)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 139104933028021)) (leaf 4309361)) (.fork (.fork (leaf 105014032031895) (leaf 139104664461493)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 140203773255855)) (leaf 53330676293649)) (.fork (.fork (leaf 713101823203226734181224742928) (leaf 4506065)) (leaf 4325687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 12645390409731)) (leaf 80823433846787)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 62126769446957)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 141303419314385)) (leaf 4456961)) (.fork (.fork (leaf 641) (leaf 132507057823917)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 467671458581)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 812149115899509319876720754696)) (leaf 55827081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 57072417)) (leaf 99513654485013)) (.fork (leaf 101716972740661) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 886434585716887172541300916262)) (leaf 69827243729007)) (.fork (.fork (leaf 96210421899303) (leaf 4342039)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 4538837) (leaf 95118829920301)) (leaf 4587989)) (.fork (.fork (leaf 443643552467) (leaf 633)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4243797)) (leaf 58186665)) (.fork (.fork (leaf 4334095) (leaf 48934106112023)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 688339999733990172990103502854)) (leaf 58383297)) (.fork (leaf 58399683) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 96210421866511)) (leaf 52232775721031)) (.fork (.fork (leaf 130303739125805) (leaf 58219437)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 58384681) (leaf 16084238292916330507)) (leaf 141303956283625)) (.fork (.fork (leaf 464449839883) (leaf 871577492225609516479219892256)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4465183)) (leaf 98)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 119311441272983)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 69827243663455)) (leaf 4596271)) (.fork (leaf 140204713140347) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 89619526868995)) (leaf 48934106505241)) (.fork (.fork (leaf 4538769) (leaf 67626072694811)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 53614971)) (leaf 35736342749201)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 99509896421429)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 29140078338053)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 53205321) (leaf 4374841)) (leaf 4522389))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 4473305)) (leaf 629)) (.fork (.fork (leaf 95117218521101) (leaf 56924943)) (leaf 4440517))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4334095)) (leaf 4374791)) (.fork (.fork (leaf 67626206978075) (leaf 141303419347177)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 4506097) (leaf 92919001391241)) (leaf 4342049)) (.fork (.fork (leaf 53823291506) (leaf 51129505521691)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 432904823479)) (leaf 53778831)) (.fork (.fork (leaf 4571529) (leaf 53332287234073)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 35736342749209)) (leaf 53942691)) (.fork (leaf 4211023) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 95119232573485)) (leaf 473846227747)) (.fork (.fork (leaf 44535523156041) (leaf 58384671)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 132506252353741)) (leaf 136905775440087)) (.fork (.fork (leaf 56187573) (leaf 141304224768237)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4211027)) (leaf 54303183)) (.fork (.fork (leaf 4489679) (leaf 1049843277800703140339202981928)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 841863304062557166928214507588)) (leaf 445254361817)) (.fork (leaf 132505178595533) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4456911)) (leaf 114912858284177)) (.fork (.fork (leaf 123709085573265) (leaf 4538831)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4260137) (leaf 53331750363153)) (leaf 4276521)) (.fork (.fork (leaf 4432411) (leaf 85218258296859)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 54155709)) (leaf 132505178546321)) (.fork (.fork (leaf 99515801968661) (leaf 58039191)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 76424849481731)) (leaf 58384743)) (.fork (leaf 4424105) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 734096635537178628)) (leaf 44531361898509)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 87421577420827)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4424137)) (leaf 128106595147973)) (.fork (.fork (leaf 4374789) (leaf 4374849)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 38521659407)) (leaf 35737416605737)) (.fork (.fork (leaf 4210971) (leaf 4563499)) (leaf 4391281))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 881482221023039860632889884708)) (leaf 39035280089091)) (.fork (.fork (leaf 4506031) (leaf 58384767)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 120406925860891)) (leaf 132507057627309)) (.fork (.fork (leaf 120407060602907) (leaf 16084304263614980227)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 141303956250849)) (leaf 136904835801289)) (.fork (.fork (leaf 439213826761) (leaf 1188490447982663666200514658400)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141304358969585)) (leaf 4497955)) (.fork (.fork (leaf 575) (leaf 4366867)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1163730740281207899548793618518)) (leaf 4571547)) (.fork (leaf 56908557) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 24740957921293)) (leaf 635)) (.fork (.fork (leaf 55614063) (leaf 454113813233)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 455724622579) (leaf 48930482233367)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 124805644050563) (leaf 66528305913909)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 50467438656)) (leaf 4227353)) (.fork (.fork (leaf 96214716899367) (leaf 134705544192197)) (leaf 54335955))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4588003)) (leaf 48933703852103)) (.fork (leaf 122609976598727) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 132506789404873)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 51407077454) (leaf 4342041)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 43891023967)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 123709085556881) (leaf 53975463)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 66527500738633)) (leaf 44535388905541)) (.fork (.fork (leaf 44) (leaf 140202699514015)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 122) (leaf 55630449)) (leaf 4571537)) (.fork (leaf 101716973494325) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1267728283084220669928156954752)) (leaf 121506572230797)) (.fork (.fork (leaf 4571585) (leaf 1138976170440675999679115264076)) (leaf 112713566560333))) (.fork (.fork (.fork (leaf 52828443) (leaf 66524816023605)) (leaf 139103322218701)) (.fork (.fork (leaf 99516339658901) (leaf 53332555702301)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4538761)) (leaf 69825364418591)) (.fork (.fork (leaf 623) (leaf 4571575)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 55450203) (leaf 39058595863)) (leaf 454248047345)) (.fork (.fork (leaf 52212482138) (leaf 138003542139035)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 53328528777233)) (leaf 4342093)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 130306155323469)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53598585) (leaf 42280214599)) (leaf 114912455172233)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 99517815234611)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 30239992635415)) (leaf 645)) (.fork (.fork (leaf 4522423) (leaf 35736342732825)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 476933612333) (leaf 139103322218709)) (leaf 4456927)) (.fork (leaf 112711552868493) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1044890913106860332580175134758)) (leaf 56628003266567)) (.fork (.fork (leaf 35738356211743) (leaf 123709085556937)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 54139323) (leaf 54712833)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 128107132035271) (leaf 58384705)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 54893079)) (leaf 124801482793059)) (.fork (.fork (leaf 106115691372719) (leaf 990414902064898750246649167888)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 58384753)) (leaf 673482905652376172523805573128)) (.fork (leaf 53331750035473) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 5014111)) (leaf 54532587)) (.fork (.fork (leaf 54663675) (leaf 2163392811492445440261135065858036871672676356)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4563499) (leaf 123709085573325)) (leaf 4588001)) (.fork (.fork (leaf 99509359501333) (leaf 105015105872015)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 679)) (leaf 46732801122309)) (.fork (.fork (leaf 4440475) (leaf 53331750412305)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4440523) (leaf 443375084243)) (leaf 4456953)) (.fork (leaf 935920755438411884356153589818) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 463107498759)) (leaf 136905372803273)) (.fork (.fork (leaf 4407791) (leaf 4211019)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4407683)) (leaf 105015105675311)) (.fork (.fork (leaf 4571549) (leaf 29139004465157)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4440499)) (leaf 66526426767385)) (.fork (.fork (leaf 62125695672361) (leaf 99509359386645)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 47830836387863)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 4407711) (leaf 841863304062557166928214392852)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 26941055115281)) (leaf 69826572574767)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4292891)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 648721082183211673325238550535)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 122609976598687) (leaf 56515293)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 131404458745903)) (leaf 68725718556749)) (.fork (.fork (leaf 57662313) (leaf 1010224360840251973481320742936)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 131403384938543)) (leaf 52231030431771)) (.fork (leaf 4538827) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4440549)) (leaf 52883652708)) (.fork (.fork (leaf 69827243728991) (leaf 43435608825863)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1158785629216065251710269030484)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 44535523123217) (leaf 110512261243017)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 124808731320451)) (leaf 141304358985975)) (.fork (.fork (leaf 4342103) (leaf 65427854876743)) (leaf 141302345441489))) (.fork (.fork (.fork (leaf 56367819) (leaf 65427989127267)) (leaf 96214716899343)) (.fork (leaf 53332287348809) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66527500509225)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4292909) (leaf 140204578889967)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 4489723) (leaf 55974555)) (leaf 58384685)) (.fork (.fork (leaf 4325697) (leaf 33538661785629)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 945862961526514563876414799934)) (leaf 124808194449539)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 643)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53286355050)) (leaf 802244386511814691661852196868)) (.fork (leaf 4555201) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1129071441200555326253214793800)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 40132468775) (leaf 119311307448473)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4506095) (leaf 1138976170883411369896697168012)) (leaf 51132458639373)) (.fork (.fork (leaf 139103322218653) (leaf 18144022454287)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 66528440148023)) (leaf 434515632827)) (.fork (.fork (leaf 4358513) (leaf 30239724216359)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4506059)) (leaf 4424157)) (.fork (.fork (leaf 110511187435657) (leaf 4489665)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 87421577519247)) (leaf 4243763)) (.fork (.fork (leaf 123709622493337) (leaf 21442020302851)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 713101823203226734181090525200)) (leaf 4530727)) (.fork (.fork (leaf 25840603750407) (leaf 62129856897071)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 911196409186092210184164016176)) (leaf 4506061)) (.fork (.fork (leaf 55528894341157) (leaf 62125695688749)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 911196409186092210183895384112)) (leaf 134705544077493)) (.fork (leaf 861672762837928402911926845516) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4260119)) (leaf 61026049810471)) (.fork (.fork (leaf 4424109) (leaf 4440571)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 4506029) (leaf 141303956283609)) (leaf 4555181)) (.fork (.fork (leaf 45636067449) (leaf 1158785629363652716749034913876)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 58384719)) (leaf 53331750395977)) (.fork (.fork (leaf 100617059377319) (leaf 72018481422339)) (leaf 56351433))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 119311441764563)) (leaf 931005867666333555936184696888)) (.fork (leaf 62127843385361) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 125906229502117)) (leaf 58384647)) (.fork (.fork (leaf 136905775554777) (leaf 1242968575382764907675556167798)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4358521) (leaf 140204578824415)) (leaf 4391289)) (.fork (.fork (leaf 4456905) (leaf 458677773053)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 62127843434569)) (leaf 128104447402121)) (.fork (.fork (leaf 48051224604) (leaf 693292363247137775041065943048)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 48453926946) (leaf 61027123585067)) (leaf 841863303177095435342177665044)) (.fork (leaf 130) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4456929)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 136905372803241) (leaf 127008827564131)) (leaf 671))) (.fork (.fork (.fork (leaf 4227425) (leaf 56695539)) (leaf 4260193)) (.fork (.fork (leaf 66526426865689) (leaf 54843921)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4505987)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4473321) (leaf 4407755)) (leaf 57269049))) (.fork (.fork (.fork (leaf 57285435) (leaf 451026428647)) (leaf 141304224555201)) (.fork (leaf 18143888236565) (leaf 4555183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 812149115899473287231209766920)) (leaf 56531679)) (.fork (.fork (leaf 4374801) (leaf 4555241)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4424173) (leaf 4391277)) (leaf 120407194820635)) (.fork (.fork (leaf 69827109511271) (leaf 732911281978543932467369508872)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 85218258280459)) (leaf 4587977)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 141302345474265)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 136904835670185)) (leaf 30238650343447)) (.fork (leaf 4424129) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 69825364353055)) (leaf 123710025162959)) (.fork (.fork (leaf 42682916941) (leaf 625)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 56629748359175)) (leaf 53332690018385)) (.fork (.fork (leaf 4235779) (leaf 4309255)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 116008879808643)) (leaf 54494462076)) (.fork (.fork (leaf 4276505) (leaf 4440501)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 54352341) (leaf 55237185)) (leaf 55958169)) (.fork (leaf 132506789388457) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473271)) (leaf 4424165)) (.fork (.fork (leaf 4473317) (leaf 48933166964805)) (leaf 4309293))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 441898509007)) (leaf 121510330736837)) (.fork (.fork (leaf 130303739076653) (leaf 4473333)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 455858856691)) (leaf 98416693764227)) (.fork (.fork (leaf 95115071037453) (leaf 53762445)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 66524279136309)) (leaf 103915996749877)) (.fork (leaf 4276533) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 14 5 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ee69c894b083a267439a8d79802235de1f485a29a6334c4313834a9abb34ec6138c231a79356e1e48c7b18ee356c4448b190c8e2e9c6a787971aba158a6b9cd531a9a172c4bf8aff0192191c59c8d369aeb27dc3b985dd1ae2193c26a8d751a62339c6b1838709ca0d2c1ed862705ae05340cf8d729aeb0cf4215834a9ae71c946b34d7199ce1a7c6b44d6f8592220c66b8cdb13b535b642881131acd35ae34f8ce91ad3234c6b3cc31086d358e6968b6518b6316415881c70f8634ca6b2cd4d17be2f745eb8d6517ba2f5c6ad82ef192a32646b186fc9acb2c6464b8c9d05de1bf43ec80c89ac72e8c3ec828b1ac32bfc6afc64716713576521848e9ab735341e480c911121f6432386fd1672327c6acc28b174534fe54a86ed05e52e8e5628ba3173a2e7c5108563011614225d1cd2b1392041c465808b14422e8c2b14d579aa635346ab85cb15fe191c4bf80c91a6e2ce4145808b1a7e158c5e88c9905dd34fe3ad85cb15fe191c064897f1a7d355e6a68d5312fe172c0648bd517b635561778c950df9354e3ad8d4d848a35464a6828b158a353c6a88b9f174635326a8cd51062221144a6839105162c640458c730ac535460838509139234ac5ce8a209a9f2e845d28d4d9a5628846a5c8cb1391352619e842b09a9351e13188ba9a8b132c1e4812710d22d7433780e5155203f44dc4d438996328464d8b7b00661b7c37e8bd105dd350624785629a7f1bf469b8c9f1672158c145808a9a7b0a340324d39958234e269dc71b1a73219c2544d379a6e2f445ec82ef192e2c6269bc6fd192a32741778bd3163134d625f8c5710f134ce25f8d0b10f134c65758d2f94e634b65b283b29a571ed43344d2992de17b2693c1c90bd9349653b85ec9a471b142f64d21857217b268fc8710bd9347625b85ec9a3718b42f64d19846217b268bc0390bd9345659585ec9a271e142f64d1184ea17b2687c5ed05fa07ea686c5ed135a07ea685c5ed07e607ea684c65f0e0d341e12c87069a0b20543834d0388b61c1a680c0590e0d33fe5a9870699fb27e44584cfb808222c267cc78f116133de55d88b099eb22f44584cf389fa22c2678c0f9116133be3f688b099db22c437f84f299d722c417884f299d322c407084f299cf22c458e84f299cb22c449284f299c717b410880ec99c317b420080ec99bf17b400b80ec99bb17b45c380ec99b722c445b83ee99b322c427b83ee99af22c407983ee99ab22c44da83ee99a72b643834cd1885a1c1a667c707006e0bea666c70716520bea665c7070f060bea664c70706fe0bea663c70712660bea662c70704e60bea661c70710560bea660c70700e20bea65fc3ef015a22c265ec3ef15d222c265dc3ef0e8a22c265cc3ef067622c265bc19d01d932d652680ec99671a740764cb1852603b2657c84f01d932b620380ec9957006c0764ca9971203b2653c4e301d932960768b131351328e076837113513286076855f1351327e0768a1b1351327607686611351326e076825b13513266076845d1351325e076805b135132560768b551351324e07688bf07dd324607684ff07dd323e07680fb07dd323607689bd07dd322e3eb870699130f1c3834c8792fa1c1a642c3ef0b9203b2641c3ef03ae03b2640c3ef151a03b263fc3ef0dba03b263ec3ef02ae000263dc3ef1422000263cc3ef0cae000263bc3ef04a2000263ac3ef10160002639c3ef08a60002638c53503f531be09a81fa98db27cc0fd4c6b8c6607ea634c23703f5319e21981fa98cb01d40fd4c63956207ea630c1fb172a17b262fc1fb0fea17b262ec3e703f5316e0fd82f50bd931660fd8b230bd9315e0fd892d0bd9315624e82fa98a7026417d4c518e620bea627c32905f5313647082fa989701e42794c49956e13ca623c70f09e5311645c84f2988713e42794c4181ea13ca61fc9b709e530f62fa84f2987707b42794c398df613ca61bc2ed09e530d62798a1f116130ce2798667116130c627984a7116130be0fd814f135130b60fd8a0b135130ae0fd8651135130a60fd824b1351309e5bb82fa984b06a417d4c2394a60bea610c6a705f5307e14b82fa983b215c17d4c1b89360bea60ccacf05f5305e39582fa982b0c8c17d4c1391ba0bea608c2fb00e61c1a607c70905f5303617d82ff0e0d302e17d80f10e0d302617d85f10e0d301e17d82010e0d301617d87f30e0d300e17d80e70e0d300626682fa97ff175c4d44bfd953a26a25fdc6f313512fe626e89a897ef035c4d44bf5961e26a25f9c76b13512fc640689a897df2d2c4d44bed8f4e26a25f5c39f13512fa64d4885b01d92f9e4d4809701d92f964d48ad101d92f8e39789a897c326a446f80ec97bf26a408d80ec97bb26a430a80ec97b726a420880ec97b326a401180ec97af26a45b580ec97ab26a41dc80ec97a726a44b880ec97a326a42dc80ec979f26a42b08000979b26a40b08000979726a450e8000979326a43328000978f0bec1c58706978b062417d4bc3947a0bea5e0c68f05f52efe14182fa977b20ec17d4bbb89060bea5dcc001010626a25dbc0010e2a26a25dac001061226a25d9c59b00012ec60d08000975f293c0004bad90a600025d5c00113d60fba5d4c22d00012e9e000893107dd2e960008a2d07dd2e8e000867b07dd2e86000847107dd2e7e000806f07dd2e760008aaf07dd) (q (ReplayFast.packedGroup 6 0x3b4e6f68ed29e6b392c4094de198fe3782738ce7106953cce738834a9e63225447e4f2f821623f2796c3330fb13bde77b834a9e57169428e4f2991e6207a784c7cd1e113c9e1708b109e4b20144284f2389aa193a759cd7305522d743378eb301c93ac67588aa89a8337ac6a04f219d0a1fe278fc40d06493c76199816900ce1aea78dc16900ce29a269dce3f1a753c6658a8b569a7331a46388d3b8916210c69d81531a713c5e5c58f1586323bae0cf8eeb1a620b5a782c0bb12ee3c144f04f138f9a21f2788c4cb07920ccc77ecefd0d753c3e3e6845f1e1b1abc28e4f0b9ad2265401f4f09858a01ea697c42b1a5e02da783ca9b12213c163578a630a3a06043e68e05058a0c0c03d4f039c220bda780c5d50f5938165978e050f0d3bfe45389269dfb019c4dc8169118217942744efb89d205a40334ef9881a068a77bcd0d097e35264fb8d2d1a92193a77acc9319b633841014dff9bfe380c6684ef382262a8a778caa91ddf21a4072866f16b93bb646985dc9dd705344fb4ee9834610341ef4ee7845e3342769c07f169a3b4c41b4ee59cc61432771c7031dc32c7c13387b9095635ca76fce6b0a4a21a45ae866f01ca2aa407e8839047618ec346850111820f942f288a709d2249c0b4846700ce06fc35d8ae3066600cc3ec84cb15fe051c3238d371486353c58c8b3905163a941824edd93c225da76dce5711922b0c3774ed98baa07f276bcd971c7a36fc621cb5f188619c276ace3d0b9a36fc3384ed391e60dba768c54f02953b3e6f581f69d9b32346488c931c0e24dc41e8ecb82ce04ca764c2a71d8f26e410488c1133d3aee75d8b9d144214246ab852510d22d7433780e5155203f44dc4ec598be11da761c9cf18120c52760cded19d2339c1ef87e706d62c3448b86291bb231fc6418cd09d7f2eec71a83af1d7b06e45fa82a49d7734ac4e481071aae14944348b5d0cde039455480fd13713ae66a98b189d6f21a44dc8b5d01fa19bc55480e49d27390c6698b9107f22c34170862900163a4a75ac64711120bba759caa91d6303f44dc4e819d022e62757c3f11d4607ca756ce9d14113aae6108e3509220a92754c3f702ce288a6a0ce171349353e5d38d411a9d3a9e6e5831308c934de1e487970886191c57f88890fb234da74bce431d2d3a9663b8ba29d472a6c1054e9f99120dec74f8e8f154d3a86644837b1d3e3a3c1794e9f99123424283837b121d3a761f48b989d37322466c8cd5154e3a3c5034e9991e62c0274bc1bb13313a5620684ac9d2726642da8cd09d232a6c1fb4e8f960223cc5c84e8d85a234fc745c5d50bf53a263be890e9d0f0dbc742c8f304693a0e3b68e8187d2004273fc3f90a9e002a73ecb9907d22e3a6adcc7b18ee2c645d38bd91a9e158c6ad848f1a6e290c3ec8e7b0f2d35865e88bd30dfa2c643ec8d609cf72bfc3234d5396720a2a6b9c6211ae6279c0ec8d529ae735cc0f7828b1cf331d45d14d698d3e35a273bc4bf069634b473ac33d085539ce73688789ce30ac419e842b09aa193c4fb4e6f8a5a1b0425f4e6d96ca1f0a696cd2d038d34be69780ae9cd725fc6a94d4d819235326a8ca051aa139a63da8a669ccf1cf41974e6591ce1482731c12113c5398630f82249cbf10840164e5d96ea1f4a72dc3c512f539662e281d29caf2a2436c4e558592220a729c4c70185394657b87549c9f0d4c4824e4d8a820502725c43b0091392659987909c8f0e344a34e458b16063a721ca3f0d21390614388409c7f12240434e3d8206271271dc601041d38e65c287de9c6f0f444c34e35952a1bb2719c2db113538c62e78d389c5f078469c4e2d952634e2715c6e51a7138a616a8d389c4f224c69c4e258f6a1a0a711c7b5106138863da847a9c3f34e425287069c3b34e4051870699a7334c69c4e1b8c3634e270cc2211a71385e20e8d389c2b00a469c4e1396e234e2708c7cf1a71383e1e18d389c1b25e469c4e0b8b8234e2704c1d11a71381e1858d389c0b34e44618d3a9c0734e42818d3a9c0334e407f8d3a9bff34e44e08d3a9bfb34e42ff8d3a9bf734e41068d3a9bf334e41fd8d3a9bef34e40098d3a9beb34e43ee8d3a9be734e41e68d3a9be334e44c18d3a9bdf34e42e88d3a9bdb34e443787069bd734e425887069bd31ed40404de7957a34e26f2c7111a71378e1838d389bc31ed45bc4ddf8f6a280a6eec7b50c89376e3da84409bb31ed42ab83ee9baf200469d4dd5888a34ea6e9cb3b1a7537463cc8d3a9b9f0e5469d4dcd9a7600bc17d4c27984e34ea6e5cd3b0faa0bea6e4caf91a75371e3ab8d3a9b8b0d5469d4dc3920e34ea6e0c5431a7536fe0a18d3a9b7b27fc69d4dbb8c8234ea6dcc2411a7536de21e8d3a9b6b34e43f08d3a9b6734e41e98d3a9b63262469d4daf9a76174c69c4dad9a76078c69c4dab9a762a5c69c4da99a760b7469c4da79a76227469c4da59a72136469d4da39a76034c69c4da19a762c2c69c4d9f9a761d9469c4d9d9a760d9c69c4d9b9a762d1c69c4d999a760b3c17d4d979a76222c17d4c01980234ea6cacd3b05d634e26c9c4e71a75364606e8d3a9b1f2c5c69d4d8d8eea34ea6c5c3751a7536264908d3a9b0f1ed410d4d859a7234ec39e84d90ba60cbc44787bc9b071d4c2df861910ca0a8c4f0818112ee283c261807a9b0335140a34d7f91fe0c126bec477097d) (ReplayFast.packedGroup 6 0x27432d4f5d99ae335430e841f095e29b4084807b04aa1ddc1c788a49a8f31f46b08839008a1d4c64d9045070e27dc696833d1e9e177458a8b5710ca27841e0883512ee02ec11d8a3b0b7e186405087af06e626545518f630e8e14b42598c9518f631dc62b8dcd18aa21e44dc8e6d12da1b0459387fb1d6635f445d8da7182a351c0f7806517ee3d72822cc9518fa316425f8d61107201143a985bf0c3202843d78c5b137221e48228e6d15461b042968f62a08b326c64c8c97123e0dcc5ab838710ca2f740f789e10dfa25dc05d8edea087336466b90419c9a188a81fce5319b633540aa8e2b126d40f66438c9b1bd638d481e84b516ce26743f78b9106d62c3433e862919a23454688503d8a2e3f9671e8deb1c6a3f944ce4eb39b9a0e745a280b7007e373c3b08ec49a8b31d45d1828b18f22c6459c8cbb1a8a3acc2a483e11a82229281dce3500222824380831d009940e638983e49ce3316c62c8e70a06f38fc5204d4d9a9a0bba81acc8119061a82819ce3905413cce6e58123182a098a80ace670b5e30fc3de4d59824e0f242658147194a34dc6ac5003982a372c22b88cf04c63ef67de84929ad331f41828d690276316462d887d200635ac80a88791cda3cca801d0030f9940c665d8cb9043e38642f44ee181fa3b82817ce671b5e36945b1502d97ca094a7eecb311fb940ae4318df915ad40a64348b5d0cde039455480fd0d1a28ec46088bb0bca36fc78d5027985e30a462885e10b2d409659c8694a047070c6288290a0432bb44168c0ea03f018c2318e68a03b023c80dc6750ad540662b586751245405e4a084a2a02b3f046b55013923e2d5a6b2cd6513723bc4093501190ca2782807cc0104d134be697834aa01b1ed41214fd99aaa3f641774edd8176219476e500b9c9a335c66c8334a01314dc6d2874c9fc738f47f14e899a063a22803cbd517b63554093886916ba19bc0728aa901fa26e2802c04b0b2206546a78443163135c634f851307b6036c12e81b70656009c36989fb11fe21f418287cd1ae2400e28e85dd0d5e1dcc22f5001820e14244e48a21173a34aa738ce711fff3f047394d6998fa33a46b3830507b604ec43e87cd0a3a1abc22f877309ca17741c38ef71ad13ff642584609a6718ec1404d638a5a30a46168c5918b6358c699874705f202dc6e981fe9ff7179477dcefb0d7535561e48aff11121f646aa4c439c7a30046214ff99c7a300411c8dc704d13d3e1a58f4f1ae13fde627810a9feb334c72189989abf336466a8d090e3e243a73acd631cea0d2a6b0cebb03dd34de6528ca31942326c1e48d371ac2290c1778d4f1112357c58c4ff380d6369c4b44d359a1e3434696c2b11a5a39b469a4ff19c6a04f446689629de303f47784fef9dc626e27f6cef90fdd3fae2a783f89fd32ef439089629fcf38d465d8cb90e023f9674089a49fc7252c6a04fe180c2264c3504d3d984e390c60a8dc31a793f7e71e894b1fa93f5e7218dcb1fad3f76436850c9fb723e438581369fb3322c70e8be5119a181401f88a51192378c10c4fd7939637043354fd59bd626947e9ce811a7d3f467e28e831a7d3a8e1fb8ea31a7d3f3e71c81369e53394c66d8cd51c0a2d6c79482349f9b38d460b863d03713f2e51d88ba9f930ac43a34fc799a6058c4cc4fc599aa335c12a4fc3837e2b8a787ce4319a626626bfc3871e2e09740db832b004e1b4c4fd8d7f10fa35d47874fc19a16352625f8d4906953efe2308fbd90960dda7ddc1bb1f2139ae2928e6b0df93ee66bb8b8e9f6f00943868b4c9def27dc3278ef709a93c6e2748f1b07c13e4e71f8f929f6b21f409d4fb394c23ec620680be9def343c77b4faf9bca283c39a4ef79dee315c43c834b1cda3eb621582b106793eae6ea8b969f4f16cc7d34fa98a5a12cc7d3c6c112da34d27d2ce4b04ad3e8e48a8ad69f4334943504f6398623d8a7cfc52704f53e76432811c9f370b943504f99867e001c62e4f9793a61772601cc030d413e5672189989f23334c7c84f939282240a7c8ce4313313e3e66a8cd7101d3e1637b83ab1f093ab60348eac9f1b3db426a864f13ed359e6748eeb1acd3e2e7298b969f1317541034f878b0e22ea7c2ccd519ae33647b58f750a4d3e067318f809d5b37ac37b86171d5a01327c1cd710bb93e063c68ec29eff1abc471827a9e473c8c4fb4f7d937223042f24f7b816e12fc69687469ef338a43e58ed29eef20f47034f759d2a1d727b9c63107d2032a7b8cd6b0bb93dbe296887912da12ca7b6c5b305620cf4215834a9ea3144c7a8869e9e9339c434f851307b61dcc27285dd070e274c7a488509ed7153466781489dc717f47714ee183ea3b8278acf15003934c669886e69ae70aa46b94f179e2e0ba2775ceeb0e493da61a588fd08562252756cead05ed3d9e3b683e904c934ce2d98d329ecb2c145c0834a9ec7339c21b89f70696044c5c08851160a20127a5cf4b16993d861828f5f8c7620e27aecedf0df93d6e1f486309eb3385c39a89a51eaf25847aac54f00053d4e72e87d09ea30d2c4fb8f4f88563c8a7a6c45702153d2e26f8ed915553d2668684bf069627dc36088050a5a2e045824f4792ee130a7a2cd8311493d0e2d288e29e83036479fc16707e13cf674a891a9deb394477a4f3b8a0a1ad411f4f3987d21db279bc52d1a6712cc360896d1a65))) (q (q (ReplayFast.packedGroup 6 0x6048268e05016e395c2288dc30b5e2bc403d4f2f91fa336466a88351ed6393c4b38f2f102209ea802c879069626e421588c1112a1794274816903de019c2928f111dbe1aec0a386fd066640142918d5b167215247998db3205237046e188a5016e351c6e1895b016d351e6f1836911fa1cd4611894b08ca142c3bb4d7da002355c63e852503dd413e6e9831f0b5d3d3672f8ad49f2b38746d987a1016e36f410482a71f29412e72c81051d8a37540c04fa79f4e12ca744ccd919aa3a22759ce6d195a1b0425f8c4f1ed1414663e8d61107201143a985bf0c3202843d78c9b208a0e1c1b989f71a5a0cf47a78995007e177458a8b5710ca27841e082a315463d8c2968ce71ada2014688867d06d60544218875d19b233548288a0d1d66396482588351ed6322c72782471822413448984bf1e9a1b02759d05118fa358441c80450ea616fc30c80a10f5e326c822838706e627dc696833d1e9e265401f85dd162a2d5c43289e107820a8c5518f630a5a12cc6738d6d100a3acc8278c9b1a2219f41b5815120a2201c5068e1518fa358441c80450ea616fc30c80a10f5e41141c3837313ee34b419e8f4f132a00fc2ee8b1516ae21944f08977017608ec3468aa31ec614b46738d6d100a0f7c64a90011aae31ec63b8c57097e0d2c4dc86c1085616cc44a8b9b11fa07bc2928edf10d21bf45ae87190cde039422b8add11ee3fd43708ec8a09f21e4736896d0d82269c3fd84bf1b9a0d2c215889511fa313c7628dd503022b0c41a86bf1cc630646288b4f1e5d3d362d98e6d134e21e41a5842b112a3d32826ccdb19aa06046f38e2b0af53ace8288c7d1ac220e40228753193641141c389f71a5a0cf47a785dd162a2d5c43289e1078216fc30c82a301421ebc1b98aa31ec614b46738d6d100a344433e836b08621d7466c8cd51d66414463e8d61107201143a985bf0c3202843d78c9b208a0e1c1b989f71a5a0cf47a78995007e177458a8b5710ca27844bb80bb05462a8c7b1852d0966344433e836b0862183466d8cd5209a21e4736896d0d821fec25f8dcd18aa413c6be4eb3906a3dac6458e4f048e3044656887918ae12fc1a586c1085616cc44a89a71e9b23f460c8f4c995b12cc66d8cd51cda25b436087fb097e3734762904f9b6a37540c08de70af5413611d868d1ec614b44fb8ce71ada201470e8c9517ca3a941458c7d18f631dc62b84bf069626e4360842b118216cc44a85e5155a23f427486bf02d207bc0338f111dbe1aec0a386fd0666401438c8d5b209a18740158b390eee02cc2a48c87209d414663e8d61107201143a985bf0c3202843d78c9b208a0e1c1b989f71a5a0cf47a78995007e177458a8b5710ca27844bb80bb04761a3426183c105462a8c7b187470a5a344433e836b08621d7448d860d1c3a32545f28ea5051631ec63b905118fa358441c80450ea616fc30c80a10f5e326c822838706e627dc696833d1e9e265401f85dd162a2d5c43289e112ee130c05d82a315463d8c3a3852d0966344433e836b0b1e1d7448d87ef192a336466a8c7b18ee39646568eb3195632b472c8c7d1ac220e402287530b7e186405087af193641141c3837313ee34b419e8f4f132a00fc2ee8b1516ae21944f08977017608ec34683c1023a2a8c7b187470a5a34445178b0d10d619f41b5815108620f7c1178c952002355c752828b19b6336466b8cd518f631dc7298ac3106a351c25f86c10b6639b45568b9b10f226e446085e509d205a40f780670a4a3c4476f86bb10d21bf41998b5d15ba1c646ad866f167203942a48dff1cae187420f84af02123d126ffc9371bf638ac12680b71fea16d446b85171d9237fc581859911ee056c7cf4eb38302064c6818eb31a06396411d868d1ec614b4752828b19b2335463e8c7b18ee315c25f89b90d8223042d985e5155a13a40b481ef00ce3c4476f86bb028e1bf419990050e32356c59c8549208e396434c8f5d1cae187420f84af14da042403d8777114a242469f5047940e393c0b690470c393ace43c8e6d12da1b0455687fb097e37346ea89b91afa31545038e4f02da01ec0f786111dbe18743e88bf90df94146824904b20a231f46b08839008a1d4c2df861901421ebc64d9045070e0dcc55189f71a5a0cf47b1852d1cda1b0425f81ef1e9e177458a8b5710ca27844bb80bb04761a344dc88c10bca13a40b480670d760ccc1e48ea50516356c59c864711123c442a48c7718f6051c8028dcd096625b43fd8b27147626543a38d110cfa0dac3ae860d17ca336466a8d471916340c123890f18aa1df47598d7d0eee22ec6d38fd918420192828c87918ae12fc4dc86c1118216cc2f28aad09d205a40f780671e223b7c35d81470dfa0ccc80287191ab62ce42a4904d0eee321c8288109209d414666d8cd50056107c7278e571eba38140c0504f8432378c452504d919a29b4015504b98fa358441c80450ea616fc30c80a10f5e326c822838706e627dc696833d1e9e265401f85dd162a2d5c43289e112ee02ec11d868d05462a8c7b1852d1a2219f41b584310c1a387464a8be51d4a336c66a8c7b18ee1d844a88551097e06043608e051bce16cc7368e57155a21e44dc81ef1e223b7c0a386fd200a1c645b988cd0432321c3bb504999b2335441a8c8b1a06091a823c61100f53d7666b8cd51eba18444ec807b016e) (ReplayFast.packedGroup 6 0x3a7a750ce351d413f6671e8fd89e5339747944fb79c923eda7d1ce391f453b367298ecc9d3738d474d4f1d9ba63c727edce391fb5413e733904e9fd338d47f44ebd9c6a3af27fbce631fed393672e8b5a9f5f38e47d74f859c9a3e127d5ce531f55395672a862aa1ff394c00250fd9c9a0cd287dce4d0a4d43e672688eca1ef38e457750f59cae0b7a879ce350bc543c671a8aa6a1df38d438050ed9c6a2672875cc11143143a672f8732a1cf36cc06250e59c9e19da871ce570b39438672b86a2a1bf395c0d250dd9c7e04fa86dcbe712a9436671a8962a1af395401050d59c7e27f2869ce3f0c7d434671c88f8a19f399c2d750cd9ca615ea865ce1d0431432673388aca18f394c49b50c59ca605ea861ce530705430671c84a2a17f38e404f50bd9cba2d6a85dce55081d42e67248454a16f39245a650b59c920952859ce4900ad42c671c8734a15f392432d50ad9cce2d8a855cc35106542a665f80cea14f38fc0c850a59cba2dca851ce39026d428671c8346a13f3974111509d9cba187284dce5d083d426672981fea12f399c1d650959cce1ef2849ce4901354246724849ea11f3924569508d9c920a72845cdb51301422672684d2a10f398c08550859cc61822841ce5d0fa1420672e802aa0ff38d4152507d9c921aaa83dce4910bd41e673188cea0ef30cc4cd50759c6a2992839cbe7131941c671a85a6a0df38d4358506d9c6a06e2835cc6111ed41a672789a0a0cf393437150659c9a2a42831ce4d05a541867268890a0bf37b403f505d9c92203a82dce630099416671a81f29a6f372c69b4ec599be396c4424f339c863cca816cc272059358e7298d62a01f38f48074f919c263e427c7ce491f1d3f167248fc49f8f390c7e34f8187423e0269cce3f1a713b5e60e8ed69a8338f46a04d5d9c863572702ce531c0940ae71c902a9bd332346f44d879b2e361a6e6cdcd1d893fce7338ff2a01338e480450579ca626ac6d785ee9d87398c7614ebf984a3afa74bccd31d2d3fe660985cd1ff13eee7098fba9f4f3e9c23150559ca630a461683e31b2617ba829ce4d15ea28dc11586e29fb330046e28b5e9ebb060453189e0a08f22646b54f9f8a9e1af26b5cc51154a21b424a4f1d9ca62a9428c8b969a6f390c0324e8f9d1e3daa81fcde5207d3b2e66d8cd51c263e446f283f71d9615ea6aacd4f0c8e31f46aa833303dd350e71f89029ebf1df46448d3ea0a338fc29e4ef19de220e44dc823b0c761a348288f5f1a86230414581470bca34dc2748f1d03dd3fee6818a069a8726e46a188c11ff623aa6b3cd6707b61dcc27285dd070e3bdc6b54f45971e37fe1f4887e9a8f1064162502993ca30547eb4f2f91923daa826c295064234b2656c58313c2205c432504b992e326469f8fd120931fbc736cdd9081a245a76fce4d0251400618890009f87229c49384671f853da60138f11865634d60db8f5184ba3c5e78b80db07b63d4419e8d350a263c4434f4ee39dc626e2759c3db09c93bc64dc8ef11ab13c0e3d78d6d81423e5630c8d7f8b7e3fbe3a98d539aa612047f74d71830e356e6ad8d711ce235fa788ce71070d356e77b8d709aa7011441c84391aa53aee75d88390c7631ec1824d579aae356a75dcebb1ab731e40f74d539ac20c127afcea506092eae5d58f5f1aa52eae63b83049a5734ac6abd0010a4a355a6a9cebb1a5731d40f74d4b9a9634aa803d005200e191a802d0051aa62eac5d15005974e3e9c58c505198fa0c126b0cc7d1ac13e9e7d3905101da296c1f75051a0a226a44b980eca0a3000453e83ee9f4f3e9c82880010d9a0fba828c9a9077a03b27d3c0ed03620fba7b1ce3f06622902822c6c9056624a47a7cc131c7a30045478db90ce1353e752828b18f631dc3cb8b391486353c58c4d2d93ee34b419e8f4f0bba31f46b08839008a1d4c2df861901421ebc752828b1936344433e836b208a0e1c1b98aa31ec614b43a38b1516ae219415189e112ee02ec261823b0d1a3e9c8289005137223042f284e902d2019c35d81ef0666356c59c8f110a920fb40b9827113722d146be87a10c1a0f7c11d868d11821794274816900ce29a44348b5d0cde03944cf8f9513ee339c6b68805094210c41f58759016e3c0c1ef8e131fea0a9c20482091d6612841f58ceb19ce37ac71e8d410bd22cdc7a64eb387c230045478c130ce13c0e4528f0319b633547598dd3063e16bc05a8f689d6706040828e051bce15ec72b84511b6a16bc43b807a9e070f846f58f03192a31f463d8c771d660c7c6c688f9026e2fcc37e8edf03dd3ace70e8be519b633540c081051c0a379c2288219190e3772781cf0319d6339c66d8cd51cbe2b548278181020a11447025005a0a231f46b08839008a1d4c2df861901421ebc64d9045070e0dcc5518f630a5a3e9c3fd83ed134e2c9c4fb8d2d067a3d3c2ee8b1516ae21944f08977017608ec51d868d09860f0408e82a30e8e339c6b688051a2219f41b584310eba298464a90011aae3a941458c7b18ee22ec6e5900518fa358411d8a3b11763d8c29689f719ce35b44028eb31ec614b473686c1097e372c82488c92096315441a50499ec614b473686c1097e336c66a904918aa32b463184d70302413470280b71cae370c80a4eb39cda1b0425f834b085622546e58cdb19aa23f46278c2320963acc6318f2f09ae)) (q (ReplayFast.packedGroup 6 0x2f9430690caa4f72f9446890caa4f32f9408890caa4ef2f9428890caa09f3724827502790da2f0c8134eaf9c7a38646448deb1c6a1e542b689df1d5e0bda76acc0118363b5293acc8f1c6e0d32939cc8f1c6e04e2938cc8f1c6e1d42937ce65038949b67238cd7058149ae6008e3d08d149a66008e3d1041499e6008e3d16bd3a9e6118e431d4d499672280f6a4c739142fb4f35985e3cd27d2cc2f1f4949866148e591309497e6148e59079d497672d8c2b0b11496e72c8cdd0d252f2e71b8bcb1365496671b8bcb1169495e6e58e43103949566e58e4300c9494e6e58e4308c949466008e3d16bd493e6008e3d0ce149366e58e4304c5492e6e58e430cd549267328a6ea48f323c71b853aa48b32ec71d8826a487335c72386caa4833984202523f9cb6337c36d523d9bd638f44d24ecf9c7a3b3a91dce3d1bd60bda91cce3d1bd617a291bce5919ba0a2291ace5919ba064a725ccd91c96338c4504bcf99b2392c67182e29ca339445e78b24a467018c2b18a210f2e44026f0cbc711e610946f04de99b2a1a2c6f450319c7a40c2711ce4519aa388a712ce4519aa3892710ce4519aa3882918cc1112be2172917cc1114b2217282fcc3302ce28e482f522d9866153c344905ea45730cc1f4827f20bd48a661988f3106e417a913cc3308fe417a912cc33030a417a6b8c9b9041235c438987f09dc326e47708208a07326e46b890389dff0f8477f84670b5535ce1f08d7301ca19ba796c1ef1e5a1bf2735ce6b03dd3f0e7e181eea44707bc19983c8a44307bc29285caa43f08244df899ea43b0bbc45286df0a91354617788a511123542699c2ef0dbe051a7d6cfad06953bae21b803f11a62652759c437070e3bac7594fb5886e00fc77587e49ddb3bb421b4ef39de610da6b6c3870b0635b458a805c9e2b0e1c01f8f1509c93d0e1c385131d653c6678c83869e073c0c1b983869ea3060413d8f511e8535fe0c0827b1afe298c08e4f959f2a0a8c0c04f2b83023d447954d359a6a1cdc13d4f9d84f63e746bf4f11860a20d478884191f693da6182807b1ed22a0c09d4ee3860a22ec6998ee29e270c14789813aa4371bf409387d8a43300cc37e4fc99f9202da78bcf170cc6160a90bc8170b05351e41a807b1e22351a90ac83500f6354c5b784c2a42720d45b780ba9fdf3fbc1e088349e8f01ec7a38d529a6327dc47e8d310c9d3c9679289f6a42300fc28987e49f0f00fc4e989949ab7356c7c34c0f909619fc607520f90962cfc4ab4d87909614546c3520d909611f2905c84b092548264258b50a40f212c4944db18cea0ffc6d852058cea1e744ab52038cea04546c352018cea09b28ffc675168547f633a87aaa3f719d403e51f98cea0afa688c167126a3442677c1670bf233ba7bbc1671eed33460b3852f19a147de0b38762a3eb059c52f51f382ce1b528f8c1670f3d47be2a7812f19a137662a7889f1bb147b62a7810ea3d7153c35651e98a9e2e4a8f3c54f131d47962a78412a3c7153c01d51e18a9e0e6a8efc54f099147762a784ce9c0f0fa40428e06a3b70fa406a8dd8a3b30fa41d851d787d20a7a8eac3e91315474e1f482c2a3a30fa406350e781be2a2c87351cf81be05e460751cd81be112c4ab502d81be0db481651cb81be0c6c6c351c981be2c6a8e3c0df0ef5471606f890ca387037c0e651c181be097a62ecadb136231728dfcadb127a42aa8decadb1462303a6e6cadb0afa37328ddcadb051d46e656d8b34a36f2b6c0b751b595b61de28d9cadb06f146c62f982851c0d46be2f988f119a1329e2f985db194d46b62f981e51bb146ae2f982caa35317cc54351a78be62d028d2c40d0cfa344286dc40d072e436a8d1c40d1146329a8d0c40d042d467e20681d4a33b103454f519b881a1f228ccc40d0ae9465e20684c0a0d71d2c1a2906aa32b1d2c34290aaa3271d2c1ea907297c71d2c14d8be2a3231d2c1cc8956a31f1d2c4a2518d8e960f2a8c5c74b142d46263a58478a30f1d2c45551858e9616328c1c74b0c25460634083f518b945fe34080151b6145f634086a917c52ea63408749175145ee34082791b9945e63408a13205945de34089d51b0d45d63408b82a2e71a0445951718d021e6a8b7c68102b945b63408ab8a2d72294166835aa2d322942658548a2cf229457f8d50a04b2c643bb84430329400658c8777204a40028b2c8f3145e34428b1c8f3001e33ba8b0c8f3157e381a8afc8f30c5233428aec8f305ce329a8adc8f30ed237628acc8f31291455e47984f4a2ab23cc0f3515391e61e2a8a8c2bd20d5453e25c906aa29b2e6c835514b927237328a4c17d1b99451e3fd8dcca28b081462e51438bd642aa8a0c277181d44fe2bb8c0ea27b0064839513b880641ca89cca2b20e544de0ac902ca26b15648165133923240b2898c659205944be33c902ca25b295c5f1512b835a2f8a894c04f12ad449e2378956a24b23546c3512380da361a890c1771a21447e1c08d10a23b15e4688511b937633ba88cc7171c0d445e2428e06a22b27b466851138892436a888cb3d21b5443e0f48ca6a21b1be4653510b9542329a884c6f11bb1441e4bb80baa20b049c1e451038996051a6b9cb5d1ae5352e2c88d4aa203290c6a5c48f1a95394e71a876d09b600442f1503b9cc640ea765ce531d953f467248fd09d5b38f47564e9f9c6a) (ReplayFast.packedGroup 6 0x4bec7b68f65197232f495b920122ea482c2d99007181a30145e38bbf17763fbc88089e5027a4d14988933f2306342c7b784270cba087299fce6f25ea373c99f916924c21fe48af8d03262e3cc2930ce171976351491c8b371cbe41bc7a390cf12d61464930534986ee3ff409e90d8a6734ce473d8eb11dde4adc92a8da31b4a4d2477792b72572441464a8eb5177a372c098812314f2436440c8b59237a45e46329180a693279490d5339a4a64adc7588eeea66318f48805347a1b221cc99bcdbf249d4cbe48a8e17166e48f476c8f550ace258485e8cb31f452eb68fc8dc121ee43648518bad1346480c40d53419d623bbc73d91051d6a325490d922125723c0c97d8f65256e16cc7e493411cf63ac4777922125723c0c97d8f6d1eca16cc7e491051d6a325490d8e1d202232fc65c92b71b4e36cc6db8dbf1b823b8498891691bc64cbc7378c571ede4cdc8bd93471cb2378c26b8fef26724cc29a3cf951c5645842628d2319994d0675a901125f63db409e8e1d21b22f6465c8cbd1b02460c8038c05178e2efc5dd8fef22022794213821d187a2d3c8078f3126224d04818534583b6493a9a1cd9720414d066819334a67f45d409e8bd9267a41bc86c8d8b1b1a2efc880926103d60304804533d97b2436487b8bbb03d6440299dccbb15fa1fe491e923906b2377299ccc8b25114cde70e8cb9197a30446278c551e623fbc8188c8b266b3a7488a532f9bc64bec7b68f231eca16cc7e48e1d197e32e46858c5f1c4e3dbc8b08e070ff240c47988de325f63d9499792fd0f7e1c648408e5924f22f1c83f5333a4463ad2998c4c50f663332997cfc9052a39ba95bd1051cf6142c24892b6a65b436453c9252a657142c2489326a653076c8935327a4323ad2991d22326454c96735922117a23532991cd51263a459a990d10316f648645e88d32a63f2e845d29232a63b2f447964f03a0263c0c808931ba20e3bc298cc9f5250d4c5e5a7878d20f14c565938c550ec2164c8a38da724a94c4e3758dcca6233ac46b9530f9bae4a1a986cbc31b26448a6b3c7731ace39c47b85119a0223e747f7822b1e8d4a1605390f0999b32fc65d812d20a132ae70a8cab192a346c6668c1119ba4be497d8e59197e32e4674839d0f421ca48b291a50fce0dbc43585c7250a44647fa8595139a21246da892f0ae6145c46b930d1e463cc47b892fd1eca3ea460c8d1b1822396466e89a7228e39bc7398c5b08ae3c6483c9087202206cc3a18f471f3a42bc76f86351d893ea62d98fa8a61b3db48a38e76a6174be497e93071ce23c62984cc951cf64c0475891691dde042490d530799d23ed66188fb4a1ff43fc7d584ed1ca14c0e96f8f3726063c6a982cf231d623db46b9930382e63d3a980d10525ff3ac477752c9a00a4b245d08ba524654bf6674869f1dd730c477552fb99d23bca97cd0131e0640446b292f7a20e4b72779cf251de54bd659385b3239239bc7e48dcf22954bce6188eeca5e300446bb87ef232e4bbe6f18c9525db40cc95892d8a5d733a49758ef398623bca975cf251e6f3cdc7b252e9a4264b9e5a78fdca5774b145bd8bdf17ba2f5c95d92e525914aee9118bdd17ae4aea972d169243a325490c52e39c6201dc30190c4a55f30bc61492af24254b866148c2b21394aee8b38d51192a3cb296fcbdf17ba4ae496f8bd7192a353464e8bdf24424ae495d52dfa59239aa96ec23b1ec21a3496dcefd254d4b666f190b0a5af2f5c6a692c517be2f7490c8eb51a9e4b247898f2d0d1a3bf296acefb1e264b02969cc951c3a38646f58de3206642c4579837d24e6250c8b052d1a58a2f745eb8be90ff23a747aa801112c243bc69f8c81190e1d0490c915d1aa24b3e6468c8f20654b3662d8c5925973f247bd8d0b1ce54b2663c92ba98e7356c7be8efb17ba2f5c73d92b91dde3ac47e58d69254b4a947965001a00231cc3bb8797032931ce6398ba2a58f48646a852c5a07223ac7e18efb258735a4960c68d1ef94afe5ef8bd71ad239e434690251efa34cc77d88eb16f54af66f18c8b1a823f7c3fc869925114aee75c8e78a57339ec5ee8bd7220a4ade951921aa56b384491e52b3992a48648b48de3206642c4958caf324e54abe0cc8c0d14914ab64eb90faa5571c9c2688ff2a553384415782a7247a39f47fa52a797ba2f5c6aa52a5a4464a8e64a8eb4a5432f845ef8fa7103609847344f3798b631642d98f36a53f4a7c5ef8bdd17ae488c7968c9f193a32545d18eb51d714a7e5ef8bd71cf6353494ecc99192e3ae45d1529b91d62f7490c910317be40048128e7b1cf23cb294ccc890f7634fa7a5ce491bd63d2a6a5c0630ac6288458c8777059a242c3fe8d4a9eb338f46f58f589da730cc7248ed29cd3018c7344d7b9c7235ea94bc6971c6a30847eb8fbf12c53f9e71e8fe69fab38f47ea52959cc63ab27bcce4918663de2880c0630ac6288458c844322014a4e031856314421ddc0258d4aa02f38e470690169fbf385c7ef52919b96390c211866a9fbb398c6288fdc9d572ef4755508b87d22dfc84550cb97ca17cc18b90caa0ef366c3a580530f4536666cc86810fd241da947cd9b0d02113c3d1528d91e61f6c84550eb91e61574875528b91e6225c854528997ca23cc4e890caa50f36640fc9076a50b057c8755283923a43aa940c77121d549fe37490a8a4fb)))) (q (q (ReplayFast.packedGroup 6 0x4e4c85a542599b233547b58feea8473c6c6df9250a84320a46108bbf027a43629fdccd919aa4feaa0fd1b51b824952a07cf23270a3bcc7b28efb28162c9ca0e8d5d24aa34c460d8eff1c2e2cdca07541d9b66370c6df8d2f1dfe506e4ef9419966e301aa0bce711dee3c62a0acc7d20723f0aa09d10728233c64808540f8c2e301aa06c6f721f5301e66b8cd5276a42e2838c811210d41be8378c0720e1502e9c28ef31eda3cdc7918f7d1f061a3411d910720223c64a04cd0d1a1e3ea29ffd1072022385c22f8f0d1cae14cc2188f011e3e42fc6b78b3727fd501e5de907ea80b31447725403982a50060919252a7ff3c241db9216a7fb1bac9fa53fb9ed6484a9fcc4d727ef37548a353f59b122f1489753f398aa451a701ccdb19aa002c3f391ef1d0a380470190c6a7e337140b98c1318854f4e6c5826097ff2c9c5ff92191d6a4f4c9299257180e4fbe6d2912ea7db495460d8f7d1e354f565938d0f1a1a4f529f5cd0f1a1a3eb49f4d3e11ced4b6e6a78e7b18fa4f929f3d3e719424b6c78c53e79a9e39ec63e8f7d1df64f967968bd126654f8e7bd8fc927c3315c73953df96f648748b493dd97a248629edcc131fb14f6660f9084a7af2f14583912ea7ab4f4c60a9252a7a72c9c60a812324aa39cc6d38da51cde4f46068912f277f30348a353cf982a27949294bff955a2c9c840871917fe39cc92992571cde30246d39146a79339cc73753cd9d4e2ffc84053cb9ac2353c63e92a7244635548b493cb254e35d422f8f0d1cae358408b8acb01224f349e48f09047630547e553cda70a3bcc6b08d7d19b633549e68d611e463db459393cf1e463db459381731aea117c7868d7d19ae336c66a91071e123d7470289f11e4e4efc2a38795215e397c7ec8f1b20524d329dfd1071e463db44d38f0d19ae33547e290b90ada13ac2358e5f277e484a9e7c23b20523f2a9e6cf831e324e445d68f652022381488389f104763c9c3468fcb1efa37049e093c31cbe3f6478d89df1f9216cc5939254a7973bac9cb8f231e323db48088b27220e08ec8148fcaa78f3bac7918f6d164e308c92a53c99aea117c6b08cdb19aa4f247c18f231a5e4f1c9e1836f1d0a38147ae9107047630547e553c9a54e358478c9011220e08ec60a8fcaa78f35f44ef841726ca34c29e2ccd919aa340c48753c399ae335485c8547215d4f0680d892324a94efe6988f7f18a24ef64088ee4a77704f483753b99efa1a3411d910720223c649dbcc2b185242029dacf4124754ece9c28ef31e6e4e9a9d8cc2117ca355409e89e524a60ddc7fe906ea75f3c8c7b68829184241fa9d6cf231eda2c9c4148c2124a629e483753ab9cee215469753a9a74e2c9c60a89e524a54e9e64d8f6d1e463df47c18edd8d1a3c6476e823aa74b3bec91153a398fa32546a78e7b1e5a3df477d4ebf97b62f6463d8ebf220208f483753a199b23354681892b121d4e7e63d8ea5273b40945d08ba5174e4a4a9cdca2727294e669118f7d1df54e5e6738fb4a72b3c9c8ef8cd719aa3f149c9d0af06b2377a9c8cd7508be35847ca8f5d25ef4bdc78c538f982e04f4837538d982e04f483a538b8d4a34b2775c69f270a339c7755389983e12f484253879a9e35f463e8efb1e36488c60f84bd1fb245a29c2cd6120263c0c80892f6a707336c66a8e2f21994e062f09122a6ff4a245c890ec9de7339c779537d98623bb29bdc9cb1b8249549bcd0f726ef47e44915375855e48e29b9cd0700ee48b29b8d2df1dde35c47638efb0d1a35a494f536f993e32748ad536da58a2dec5ef8bdd17ae4a7490c8c9f193a32545d1921d1d714dae6c690d0a6d33f0434f53679ce21a7a9b2cc1f18464d3478d53638ec2451a9b0ce1924714d7e4148c17227e23d4836535da1964cca9adcb7d214d4d6664c8c971bb14a768b4929d1aa14d5e5389238a5cf3064973535597ae2f747968d4ca6a736cc7098e0d269a35c49a8cc15269f108c926534d9ab63df2940ce171296333c69f80111d3a48ec6788e8b1a2a292c94052a399424692854cd9b07d20b648544d579a1a442a695cd7d1a56355c8ad50499dde35cc6be8d2b1aae385c4a58fd51a7e32ec824534ba20a4d2c9648e7b22d2486c56392a2a69748847359167192a2b1c6a652618ee630c47598eed1dee1a7a99fc3ed134e4c5c3c68c4f1fe63f049a0c35f1ce54cc637b905a975b3d1c80887731e32117c7788f0d1e11354e7968d4c9b07360c6a9533997563d848038ee326724c7c75d8eb9174548c61d48d42a6873ec46a153479eca3c9287fcdd521fd4d2638c909aa57337048515339a00e372c7788ebb1cf64ce459383770aca248c8e485b31eda481c7fe91751b023ac477791052572488495b8f031e463dc478c934917a62f445de921b1d564d1c5de92fb1e463d940e18a6d1e624bf49a18c5514a239ba9a1d3430dd629447375343a2f236bc8bd8a511cdd4d1e9a38eb11dde2ef45e98d81256e401c6c791010c7a43629a3d179268e4c449a18bbd17a640447918c65246239647278cbb0f7e0ebc97e925f1e8e4cbc5d69168a46348c461d90d924064cc29a1d0d90c7a23d49a1881aa69339ec7588eef256e441475a8c9524364d2459381650aca0ddc9038ffd124647e48da873b2682370c7338eb11dde39ec8828eb5192a486c5ec8e1d2022360491092b91e06) (q (ReplayFast.packedGroup 6 0x353c63e94bf29563e0c9cb94bf1e463db4414941516f6533c9cb94bf1f063c8c7b68b27209a530c6978d31298a3afc9a654cf9a664e7c5df94cf1a6230940e1907ea95752ac7c18f231eda2c9ca7194c529bd538ea6b8c951f063c8c7b68b27282a353c8b49219298a4f3c9a654aba66634cc9cf94cf1a6253549a694ab243a305c7c18f7d0d1a08ec77b8d7508be3c347918f6d164e5104a718d2f1e120da49a954d5a9aa3eb29a9cf831e463db4593903928824d4c92a8d2f1b7e506c77f54e593be301aa71c3af182e3e0c7918f6d164e20a4a669253181a29e483a54e1982e441c7c18ef71aea117c7868f231eda269c4148e4f144e259c7848f7f1202204483a8c0d16623b92a6fd48d269953768838e4f12ce3dfca6dc90120dd53667c18f231eda269c77b8d7508be393c4b38f7f10222cc476154d79f063bdc6ba845f1e1a3df4346823b242623246458cd919aa378c9d092771a62477460c8f2f048e393c60894cca9ab12642cf93e8a9a7372485154d1a49629e486c54ab984652aaa67cf831e463db45938b4512b64d346978c21288153367c18f231eda269c8438c3d2109532e6288f831e463db44d39087187a4212a63c14521f13afe6119440a9733f0426b9146a6bb16dc843538fa496368c89f53a1991623249d094c9a3ba49daa5fcf831dee35d422f8f0d1e463db459388291a9e39ec6b08c7d19b2335477d92232666440c64a939f1e5a52fc9e78c17027a532471c938f2892393c72b94c31a620ebc9ae88c91ed646ac78494c529714d766b09213047653147e554c998fa3bec9119103273e3e0ca5f8c171e463db45938d4f1cf64ccc64a8f2d279e269c4148ef71aea117c66c8cd522d2378ca618d312992322c464935d05a23cbc1238e4f144e259c6088ebf298e3d1aa64cef71aea117c7868d61242608eca628fcaa98f41c47bf54c58932167c69654bf9df631f46a794bf2665530e5288acd1a5953067a78f1aa97f3bec63e8d4f1cf632547968f231eda20a45df94bd982e52ee09e90d8a97308ec7e554b78c2e52d648a8c06a9671d7c7f954b19efa1a3411d910720223c646868d0f2791520e70c9482a95f03446279146a95b15b482c54ab9b82495298dd2f71efe4c6a638cb2727ae36bc6d2925524ae302463894a9a6c63ffaa53c6eb1f8152966e790cea94716c48528bfb2011528604981a7073a4f8aa23cbdb17b251948048d8b288d517e2758e1128bd527e5ed8bd904e2513ca298260a8bf1e54a2f549da7d650f2a4dcbdb17b2513c1308d8b25714e8e6a78c7d1e46505c7b69011164e441c11d868d1efa4e8c77d90292933488c8b452f78ee6117c6b08f9d1efe4bdaa4bcd091a5952560b291b50e764294841871929271d847cc549198464952a47d3db1dfd503666b8cd9014e5032a46cc151b8249527fdcc8919b233543be8ffaa9170c348525489814e3dfaa21d0a521061c64a215487834e45928d3ce4f182e40447f78bd7270a3bcc6be8cd719b23354a428f6d1e463bac4b58ae70f7e2eb47ce8f3121f2340c37b81c110d629ac8d38e991e0e281c9988cc31cbe185c3508f1b1c7636fc9e0900ea90b20a460b8bbd21b22c9c60b8a7924a5520e4ef93b4a9032ef45ea8bd31c6618f47c282611cb2363c897547f982e4e147798d4f18fa488c6aa9169027a51247b68f231dd61efc7988093034e34b2a24cbdb17b220a4138944921b151f66a78c7d24463554a26916900be47048fc80a520122fec8524f75a1fa3dd47b5547b9b22226489754798c7a3fa2a3bd03f1f9151d62a88f8aa8e71dcc22f8cd719b240447bf8f1919be43e43db90fca8d3326ca3454719f7e4f3aa37cd4f18fa4a9c9998c9b1e314f9e6b08d4f1ab63f2c639823b220e404478c8c9b27cd51b6a0b94291ef951aea0a8b7b18fa440c69992231936325477d921928d32f74a1e54679efe14a478454659b8a428aa31cd8927ad518673e9374a8bf185c9dad3b51f1d517637b83ab21f5516e60b8f0d1eda05cc6b08d7d1f964d3411d91071e12484c9fd8f7f1a06223437b8f0720b6397c20b86171a5e3c6ca2ccdc724a1515e1578d70a8ab3d1486954539b1651465e19380a89f07ac804544da71e3552a25c21f26e951268048bbb288f07ac1305445a69a3beaa07d1071f063bdc6ba845f1e1a40e47918f6d27ae12bc6c88f091eba283ca07540381a23f04a018e72a88739cc3b08fc0a883370c92a543f994250f678c8f7d28534044a1d868ca8571dcc22f8f0d1c9e441c8088f19282e3bac5368ae70f7e50ac7bf54379b122f5c78c901117a63a9463d9025177a393c72b8f231eda50dc8978bad1cb246aca149424a86f305ca1b543ba20e08eaa1cce590c0644bc6c88f94a74b31f48818f7d2749508e6be8cd719aa42d48578b371cbe508aa1bcbbd10522f545e98c7b082a436431e91011b1e448aa1acf0904754fbe5938c21177a4fbc92a54339cb2180c8978d911eb946ae66b8cd5235550c67918f6d164e2f4c6a78c7b1d4a440c8b490251b82308492a542f8eba3a5487c4f739ee63812a16c0a71d5d50ae9c28ef319ae336466e8cdf27d64fec798875d0dee3a5487e51ab85a246ac06554299e4639c47278e5719b633540e182ad14da34c49cb9417175a4e544f88e051f2a0c7c1ce8d2ea84f2cdc756539399a222328d5d1ab1e72) (ReplayFast.packedGroup 6 0x43f29d6d3ad2a8d540ea818efb27524d32aafc5231ce5557642a88db1a59540e5f29502a81f488c9fa8d5b281e45aaa1dc68d1efe50eaa54c8c51ce5501e6a78c7d24464ccc881940698df31447c1950d1e463eb47b689a7164e308ca8c9255210e369c63794a8aab71c7c9c15559918a4292aabcd33273d5556552930c98e32ab45838c712101554ea868f831e463db46a791031d6a4e7c58393eeaaa332247c18ef719ae33640538e9b21e234243f78e8b223e553e74a9403932643eaa33cf0d28ce441aaa6d50d1f063c8c7b68b271f5a35846a78c7d0d1a3f2c7be8efb2a9a500c999554d9f063c8c7b68d611a9e31f43468fcb1efa4e9477d939f27de4ccaa17cd310f7e4e7c881922324323bec9e7934caa0f3fac876552f9326410aa45cc8717ca552ca868f831dee35d422f8f0d1e46353c63e9529269a08ec77d91072426488c6aa948b1cae54bc69780910e4e45a4784838f2a0d522e7c1950d1e463db45568ef71aea117c66b8cd919aa420c852948b1cb2396c7bf87bb014e50baa83c56d1fa150bea178f6aaa5f441c6438f0d1cae54cc7ae86112a5e15b47844f05a20e3db466d8e570e4e27647ae8f051cb21c7c73b8c4f2a0d552e60c8f831e463db44d38fad2a32048c0e58e731fee3f02aa4cd7725b1551e5f28f831e463db44148c7d269a3bec9119103289a4e7aaa2cfef1e1a024439389d922d248547ae8e13071e3eba9dfc9131eb954a663e8f830d1a3df477d92232a1a3c8c7b68b271f5a35f47778d611a9e3f2ca9f8c152a325234a9484231b6636946df933325b63b1c78d916928061d04157894b225e2f1c7f25543aa1a3e0c7918f6d164e20a47d695431f063c8c7b688291a9e39ec63e8c95275a4d3477d92231e5a440c9cf8c172775550eaa194d3274a356c60a9519280654a40918da71b4a39cc89793bf1f81550e7c18f231eda20a4a0a8b7b1a9e31f49998d331df64e7c9a68c172a3229e483753ad992a3e0c7918f6d164e50549e7921922064eb49cf55419cb24202a9fcbe51f063c8c7b68b271ac21a347e58f7d279e54f677d8d54aa77304c9335539a1b60f7aa76d50d190e32547c18f231eda2ab46a78e7b18fa441c7a3823b0d1a3df477d92231e5a4d2472b809129d954de6809234aa6b0b446f390caaa67379c561953129fd510ea218e5701221c9c8b48f09071e13ac8255531a19614caa97cc871a9e31f430881171e1253b6a769168aa5b54347c18f231f5a3db460a95192a52048c6d38e731f821d849f9552baa1a3e0c77b8d7508be3c347918f6d155a336c66a903f1a5e50cc73b8e2f218e395c5078f53095e3c22a94cf831e463db45938c1524a9549e7c18f231eda269c35f8c1918a22d3c84355259d2249eaa91c90120e95486186909eaa333e0c7918f6d164e494aa70d219220550ce3b08c552a0d53fe66d8cd51bce38ac86353a9992a54347c18f231eda2c9c7d68e71282a4ea460a921924a6440c091939f1ce64c547e05503aa1a3e0c7918f6d105231f49119103273e35545df8a6d271954367c18f23272e5354a86950317ca3db477b8cd919aa53fc9a68efb25b650cca708c8906f61d0474d8e9f21e2304473b87ef1722469474c83211ed634bc72c9506a9c350cc7c18f23272e53546b094ff1f9608ec88395031ab64e949a68efb2a0234c4a86939f29c25462a85d50b1f59541e6e79146a8673e0c791939729aa3584a7f8fcb0476441ca808d312a1a540c77b8d7508be3db466d8cd5178a51eca7b94332a0e3d746978e0506420a54a8fcd110265547662886eb2a37373c8a3551997ca3c8c7b688291dee35d422f8c7d19ae336466a922325b6440c9cf94d3177a02a4a198f7f1ed6051435c942eaa2f3beca4c55159fd64472a89ce8b0acd529e5e28c19164e49549298da5024644bca538e72a80f4e7c61281c3280d54469cf82ad29a5543e60a9440aa1b4e5c7c18ef71aea117c7868f231f5a3584a6a94ff1f9608ec90995011a6253dc697950b86420a549f45501aa023eb2a84d03f1a5d541e72b9503272e3e0c77b8d7508be3c8c7b682711ac2353c63e934d1f963bec11d9223220e3d74404824f1a5e45a46e48d89214554167778e8b1e0243bc80b894b29835304763547b978a51eaa69d39f182e52fa6d5cbc5182a309c59386eb18aa44bc6d58da5227e04c492554bfa80e4e7aa81d3971f063c8c6a78c7d2a0652fc9cb8f831dee35d422f8f0d1e463db459382711ac2353c63e8cd919aa534c9cb8f831e46413469794c329ee34c2a69d04d298653146978d311d7e4d347e58efb0476488c883921306f6232479794d305a1540e9998efb29aa53fc9a6550194a22b349f454ff9f063c8c7b68b271f5a3054a2092531a5e048c1908e729af335e469f54fd855e3f52a7dcc1512963bfc6df93370162492aa7ccf4d2471534e64390cb1b2a379c6f18f5d22d20c7ca6954f798a23e0c7918f6d134e306498b54f590da5332a79cdd318a2135c8a34fab954a3eaaa78caa5211d53be7c18f231eda05cc01e93daa9db0e3c82554eb9f0634c460c8ef71aea117c7868f231eda269c97454e9934e05cc77282bb24d1539e7c18ef71aea117c7868f231eda269c9748f08a83742a470353539152537e48a94e3871e3f42a67d40d2957029c0e08e8b21e152fe9cb8f831e463db4593941516f6))) (q (q (ReplayFast.packedGroup 6 0x526e24b949aa903315497a55539a9e39ec63e92231e5a40a48b4541da0223c646158bdf17c230bc95790530bc20982a5bcb37296d4cfe64a8c7d1a9e39ec73a950d293a3bec7968f6d17ca51aca10939ea137393c64d950d1cea3c64808910704761a3464a8c7d1a9e39eca4e8efb1e5a488c7b68b2717ca51ac6be8eef205230544f29169249636dc6df8ec71e360abca10939f2a8b321c7ef54ed9eda2c9c64a8c7d1a9e39ec73a950d293a3bec9e78f2caa674e44a998d2ea75b306c6df8d36aa6f35f44a58f1b183636fc62153a3990e326ca868e751e324044883823b0d1a325463e8d4f1cf6527477d8f2d1eda2c9c70e8d7d1dde4e8c60a950f13ca378c697924b1c3636dc6df8ec71e360abc6f5894b1fbe3f8c7f288a90ff20ed474291592512457c81f9536aa1b353c63e8f831dee3c8c6ba8f6d08be54349d695291a5e53b4aa28e011a6254b472787bf0e8653bc9cf909b2aa23dfc883823b0d1a3df477d933325b654d43a08e771a2a3a6a84dcf831e464eb47008d312a1a54a469794ed2a5a1efcaa294ef273e1d0c7278c191dee35d422f8f0d1eda3eb46a78c7d24263fbc11d8f7f0d1a3df477d922326664b6ca9a81bb1cee345c68a8d1321362f1c99f8d4f1b2236247ae8ecb22d14cfe89780c1267d426e0538cd319ae336487887ef04163a5474890fb1d2e1f146fbcdf719a153be7c18f232a5234bc7008d312a5a393c77b8d7508be3c3481c8f6d282a2dec63e8cd919aa440c69993a524462f443469219047606ec90995351cee345c7b582d11f123eec7fa916b1c2253bc77f55359b9e52ba700cfad034e024c9f45545a75a53b47c18f232a5234bc669950d1dee35d422f8f6d19b23354aa68d312a5a393c3df87432a86440c9cf8c872a8a55447008cd919aa313c6e791471cb2244c7b595351afd380673b8d171a2a3dac74d82d1076a432c70091aeaa8b3e0c9d6954d1a62543479195291a5e53b4a9687bf1c9e1d0caa19103273e321c7b68aad1dee35d422f8d4f19ae33647f78f7f014e43c43f78b910022082c74a8d771d2243ec87c954511ae396c84d8ff51cb23dd66fc9288aa8755346988c951e4654a46978ef71aea117c7868fad1eda505463e8cd919aa488c90c8efb1efa1a3411d910724263dfc645954319ae336466a8c5f189e373c69691471a3e348472c8f74aa873f0473b8e731a2e115c38c8add1ed645341688b031f12432c6b88df92a970a9c7fa552d9f063c8c7b689a71f5a54b46278fc11f0239caa96cc191f063c8c7b689a7262d53b67c18f23275a54a4697950d1eda269c7d693851de63d94a768f6d034e54b4a5054ed9a621afca198fc11f0239caa94cfad0e521a949f4552da86639da9c5c729271555360d380931a594eb6a868f831dee35d422f8f0d275a5534a9695290476441c9098f1f1a6253b4a968f83275a553477b8d7508be3c34a94823b24263c7c6988c19220e3c8c7b689a72a964d3477d92db0e8254acaa88e9b1efe3044838552ba20e3e0c77b8d7508be3c347918f6d134e1eec2b68f7f1e1220445988ec29e3f3e0c77b8c7b18ee3fec3be8d0305a23a6c3a08ca6aa5b54b4a868f1f095e2544727954d275a3e0c77b8d7508be3c347918f6d1ac2353c63e8fcb269a08ec77d91071e12488c99993d728f64fd46ca8f5d22d2283ca95838f13e23c9c7e24f1faa5a4eb4a868f831e463db45568ef71aea117c6b08d4f18fa3f2c9a6823b1df6441c911933325b640449eb8b0728f636546c4908321023d748b48e571cb60d04a95921708620e2478f8d6eaa9b4eb4a868f831dee35d422f8f0d1e463db45939039282a2dec63e954d0476550ca0e95432aa64eb4aa6823b1f063c8c7b68b271f5a520477d934d182a543ca8c8d2f0246236c73954819f063bdc6ba845f1e1a484c883950d1e463db44148d4f18fa488c9999103273e305c5738bbd1efe520486c541d9a621efc2d8939f1e12440c69993a52446356ca46950f1aba45ac69787672839554e9d6954d047654347c18f231eda50545bd8c7d2aa629b44a8939f220634cca0793a4aaa74eb4a868f831e463db45938fad282a2decaa98efb269a31c4699939f1842510498a8d2f1cee21546375553a75a553411d9107202254347c18f231eda2ab44148ef71aea117c6a78d7d18fa488c99992db2206554c9eb8b0728f64fd4a5f939f269a365484190811eba45a460e8e5b068254ac78d921707124ffa637cc6f1a614eb6a868f831dee35d422f8f0d275a510ca9f823b220e484ca458f831dee35d422f8f0d288654fc11d9213275a321c70e8f231eda2c9c0b98d7d1ff65574681877d05a222346978e9b1e0e543c18e83b5269a416c8d78e5f1bd6516478d548b9a62522ca76ce4f0e8655447bf545998265162a21d3ad190e54347c18ef71aea117c7918fad1eda510c72786bf12a212bc3128d312aba34bca198fc11ce653b4a678f7ea8874eb46438c952a1a3e0c77b8d7508be3c347918f6d155a3eb46a78e7b18fa54fca93952d047634c49a6955d1df634bc91194431e594eb664a950d1f063c8c7b68b27282a31f49d6942f275a393c7c18ef71aea117c78695032a7e08ec9098c8b220e54347918f6d164e31f466b8cd919aa340caae8a071a5e1d74a878e95269a3bec9119103273e25ac573945b1efe123437b8d2d1a42) (ReplayFast.packedGroup 6 0x32546a78e7b18fa336466a95191c9e4ffc727950d193650446458c95282a353c66c8cd5164e355464a950d1a9e39ec63e8e75293a3bec9e78f2c9aab3c8c77588c91e5e0b448658de32aa63beca349219291a45a29ffc5b31eda3cdc9d38f231df63bac9118f2d11923cbc9e782d11246432c9008de71bc64e448b48dc1209a3f246e9831f202954669c28ef31eca54349f3956b2762326ca088c8b182a32546a78e7b18fa54649c28ef31eca2f9464d8b2727fe3554791904d1dd554662d98f6d1e6e4e9c7918efb1dd6488c796904d11924f3c7e483771246482c8fc956905a2432c6ca8de71bc64e44a8c9168aa7b029c74d90f11a121fbcaa78d2caabb0c3440880bd20c155a664d94111192322c66c8cd51e5e091c5138967182231c497b881116623b929ffcb272a1a39d4a4e8efb27fd4ec6a868c9b2822322c60a8be528d64e147798cd919aa3d949d88e4f2ad255747b68b272a1a39d4a9e555d9e62340c503955d111a3c1c6aa8b2706ee248c2d98f37274e481c9008fc91b864c547278d7d12d62b9c63892f72662397c30b92511e354c569cf93151d364e4418e89d91ba6416c72f90ceaad33054ab44d55982a54349e792551aaa370c77d92cd28794ec69c28ef31eca543464d9411191632545f28d4f1cf631f49d893b90b663db479b93a71e623becaae8f2d1f924f3c8da873b28b21df498a94cf27224bdc4ec830d2149516664a8c7d1a9e39ec9c28ef319362f949dc8f37274e3bec79693cf06ee3ff4a86946b289a4e7a9dcd50d164e2ab49e78d5527723beaa9ed3cf293a54f29d8cc152ad355a47758f232ac63db45939440a8231dcc22f8f0d1ac2484c7f792dd282155aea8693e72ad64ec435f8c2318a232549c28ef31a9e39ec63e9458a76355aca8693e7276254345f2946b14da4e7c64d862521364bda9d8d56b192a326ca8693e7270a3bcc6a78e7b18fa3d949d8953129da5254a76950d27ce55ac9d89531190e4e147798e5d192a326c556955f1e463cc4637877d262a4f2c84193911cae1844a7154958b663db479b93a71f923cc477d8dc318de4c54796939113b2374c84194950e76495492b8c090a46373462e509b990e393c9c28ef32136533c79854e3a9c631c2aafcb272a1a353c73d8c7d1cea3eb4697949d2866370c77d8e7724ae3cb4685955ea6c731549b154edaa1a4f9c9c28ef32aba53b479855639e4634c4aae8d2eaa63321c9c28ef31eca3254a868d4f1cf631f4a988c15190e40e464a8be51c3a50546a78ce702e62c9c92a93cf291a36cc6db8dbf1aaa48648b48efb29f63bfc6b88deb055e3f547f2923d076a1fe48af85991a2a43aaa98c5b31eda3cdc9d38f311df655749118f2d1f924f3c8da94950e76395c048872722d231c4a9894e2a7634ec4ab5d50d27ce31f4ab59563190e4cfc727886d18e24f1ca8693e72ad6558c99f886d18e2326c4f492f71c9e398c8268c8718fa335c6758cd919aa339c05390f10fde004474a8f3923ae43e4092904b215e1e5487453c79dd64f1c75f838f0ece412a9d1cb2724aa494c6d38dc30246451c965533faad631449c28ef31eca308c64a8d4f1cf631f4a4585b31eda3cdc9d38f231df63bac796904d279e3f241bb920b262d516e2288f289d7f3c8c7b68d2f164e3afaab1d50d27ce55ac6118c5117ca51ac9c28ef3273e2efc0e195630b663db47918eeb1eca41347e4945b1b8620648da9560aad7325464d950d1a9e39ec63e956b267e4e8ca4d82150c163bac791946d1a623db47d68efb2aba4c545938f2d1a5e4e446e18dd324ae451c2918ffea67f54345f2946b273e4cfc6108f232ad23baaab5d50d17ca51ac64a8c9b1a9e39ec63e956b297230849d754b9a73e526c7758f2328da34c47b68fad1df6557498a8b271e5a34bc9c894411b86374c60492570a4652e4739556baa1a2f94a3593a3182a4ebc9cf549b9916325464d950d270a3bcc6a78e7b1afa3bbc63e904d298655a41bd8f3118363db473a8d2f04e22c9c78c949d1b86404477d8f1b24ae441c9118f2d044e08ec3468ec71c160abc7ef8fd522d21e54a4d8c70a7473054ab48eeb1e464e8c69853af977e55a49d78eeaaad34e14779904d29863cc47b68d2f164e370c92a55678ada4ed2ab2c94b2579558e6118829164e269c83a92530d8e421a9e3d50d1a9e31f49e35561984649529e3ceeb278e51b46e09516a75323645529056aa8f1e547e8545b83862efc83f550399ae3354513942f922a42d2a2cd48b1e6e4e9c77d8f2d279e0ddc9058b4f210d522e6118b27134e494c0e59086aa7f09ac07492f718e2510e4088fdca7ff32546a78e7b18fa4f3c7964f57a5b23d5c6a0538f9b9620a4593907514f223d49c7540fa8d23cb29e5cc9b2a1a4c549c88eeb18de32549f394151a9e09c49e58efb28d248648b48dc11b1a045c85153159bce2b0c98a53cb955a1df46458c95193654346a78e7b18fa3cb49e5940f213d31be64d950d1cb2154498a8de727214f2e6a78c7d244645a45f28c9b2a1a4f2c08b8ac327214c5664594c91d114ec6a868be528d64f9c9cf8a6d177e4e1477993b1184220a483f53b19e6e4e9c77d93b098e31dcc22f8f0d1ac23c2496e8baca81f0c34a6792f6aa63378c6438c9b2a1a19cc27592f7175a0c34393861121023f249c88e592a6240faa8cc31f2571)) (q (ReplayFast.packedGroup 6 0x4ccca868efb28162c9c41493e7182a494c53c906ea9174e7c3a093fd19120decaafce9f1e6243c4aaf92a30fdd529e480881120c135be77d940b164e54349f39415279e48629d8d56b2a1a4f9c9c28ef31a9e31f47b293b11ade4ec4a8693e7294e314435f948a9adf16cc79b940b1df64ccc96d8b07194235bc72784af18e22f1463e8efb24464e147798f652a1a353c66d8cd5182a44c41bb85652392481c8bc8daf1b2a36446c494fb272245a47378e2f141e508c74390c69adf2c1c63e93851de63d94a058efb24463cdc2d9913119422c1c5e2950d1a9e336c66a8565236a47248bc873b1b5e36546c88d892102420c9c891691cb60d0472b8d6d071253ec6b78e6f0e5a38bc74290c6a9db40b4052544b9dde36cc6e18db71b7e3f24763944b1e353ca69dc939f18425442898cbc5182a49549298da71b4a048c81691311f3253ee62a914aaa2320645ac91b52a2245e2a53cb27276254349f38c15294e4f5c6d29254a94f543459393b1270a3bccab5941516f6353c63e93331a663bec6aa8f3128823284a538e4f14da12bc312939f18e24bdc5708d4f2ad631f49999039281a070474594faa94f4ec459394411a9e55ac63e93331df62ab4a86943f185630a484053cb9a8637cc819542197be50faa20cd4f2ad63ad4a8693e7282a4f3c90c53b1a70a3bcc7b2956b2a1a4f9c6a78c7d19ae33649d88e4f28823db4a058f231df63bac911933325b6440c5e28ca1284251047b68f231dd64e14779909b1ec950867988c51184627a40e1886d25ee4e7c6388ae1028a43e40e08e8b18fa3bec9118dcb1a9e35f4877838f0f2a45a478d948d18020ddc607920704664cdaa03d1b522655106a8693b1288221b463881c313d24f9c6118c51164e393c9c28ef31eca501c77d946d1dd650845eb925524a64f2c09194b0a8432c9cab5950d282a2dec6a78cd719b23ad4699939f2842328497b903915c2051487c81c11d1653eaa03d50d276251044368c7113d24f9c61188291c9e55ac6a78c7d24464ccc96d940719424eac97b8ae1294e51eca868ca1272205cc6a78cd719b2051422890f91e520aac72c8f3927ea508c8b454a79dd63c8ca538facaa23369492a4daba7e24872a7dcb2702e655aca8693e7282a2dec6a790ef29f61e5490e93f11dfd5086a8693e7282a4f3c90c5441a7624e147798f652a1a510477d946d1aaa3bac79894212a1a3bec5eb93e7182a2c9c6d594b10246494aa20d50d27ce3054593817310524ec4727956b1a9e31f4953922326664b6c881947b19424eac9c88f1928824e7ca88812b18e24bdca768eeb1e4650c46c1950f284634bca71836e98131e5463854219c9e55ac6a78eb5282a2dec6999421273e3024650950d27ce1d0462e9039282a2dec6a78dbf1b823bfc90e894b21de2b34528951498bb2c9c60a9254981354349f38b27282a4f3c90c5421aa1a393c09594211942495c97b5421a82a55ac6a78eb52a1a4f9ca109218a4af05146508cd719b21ae487c886b14a22b348b254e39d0a40faa76cca12a1a51ec9c88451028a3ca472c93eea7634e147798f652ad654349f38d4f18fa4ec4a76940b1df64ccc5e293851de63d946118c5118de538c1bb920b169e421aa71cbc50b66308cab092531b4a048c8998f6f0dd6342c73753cb8dd62f146d38da526274c4c8994c6f9846372c8da91bb2ac2494c8438da313de46f2aafd50d2ad64f9c611941516f6353caaf85450e8243c43f7806121b6308c4a08d711b6e4952aafd21d1b824952a4acdc1249553b6a7693b0a75732849d554edaa1a4f9c628948aa7634e1477993b11eda3c8c7988eeb270a3bcc84d8f64aa6322646c89178a1372b345288fa8a7574a9ca1e53fd86f6322466c8cd50e823a7c87887ef159a4a8a9d8d3b1270a3bcc7b2950d27fa5104a368eeb1aaa3cc4a868ca127554ff6a8693e7182a55ac9d88ca11dba20a49cf8bbf20fd4eae7be868d0476441c8088f1918b2316ca82cacd14a24f22a0ec77308be3c34a0e9106a85f335c66a942e9aab39d4a4e5441aa1a4f9c60a8ca1164e05ccab58d4f18fa3bec9119333178a51ec9c894411942543477d92a71e324044883823b0d1a51ec9c88c7d244630545938173270a3bcc6a78d7d0e82355479888a92a0a2c9ca465505a2d237941279505159a294488f54419dd63c8c69894411a5e4eac37593fd225e45a46ca8155207e54dc70d909aa7573c8c59394412755426e9ff90b0a62b3a0491e4d559942543477d92a71e324044883823b0d1a31f49118d7d1dde353c9d68d371e36370c6db8dc11a5e3b1c8b488091282252c81f902b27ff3c0429953a797be50f276ed41516f634cc9d28bd71db951666a78c7d24464ccc88194d2a7634e1477993b11ec94ee69cf8c21297d54664a58fd4a96f385ca5b53b1aa1a4f9c60a956b25b63bec3b9845f1e1a4b5c6a79415164e4ec490c8eb51b5652c40919252a873337478c9438a76354349f38b27279d55aea8693e72ad64ec464d941119162f94a358cd719b254649dc8e4f0f7e1d0c9cf953d25ed4ee69d8950d193650446458c15192a2f949c28ef31a9e39ec63e8cd719b24ee4a2c8f37274e3bec7968bdb279e05941bb918b231a482c7d2955d25ee1eec0538e9b21e230443f790871d2a398487d5519a70a3bcc7b2950d27ce55ac64d94111916) (ReplayFast.packedGroup 6 0x3bec6aa8f31075e02a463887a10932167c9d78c171c9e50546a78bbd08363ad490c94491ffe19b488e8cdd19be39329d7d3af28723dac3ae91dd1d2a51cc8838ef122394ebea0a8d4f1d6a52f490c54b9a8163beca6292da9fff335c6758cd519ce3c9c8f590af1f8a0d64874549ba98a4ec275fcb4527614ee6a8693dd273e538c6a78e7b18fa50445df93b92a1a4f749cf941103864ec49c28f291de54ee67758f2328da3bec79693b929793ca6a6a8b451e61538e9c28ef31eca4ec4a7188291eda3c8ca8a8eeaa9c7538ca868ca1192a3b749cf94591df65084a728c171e514f1e8c693851de624ac4b38a271e624bdc638890110221a1c831533f8b3e4592a8ac4990b3e3ea262ecf3118a2421aa71d50d1a9e39ec63e93dd273e305ca7193b1270a3bcc7b28c5d2a1a4f749cf8c17276250546a7882929c2531475a93bb24313176a058efb298a4b6aa71ceeb1e4651b47b68efb10524eec79654859cbe48eaa18ce4f192a32849d8950d270a3bcc28391650126500c97b80a91e623db473a949d1df654346a78c7d254e4ccc5de9438a807335c66c86b92805469e5eb943e9e5341fc5dd82610c7a41ba7c2ccb11f4553965f0943ea97f20a49cf8c17297d51265e8941516f6353c72b8915289248726b7d50d27ba4e7c5df94bca77320a47b6550f946e46429eed41522064f74a3554579e4e002aa2dd45b1eb955ae6148c2f0521534e6d18da1227d5386a0a8bd129c2534a9d8d50d27625044ab593851de6335c66c94572a1e3bec96d8ca127721d046448d6f164e3db4a728e4f1d3643c46848d030fde2e448b28f311d2a1d0ca0192f6a9cb35bc1bb920b164e3db42d9950d276250449dc8c892ad6543c77d92db0e8232849c28ef31eca4f9c60a8cd719b253949c28ef30efa1eec2b68f3125ee31c44088b311d85539674d90f11a12340c3f78e6f1e623a547fb8e61102243ec97b4d6faa1a4ec4a0893b9191255aca878efb25b61d046b78bd719423c64808910704761a3463e922327ce30546be8eef1a9e523492a91691b6636dc6df8ec729ca3c6a9dccd6f17ae5434ab5950f1df64b6c6508f1918fa488c88194571cba4e1477993b128224f9c66b8cd9273e4ee472787bf15ce4bdc35c8f852772393c63e950f1df6488c881939f2ad64b6c65094571ade4e147798f652a1a4ec4a0893e7182a353c66c8cd5164e4fbca4692531a7a3964068836322d2048c9658f6b27223ca40654f859eda3cc437b8f8521f621ac68b916500c22bec8d34f299eb640fa9dccd6f18fa543c77d922322064e7c5de945717ae54349f38c1527723ca43d8881901a246d4a00d4011f31543ea2b8d6f17ae4e147798f652a1a4f9c60a940b164e49549298da71b4a048c9e894b0a8af35bc5eb950d27ce3054ab58d7d1dde353c63e9457194250fc76e8f191df64044911910704761a34a87950d2ad6515c6508edd270a3bcc7b293b128224f9c60a8cd919aa50c472794852862393c6b7950d28ae32849c28ef31eca4ec4a088cd719b233545de94e30b663db462e8d6f29c64e14779909b1ec9317679880a925ee051435c90f910d63a647b58e590c06141c9c88e6f1b223754627902d229552169cf874119123a6c74f90f118221fbc5c891a51d323dac72c832125ea4e8c92a85b31b863f22a87ceeb1e463db47d68b272a1e523492a92531a5e45a46d98db71b7e39040918ec71e3639cc4a0812d055e434c1638f551fc652149cf54e3977a54349f38c1510522c9c9298a7921b150c6a2b8ca11ade2f5ca8693b128224f9c60a93851de6335c66c8cd528621d0464493fd06f63a6c74f90f118221fbc5c88e95234a3a6463085451ed643e472c860325ee4e449fb8f311022421c3918ac91d0e3e62a18d50d2ad6515c6508edd1ade2f5c9f38c151b964e7c9dc8bbd0f6220645ac9511236a49549db92529d0f37548bd53f79eda4fdc73b53b79b46048c098902118ca3e62a20cd912721515e6b78bd117ae4e147798f652a1a4f9c60a956b1b96505496d92191df6440ca36940b1dd62c9ca2b939f177a495492993ef1b46048c098913f18ca52c2a2bd3851de63d9477d940b164e543481c93b128224f9c60a8d4f19120deca46925522d236cc6db8dbf1dfe252ca2b8fd49adf4e147798f652a1a4ec4a0893e7182a55aca0a8b7b1a9e31f466b8cd9266634cc77d946d281635545938d6f1dd651046509039276e4e147798f651a9e55ac63e93331df6502c59393b12a1a510481c941127ce3054a0a8b7b0e823224a469255243a36cc6db8dbf1ae2539477f53b7a73e4edc72787bf12d62b9c7988c7125ee340c35c86f721f629ac78393310c2e508c77f53b7aa1a3beca058aad276e50faa11cdbf24a95396157955f92963f92a45d087181a41d26b7cd4f2ad631f49998efb28162c9ca0a8b7b1a6654349d89411270a3bcc66c8cd51ade393ca45955f291640e46b78d4f2ad631f49998efb28162c9ca8693e7182a50545bd93851de6523492a921d1b66370c6df8eff287e4b341b4895b1e620ebc6388b3729c9557e9cf874127fa3224aaf548b9a9e55ac63e93331df6502c59394151d6a54349f393cf243150463b9845f1e1a484c77894109adf353cab58c7d26663beca058b27282a2dec6998eb5276254349c28ef319b233546b78ca12822522c6a7956b18fa))))) (q (q (q (ReplayFast.packedGroup 6 0x54346be8edd071e3c6c25e8c70a787395c72f93c2a84b304c0b994b91a5e40fc9c88aa5261a09840ed863724d144e6a6a938b1dd634bc6988c5118324c5aa15cfad2762384c7e394d51ce63bac6988c51183250c2a39d54d2761516605e883f02b64222ab8d4ff27213b764a58fe32883183c87654b99b8e21dc92854e3aa1a4f749c28ef31a9e31f4a7194b91c9e4e7c3df8ae7263651046508c950d723b747988e75293a3bec91193332ae23db2a20d50d29c652e49ee939f0f7e4e147798f65288220a4a7194b92a1a4f749cf8e5d0ee6117c786945929c652e4a8693dd273e29b4a0887bf1c9e39749c28ef31a9e39ec63e8cd919aa326c64594731e6239d47d6949d28563c6477d823b20223cb4346913900164774a128a071cb212345618c1127ee4e4289ccc171fe204f45ed8bd902e64ec46be8eef1776098489c8e111c12530289cc7811fea3f1c7208ec91ce600245be8d392271516696b92db28563bec11d868d1ef951069c28ef31eda502c7988efb28e64b6aab8cbbd194254343df93851de6393c536941115ce4c6c35c8edd1e6239d478c90112ae2002c1ef91dd1f3e5094a018e5925465104897557184e22ef49d881bb1a9e3eec7fa91691b66362485180c1225d3b769d88cd719b21bdc87d886b0126521a9eecc7d220651ac9ee922317ae50fc77d54b9a9c64e147798f652a1a353c63e8cd719b252e46508c951dba4e7cab89411182e516441487b110322d6402f91c10b663db479b940b231646ec8fc80a51e323bec808922326662f547d294392316353c64a8c7d270a3bcc7b2940b1df64ccc5ea8fa5177a3284a868f371e324044a0893b12ae6353c64a8c7d270a3bcc7b2940b1df64ccc91193b12a1a335c66c956d00163e7ca2e918d120228543439062a8bb4c6c35c945caae731c40b6957300164774a1280931cb23ea4a209178aae7353c64a8c7d28163bec999922327623eec6b791691b6652846c494bea8733cc4a1c8c712ae6002c8ee8f9f29c24c6c35c85ad21f2509472d9540aae74ec40dd8d4f1f763fd48b48db31c2a3624ab990a2a8b35434a5c8ca1192a3b749cf8c1728b241fca868efb284253945dd82610c7a41baa70d18d182e2044a538ff7118a3e62ab9c0911f91510638f9440a97f0244851556d9f7635bc8b48db31b122b2c8515571aa1a52e46508c951dba4e7ca7193851de63d949d88d4f18fa2efcab8882916b247042d9940b014a3bec9119333160e54c48bc93911b5e36546c49169246e55b42998f891f7555c6a5c8c95270a3bcc7b295712a1a52e46508c951dba4e7c5df93851de652fc6aa93ab2ae654346508c951dba4e7c5df9039276206eca708c1d1dfe069c0498e1125465132ab9cf31184a41faa5fd50d2972328464a8edd1a9e31f477d94bf266555c6a058efb28b155be8bd8f98aadb556ca7d8e6e9adf3f1c6b75237992a39749d88cdb19aa3eec3f38e8522b2420c72b8e05218e346491b4d6f834e3ea2a3ecd8f0bc2361c89a544d87be3fd2a70d07f273d52e6a7193851de63d94a8694151a9e4f749cf94b9182e5384a869411270a3bcc7b28d4f1cf631f466c8cd519362f94645944d1a9e39ec63e882928fa20a460b93baa8fb3cb460b907f2a1a3bec9d38bb51776098431e906ea89b16cc7b68f3728163bec9118f2d17b651343d88819231646347d2947d182e4ec49c28ef328725534798547d98e251cc798955d263616b4a3e8c9b1cb212345618e6f2722313c6b7547d9ed60b448658de71bc64e44a3e811722d1538696d94e11df62ef4a058eb510524eec90c5473aa9a4ec2a1cc81923761ec4a248c4f1f32115c5988ec2a89320648dd8b4f210d513677d8be528994ace95492b2a8af515c8574d6f9baa37329d7d20b065946aea238f1aa8ff52843939082a6371dcc22f931a98bb1c9c85254b9aa1a4f749cf8bbf270a3bcc7b293b11a9e39ec63e8c1729c255349c594b9182e2efca8693851de6353c73d8c7d1052269c9c690751e5a16dc77d8d5518b952e62d98f6d28163f247988efb18a23cb49c6881923764c5aa70d50d27ba4e7ca0a8d4f25b63beca05882929c24e34993543188ae421a9cac611272150de39390a4a7731d8462a8290a74f326c9d354e3a76254346a78c7d29c6393c9dc8ca1192a3b749cf94372a1a4ee46508c951dba4e7ca718e4f27624e147798cd919aa4e549d893851de6070c7945395a8224e54a8694111c9e336466a800b0fce47747cf94311ed54e567dd94d5168a12642cf8f31254644741d7875d18e23dac56f9394a86f3bac791946d1eda3bec138922326662ef4a1b8f232762070c7008d30a86f06eca1b950d2822353c64a8c7d28da3bec9998f231eda32849d88cd919aa002c1ef91dd1ed639648978daf1b224e4438f92a31cee024c8a38c4f1a6150de7dd8ff522d236cc6c4943721454ee6a718e4f2762543466c8cd527ba4e7c9dc94b91dd63bdc791946d1df64b6c5f28c8b28fe52e47758f231c024ec2a3fcd3103860ebc6388ebf1ed60b448658de328fe395c8d54ebf9cb212345618e772722313c9fb54b9a70a3bcc7b293b129724ee4a8693dd273e538c72793b10ee6117c78693851de6336466a88291d7e4ebc75f950d27ba4e7ca7193851de6070c6b78f311aaa3bea6b7c8291a9e39ec63e8d6f1e594ebea4d92d725b6) (q (ReplayFast.packedGroup 6 0x38dcacd94ff0112431c7e48e6f1b6a52e462a957aab37396472e950d272248d43088d0b213e3dbc7c7811ea9473cc462893b129c6321c7b2940b0b6654346be8c712afe002c7f58f551dba3c6c9c59580a8df45a4a378bdb17b24e147798acb294655349d8546f98e213ac2358f31263631441869589270a3bcc7b28fc928de02448dd873b2149562eac591692b3656447988c512b26002c3f38feb1d0a34fc3ca8f1b183e55c4a2384bb2386566405290a5210631b4a49559b9a9e31f49c28ef31eca502c77d92232b1645a45ed8bd91eda54346388acb294655349d855719cae55c47ff559994f646ec8435593a9c64e147798f652b123f240488d7d2b26527c78d559799a638443ca95959fea3f1c81e5593816a511c9ed92070d915646aa693b0ab173974a718c871eda4ec4a8693851de631f46f18e132b163cc462895911eda4e14779958b1e62378ca718c871eca502c6be957f1662002c3f38feb1f3e4a2469f90f11cb2252c78d8c1f29c65434a2e80a71dca4c6c8dd830d0e764202ac8cc71071e412c69f87671722082c9448e9123ee563e7e38d17141956369059148ab1755349d855719936395c08b9570ab134e2c9d854a39e622cc4ac3845923fa470c47294a2ab0f423c84985e12b0b24fc130553b8b664ec49c28ef31eca3f1c9c58f6f1f921c64a1b8af12a75560e7098c870a2e0a9c97890ecab0330647e4946f203a52e2abfd3b11c2616cc9c28ef31eca3f1c9c58f6f1f921c64a1b8af10e4e54ee39d91b723763fcc6338ec2aaf7481c8a44f8f95ba464a62ed3851de63d9486b940b1df64b6c7b68f2327625314775547f9a9e31f477d922322d24ec46be8eef1c22385470493871f923b1c8d9849714f64f4a86bd3851de6543486b92db1df63554a3f8f312afb31444d38c19169e421aa39cc7128be3bfaa3fd47f2a1a1dcc22f8f0d21ae4b5c81c92db1a9e5054a398aad02e6538c9c28ef31eca4ec4abe947f2a1a435c96d877308be3c3496b90391a9e5054a398aad29c64ec45bd8bd118ba002c7938f9f281a4c6c1868f8f2a1a538ca3f947321ae1dcc22f8f0d25ae4b6c62e800b1f3e503498d87e7288255ea7c7cc7128be3bfc7c793f1071e48727c7cfc51cae4292abed2191d6a2f4c5ea8b0727ae4fd46ce8da51b1e4f7c1308e132afa002c3f38f271f1e5434a2090829f1f31c4a2f838f1dfe3e3c72f953aaafb3bec3c08ff52942390415394331ae252c45818b7d206d31765e88efb2a1a2ab49d894e3270a3bcc7b2941516f6353ca50943329621c6485294371cae0244638921d1c260e3c7fa8fc50a2e137c74590eea8ff543486b92db1df635544d393851de651fc628946ea8ff3cc4a8694e309d631c486b9473155a4ec49c28ef31eca50546a7947f155a4ec4a7193851de63d94a86867309d64c6c638830d18ba5282a3fd2191d6a2c1ca3f4d85982618dc807557baa1a3bec55688af270a3bcc7b2830d213e1d84a58868728b15106742877308be336c66a8e570c22510466e8ef11c0a55d2a20cc7b18ee4572abacf5d220d435e86b950d270a3bccaba8d551e62314460c89a7169e421aabad0d728e6353c73d8c7d1df63cb4aba8efb18fa488ca718c87193605cc6a78d7d28822f6c5ec8c7d1df6488ca718d4f1afa002c3f38feb1eaa3a1469f957b2a1a353c76e8d84aaf73c6ca1293f122d15106a4f94411e3555e666c8cd5091a342448755779b8a307c25e9250aa973824aa5546f98322d3c8435395aa1a4e546a754c9a762336466a8de31c263f1c6968d151a2e532448753c3a762334ca868d4f1c223fd47e3903d272b252c6c2549f990e4ec46f58e111fea3f1c28b8d2d21e2345474954259826538ca8693851de60e3ca128c709b0b1e546c2557598fa3bec91194e3190e326c55693b12a1a353caba86990f7615b498d8c71061a527c8b48de31c264a2486587e70a663f1c9ca55759df631f4911817329c6353c6be95751e3651046be94e318fa3bec91195751e3605cc138950d1a9e002c79393c3171e35dc3f38d7d29c631f477d92232aea3c6c5ed8bd9190e326c72e8aad276254346f18e1325123964a37838f08d64b6498d8e572a4151be3f38e85001647a47aa8feb1826538ca8693851de631c483480a7284a43b29e1d169293e511c9ed93c318e14e5669690a52ab64e52a20d4412a1a2f94a379011220e08ec34693b11afa3bbc7098ff51e9e3b22a20d3f122d15096a128f3118a25304a745575990e4ec4669950d1a9e3844aba93b12a1a353c7f58f551dba45a4a4f8c710a8e510495a557580163fd47e3903d1296151c6c2d169293e31c286bd54d27614f4e8048dbb07ba4f4c851549f9596527aa39d50d28e64b6c77d946d1dd635549c28ef322723cc462892db2a1a3bec6aa93851de63cc44d3956ca49337241f6827115e2125c8678daf214549c63e0866d012a1b446a7941527be372496d8efb07da09c49d8950d0ee6335c63d8ceb19b631dc153910b1ae249c49248cdd19be3bc486b8e4d220e395c8089217171a3614850544d983e02d4928545d99ae336473088112636029c87d556d98322d3c843557398321dcc22f8f0d01d254fc63892e91de144e65a293b0a873371460f8c42aa67395ca718c871936543424b88d92a6551cea3993b12872269c89c93b0a8733c8ca628eeaa983) (ReplayFast.packedGroup 6 0x402478d8ec71d9238dc4cb8e11293e0abc6b6800b171e47746ff957924e2434aa90cc9b191254346f194c900161f9c7f5928921e2396456180a727224c6c30885292a4155fea8690d72822538c9c28ef31eca393c3be87bb0ada4c6c638957f2a1a538c86b94110ada31c43dd931b0efa393c9ca9415270a3bcc6a78e7b18fa526c7988b31270e5634a8694e321ae50442b68c710efa4e14779949b1e622cc43dd931b1022393c9ca8bdb1d861c8c8c5918d1f4a5572ac6d2191e5a45a477d8acb276603ac3439092aaff4b6c77d940b1aaa269c798881116623b0a9c3d50d29c6435ca08856d18e21df49c28ef329363cc459887bb263620447278d4f1cf631f49c38de321ae5434a7194110f764c6c3be93851de6526c79888111832326c2b68c711c9e4e546448f6528de16ccabf87e7251239642468ac31cde4e44627958d1fed4e1e7968efb2766269c761558d9baa5632a37c0bd061a204445786872111526ea8694e321ae50443dd931b272a31f46a78e7b1cea527477d8f2d061a15b46388e4f1eda2ab4ac494371a5d4e56a71950d21ae504464493851de63d94a0a8d4f2b164e54a8694e321ae5044ac58c891a9e39ec6be8c7d29363bac7388f23282e51b47b690111df605cc88392231e5a08ec34691391a6251bc5ed8bd918fa3bec9118f6d134e05cc1388c9b29c65434a088c89276235f47778d4f29824e1c8b48e11293e54cc0058b8f27a640248ee8dff1d8e3b2471b89972af20abc86992711ad951be638958f22d251bc0058feb1a7e1e54a1c8f1aa8df3db40b994e31afa5624a4f8d2f1e3602d49ed5395a5b640e477d946d281635547758173134e4e545a293b0a72b3cc4aba8c7129be4f7cac88eff007a4f6aac8d50d282232249d88c7b18ee38443ca95979a7e3fac6ab8e8eaaeb40e496d93b1282a353c63d8c771662517c6ab8e8f1c22384c77f957727bd3a3e005950d282232249d88cd919aa3f1c7fa8517223a43c466e8e8ea8bf3064a8694111912336466a8feb23ba3e7c8788a0728ba517a938c0ab1a59530660c950d2822322466c8cd52992002c7f591dd1eaa3e7c69f90f1140e5174a60945f814e304498d88ef1dc944e6aa693b0ab17353c73d8c7d1c9e0dec3be87bb0ada3bac98d8c711e4651b469888111eda3eb477d8c19115e269c7968687166251647728e73189e3f0286bd4e3270a3bcc7b293b12a1a50546a790d72b164b6c81c8efb28da502c6aa91391dd61afc2578f3118e2517c77f92712a1a435cac592db1df651b489c8eeb0c4a4c6c2578c711aaa4e1477986bf1e6225447b2940b0ee6117c78692d71a9e505472793b129c631ec63b8e13071e55d47cf940caaeb25847d7957529c60e3c9d88e13270a3bcc7b2940b155a54343b9845f294250cc7be94b10d1a4d2411d8e5713b2441c7e28f5d2b2e137aabad21922163ad4778947b2ae949c69f893deab2f3c047d75139a70a3bcc7b2958b25b63beca0581732a1a355481c90d71c9e538ca0a8d4f22723cc443689e918e24c6c62e93df2b2e543486b958b25b63bec6aa93851de644e479889e9263621b46388e4f29c61e54938800b1fd65642938d50d21ae562c96d8efb1aaa4e1477991391e6221b463893b129c638447278795276a277c4f4931b18ba3d94a058ff51f8e167c9f19271014e4e52acbd3c31dfd4e567f590eea787371460f8c4298bb0e3c48a8fc509be3a2cac8c0a721dd562e86b93851de6562c35f95912a1a435cac584af18e21afca718c871c9e4e147798d4f1cf635f463e827118ba563c7988e75293a3bec9118f2d22d24f0c00587e71fd63a1469f9571272a46aa9e1cd4f29c6435c727950d2b1612bc6388c5d2b1e31f435f93851de63cc473a949d1df6488c8b48e7b1e5a09c46be95892786412aac8cf6d2b223cc2825cd2f1e360244a234c5daa1a435cac586252636538c6438e4f299d562e9d8958b2762543462e8efb28da53147754c5d82e609c4a718c8721ae393ca868d4f1cf635f463e8cd719aa488c796946918ba543472793b1045621b498d904b29c6321ca67504b9a6253147754c5d98e23174ac791692096002c7f58f271a7e1e5478d94471cae42bc72f93daa0975434638946904e2538c9d88d7d2096395ca2395971e35412e9d894e32a1a31c4a348173190e35f463e904b0f2a3c6ca628eeb287234c2ac5cf6d1e465314775543d99362f84a1e558f990e4ec46f18e13071e34fca62938b1722082c9448e9123ee563a62ed54d2761435ea7193851de63d94a868d4f1cf635f463e90d70b663db479b940b1df6488c96d8f2d190e3174ac58c5d29c64e147798f6521ae502c77d92db18fa353c73d8f2d24463db42d9950d28de317472e94e3270a3bcc7b290d728163bec96d8c8718fa353c73d8f2d2762334c6758de31c26528c2b685472b063fd400587e7171e3fac8ac928923a635dc6ff91d921da3ebc96c90330c1e0ed491a876716924ac46858d1b24de47bc6f89050a9473db49c28ef329464ec47098de31cba538c6438c9b270a3bcc7b2940b1e6e16cca868d7d0efa19cc2758d6f263631c400587e7171e0c3405e8feb1eaa3a148ac92891aee3b7472c8f1b1826566c72b909f023e1cec8c691b329723f2481f8055246a35b4685827d28b23dbaacdcc131cb24ec47098de3193616cc66d8cd52182))) (q (q (ReplayFast.packedGroup 6 0x2f149d894e3270a3bcc7b2941d0b663db47918eeb2a7e2b248bc86eb0b3e39baa0ed0d7276206ec6a78c9518fa3bec9998d8917a62f54650950d254e3c64808910704761a345e28e491cc635f47778ceb19b63354673827102e651ec89795772722396478d8e111d2e002c3f38b8f1eaa47ac7428dff1c0a395c80493d31c6e3b1c157937521a605c47a6542b9a9e435c64a8c7d1df64ccca158b07178a4a9ca978c511c9e538ca86941d0f764c6c40892370e462b248dd920b22f21cec8408daf118a45247cc523798323f72a0ecd4f21ae325463e8efb266650ac5838e5d178a3924a978c511cc6393c65094e3270a3bcc7b293b12a1a35f47dd941d00161f9c2d991e91d0a41a491b80e32b024ec486b8fbb171e35dc00591eb1f3e3d54a7187411c2633ac6738fe32476275c7a6904319661dfc81555819e36560481f93911ad636448168802a47f4804867542baa5e30649d88e131a9e435c64a8c7d1df64ccc5e28e491cc63284a7193851de63d94a868d7d19d6339c7dd800b0fce3d548f58e85283a16cc7b68f231dd654fc564808f2a62406c9c8903f1e9a3f24a4e94b91e3550769d890d71f761f9c742800b23d63d54a978c191c26353c64a8c7d1df64ccc5e28c271c9231447318e4f1942538ca868d7d19d6339c4d3947b272240fc7a6949d1e36300425e913f1bef0d0c772549d929648eaa97ce4f21ae325465093b129c6334ca8693851de6353c63e952f21ae325465094e3276254349c28ef31afa3bbc6a78c7d293a393c86b8ca129c64e147798f652a1a35846fb940b1aaa13c44578f310efa19cc98d941d25ba50fa6fbcdf721ae3bec6a78c9518fa4ccca15922322d236245e28e4f160e2b2c8bc851f210537dea71957f284a44e4698549da82206ec3a08c8906f61df43dd8f311a623db473a949d1dd609c478c8efb2022488c999910717a62f5411d868d1bee435c650950d1cea3c64808910704761a347b68173293a538c3a093b1037635f47778e131f76002c5c783df1fd63d546ff919f1dba3c6c60986371e9e52e49348ec71a5e38ec4a0923e9bef45a46c48acb2146519480493d31b66372478d8e371d8e3a5c69782af1bed54be638856d09d6151c07494111e6234c43a08f6d1cea52747758f191df6488c999947b160e4e449fa91691f7654bc6c18cc11992331c7014df7971e0f7c6ff919f247f434c86d8339025a48faa30ce9728c235c2a12d3b129aa3baa89cce01276150ae72790d71942538c9c28ef31eca54346b0942b191244e4a058d5509e222bc79886732636507496e943ea273538ca1580e30ad2331c89c8e4f21ae32549c28ef31a9e35f463e8efb26662c1ca978f6d1e6250949d890d71f76002c7aa8e1312a648eaa12cf1b1826509439394b923661cec8415425a7624e1477994a11ec954be6a78c9518fa4ccc58392a727623eec5c78d7700163e7c7c487e71c263284669950d18f62ab4a3d93d72722365481990b1196625041c48e57215235b484f9161138638bc98d952f223d50ae72790d71942538c9c28ef31eca54346b0942b2816355427888af1e621df4339931b283a4b74a1f542ba272393c79d92379a9e435c64a8c7d1df64ccc5e28b0717aa2f4c65093b129c654346be8fbb00163fac7aa8edd1e36304ca3e826103b618dc934816b236645e4a98873b1b2a48dc9c85139a762384c86b8c951942538ca868d4f18fa55fc7b68e75293a44e477d80e3266651ec7dd9391171e37946bb90b1049e3bac7008d30a273435c650950d1a9e325463e8efb2666538cabf8f6d28f64e446f28bd517a6269c9d88e131c9e35f489c8d3128563bac00587e7171e093c7f58f551d0a35dc8588edd284a3c6a89cce01276155fe9c28ef31e463cc44548eeaaa13435c650950d1eda05cca3d94b92a124e4286bd4e3270a3bcc7b2950d282a353c86b957f22724b6c81c8efb281635540b989a71bee3cc460c957518e2564477f904b2a1a504464493b118f631dcacb504ba0964f7aacbce13071e565a6fbd50d282232249d88cd31ff6340c44691dd034e3a6c74783b51bed44e6abf94e32a1a435ca088c89282a4e147798d4f1cf631f489c903923563cc460c949b21ae538ca869411191255fc89c93851de646ac79893951a9e35f463e94691df6488cac78c9b2a1a2f7478c9011220e08ec3468c7d28d23bec9118bdb17b2435ca7194112afe44e49c28ef323563cc49ca8f651a9e336466a85b1166251fca86946917ba09c45569270a8ff16cca3f950d28d25044a6093af2a4151fe8b4947f159654ec00591dd28be3dac8dd8e592b11563e638958f22d23a8c78d93c302e646cc2d98a7b2b26511c00587e71d0a55c2a4dd2191e5a3bec9d9817329363bec9d989a702e6543481c94111912353c598945f00165324a4f948f22d1526e638958f1d4645a477f904b9b8a310a751c7951d46527aac4c73b210546ae86b94e32a1a5044644957f22724e546a78e7b1afa31f47b68e75293a09c45568efb24463cb49388c712b1e45a48d58d4f18fa39d4a86949d1df6488ca71957f21ae504489c93951eda09c45568e7b1e5a49c4638958f22d235f4ac4949f209546ae00587e71fd63a1469f95710f2a46aa938cc9b2a1a3c64808910704761a345ed8bd918fa3bec9118c89276235f47778d4f2a4245a4565944727a6) (ReplayFast.packedGroup 6 0x20a483654619e5a3bec6aa8f652816518477d93851de63d94a058829182e393c034931b120241b2a30d57d1e6150969ef916924464864a348efaaaef2efc60b950d17ea393c7918f6d105241b2a24cc17177e393c9c28ef31a9e39ec63e9465182e2efc727950d282a4e147798d4f1cf631f4a248c17177e393ca8693851de62f74466850b1d7a4f9c41487b116b2384c7b6918d22e23c8c7758f651046502c6b7931b1df61f9c96d8e851936435c9c893f51f321a1ca2c5449a4323cb477d946d1eca502c414906d12024c6c4118eeb0b26211c9f3954d1d695196a328c17177e4e147798ebd10523db47988c51289151967968efb1aaa3d94798940b18a22cc441489a71dca54be2db906ca7873e0c7918e01282a31f49e1922324323beca97934ca7873e0c7918f6d1052393ca868d4f1cf631f4881939f177e305c75e8f2d1df64d349e18d4f1f0631f473d8e4f1e463db44148bbf182e3af47968efb1efa1a3411d91071dee35d422f88231efe240483653c38b264e5a662caa50c22423a9d8ce590aa24e0c7ae54e398a64a1a86bccdb19aa04141278e04aa5f543418993971f06540479153f5954a315426b8494a7ff336c66a824f21624ffc70253d386c644baa0ece13190e252cac192a91fea4bc40058f551db95436a86941d18e24f4c9fa952f21ae40e464a94e3270a3bcc7b293b1282a2dec6a78cc528164eac8d38173243a46649e18efe998b435ca7187412a1a507463893d327ea3314628952f192a353c6be8c7d19ae336477d9223266645a46138bc528ca43bc3ca8f1b18323714abb800b1f3e50942d98f6d1e4600f4a3089e90d7e4c6ca638eeaaaef35f4a71950d283a31c49d8952f21ae1d04a3290ef0f2a3c6c60093f51832328477d92a71e324044883823b0d1a33146a78c9518fa4ccc5e28c2727a6488c8b48c51270a3bcc7b28eef1d2e385470493f11d8e16cc7a78fc902d6471c05a90210d3655da8ccc7411c221e5474b8e7f21dd50966008173227e08cc9275577868641e2a32d0d71942543477d92a71e324044883823b0d1a353c64a8c7d26664f4c91191691b12507463893f51cc654bc9d88d7d1dde335c6758cd519ce00441058f3923ae3a4474b8e111c2a382478d90e91d8e42bc72b946514f646cc7a7541da762435c81c950d283a4eac9fa8d4f27a63254a0a8b7b234e48749c28ef31eca502c0b995771dfe38444d38b31198a21b4628952f29c63a5c0058f9f18325174772541da7ea353c9e98c7d1df6488c8b48cc5283a3db47918b310b66435c9d88c9526662f14613886d18a235f460c94611d2e384478d9425210a30041a19021159151869fa8c191a9e435c64a8c7d26664f4c91191691b1233145e28c512a5e538c9c28ef31eca4ec4a86800b1f3e51747728ac922f22c1c3758eeb0b3e39ba9e9d3f5198a3144a9790d7207232549d894e3270a3bcc7b2950d18321d047dd947300162f1c7f58f9f21de51744a5838f18e221b4a12940b27562cc4a748efea84b30646a78d7d18fa3bec78d9333180212f46138ee51592023c810901b046649a2a39c7411f7639fc87853f5aa1a435c66293f5234e4e147798d551e624eac7b2940b20723254a7193b1282a2dec6a7947321ae4e14779950d198a4fd46aa8f3127623eec1ef8093034e4a8aa39d21d27e251cca128cc5095e4e147798f6527ea502c07582712a1a435ca729421275640e49d893f1159654fc77f93d31cbe3844a304cc5aa5e435c65093b129c65434675941103761d046448e9b21e2331468487ef17223fac8b291991df23a3c7088e091a3e491435053f5a70a3bcc9fa8f6d1e624ec49c28ef31eca024c0d38fa8a7eb50946a790d7192a31f477d9333160e488ca978ca129c64ec4a868d7d28f64fd49c89169285644e4a848c70a2730e3c6605425a7624e1477994251e4644e469854259dd650945a28f30a8571d047dd800b1fd643bc4a58c131e35542686b8d4f192a31f477d933302e654bc9d894e3270a3bcc7b28d7d0e823eec00587e71fd63a14877894b1e365424a5c94a11e6154bea7193851de63d94a868e4f2a5e50aca0887bb0ada4c6c6388811246e502c59889a71d8548de727952f2856538ca86941106f61eec98d856d18e2332440890d717ce32546a78c7d1df6488c9998bd317aa2cc47618723011e46248fc91fd246e393ca97942b18325434a7194110f764c6c408856d18e22cc4761808f2036435c64493b11afa3eec0058feb1eaa3b7478d85cd24d148de8b48acb20124f4c849827d146e2f2a664c8111dd63c8c7b689a716623b0aa15d52f1c9e538c9c28ef31eca5434628942b18e211ac98d8c191022332477d940b134e421a664d4e32a1a50ac638952f08d64c6c4088c190a8e314472790d7192a32849d88d4f18fa488c9998bc519922c1cac09391198245a46c49179246d3326a71950d285631c4a9780e91cc6393c86b8ca11dd63c8c7b689a729c65434074846b1dd64bdc698881118a230648434cc19c263eec7dc8faeab032f146289531246f2b24843542ba85654bc9c28ef31eca502c4d38b3118a2393c60c8b4f1dc954fe5659586aae70decab9542b9c9e435c64a8d4f18fa3bec9119333178a50ac8b48d892a7e2c1c56591790a3e420aa9fd52f1832353c86b8c9518fa3bec9999223285645a46c48ca12a1a)) (q (ReplayFast.packedGroup 6 0xebc75e8c0d2ad9564690c8eb517da211c2488eeb27ce384c5a28f312aaa4e147798f652816269c4148c1716620ebc83685b71d85380e19b906caaab31c4513859f1806137c1b78f271f123a647e38f6b19ba4472601c9151df64e147798f65281605cc60b8cd719aa50bc8578b371cbe3bfc2e69268a99705cc4148c1729d249a4606887320d9525e6458cd919aa4a2493b87e723ba3f1ca4b8246a7634d34a6a9396aaaf3e0c791952d2a5234baa35d50d1f063bdc6ba845f1e1a3c8c7478d6118fa484c11d868d1efa3bec9119103273e142c4668fcb29aa4e5a747d50d1d1e509477d8d4b17ca51ac74794251df63e0c791950d282a555c77d8f832a1a272c084934d27624e5aaabd21922064e7c5228697272e53549a6546ba8d651b49cf8a450d2e3baca6293e69a975434a0a8d4f1a965434a0a8b7b17a21814aab4d4ba432440c75a95758e424e7a9d8d4d51e4553c646c94f09d1f3a3ca869415270a3bcc6a78e7b18fa4ec49ee939f2aea4ec49ee939f1d1e4e147798d4f1cf631f46a594cb1d1e4ec49ee939f1a962efc9c28ef318064f749cf950d0a1653149f34c03a5b63bec6aa8f651e62502c61281c310523af2a65cf2d1df635547988c5103863bec9c28ef31eca502c4d38c25210e30f48425575aaea2efca8688cd1dd63c8ca0b8f6d202220a4883823b0d1a3df477d92db299634c461281c31d7955d690c8f2d22d23beca368d551dd60e9c2c9884727ce3ad464d8c8b1bc640e4aa68f3118a23094aba9289091a2b0c6969391177e54341d3859327ce31446128efb270a3bcc7b2940b01d620a48368e3318062cc46624c0398e2384c7e38b8f1aee474c00591e120723bec9c28ef31eca502c4d381730b52512477f803d24a249a477294d31c763984601530d801a4c32a24ce13282a353c59b92b2aaeb1fe47098efb270a3bcc7b2940b134e421472f8b31007a31c477f8b372475532ea86850b2a9a4f9a7ffc8c91916378c93b8a27122a41347ff4d4baa1a50546a78d4b2a1a142c5a293e69a9748648b493a11d6a12445a293e6a76354346a78e7b18fa3e0c7918f6d134e4ec46a593b11f06435c6988c5103863094a664d4ba72e0e9c2c988cd1e5a3bec9a68e011a6231446129087187a4212a79cb370ece301a86bcf832a023c8a9d0cde327414ec67c18ef71aea117c7918e8f2a1a50545bd8c7d273e440c8b5922324323bec5e88bf91efa34cc3468de30476441c9d88f8318fa4e7c88192231df63df4346823b220e3a3ca0a8b7b24322f446998c8b1bc63bdc6ba845f1e463db49d088c91a6249e48658f5b05a2435c7ae94f31f0631f49cf910324463bec7be868d0476441c77b8d7508be50545bd921917a234cc6f18e8f1916543446492791eb6435c7ae93a11a622fd45fc8bdb17b2393c51389671f063bdc6ba845f1e1a31f49cf910324463bec7be868d04763c2455291071efe3c8c7b688af01d650545bd8c7b261a352c51b908920f61764a6554f3aaf239dca79950b1a5d4ec69cb8313269a384c9d88f831c023c8a9d8cd3118a24ec472c848d15864fdc7ae53b19f063c8c35f910719163db45568ef71aea117c94492790fce3d6c7e3938b1a5a34bc9d88f0521393a3ea8694151a9e3a3ca128efb2aea3a3ca128efb2a1a50546a79449148a1c8434b8605272e4d3490c94c51d69512674794251df65434a0a8b7b273e440c90c8bd113960424699934d298a4e5aabad3dd28da4e7c52287210d2e181477593e72432531475a5465982e393c4119237a0da240498d5425aa1a353c73d8c7d24463cb48818605273d3a3ea0a8d4f18fa3a3ca128e8f27ba4e7c9c28ef3246e3a3ca328c7127ba4e7ca8694151a9e55d4a3694492432555463e8d4f1cf6512479694b71c062d149f355559dd6164c42393e72a9a3ad2abad3dd273e353c73d8c7d1df64b6c796950d0a1655349f35237a46e355479881c3270a3bcc7b2940b18a2269cab65237982e2efca868d4f1cf631f477d92db1e5a233428593e7298a3bac7918d311eda070c4148ebc9c074e147798f65281640e477f81731da95126a36950d119a142c7758b4527cd519674793dd273e305c5df93851de6353c73d8c7d055a519474793dd273e0ab460b8bbf28925434a0a93851de6353c66b8cd91c063bec7b2946d281620a491b921920da3f347198bb712024c6c37b90fb10d63a14aba93851de63d94a05946d2a1a353c2c984911dd63ad486b8c9b274e4e44aaa8260aaeb4f9c5a2954d1dd6211c75a4e039d1e4f749cf950d1a9e39ec63e92db1e5a142caa693e69d1f3a3c7c18f231c063e0c791950d1a9e39ec63e95751f0654047915575a72e164c4668f2d1df638049a64e039a6253dca938d2f2a164e5a91bcbbf055a3af2a84c9a7164e421c1a181cb29a64932a15ce571eba374c86752459efe4f0e480906c9d1f50549cf910324323e0c7918e8f1f0631f49cf910324463beca868f2327864e5c1898e0126993a3e69894f72a4e34bca859396a98f3db40b98e5f082e4944abbcdc71a5d518630b8b3727694f0e7c195011e455126a0a8d4f18fa51249e18f831e4634c4a93939729ee542c6975449a7ba4e7ca128bbf1c9e4e147798d4f1cf631f4a248c7128c2305c5df8e4f2a1a4e147798bf52aee3d94a63950d119a3bac28594c527cd531e96d8efb2816) (ReplayFast.packedGroup 6 0x47ec917532d89222c9c4148bbd182e4cb2a23cbbd182e436483f88f512d6564e6c78d97184e45d48bc959720423a8e632925eaa872f447b09542a8bf173401e9268a98325ac9dd51b1997e32e465e8ce91c26334ca3f8de3191654847e3953b223e448486591af298246c2a9dcc8b091a34249d7ccd124f554866458cbf197232f46748cd300161f9c5c791ef2512458468494c1995649c6561908a9f733ee48195569a2063d84980504b982e4ce2945cd9b25154bfe97f9556aaab3ac4777921aa8ff3adcaab558f9cf6561697f9220aa873adc735539587c6448aa4bd5911ec2525c9ca8eb11dde4414aa18f612b0a563c72495851f762e3c6ff8d77001647848ef81bb1c262ef45e98c171c6a3bc47b093851e323c0c8038ebb175651fc71e8dd9201a32f465d92fb29b23b849828f4f02e605ac8d98f6d103255545f5884725fa46ac7ca959722023f341d78b451e6151fe72495851f762e3c6ff800b23d647847aa81bb1c263d847588bbd17a63bc49c28f191e06401c75d8bab1ae637ac6ec8ce9197633b4a6c92391dc2397ca3f8f0325f632fc6768cbb197a33a47248fbb001647ac8f08b8f0fce06ec7098cd3177a305c78c8d8f209639247098cd32742448c70383e31f2a38ac7178f4d01264592825c5b31eda3c8c7b2904b1b1e2ef4423955516b245dc8bc83e301a23e547378de51c5e381a825d0d725f951fe88090d725f651fc65d8cbd12d60cdc1d792fd1f3a34c435c904aa8ff3f3441488190b663db48db91bb1e464bf47b2947f2ad23b0aa3fcf3120624aac7e4558fa70a2eb47dd8b8f1bfe002c8f08f550fce06ec7098eb1182e3bc478c8f031d762eac6ec8cbd19764beca6c8ee1293635cc9828f4f02e646cc7b6881929964bf42cf849922c94e5664a9557284a3bbaa65cbbd108e436483f8e33150a1efca65549b966e4ad28d5cde5049e42c2acbc3e322ed412e37b86a09c0724047015555a1b241fc7198a85075e532e3508f9d0dee3cc2ac2cc17267153661d48f92a74f36dc9484f93997e32ec7c950d7968a1e847a65569997632f473088110d421ae47ce53a19b2a379489183e31f29525eac88f61282a525c7588eef220a550c7b08eb11dde401c75d8bab27423d847588eef1a9632243a0837b21e251cc5c88ee31a561d04644837b21e23a2c2b380111aee1fbc7d88ef917223ac48248ef1270a32f465d946b2ad236fc60990d71b7e304c9265569975a0e3c48a902b196632c485e86a10a0e535a9d0d3a11a9632243a08f611de232f465d8ced2ad21d046448cbb2abe4c449c28f0325f64e9c3a08c891976557c9888dbf18264e147818d61051a435ca6c53a7975a15b41c790f10fde00447d88d7728d64e9c593816506ee16cc9038f652b0a46149c28e3712820e247708d6d151e077c69d5585a0561d9c7fc8fc8a74f1d04644856d21e21fbc7d8946b1976557c9888dbf18264932ab4cee31f7606eca39800b0efa1eec8f091ed0d42347c92053a1a44239eca248ba2a92f3254aab94251ddd550e8b3916925924882a6cc741191232ecaaf93111b7e304c6768cbd24964a44720946b1dc20b1c6ff89411fd647848f6911121e21a840ee8d290efa49026b0d2fd1e463db40b9863724a1535e68f9164a1af0ddc903863724a151ae65f8cbb1c82108c77089411c1a350aaabcd4d220a488475a92c8aabf385caaf53b1a2be1f9aa24d31f1d7156467b08d80a82b3aec5d5941517a640945d154159ec2401c8008c951d6a4414a128eeea0034c7c80053859d6e4b7a6a5c77308be3c347f7921320223bc478c92df1dde3d8475854259ec23ac2972d2c516f62f745eb92e4a7ff37949ff4e8faa1a3a3ca128d4b1df64e147478d4b284a3beca8694152b2254344e58109269a53149cb5591a432440c9cf8a450d2e4e5ca62934ca70b4f74a36939f148a1a5c77594c527cd3a3e747950d282a4e147798d4f19b23354ac8950d282a353c7c18f2328923e0c7918e8f2a1a50546a78e7b18fa4ec47c18e8f2a1a31f4aab946b1f063c8c747950d21ae50545bd8c7d220645ac91194d71df5435e9cf850b21ae53547c18d311192322c77b8d7508be3c346b08d4f18fa4d347e58efb0476488c88391691bc63ffc93b8f0923ba53649fd5557a72e2334189939f2206488c77d934d2a9a34c4aab8e4f0e86550a9d8d2191e5a440c8b48efb273e535c9cb83a70b264d349d88efb2a1a535c9cb85932a9a4d329d8cd312a5a54a46975449a5b63beca248f831e465434a0a8b7b17a234cc9cf850b119a4ec2a24d21922063ad49cf884709224ec2ac8d3dd28224e7cac894112a1a50549c28ef31a9e39ec63e8c9b2072512464d94112a1a353c63e94690a16233477d93e7244645a46f18e13298a3bac79194972a9a3afc6985449a4323cb48b48efb1bc64ecca368d55134e51246f194111916305c9c28ef311924e8493b8fff1e62477463883af2ad1512677583a70b264f9c7099497091a2b0c69693911f8e2e3c8e98d77289254342c9954d27cd512679894492a1a0e9c9d980eb274e50f45988611211e424c1f19584a89331c4a248eff007a532aac8d2db27be40e477d946d1aaa564477d93851de63d94a058d5528da40e4a08950d19b2335428588cd27ce3bac70995552a1a142c9f3946d119a2d1477555559e6255544d38829182e)))) (q (q (ReplayFast.packedGroup 6 0x318c53f89dd1872212c2c090aa98731c748bf528f9782365c5e98c2722ea45e492f8c63251e45fa8dfc40b1ad941864629060a1c73b64912506182b641826d8cd97134647fc8ba916d236e497c6318c651b62408438e88c70686438c4ee8a7f237d438e93290e3187242b2a51cc170e422f046cb8d89184e3714a518f4f02d646cc8b6917922ee206453d90d9288e428c47a89a3267a4082a51cdc5182e1c845e08b9d1b122f446f890d910e6493c51291b3231229eca51533d987649926f8cd8917a21ec402f918923f2528a9bbcf6126ee3254aab94251ddd4dde9bb8df1292e55a48038ebb259239ecab891011a9651fc6458cbb1de24e1478c8e391d623bbc90d834f03d64cf4a4995ad259251fca498e7b1d623bbc90d81eb1a964e1478192fb1c72304c0ed924f02e628948d9901b0b663db48c28a7b12463c8c8148ee31eca53fc77088e9214e367476d8fdb26124bf4ace8bad0f42125c7e455ad9ae656b44e58ee31c2250e4a7f95a1175a3b847ca8b7d11b24dac25d893f232156b6a4992c91cf63ac4777921b03d60d3c6a593851de23c64ad692c91cf63ac4777921b03d60d3c6458cbb270a3c6471c8e11287253fcad08bad1dc23e544748b7d1b1a236476d84bb10ea46148c3918f2322464c8b990a70b0a28dc69c8d9f1ca249747cc8913213156b67718c15205227945938165124616cc7b6919323f23c8c78192fb1eca396c9bc90091b1a395c7ca8ac32b5a2b2c048830d175a3f24a168f9cab5b4bf41bd90bd2a66207a99eceb11a96401c9c28ef11e324b2473d95711d764404777921b17562e8c812933d1ae6305c7789339259239ec7588eef243618140f5834f1c723844a7f95a11dc23e544748b7d1b1a3b6c25d91852322312469d51459a46350a89ecc131b8a4d129adcdbb07ba4d6aad5c8c91ee9568ead192b4a67b181460b81eb069e322c70e8cb9197a3c0c7788ebb1b8a4d140b991b32036481c7b6881914f6248c79194bd20de4cf48049029181a36bc6ca8d8d1dc63e5456195ab018214fc8a4913d15ba4512ad5d2fd219654ec24c911ea6ef4ddc64a9557284a3bba9bbcdf1292e55a49bb5231997e32ec91855a982e6304c6e28c42ab4f3d54ad2d23d2b470d6491c4f759a7e3f547ba8b90a413381c93c50459c224ceaa1cc56d23854dde964947f174239ec5d58ba31de24e1478c8f031c723aec6a58eb11dde486c9bb8eb1191638746c593851e064bec65c8cbd1c723bc471a8c17177604f4302929721b23b8c414805f0b6647e476d8ee11eca0a9c70494391b8a37246b98fc92676457c684872922c950e67048cbf197643dc71b8d431f620f7c7875377a04a524c9bb930917ee2fcc4e58ee329fe3b84ace8bad1b164bec7b294391b16304c7a78d61208a05cc7ed85b3092e567aa1ccd731c2256847ca88d91fb609c425d86c9230a4824a1c5377a59239ec7588eef2436352c6458e1d1b164e1478192fb197232f47788f1926ee4b2473d8eb11dde486c6458d8b197615b4ad192c91cf63ac4777921b1b1632ec71c94ff1dc2470c9789310ab473b8c60a902913ca0ddc903958d1d623b846218d730f2a382c7ea5377975a4ddc9648e7b1d623bbc90d8d8b270a3c0c97d8e3929fe3b842ef88e91db64bc413884bb0d9235cc8c292091c2250e47b253779dc640a49bb8b271596125c46c85b31eda3e547918de715864bf47b28fc9219654ec190911eab43322c70e8cb9197a379c5619521219654ec7e3911eab3f1e847e4559da8fe322c9c28f0325f632ec2b691c326224c147a792fd02e654547b254939c7237046dd8ee329fe3b82a1cc0351a761b846248c3f1ede3f1c3f3953328723e52accccbb1fa9470e70887951fa953fe65f8cbb054e3824aa58b8f23a637fcacdd0511a8602e493a4df1a00e3aec5d5958f28922e8aa89d5132179528e85190f715662f2a72ad0c5135e433276dcdbb0bbe43da94bc13d13ca4a5aa1cc8d907c64242a99cc8b1bce2b0c94452f19b8a3d3c2ef91b314f643daac6c9cb0bbe4de29bbcdc120524ddc7ed53799b824de4925504b82e64942a4bd49720963d849c3504ba92e56148258ebb175655a47b090072b1a2e8c9498f611de2352ca3f91b11dc64bc46d98e171c1a4c4460a922f1dc2108c92652f1982a4b2473d92f112964c446df8eb11dde486c4f2922f24994bc660a8e1d197a32e46f1953b1916359478c92f124e234fc87692991ebe393c1bd85171f3a54cc74e94391b7e2eb46458de31c3a4be497d8cbf197232ec65e91d31aee37fc8ea8e07206642c471b8af31cae4ac46b6905104fa39941378edb24f633446088d611386395438282b71eda46ec9c48f30a8733b7498855339916387493c8849222956367b090071d762eacac7944917455326a6490eca03336fc6098f4f20324a429c3cbd12a863ac49648eef243639eaa47cc8906f634faa4fcc8924e253267f58e1300163fd2ab8cbd92aa948be1bb92071da94a4e8128ba1174a4a4a938c56d1a7d4bc66458de31c3a32fc65c8ce90fde2e4400892f11f62469494491610f6633349385507aa0e002a82fcd070e1a417aac2cf612b0a4b249809168ab0b56148b3504ba92e412caa18f6117a24b2473d921b1d623bba825cef11a96412c7b091b11ec2401c75d8bab2b1e51245d151fb987631941b187bf24ca) (q (ReplayFast.packedGroup 6 0x3df477d901325d62c9c0b992df1dde4b24972845f2ba24b249728d8b220e404480992eb164e05cc138882925be3bbc6b4868d1efa39d497d8f65197e32ec22f8f0d1c6a305c5dd91231c8a571478d95cb20fe4364ae68c17220e40446b4868d197e32ec22f8f0d20fe43647278a79120252547bf8fcb1c224154ad195b507d6395c7d895c8ab6b38446b4868d197e32ec1ac95a307d63b648cb8fb109be42bc31a92172b8e36ec7638ec92b6a49d46a15055a20e404480992fb1e1225ac1d7930b168a3cc2ae6ce4f14f22404a4a8f7f1f963844a4992b5058e002c76c84df2b9a2eec6c58d690d1a56746dd8ec91e1d573678495cd1cae5722ae6d0b51e9618d44ef92172b9a4b32ae8d5d11826371462155d19e364a6cae88fcb1b823054ae9819720aa382c763842324994156883901126160dec6e08c891b16404c97582f9164e09c496f8eef1ad21a3465f8cb9197632f422f8f0d1faa1e5478490551eba575472b829921a2485c71b8b8d1d8e575c3018e1d1bce54cc93e953b098a45148d255d7a5ae1d04aeb9230abab180c1bd8c1519124b7c77795d525ae1d0487887ef1d1649347d885671c82108c85e8ec71966350aaecc4232499575e8788feb058d57563018e1d1bce54cc93e953b103e469469090bcaba72c9ca4655d19912441c808901325d6269c17c8e7525f632e465d8cbd1e1a384499e92d72b423d7482a94391e11415646c9054a67b38446698c890e8206ec74b933d001643c47aa91e123de393c3be92390d4230447988e5f1cc2573e60c8ee4a57f552c7a28d42a53731e494d8c95257d57366e495c6ab9738d46b48697148a3f2c9858e112676524c005933f9f8e4cfaa49ccbb1eaa568ca4955c9a012428c71b8dbb1d8e3b246a155c7a1462acc87b55c59b8a310aae1c4232499570620a9122aa93322c4648de32a9249e2a16c77308be3c34ade8f19194632945d19449285a3c4c34655bf9e261a32a24d449174e3ae2aded29f1df63df4789868ca85b39eca168bd717a23df478c8efb19423cb2921cc13297142ee68380770ffd50b6a168f1917ba3df4692cefb254950b664d8efd26654d566949355193e3274a164d299932325ca16d4491745565e36488751ffa511a5e5cc150f6220648c491b525222f2a889cc1529a320a459394d0a51f305453d86c9236a3ff4a6851f19c9e259c92252a5a54a39ea80ccdc5182605cc6215539aa723c3aa0ad3851e323adc6ac51a998323cc2adbcacb092e4bf43d093e298732e3c7fa5377982e2eec09e860521b152ee60b8bbb2975525ea4b9377187232ec7b08d811d624e1c5eb8d8917aa2f4c7788ebb1a9656dc7718ac7182a46a49bb95b71dc63054a4b8ac7187232ec7b08d811d624e1c7788bd71e3236246a58bc1282a30545638d89203247c48f695b9257150566b994151dc6305499c5415a82a1d048f692b91cae4a3c9d383770aca361c8bc8e451cb2268c7ca91132b2e2eb2947cbd71dc24a3c7059315175946a688091a9182a2b1c6e0913d2036248c92a51a99ae646a460a8ac70c7a3fa4a0f8818a35350543a08c89235230541ee842326f146a67708e0b262a47b41d48dc1197232ec65e92b921ee395c5598e371ada48c416384c5235247848f288590d4250b46768d291326349492190baa85b4594addce1f1a1247baacbcacb2b2d444e644856d0f2a4c5482c8df91bf62e4474290c4a51f2e745638dc11b122f4495c90f7156623645658bcb251e20ba98acc890ada1e5498a9058a3db2b1ca0f8a7aab732b1c5ce8c1517a22acc5e5941f146547c660a8dc126f243dc0588a7b2366493aadbd49726ee30e465c8ced197632f46748f611b023ac49c38ef117ae3c645ea8bd31d76352c0dd95b726ee3d849c381bb19a6525c61c8cb919da32ec65e8ce917ae3c0c7788d4b23e23844adc8741191250e474b933d00162e3c74890f11eaa47848f591ed23de37fc727877d06f61eec91c86a11822490472f8f4d1cc234a466691131dc238dc6dd95bb011a4bf47918d311eda3064a1655bb97ae3c0c97d8d8921ee09c453d8f6d23763b0c79855b99a96525c9bb8c39197a32ec65c91f11ec24e1cadc8e11037632ecad18e9d171e3fd2adcce11037638e4a49800b1fe956de88095b726ee3d849c381bb17ae3c0ca4b8c3925f632e465d8cbd1b023bc478c8d4b227a05cc8e38f6d0d3656bca0a874119124cf48788e4f0efa1eec2b68f311f3a2eb425e95b0ab6f35cc70895b70e823224a1c8e97267a2eb40058b8f1d2243c47aa91e123d647b46ff8e4f0efa1eec91c86a11e9a3e749208e6115ea28dc6948ccd22263b8471b8b7d239a10a43b78fa520c556de7088f61270e06ec65d8e392b6a568ca49800b1fe956d60dd8e9d171e3fd2ad9cdbb07ba43daad8c8111d8556be89e91b31032304ca3c542d934e3b92728cb8f1fe956764148271224656b683f84152145524e65d8f5523be42ae6ee92b4ab473844ad151f19ec24e1c0dd8cd31b0238e47789311294650543a08c89267a43b4878856d1bb62bf444391df22be47c4855533d99a61fbc5c88feb1df2457c855c6a11a12347c88e4c399ec23ac477792211cf62f5475d944917562e8aac9c1312041565e6c48c15158e37045e08d97184e108c9d3937906ee15944918d8722ea45e4acb959323f2497c1a182332146) (ReplayFast.packedGroup 6 0x552ca3992d71bc65482aeec38f1d92527aaedcc1302e6517a832d1071e1a393c3be87bb0ada3cc47bf8f0910221a1c8325145a5d6269c73a92fb1e622cc484254dda59235a465d8cbd258a535ca6e8fcaa4fb18f460b91072022404c97588291cea4bec65d8cbd1e1a3f3486c83a72616535c78483af24e9575e60b91072022404c97581731ad21a347be8e7525be4bec7b28f1b268a076c6e38dbf24d23f2c01e94a11e61529e31e8c17115e20a4883901120264bec22f8f0d1c9e529c7e68f09181a419c7bf83ab1e62393c4d38b31169e3b92833ca3720cd57560ed863724d1529e727816d0b5a3cc4a538f7ea4eb54147984fe18d723f82a82cc5b18b254129d7ce1d1bc6322c9d754d7966e569448a87f907d63d54aa48ef912c24b5c815932f196232bc28394d70d41573660b90112026393c8f8907f29bb164c97e4ed782e63b5a959cc5b18b2024c73981a71cdd4b169628bdd1c72526c59b83eb1d3a3d548cb8b8f12c23eec95992d6ab732cc47614bc9982e441c808901325d620a496f8eef1ad21a347be8e7525f63d9478693031e363b1c76495c921b241b41d38ff526162e3c7488dff29b24b5c6f18c8b119249eaae4cc1702e621cc92792691b8e00f4a508f30ab6f305c8838f0d1c9e49148368f09120221cc7bf9269075612f479851c3951e403aa7cc28d0626354a889c77308be393c3dd856d1efe2eb440884bd1d85574637b8ede9c07305c7015245982e393c2d69244a08b173431b9268a6db525c6a5936d292e441ca169010a917305c727816d0b5a3cc47bf89011022522a9c9d3930c91566e8cb8fb12b354cf62b68c8919763f529b6d1072022404c97d8f651ad21a34964941526da326c6508d0d1a1e35647d48eef1efa2c9c77d88eb27be4cf478d90451ad21a349b68f7d1ab2441c80894152592404c97d8f6527d6328464d8efb11d64f7c99e8f1b1a1a343c7d48b271dde2fa46718cdf19ba574488994f9191232849648c9b1ad21a347be8efb11d64f7c68690112026505c6878d591dde2fa46768cbb19d2470c5d695b72b6a4bf41bd95c91e1e145c87880111d3a475c86b9238ab6f4b246b4868d1efa3bec47593df25f63d947d48271197e32eca7f95b71d8e2f2480485df20a92f2680490a31c6e36ec7638ec9257d53e67e5902924323ad4563948ca2274c8496493df134e2c9c138882918ea2e8c6b48c79273a444c63a8ba318f24c849ce8d690d1a524ca7c92c927be2f243028721264d2f2660b8dbb292619b4005933b220e4044a0b8cbb20261dcc22f8bc9182e3fd446b851719a6441c808901325f632e465e83eb1d3a3a54adc83eb1d2a441ca6e8b451dbe3cc47bf80a929b556e697e935d222a2f1c86c907f1202393cadc4bc9a47a568c91c8bad1bba221c8fa8bc91d32454c6768ce929ba2d147268f6b2b9a3d325e4d2fd159625ac851900920fe2f241ee8bb5103553e60058ec91fe9444e7e58dc120521a5c90c94f9222541167058e111d8e3f2c2118c15208957266768cbb19d2002c7aa91eb21ae48e2adac109011a4c9a82ad2191b123ad2a7ccbbd1d6957364048e22ab733b7c7bf535d982e30446818f310f7e4d74837533d9a1a343c7d48173182637146215045a0525254a1cd219158e3ad29b6d5d1220e40448098d690d1a50543b9845f1e324b7c975936d25423df47778173164e3bec89e8f1b287235a434690111efa4b7c9b692a120264bac0b9913d1e362c9c4148c170c7a572c86c8bc7208a38d465c8cbd19a63844a49933b0016457c684911d0b523c3a822d48d1f9550e694d94391f96370460a90451c163b1c211924ca08b3224883901126da32ec65e845f1e1a411460a8dc1191235a4346910720223df496f92a120264bac0b9913d1e362c9c77792fb1eca117c99e95b9032e4c2cae68c5b18b253e47378e7311923c34784910720aa54cc9448f5d1b2a23641908d62a0ab1ecc6768cbb19d21fe42628861247233345668f4cab9b3b1c211924cab73404480992eb164e5232822d2d70e8241140cb930b06f643c43f78b911df24a4c8b280611a3e1a82822d1072022404c9758b2729194a4e65c8cbd1c3e34248af4b9f9822340c79890790366421aa7cce1d197233b465d8cbd19d234248af829514a21fe443094f8a67b322465d87950ada3f52a1ccc891ad21a3488390111efa4b7c80992eb02e644f478d89a704e23bbc73a92fb197232ec65e8f0d1c2250e499e94ff1e124b5c76395a11b760f747ae936b91b24daa7d0ccbf197632f477c8fb1246241446578fa0aba3574464d8ca11ad21a347be8efb11d64c8496493df1b163434883901120264bec7b28d0f1f522c9c1388d591dde2fa46718ce119ba2e7c63a8ba318f2505494992c91df623ac9ef8d8b164e05cc4148d691c6a305c5dd93772246486472295c51d6a3c6c39090d920fe29e472794951ed63f2c74c9044a5274a4c7d481731826371462152939e364a4cadc8c89259235a43468f7d1df623ac9ef8d8b2022404c97d94171eca3ea41388cbb0ee6117ca1c94ff175a3b1c6dd95b7214643447ed8b8d2432485c75a8bc1011a448c97e8e4507c60dec7ae8f6b05323dcaadccfcb1b82305481492191d6a2b1c94890a32b7243da8e1cc890ada32ec8e155b7a5f656dc7b255d1a20e4044a0a87731e3235a434691072022))) (q (q (ReplayFast.packedGroup 6 0x2f0caf9881916b246d4af89176ac1f069c7984fb983763e447098fb8ac1b20648d98c42ac1738b4914540794da164c83f4bcb9b82017c8fc95c7179643da925d407249558266df8d8f178617848bb816b18853e1e07484eb08d63e1c7ce5607811a2c1c89b56059d6e4882adbcd8b224550b6a169011220e2eac75d8ba32b6e5122b01c27d211157ce5e195f2ac0330549d355ff98d239caafed3e31b864952afdcc131b7e279492555f996064532838cc51183241c2afbc6552beb38ac86155f3855a41faaf8cda52495548e60b812b2a4557bea248ba2abdb38f46df93ecabd73064a2f4e819d023b3a9c4cc5110da4e22af4cc51183e12f49c4901d24a157466718cdf2ba15486a908f4eabcf471c34d9086abcb51245d1532d9b162f0c99655e3969e41e27decc510d7e421a7c3cf6d1f0e3c947b28f311ede31444f488111e663ef484355e1817a0c348c955df8d7e42128a0cc151c9e13ac2358f311f3a31448384df19c22568c74e8c38a49f305c6c78d97178a309c3908dc5249e37145ce88191be246cc7a7524fa1b221cc47a924f228254868bb816aa5a3432c29990c4a747289c48a90bca6e3245485e51459b8a310aaeec819236a34daa53cbc3001a364c8bb53c3982e04ac9e15549922a5522ae4c50b29753aa660b89e50a16492aaebcdbf182e2794285924b1f7e52eaadbcf612b1d4cb62f08d86a2433a74890535d9ec23ac28a0cc1720fe43641ec88732282406c9274ead9ec2563aa6dc829178a536a8f8c8291b1e2f143908c172246536e897899120fd4ef65df82ad1d79537662a913ea8e7384c7e34bfda1b22ff492552759f1a2c9c7998e72a6db3d846dc8dbf1dc23b8c3598f90a92f38447e34d4b9a96525c8839011202650549b69275197a32ec63a8cb918f235a497d8ba30d1a3d94a398c9b194233746718d0d1a1e2fa46ac93eb1f523df40b98efb11d64c84a6e910728e64ef460b8c9b194235a434690111efa3bec4758d0d20264beca0b8f651a1e3ea4593882927d62fa46718cdf19ba4b24a0a877308be536c8f88e17182e404480992fb1eca3ea441492c919762cdcad287f91db23a642b38ead122a42f2756d2fd1d5a305c7d489a710521efc93e935d20fe2f1c3244ead9e62340c75686491efe2f1c4808ae720d947c65d691f11a1a4bec7b28d0f1f52269c41483af166254ba8f8cf3123e24bf45a28fcb265a3ad490c850b279d4ef66b4868d28e63df46ac8f1b182e35a43469107202251cc7be8efb11d6343480992fb282e3d946878fa9164e05cc6ac8eef27d62fa46718cdf19ba328464d92c9282a1dcc22f8f4f1d8e38349de8c1702e620a4883901120264bec9648e4f2b6e576c5de8f311d6a24ac90c92fd119a4eea9ded3bd182e36fcaeb9336a77b3f2c9de81731e9e305c414901120264bec7b28d690d1a32e465e8cd31d923aa497e95db1e62340c9c98bc72b92529a9decbad2972576ca508f30a9bb4e7464494dd191235a434690111efa404c97d94171eca32eca0a93bd1832404480992fb1eca3ea459381731dde35a434695dd0ada0e3c6448cbb1c2e3f52aeecf1b007a470caee8fcb1b7e403c058924ca77b2eb459892c525fa4ef4808901325f63d94aed8fa8a77b0dec9de54dd9e62340c3be864927260b444468cd31d163b647838fcb1fc6305478d8dbf24a243c472f831d20b549d6a4b9107285a40429decf1b1c2e5462962cfa9134e16c496251f192d649f483f93bb177a4c9aa97cc17210a3b0c606952ea9b735a434690111efa3bec475901325f6505c7b28fa910524b243b9845f1c9e536c7278c172022404c97d8f651f52269c414816d0b5a49147988f7f181a41c2a6dcbad29b6393c60b901120264bec7b28fa9134e20a459892b325fa47c44b38c0d2779536e798892b07564bf47bf927d29b54ef69de8f7ea4fb23344239326a9af34346878fa902e63fe4a5055b99d923aa2959cfa9134e1efc962cb4f1d85470e6dc91c29793204476155d781624cac92554a7a0da0e9c86c4ea9922a3c3c7548e4ca8e7441c80894171ad21a3480992fb197638e4a0a877308be3c3478c8c2b185e4bac73a8f7d115e3beca3991072022404c975817325be3bbc6b4868d1efa529c70b8e0d1e363d3c76354a7a94e35a422f95d71776305c883901120264bac4d388291cea4bec7b292c919763c345e492c51e124acc79883af20da16dcadc55d79f962eec883901120264bac4148d690d1a3df473a92df25f63d9465d8cbd1e1a3b5c78d95cd2bae164c98594d71e1249f41d79274a4fb305c4d388291cea41b42db927d16623b0a93ed5051e61575e60b901120264bac593882921b229e492954a7a542441c8088e7520264bac6178c2b25f63d9422f8f0d294e575c93e8c0d178e537439c9145182e404480992eb164e30a49648d6919763c34ad292c50ff20fac7e592931f624e9c8b293710f6633349d151459e1225ac1d7930b2a0a3cc2a6ec45f220e404480992fb1eca30ac61792eb1cea529caeb927d181a18f460b88291e1a41bca6e8f09228a404480992eb0c7a20a48378c17134e39d497d8f651ad2164c7e592b31e622cc45a78ee4a28b4c2ca829144a8e74a6c83294731c2e3f8c4a592d0a8e7441c80890131ad21a347be92df1e363bec94d8c8925d605cc77792fb26063b1c7068ed51f96) (ReplayFast.packedGroup 6 0x33b465d8ce91e9e076c9948ee124d2391caa582a71cbe002c3f38b8f23c63c9c8b08d771bfe476485790c120a238840218e2b093249ba75ed21b1d623bba5fecee3177e20a461092c90c7a436495b8eb11ddd4c0694b8b271052352ca168c75174631e464d8f192022441cab4939d177e3d849648e7b2b0a4c047718dc117fa5552755cc211b7e4d127acc9151c722cdc7ac52979a9650b463a8ba318f2326c78c9011220e55a49ce8bbf173a3d8480392c91cf655c440d8eb11dde486c11e92971d564b2473d8eb11dde486c78192fb1f1a3db45df8c171d7a384c6f192c91cf63ac4777921b047a3c0c97d8f8d1eca2efc8038be51c3a326c65d87b110322d648d991712362578460b85b3197e32e47a793451dc2371c153954b1f921f9c5c791611bfe389c6668fa8abc34c44af0859f09323ea2af0d2fd14da578465f8cbb1c6e002477082a7257d5786466918b1f1e3dbc7cc94732772002c79a8f552bc2526c058950f17593af675e8ff103864bf45a28f309d573b8c61092b721b220648da92c91d623bbc95b8e7b279e486a94bd42d18ea2e8c63c8c9b1e3240448839569273a3d849648e7b1d623bbc90d8d4b177e561498092971dc53e3e38c8f8ea9b750b46b4868d1ef936a630294bca0f750b478192fb1eca502478c9011220e3d849c3d38728fd4c066a58b9d285a3c0c9648e7b19362f9478c9011220e3d8480395712602206c94e8bbf259239ec60b863d20f620a486c860524363ac4777507b99a64bec9648e7b197e32e42d98f8d1d623d94777921b0c0a07aca5e881900be46cc8fc913d20124c44a498e1100164cec99f92fd022e02447ca8fc92c33379c7159116a67f326c99f4b9da85a3c0c97d8d690d1a31d45d192c918f2352c5ce9619220e4044a0a8f19193632846868d0f1eca3ea47be88291df623ac99093df273a41ec7099107202235a43468f191efa3bec475877308be3c0c97d94171eca34346878fa9261a3d740b988291ab23bbc9f58cdf19ba328464d8bc3259232ec7868c1727863dfc6d492191d6a363c891938129b63c2493e924f25fa3c6c5b08f4f2b7141ee7e5907b1d6a572490c5619a85a4b245ce8f612c323254aeb8c75174631e4ac8939d1de2352c60b8eab1e322f0c65f8cb9197632f46698e131f76002c3f391e1294e20a498693c31f2a3e746f28fe12c364582a53cfbb001647843f381bb182e325478c8bc31e064bec65d8cbd1eda3e347588eef2aae363ca5393c329963e7497e8fe10b3e4592755cee31d562f2c7588eee97972f0caab92b71b1e2f2a755cc17192a2f0c78192fb25923db47c68eb11eca3bbcaab92b71d5632547588eef2aae363c78192fb1f1a3db45e18cbb10322d64aee917922ee36fc72c8b07021a17844c8931125fa31bc5d691b7265d3aaea038eab25fa070c84d8f30a0f730845e18d8f09222f2a6d4cc1717864bec7f88ebd25fa070c5a28f30a36f2c847984fb39c2632fc65d89410d66350c7d990c0ac3738bc8b254a79c26334c5e18f0319762d64a5391771f2a17846f28bad2c36493c98855f3834e39bc0498e72abaf45a475b9104ac3350b45ce8c75174631e4b0c942d1ec256147788f191a964b2473d938728fe38746f195d7182e3c649648e7b197657cc7098de31c3a3c649648e7b197e32e465d8eb11dde486c8db8173261a3d3c7ca8ee12a960a9c3f38b8f22c237fc71790511a3a45928dbce131bc6387460b8bc31e064bec7b68f8d2c363af47f881c325fa2d1479855f3a62257cc414930d1f2a493c5d693bd24363ac477755f39bc6305c5e18f03259239ec65d8f8d1d623bbc90d95f31e064bec7b28f6d0b66384c60b8bc3197620645ac805f236e529c8fe8f95249e2eb42f082ad22ee36bc6d48da520f646ec5e18d9718a22cc46fb91bca0f73cc46b7800b1eaa48e48188e5f1f9241ec62490acabe74ef47f88bad25fa2cdc48a8f58abaf3b8caeb88292b92486c7588eeeabaf305c78192fb259239ec65f8cb9197616cc7588f651dde486c95b95c92bae279440c8b59262257cc8da94a71c2e2eb47548f952b4a370c3fc961d1f912ff6610850b17f92f2ea6d9122a84f385ca134ee99dd21a82927ce1329362cdc7aa89611f5d58767159160ac374bec7b285b3197e32e440c8b592c3646cca538d6f1f2a1f9c8b08e2b1ff23f22b0dd2fb105220647b691b328be3cc25ced42d1e064bec6b4868d18ea2e8c9648c791a962e7488390111e32326c6508d0d1a1e3d947d48f7d10523bec47593212c364e725cecd8b1c72352c5e18b9d285a3c0c97d8c75174631e47b0961d192a2f9cac8939d182e3ac4777955723e2493c39085b31eda3e349888f65179606ec708949300163fd25e5cee31b822f2ca0396111d564bf473781c314a23cc2b0ed42d18ea2e8c63c9619285a3d847788d4b17864b2473d93872c3a50b49648c171cf63714b06937724364d74777561da6225874a3f8e1d1c7232fc65c8cbd1c22524c99d800b1f8e459468a8d1322be32a488b561d9dc64a5c75b921aac3747c49bb9326ac0f581c97e5619aad24e72879cc890c06544c879561785ca416c4ba887b22c558566db95c2ac27325475b9556ac2330546e58bc31b2e3154375924b226a04c460755f19d6235cab02d60522cd5156aa58e0928a93de63b38f78a1ff135c87f55f38bc2)) (q (ReplayFast.packedGroup 6 0x41e2ab4cb451e61572e60995c4ab531d040dd8cd3194243c43f78b911df2457c3508d1f1a2a459294dd2c9253639ea99dd4db1e364c446ac94131ec14e1e7b09386a927536c77d88eb285a524c88390111e32326c6ac907b1e364b2499d93dea9273c0ca168f612b0a4c44a4995a9285a3d849648e7b1d623bbc90d92fb1f1a3d942d98dc529fe3b844748f4f0bbe2a3c51291851a76429c6ce92f102124bf4ae58b0309323dbaae5c7a11f91524e771949326214cee0b98c132b893e4638c8f98a927306c6e292c91cf63ac4777921b20520ddc9038c42a76332e465e8d6f1a064ec299fc7f91d3a2e3c99f534f9b6e4d3a94dd21b17a2555a5ced42d1ad21a346a5877308be2e747be8efb2536524c7c892df1ad21a347be8e7117d24be49758efb25362efc95d933b1e36305c41492fb1eca359496e9107202239d4ae5907f14da070c97e95051e612e76a168c75174631e46a58b9d2ad2328464a8f192022441c7b09591200e4e74a3f881b1d7a4ca475e8b9d285a55a46508f192022441c7b09007192a51fc40d8c75174631e4ac8939d280e55a4a168c75174631e46508f192022441cac8939d182e55a4a168c9519423c6480891071ec251fc8038ebd173a206c6a58c75174631e4ac8939d249e50b478188291f1a2f9c64a8ca11e3240448838f6128fe1ec48038be316b2352c5df9531108e4bf46c892fb1eca45cc40c91bb230e3db42d98cbb1f0a20648d98f611c263d3c9a28ee126da1acc7a28f929f0b4c447c28bad055a2ff45528f3121fe2944737524f99423c647ca8829103246ec9278f951bca20648d98f4f2baa3b846c18fb2a49f4c4478192fb1eca3db465d924f175a0ab45fe8f31034e024c7d454079c2650b46508f192022441c7b08d4b177e3c0c65d8fcd14da0ab40e18bad280e05cca0f8ee11e9e4c44ad28f850ff23a7497e8b8f1a623f1ca435407a5f63db47c68f31168a4bf2994cee318422efc6508f19259218f499490d9256e3ac47774f91977e2fa497c92eb10524bec7b28d6525ba441c73a8e712592305c7c88c73280e4bf45ef930d1aca4b748838bbf17d24be497588291ce2305ca0392fd09e24bec7b28e75185e30a4811824f1bca385c5df93c31efe051467695cd0c0642f43368567103e47947cf8f0122ae3a1486091ab071232bc59b8ef524da381430390f8a047408ca828f30a61b3d7498692a11f9a070ca828f3097bf2fa497c92eb25923e446398d690d1a3df40b992df17c22f7c78d8eab1dae206a811cbbf20453e466b292dd177e2fa497c92eb10524bec7388d690d1a32fc65d8f0d1f223d5c5f492f925d613c497d8f651aca4b748838e7518b6316465d8f0d261a3d749278f09204e57cc7984f57a5423f3453682ad25fa3e147844f919c263df496f8eef26063b1c4a086b31a863ec41ef8f90a927117c78692d71ad21a347be8efb25362efc5f492f925d605cc4148d6525ba4b7c73892c91976117c7868c1729263d5c5df8be925f24bac41492fb1eca39d473895491c262fa497c92eb09e2359496e910719763c349868f5d2ba6493cad08f090bc20ab495755d39aca4b748838be925f24bac9868f5d1c26378c70e8d690d1a3df40b992fb1eca4b7c7778cbf19723c6c9818ec72a961f9c8b08e2b1ff24b32aa4d2a11f9a29b40e192fd2a0a3cc27abcc73280e4bf47ab8be925f239c45df92eb1052305ca0392fd1aca4b7427892fb1eca39d496f8f0d2a922fa497c8ed725d5552678d95492a0a3cc27abd2a11f9a3aac1568f1b1e12385c59b89151ead524e6b4868d1efa3bec94d8c1717d24be497588291aca4b74883901125be4b2495d933b1e36524cae951e3983a4512aa4ce17177e31440e190272ad63c2459b9548aba731cc34b95d2a677305c0b995c4a9272efca498e112676572c005907f267e29b49854c6f91b63ea2994cc21192a51fc5df900717ce3c0c97d88290f6220645ac85b31eda46cc8da8be31d563d9424893112a624e9c70b8f951dc237945f98fc902aa4ca48188f3118a2070c637532992823d544b090c097e7370c92a541f9c261acc7c98fb107be3e427c2ce132b4a2cdc74e8f55171e25847c28f9097fb31445988b4f1dc93af65ce942d2ad2328478c9011220e3d848038c9528fe206c6a58c75174631e4ac8939d177e4b24aeb8ebd1a9650b47818b9d2ad2328478c9011220e3d8463a8ba318f256449ce8bfd25923254aeb900728fe206c60b863d1fd2555ca128eee9d7b3b8c61086971d7a507c40c4ebd8c7a4362980cdc11b1247b487b547f97a651fa7acceef2aad2ff69648c952bae2efc97d88291ffa16cc7c68eb11eca3bbcaab87211b1244d458386eb25fa167c7375569a9b63bec4758b9d285a31d45d192c91ad231e46a5956920f64c84414939d177e4a5c5fe8f61220e3d648088f19282e4fac5df93011f993d667e58c21265618f486c4bfdaad250548089107270d4c0678192fb14da070c97e8b451e614a5e964929724323ad45e98bd510354a5e5ec8bdb103555a65ce942d259239ec63a8ba318f2352c64d8f192022441c7b09569200e55c49ce881b252e4c045fe8de310522efc78192c91cf632ec60b863d1f9a43647278a6d055a070c5d68f591e4638046984f59a5fa3d645f28c9b23613d667ac93111d7a2fcc48a8e131bc605cc70e8cbf1972) (ReplayFast.packedGroup 6 0x2b2c9a18e5f24721fe41f58e9d22ca2e3c0308fa1292e487c77151bfa5fa53b47718c15274e52547208ee1237e350c2628dff22224592a89cc15274e3b82a76c741194233b465d8cbd19d206ec74b800b0fce3d548f091eb22ca48e435082e50e523d327a9d42d1e064ca4ac292c9192a328478c9011220e3d84aeb8f8728fa4c4ca3f90071a962eb4a29881b01d62f9c7a994ed19763a5c0058f552472397cae79512a9db3b8c9a594251ddd3d4ea168f03262632546508f192022441c7b0947f200e352c5d69453103603ac59382711ea632ec74b800b1eaa48e472f93432a253d4ea468ee2ab9f12bc565893f2125544e2cf92fca62750b464a8ca11e3240448838f611d623bbcaab8f2328fe401c6a58bad28a6206c4d380eb173a1d046768cbb197a33a49898ac71dc606ec74b800b1eaa47848f592390d42397c7309513206234c4628886d2b9d4c4ea168c9519423c6480891071ec23ac477795571b1251fc8038d4b28a6206c5938271197e32ecad98ee1075246fc6a18fb107be3a5ca468ee2a223151488855139cbe3d3437b8f9d2a26125c69751bf994238dc31c91bf201151f6ac28f87175a50b49648c9519423c6480891071ec2575c9948f0325f63e347588f651dde555ca3e942d2592561464a8ca11e3240448838f612bae3ac477795571a963c0c97d8f8d1eda3e1c5d68be726263d4c046859f25f93d4e7a9859f25f94c4e7718dc1182a4d2c69b8f5306ee4bf49058bfd14a23cc2a3ecfa928fa2b1c0468ee309324bf2a3ed42d192a3d849648eb11dde555c6a585b31cde1bac7d480612bae36245e28f6d28fe401c5f3947d22f2206c2b288752b663b847d083eb07be525c7718dc1262655848188f309ea736245e284af15962c1ca768f52a627575c2d98e6f1f923ac462a8dcf1dde555c9a58bc51b121bac9895513845628dc8494f5999120dec878521fa0124ae41ee8d89243e3d629a1c4af159640245d89092a6030ddc9059084a523069c9484cb599a63224650916525462e443f38ee71fea291c65a90f0a52338446768cbb19d24a4c3fc886124721a947a64f87a85a4b24ac28c9519423c6480891071ec2575c5f38b9d265232ec6a58e7d1dc63e1c5939291269650947775291982a370465f8cbb252252547208eb11dc23bbc70595572b4a4c041f58e3726853e1e60a92c9192a575c6e087410f2a328478c8be71e064bec2d98eb11eca3bbcaab8bc51b124d2c8f690a32b8e395c6b68f871a1639bc37591790aca49527c3cbc525f63e347b28c151ede048c9258e59160e4bf47c386432a2643ba73ece112b4639f474b558d991249c2ac2d4db1df623aca1692c92b0a2e7499494db1df623aca168f031a961dcc22f958d267e55c47b091072022505c78c905525f63d949f58d0f1a1a338c66f9107134e2ab477d88eb259235a465d87952b3e333c8938fcb1c22568c1f58e952b324bf49bc8f31252a3dfca508625012250cc7378e732b6a5562acfcefb11d64b246b48cbb224e39447e55055975a4fac6878d0d259235a482a9453252e4bec7b293eb1a1e34341f680eb04e24b24acf95b525fa2d143d08f3127c621b45988dc9092e424c8678bb11b5e4342acfd453252e4bec7b293eb1a1e3434964959f25fa2d143d08f3124924f8a82acfcb28723704a29929725f63d94593827125924cb4acf8f3125fa415424b895b27c5415695c944f20a956169ef95851936504aa49c9a71e62306497455999976568c74e8b8f1c221e540748f0f0a2e3f9a9bccc190d7e3ef48388e611efe11ac86bc0a71dbd52a6a1990a5295239ba996cc2324a9449e6e08b27182a40a490c8eb5158e34daa1cc9cb28714cd665c8cbb197a4cd2ab8d42d267e4a6c7588eeeab3f09c4565944f2432518c75a533fab1a2e74994942d1a96326c78c9011220e3d8499f8c87197639445d692c91cf6567c9648e7b2ae2401ca29881b069e07ac3c094ff1dc223a45be8d3b1892449aacfd21b1d623bba99fcee3259239ec593902924363ac4777544384d622a47ce94431e61566e705959b07d65692ac6cb9d265250b478192c91cf6352c2d98f8d20f6326c78c9011220e3d8480395711d623bbc90d958d19363c646438cbb1ca22eb49648e7b1e063e347588eef243655c42d994ff1dc2177c6dd8cbb190e39447089007259233b4674933f25f63d94565959f25f94cfe99f85df0d924cb440d834f16fa24fc907533fa0123f6c9848d951b1a4bf47ca933f020a48e4944886121ad5636771958d175a272c97d8f65190e387465f8cb9182a40a44f2837712464cb48fc881b03d6513c9bc849711b22b2c6ca8fc91f2a4bf470c8e2b020a4822ac6cf6d0f2a4b2473d8eb11dde486cab89007190e3c0c97d8c15205227940b28377230a482c8a0958d1b3a362c40d935b2b314cd630b8d03266a3b3aad5cc872b555636643958d2b333b847059598ab3f125cacf4e519c221e54ad18fe51d3a145c7285329a65250b4a498ca11e3240448838f6126224b24aeb95c582e6304cae25329a85a4b24a498ca11e3240448838f612bae3ac47778d4b262237145f39329192a3ac477795571b122f146138f0325f63e34ae5816b238e406c34d95692c0d4ca67718c1b26964f046214ebd8e8243baac8c86d2bd12ff64368bfcaad33db4ab48c131802314401e90210686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32f46078741071e3c0c97d8f651eda505427590ef002235dc84d8dbf182a2f1478192fb1f1a3d942d992fd1e660a342b293c12a623e547fc8faf1c363f22607cf6f1a1601847378c55181e3cc427582e51fda43ba7c3d3111a8a385c7aa8f871fce258497e8e4f08d613ac7d7828d1f3a3cc47ca88112b013fb67f686a0981f306c6df8c01192a3ac47779557178a309c7c6803d181e357435f9300981f4bf47d1924d06ee481c9058c0f201e10bc83c4fa3a8d6108c7d88ee114c225047068fa2a82b048c6df8e431e62314401e9002a9b74ca4a6d8efb11d650b478192fb173a35a465d8d4b0ee6117c78694151ec2441c80894171e32326c66e8cdf1a1a343c9f58f6520f62c9c4d383ed2af63f2ca15942d1ad25054abd8fcb1ec2441c8088f19193641ec55681731e064beca0b8f651a1e34346708cdd2652536c77d88eb173a4b2465d8d4b0ee6117ca9d8b9d191250b46b494152af63f2c7b0910720223c6464d907b1e06505c99494db19760e3c2b6933b0ada0e3c6448b271ab2326c77d88eb2bda4bf49b8866d1fd649c299dd33b1c2e3f52a9dcbad2a764cec7f1894b0ff23a747428011291e4bf4257955527aa2ffc75a85510ec248647ae8e6f1bca39cc38c90a5286e395cafa93e2a85750ac0b9953aa8574cec70b8fe312963b6474e8f550ace2c244b0942b19763f8c76c85670ff23a148a9894b182a4bec7b293eb1a1e34346708cdd19364b248d493271c2e32ec674876713be3d2c7108de52bed4c9eafe955526e24bf2a15cbad292650ac59392fb1eca326c96488a9264e4bf2a15d2812076397c10f93e3049a370c85e91ab28554c9eaaa93d5279e4c9a728d00f01624932a9dcdbf1836310aaf6cd690d1a4b24aaa95eca6e3337c66e9370aaf750b4a0a8f61220e404478c8c9b20f6269c0b98d591dde3c0c97d94171eca4fac6878d0d26522e746b4868d1976352c3b9845f1e1a384cabd93291c262e74669942d282a3d8488390111e32326c83d94db197232ec65e8d4b191254ec5ce8c892652334ca1694151ec2441c8088f19193641ec4d38f03282e4fac66f8cdd25f632e465d8cbd1a960e3c728927126762e44745915f0ace304468193a31e624bf460f803d2bbd54eea9d8bad1df623ac8088f191936304c0b98c432baa3694a289296aa77450499d557baaf6404478c94171e061dcc22f8c132a76304c6ac8eef25f63d949f58ce319be337465594d71826384c6b4868d007a470c76395b92a964bf40058f9f26f1535ea6b8f30aa7741145d6557ba6763f8c4a592a91d3a3b1c0088b8f1fea390428b90ef23522eb4a498b45294219cc97e94331efe39bc73995f982b62314afc51a9a5f632ac27591a899574bec074846b09d64bf47bf8f31270f20447de51419fc6252c7ea87f9148e457aa0ad4152022441c8a09386aaab0c4c1469326a7f331549fc5049980205cc628803d227e08cc80751b19b7e306c6215141a82a4044883942d22823b8c5ce91b1259239ec9948c871bc6387465f8cb9197632f47588eef243641244f28c151b7e48bc9265049a676412470b8fe312961fe47aa91592512457c8b089611a3642c423a873f246945065ce9141175a50b49948c871bc63874a0a9011220e3bc47818cbf197232ec65e8d4b1c26507499d8c132aaa05cc7a78ee12a960a9c00587e7171e47bc9448dff1a36414468e9164aaab378c70e92fb197232f42d98f652aaa371c6dc8fc91dc2552c00587e723de32ac9445555a5f63d947098de31eda16ccaaa8e1d197e32e465e800b0fce47bc9449161182232ac68d8e591b6a3f24737957b297155566b78f3110da57a28d8d141175a50b49948b9d282a40448838ef11e0632ec6a591b11dc6559499d8dbf1836555470d8e0d1dc254ec0b98c42aa77306c6df92fb259239ec2d98eb11eca3bbc7e4921b2972089c80d89232499555660d8dbf2aaa05cc6215555a59239ecaaa92fb1eca3db42d98c871bc6387465f8cb9197a36fc60d95911e62340ca9d93af222a39bc72c88c91586381c62a8d611f2a36d46e684af06261844ac45141a6522e746438de31c3a50b465c8cbb197a33a46a5838f22823f8c7ef92bd25054506a0a9011220e4ca45ce942d2676450459395831dc64b2473d92f51b7e304c4f2924ca5eb486c7588eeea5071fe474e84eb2512457c68d9282a3632f948d85141a82a40448839329285a3c0c97d8b9d259239ec6a585b31d623d94777921b2b06304c7718dbf13ca450470d8fc9249a0ddc9038ff8a2833c0c97d8f651eda32e465e924d071e321c6f18e1d06ee482c8a08d3f17220044944915f1aee39646088d1b21621d9c97a5583871e321c6f18e1d197e32e465e8ce91c26560c7fa800b0fce2e3c8f7928922c235dc68d8cab1f5e422a7c3c0e91fcd52a63128aad29525282ac2cc871ca14ca6a168f0325f64ca4ac28ca1192a2f9c78c9011220e3d847c38bad1ea638447058e191dc630547b295d7164e544c9a594251ddd575e96495d70b663f2475884971dde555c9a58d8923da4ae27a9cf87285a56146508f192022441c5f38b9d26523d4ca3e94ed1dc64d2ca128eeea8fb3d4c9949585285a4b2464a8ca11e3240448838f612bae3e1ca3e931328fe401c6a58bad28a6206c0758b2704e22e743a08f03197e32ec8df942d1ec232546508cbb1a96) (q (ReplayFast.packedGroup 6 0x1d0465084eb21de1fbc77c8f9b23492ff65fe941528d5584e5d6933703b6206cb049612a6074c4470b8fe307d63ec4a6c8ee11b6e108c92652fb9ad21a347be8be925f24bec96f8eef1976384c7dd800b171e3d546ff8fe329b24c0c7634e7d9bca4582a8cd5191e353596a7f8d690d1a3df45f492f925d6269c55692fb1eca359496e9107202239d496f92c91e1a39f46398dc125d24b246b4868d1efa53fc73e8c731aca4b7478692a11b8235a43468f7d17d24be49758b2725be3bbc60a95c51e361e5499e8e0b2bb23b1a950cf091aca4b748838be925f24bac8088aad25424c2c4d392fb1eca39d460a905318a221b45989084a0a7541479852e9982a57143a08f1b25d22fa497c92fb1cea32ec3ca905317d24be497584f1164e30bc6148d690d1a32ec62890651fce3f947278bc70521414e79884eb0c2e3a0487752e99e124a84974930b2a0a3cc2832cc1525be3bbc7058ec708464932950c4af15964b8273ecbe925f24bac4d388af25f6359496e91071cea4b7c6178c2b197632f478695c51e36384473e92df17d24be49758cbd1972571478d8e111e1a22bc97d8d6525ba441c73a8c2f185632249508c89197232ec65e856d2b514a867849453254241948298f7f25222b8465a90f11cfe525a73ece7d1e121d040dd8e9728a6002c95091e120a61a847bf86f71e62306497454ff9ad21a347be8be925f24bac4d388af09e205cc97d8d6525ba441c73a92df185e30ac9648cbb1e1a4b5c64394ff18e6560c9578d690d1a3df45f492f925d605cc96f8cbb2aca46c478d52af982a4abc6f18c871c3a35a43468f7d25be32e465d8cbd19d24a0c1c78c151bc6321c70e8be925f24bac59392fb1eca4b7c7778e751ad21a3465c8cbd1b7e566c79884eb1a7e2e4400891592512457c6bb8d1b2a0a48d4ae18faf1c1a3b1a941cf1b1fc64a0c7ef52af9e1246c49748f1b1e623f7c3398e4f1efe4abc82985e12541560e96494ff18e63c3496b8c871ad21a347be8efb17d24be497589a7115e4bec6b292dd220e39d496f8c2f185633b463a92bb2b063c6c8cd92df1ad21a347be8f0d25ae387464392c929fe31ccac18f1b17d24be497582f9115e2c9c6b292dd220e404497d8e75185e30a46168c2b197232f4ad58f0928a64a849d48f5d1bce2b0ca99927b172233445238d0321e23cc471980a710da419c7bf519b982a466c6b4868d1efa3bec95d8f0d25ae321c5f492f925d62c9c97d8f651aca4b74883901125be3bbc65f8cbb0f2a52540cb930b01d23dd47ea81051c323d749668d8d063e358a8cdcf0928a64a848298f7f014e4ba479886730dee43c43f7919b233a3a545e790fb1dbe0eec936559b82e600f49335495982a52549d38e412b363b1aad5cdc1190e387497c92fb197615b43ca95ab266a4c2c79881972921560e5f492f925d605cc60d9144a9ff3c3496b8d690d1a3df45f492f925d605cc6b292dd25be53fcac1941d1e123c6c6099044a9ff3c3496b8c871ad21a347be8efb17d24be497588af04e24bec7b28d6525ba441c96f8eef18b631646178c2b197632f495d94ff1d8e36ecae28f1b2b0a3844784945325420f74829936b1efe3d740538ee91bce387465f8cb9011238bc9044ee99cde39cc7e385a913263ba27cdc0611f35450668591411e4548be5e28d8f27013e8e657902aa82b306c6df924d24aa3e8ca0a546baaae3ac47774bfd983636fc6008dcb164e05cc64a8d311d6231447779557178a44fc9268c1b1b7e2cb401e900ea28336fc5938f331ce63eb27c3d42d29b6328478c9011220e3d849948b9d192a3c0c97d8cbb1a9616cc7b68f8d1d623d947779557178a3e1c5d691410e822ff460a946b182a32547588eef2aae4bec7b28f6d1b7e48bcac88fed21363cc2a35d3111c2e3f8c4a5955f1fce0fac7aa8ccb1f622584a3594d91dc236dc97e8bc5288622a48d58ac91e623e548b89046a5fb4bf47f68f9d178a3e3465f8cb925fa3fb4583828d0aca492ca988d951f2a38bc88b4f9d960e0a348e48e6f249636bca7d4bfd973a536c3a08f87175a352ca168ca11e3240448838f611d623c0c97d8f651eda4ca465d8cbd1dc6384c0dd8fbb00162e3c7aa91e11bfe3f8c35094d91ae63b846098f4f238e1a6c5fe8f3105ca069c7d451419f0e2eb4a1694db19423c6480891071ec24ca45ce8f03197232ec65e8d4b191245047ce8c951d623bbcaab92fb1eca3db46df8c1b2362564480d8f3112464ec47c693ad14a250529d8cfa9159a3fb28a0cb9d191250b4a6d8ca11e3240448838f61265232e465d8cbd1a963b8c6698e132282352c7c38bad1eda50b478192fb29b6328478c9011220e3b8c6698f65173a3d8464493291c264ec4798886d26da1f9c5c792931bfe3ea44b28f93181e57a29b6c86d26da57a27ced3111c2e3f8c4a5955f1faa1fe47aa8caf148e457c4b08dfd9bfa40ca7f6cf8d25fa0a3492a5415851a4bf28a0d1412621303e6dc8ee09f0f50b4a6d8c9519423c6480891071ec23ac477795571e063e347b6947f26522e7471c92fb1a960e3c3a08f870e820e3c7588f031eda4bec65d8cbd1c2639f40dd8fbb1ae6002c5c78c131fd647846ff90ef0d423e4c72784eb1cc23b847988db9151e314401e95e7201d3e1e7718c151f0e1d041c78c951d623bbcaab8f0325f63d947b685b31976) (ReplayFast.packedGroup 6 0x42a47e38e071a26447aa92d005263e39ac7778be519163c34789868d1776362c8968eb11d8e480c7b091071e120f8c7ae8de715865492acbd5971e1a3c4c3468e6b1dde3df48558f1a9fd348cc6948fe91cd63c4c777868d258239ac7778f7d21563c6aad6cbab1d7657baacbcdbb1e261a347358eef1776362c6cb8c171d623df47b08efb1e123cb46a68c270e42565c8518acb11b256b48bb91251b0e2d641fe913521b2497c47a8c65237956b66c58dbb0e42565c8518acb2b8e43dc6138bbb182e56b440c8b5900be36c48bc55ad9776362cad65525aa4a552a907d1b9200a400460b92e31e1a2f44302813d241e2f448dc900525c63c347898d39200a40046c5860526ee017c8fc8edb1e1a3c4c3468f7d17a230e48028d289873555c7778f1b1d8e3b2470882af1872474474e8ddd256934e67e58d2925fd483e9198d2903d64bfcaab8f131f963d84777868d1e123df478d90ab11d22df490784bb0d9246148c7919123263ff451b85851a72530492e520f9db640246ce935b0f263ff490785bb277542ae7088ec71d920abc61c91d11d3a42aa8dcd00520024b8c78691b92b6646e49718f0d1cd63bbc9608f0d1e261a34735900520022eec6c58d971c92305c6a58df1200a34a26f8cdf11b764ca461395430e423df48838f1b2022439470884df1e723b6463650e5a1ca1c846138dbb1776362c6cb8e49182e50244148271225e436483f90a3018223d44d1913f18ca30ec73454099c8a40443908c271b762eec6c58d971c92305c7cb85b31f1a1a7ca048c271b76362c724881916b2017c8b6917923f243dcae390a31b6203bc6189264a813491486c907f120223d47bf8c311dda00947928f6528123d0c7238a7b10ea46f48bc8c6523f639bc2cf9210a1cb448c8bb91251b0e16cc7c68b5910ea15c489a869f248a436483f90a30182240447a90e51efe46f46268c4f1dda3d2438680251c8d4ca6adf8d4cab6748cc6948e6b1e263bbc3468fe91be24b027f4c63d182e56fc6a687211b123fa4ad991f900bd39a692f920da4ca48341fe4e47ab8e428c90b8b9d9cae50b631a90ae98db30e46d4c4092b4537c67358eef1efa37c478d513b9ae20b447c4954aa37340148008c1725c63c345e88605027a46e48028bd125c63c34789913b200a40046c5860526ee017c8fc8edb1e1a3c4c3468f7d17a236a48028d289b53555c7778df11e3544ee7e58d2925fd46e69198d2903d64bfcaab8f131f963bbc3468f7d1e3637c46dd88e916fa46e425d91852322312469d51b9a0123b6c6ce90a70f2646e489d884b023144ee7fe920f008e44ec6d493bb08e63014325853f043a31b492e4df19d8e3b241578df0a5bf48ac06552e39e1a4b8c78692df1e1a50b48838b9d1dde391c96092d523c54b7e8b38f130d1a4e6496f9169200a4c7c7868f130d1a39a2971d2e31e1a4ca473d95211e1a39ec9788e7b1e1a352c75692211e26441c7848eef0d1a4e6489e92dea5e356fcac78bd125aa4bc4512816b2366206453d8f130d1a3df477d93331932325c5d18f611e122f646098ba927320d3c0ed81eb2322440c8128605277616eca2752f198264512a90d2c11dde4882971d1671e261a349cc95bf22d2401498f8bd125393d6e9dd896b1e1144f66c58dc517a23ad4645913d02e628940b591b31f1a461453d869f1fb6395c46c8acb1eba48446f38ac324f24a247ad87e725c6552c7768ec70e9e1fac2ef8a8f214e54846cf8c0d1b3144f66e28c1318854ca68029001265244f46948d4d1e261a3496f513da00a4ca46e2913d25e24dda89ec13d0c0a401460992331a5244f40ed81eb25fe28948d98f612322206453d8f09277616ec80451299bda341c8f74e6997a23df477d922325394bc640c91b31826310a96acbd517b64b5495252c19d623c4c7e551e3a3c639ec78692c11b8a3c345ec8bd1216628948d991851e261a347be8efb2666325c9ac800b2a963b1c2ef88e9151e34ec8538d9d25e239a45fa8c49225156feadf92dea16744f47a780631f4e44046ec91030016488caa58d711df5478e73d8dc51e1a352c7cb8d8b1e261a348f18173236616cc7c692df14f61a7c5e88fdb1efa395c77d9333191630c4776870d1e4a3d948598f5d1bce2b0c71892d0a3c737146098c42a167045c18f92110f423f2285cd0b9146a42ca96fcf2d1efa3bea960cf2d1df63c4c9604e479e1a2e74777942d220e371471e900520024c7c9948e47200a4004994931f25be478a723d2331a5244f40ed92ff1e2628948d98fcb0d1a46145f18a7b103218f430281eb20de43dc80491291c9e36746c68e571c8e3d7418190a71d923b1c7048c3923a23ce46ef90b4a14f23a485352df944a46cc40c937717c54ca6a5195af24652e769108e6b1cf62f445ed8d292aad50b65d58ebb1ec2563ca248ba29a971dcc22f8d4b285a32ec6b492c90d1a2e749948be925be4be477792eb164e3df4a7f8d6525ca4bec6398c152b864b2497292fb18e62fa497c92eb02e63b52ae1cf1b1c2e3f8c1f58fb129b23b1c6db95c2a6532e74a168cbb1a964ca4a6d8ca11e3240448838f611f0e05cc59393031976384c7dd800b171e3d546ff8fe329b24c447a78ee0a6073b8c60a9303182a05cc64a947f200e3c0cb098b27192a32ec65e838f17fa45041c78b27192a5054a354bfd97fa))) (q (q (ReplayFast.packedGroup 6 0x2e8c8ed9449019638fc48793f91df61c347378f7d1ce61a341d08f69166221b47614cf59de63bdc6a593eb1e623dcc618869f1dda33846838c891ee2338c66e8ca5194619248d682d0a63f32946518f130d1a3df477d8e3f174a3ae45d14ce19de63bdc6a58f650d3e3bc46878d0d06f615b43dd921119c23c2459892c499c354944d38ca5194634d4acb8b311ed21a347be8efb1c7e2e9475c8ba2986f1e5491d52ff9de634346878f65183254944d38f131e223cac35f93f928624f227b9cef31dee352c9f58f31183254944d3869f169e3dcc6528ca325fe3bcc61b93eb1e622cc49638f68a5ff1a347be8efb1c7e2e9475c8ba29ee748447de8f110d1a3df46528efb1c7e2e946518eb917454b1e0748ef71ee2337c66e8ca5194642f46ec866c986f3bcc9f58f31169e3064a9289a720f23bcc9f58f31194a328c6288f110d1a3df477d8e3f174a3ae45d14f9788ae41e2a71cc1f24a14c667798c892a4a338c66e8dd1263223ec79894e30efa340c32453d598624f547798d4b1dee1a7c77693eb1eca3e5c61b9211258e3dcc97f8f3119fe38c4a9281731de2338466e931f294227c47fc8e0519ea57dc7908ef325863e5c6a58ef70d3e3bb49638f731eca4fac61b921125fe3cc4a508ce11c62337498f89f12186379467f8e0519ea57dc6f98df9058e32946518ca119365164312952502e63fe41f68d591dde3bc47888d470d1a297421a92ab1efa3fcc7638ec91e3639949435459a8b24f7c5d28eb917453c8669a8f1324263c2434684af1efa516479054a99de63d94a5095251a1e34347b48f110e4e52a2afbd331014e092474a95d0a50f0abc82852ff9de24bfc35f85b11a8d4c7e77b8f71194632946ec4f7399c2337403b8d071ee63932963cd4b1dee1a7c7768f7119c233746528ca3258e01dc7028dd913e14b1e7798e4f1a963bdc34f8c3724223bb47188f971eca4faca9283ed02e6343c68692ff1e6219cc4a993d529423fe4a2c8f211efa1a347b48f110e4e10d4a198ff3225b4d047374f219dee3dc46ac8ce119ba328464d8efb1e364c8c7088de5293a3c8486154599de63bdc7b293eb25fe3cc4a50952507da22bc7b88ef11a1e34346508c9b1b92024480a8dcf1cde39cc1af8ff3086a31047b48f091a8e1a3469a8f7d2952516477d808d1aa54f567798d4b1dee1a7c61b92111eca54945938ca519464f548969347269a2e8c77d8e3f28914f566a58ef70d3e3bb47188f7119c233746528ca31bca430c6ec89f0a25b4b0ca928b271dee3dc46508c9b26463bec9a6912d27aa4f3c963512da586328464d828d22594d1e0cb948ca25b0c4c9634c379de63e5c9f58c371c9e0dec45492ff1e6130de66f8cdd186e3bdc7b88ca51946376261bc66d21794bfe60c8b4f2a4a269c7788ec3210e2cc46288d469c9b338c66e8c89121d4cb6a928b271b7e4cb27cbcd4b1dee1a7c6708cdf19ba3e5c0748c311dda2ad47028e85103e39327cbcef31dee352c7b293eb2a4a269c34f8ef11a1e34349088f971c9e15b423584eb1e62306497f8c4d210a50c48438c371ce620447378d35228e1d8490952ff9a1a3bdca9289a70d3e338466e8eed169e38c455a92ff1d8638146088e5f22593e5e81c92c31a963bdc34f92111f2e54941388f711a1e34346708cdd194a328c6508c9b22b62e8c6ec91090ff219342f38553289227c47028e45156a3bb46779347263e38fc77d8f7d250e1a349f18f131c5657dc7868df91b2a37949ab90c927be3bfc29595b51b8a571c78b512da45a27c2943cef320724faca928d0f1a1a399c6e893191e62138482d824d18224a1c1a48eff1c224d5a71fce7b1dee3dc46508c9b27c954967798d0f1a1a3ea47b25319989a374498c531f9de64fac6878d0d1cbe1b3c43d93e31e6237446269286ab2f1d0c3d48ec2a0e327a48384fe998324c5a800d00520012e9e73d92c11dde48829d2d3a5273d4bfe7798c191a1e2d3c7b28fa9134e421a9adcf431e461a7a80fcbdb17b223a476d8d9d1b164d6c80f55439912321c90995431ec24bfa97bcbab1d762e8ca248f612b1d2e867088e4f272e3bac791941728da39c477b90111df642d45d692dd1d1e4b6c6438ba11fde380469888ef25ee029c8788e9b0fde082c7488d091f8e46925d0cef71c9e08ac43692f7299e34c296ece71216a2eb4a0b93dd1c22393c0dd8ff500163fac7cf92dd1e460ebc7008d30a5bb4e7c3a090f11912504488c886d281a34c285ad4172022441c11d868d18fa51b477d92231f1a0fb477b8e7127ba54346be8eef1e46353c66b8cd51c22393c81e933325b606ec8cc8ff5273e002c3908f551e4e45a4ad18b3719820abc9da90b527223b1c72f89df1cae2d246978d6d1ba636f44479096a07b38446698c951d1e1e546438d3f04163a447e3903d1fe94e1670892890fce3f1a792cf651de7404c7798d4b1e4a3e5a781cca12586326c9904fc396f64b0e4758efb258640e47e15013a02640448838f0325ba4e129eed3dd1a952e965d28ba1174e48ca907cf231ee331f47b88d4aa3734b8c7869005200246e49078fe9241e46e49718f0d1cd63bbc9608f0d200a4004acb8e6b200a4c7ca928e3f17ca322c64b8c9b19a63c34789868d1dde2eec6c5912d1d623df49018f611e36441c7848deb1c220f8c7ae8de7158654cc86592790fce) (ReplayFast.packedGroup 6 0x552c7f98f17111e35c2ae8cef71ee232946518dd8a8f73bdc7b88cdf19ba32946518555217a37643364cf5994a328c71f8ba51d722e8a6ebd039194a375c77f8e3f174a328c75c8ba2aa37313ca8d4e4d99be337485e512d886a1c9c89655fd984257f26ebcef31eca343c6868dd7194632945d194491a9633847818e4d19e9375e9f18c131bad4cb660991c299eb3bcc9618e3f1df6307477b93eb2a4a2c9c34f8ca1193633d49618e3f1df63bdc34f8ca1193600f497f92110f424d34995932c99eb3cc41ce895b269a4844aaa9254a5ff3bcc7b28d0f1a1a4aca726cef3194632945d194491c7e3bec6708f031dee352c7b293eb0d3e343c6868dbf269a393477993eb007a0e747984e4d873a3cc43d092b324213c0e7818ca519463dce9ce8ba29baf371ca92817318854f4e42393d2a25b54941f68d0f1a1a40547f98dcf225933866528ce11df638fc5d28ca31d722e8a73ece311cf94bce34f83bf25e5314ea9289a7169e3b0a670cef319c23bdc6a58f6527d61a7c6878d0d1efa1a346298f311bae3c446288f7316623da472693e30aaa195497f4f7398a63df43468dd71ee54bfe97f92109c9b3bcc9f5878d1e613dce77993eb1e623c446288c192a4a269c5a790789baf3bcc9f58c531e6254944d38dd71ee63bcc77b8f7d0d1a39347b48d4b0d3e30c47768d0719ea32249f58c531e623dc46718cdd194a328c4368649235a0b427b9cb4f1d85388e1af8ff2a633269c6278fe89c9b352c77b869f18623bb46838cf51ee23294651870d1c9a46b41684dd79de6352c77b869f18623bb46838cf527d6314c7988f7d0d1a3d946878d0d1cbe1e3459893e31ed238a43868dd699eb3bcc77b8d4b27d6314c7988f7d0d1a3c4ca9289a70d3e1eec1bd856d1a6a48447b494759662565a629cef31efa1a346708ef71a963d947b8869f1a1e34346528ca323b6032c629877d1a063934a3a921119ea202498c93e299eb3bcc6a58ef70d3e51d49088c5319121df46518f71194a476c0658d031c9a39b41c2915b172233847b28d0f1a1a33d46198e23035e34fa67aceed0e1a2d1467a8a9927c551d67798ca31dee3dc465291db0196314c3be8d031c9a39146448ce319ba19245d1944922b619348848f7d0d1a3c4c6708e571eca54941f682f91a1e3434a3a8ef32586340c77b8f7d0d1a3c4c786845f1cae3d947b88ca11936399c7b9905b29424d34aaa947b1e5601dc2708ceea8eb4f8c98c8f2b1ba651d46d29014a63339146708ef71a964fac34f807702fe3bb498c8f68a8f74b0ca928aad1a1e34346508c9b0aa24fe4a3d8e6f1d6a39cc9a4921898a73bcc9618ca3194a2e8ca248ef71ee2456c4358f7d0d1a3c4c7868ce11cae352c7b29525155a1a7c6878d0d1942326c7888c532ba234d47128ef325863df43468f11194632945d194491e2633847b29525164e343c6868ca11936256c9f18b45269a370c8938f3327be39cc1278e6f27f23caa712d2111c4a189498793e30caa1d9c3d28f2b27be3c5c2a895b51386427a712cef325863bdc7be868d1ed23c4c6528ca31ee2456c4358c532ba234d47888ba3289239b46708f652a4a343c6868ca1193638942578f0d1cae54945568d0f1a1a50cc7378e73118a489c7e192c3095e395ca928aad115e328464d815b118a4274a1b8b072b6a580a913d227213938969f18e2502aa4f7cada912729524d32987d2c30c4a395ca928aad1a1e34346508c9b286639bc73988c5214a4274ada855127be283c79552278aa23caaae8c0a72ba1314e7798fc325863bdc7be868d1e22328c6528ba328923c4c7868ce11cae352c7b29525155a22bc34f8d0f1a1a328464d8e4f115213ac33992111ed234d462992c31dee3df43468f130ce634d42758f691a961a7c45492111c9e3c446518ca5174651247b88e6d1e1a338472b9525155a328464d8e2502aa29549ef8f172b6a270c8524c53a7c650cc7378e7302b6231484e94370aa22c1cada8f2b2c073ad490e9219035602f4b018f169c4b352c786845f1ee60e1477b869f1e5638946298eed19fe38a49134dd7a5be39327b9cbe91ee5537660a8dcb2a4a2c9c6878d0d1e664934739813129ba39ba7b9c5bd24c133866708ca519463dcc788868d1efa3bec71f8ba51d722e8a7b9cf731a963bdc34f8c311dda33fc6708f7119c633746528ca319121df432491ad05a1314e77992c3207207c46298ef71eca549417c8f711a1e34346528ca31942326c6eb85510c224c3c7c588fb0e9e36349f18ba322b651243fc8e3f27be3bfc70d949c99c333847b98b451de6343c6868f651ee6256c9f192c727aa32946518cf51df638fc5d28eb9174533d6a9283ed1efa4d343468dc31e263da479585191ba64052670cef32586352c77b869f1ee64f547b29525164e32946518ca1193648446708e671746512471f94a11df63df49a6868d2aaa3c4c795947b1d6a4f3c90c4ce19de6352c77b869f24223d94a928d0f1a1a4f8ca198e6f1ce60d7c670531f9c2e48ea670d03927aa54941f68ef71ee23294651915b17461fe4a248e3f1df63df43468f131e5627646e990151fe636cc6e38e5f086a3bfc61b8f68a8eb374c4ec94749ee73bcc9ea8ef71a964fac34f8f311ee632246188eed19c24c7c7958cf51de6341c77b8f652a4a269c7b88d0f1a1a338c66e8ca51946)) (q (ReplayFast.packedGroup 6 0x56d49ef8e8d25863bdc6708f831a9e543464d8ca11cc6337caaa93e725b63bec5f4944118323a3ca08877308be3c34a9289a702e63bc48838cdd007a444c8e1913b27f53a3677f894b1d1a15b45d68b3125893a366508ce11d1e3bdc7c19441282232243b9845f1e1a3bc466e8e8d27f53fee7988ffb0efa340c4468e9b1e0e183c18e8e8920b63bfc72f8c132081337e81c8ca119c23a3c77b8f8328825044644877308be3c3464d92db1df654940b98ef11a1e343466f8cdd1dd6562c9fd82d1111a3a647458f8923ee207c87890bd0a2e2a64329954b1fea35c47088f4f1dfd510681c8ce11942326c96d8ef71f063a3c66b8cd517d2343c68694411c9e57e472f93ff1cc621b401e8bad1dfe1e5482e93b501b2386470891f70ca54ffe779903920264b0c77b8ce127d63cc46508c9b25b63e0ca868d4f19ce4ffca208e4f1c7e338a9ffceff27fe53749f395551e1557e681c8ef32882393c67093eb1942326c96d95f91dfe55b49618ca1193633846a7912727be3a3ca208e4f1dee3e0c5f48e6310da1afca498bad1dd63224a6f556d9e6238fc67151279de640e49618ca119c23a3c64d92db2bf23bfca208e4f1dee3e0c3b9845f1eca54346a7952507da3bc48838be91a1e343466f8cdd2b6a3bac89393e71c2255b44368bad0f2a4ed44ef93e3209e516a893d2c319c254346a78ca1193650e2afcd2c319c23bdc7c1950d1a9e54940b98ca1193657e480992c31dee33847c18ca12a1a353c6738c9b1826449c77994411826393c77b8ce127d63e0c6508e8f17d24104798886d0d7e2eb4775838f26e23d9ca815127a926398ca6e8f0b2aaa449c9f355f9a7be56d47758fd9183e306cab693e6a9bb338477b8f832ada53749f354939de632846708e8f2882393c77b8f830ee6117c78693eb2a4a3bc45f48f3129261afc4f48bad1dd6317498d50419dee33847c1952502e649446df912727cd510681c901325863bcc77b8ce11f064faca868ca119364b6c6a78ce728823bfc8208f0b2aaa4f9cafc8f3127ff3bcc7b2952502e63fe4a5051279de63d94a9281732942371c92855f9a07233846508c9b25b6510477f9525134e307c628803d2109410681c8ca11936338496d94411dfe3bdc7c19525134e410481c8ca11936338496d94411dfe36fc60d952502e6310a820d3e72ada307c628803d210955b677993eb168a3cc2a6ecc011b7e306c77992c319c23d94650950d1a9e54945938c9b249a2fdc90c8eb5178a5372a20cef327d651046718f3118a254944d3956c99c73bcc80992c3194233847478c9b25b63bec77b8f652a1a3e0c6a78cd719ce54945f48ce319be41046708ef71f0657e477992c31942338474788a91d123bdc7c1877308be3d946a7952507da3bc48838be91a1e343466e8c9b224e4f7c7f18e1712964a04a5b93ff1d3a2eb47ae895b20764f8c72f8dc31ba6146486755f9968a4f9a820cf0b2b6a55549ef93e71fc6385c4a583eb1eaa4aa474a800b1ae23fd472088d70a2e52848209433263657e4a584e89a5863384a868ef71f0632847478d4f19ba326c6448e8905a23b647f193df2b6a3bac5a2943927cd5106a20957d1c7f404c9618ca119c2326c96d8efb2a1a3bdc7c18d4f19ce0abc2048d711c7e275c3078ca119c23a3c7f58ed121e243bc66784ef20b538fe005866d1c7e3bcc77b8ce11eca3e0ca928b271a1e343466f8cdd217a2a645a293e327ce36f49a84e3f9e1656d4aaa93df27ce385c7fa557d9de64fac798957d2a49510677992c3194233847478c9b25b63bec77b93eb2a1a3e0c6a782af081235c4a20957d2a495106abf8f312b6a19cc9ef931b1c2e252caaa93e71fea002c3f38f5524763bcc72f8ca11936338496d8efb1dee3d949f58f831d1e54941f689a717d2343c68690712afe3cc4275821f175a4f8ca2094331fe62c0ca584ce199c21a347be8efb1c7e32945d28ca31d722e8a670cce126563c0a9b9ce3126e54cae9618ef71a961a7c6528ca31942326c9959211182e33d43df92ff261e54944d38c0d187a421a987d30f24fa2e9475c8ba2a61f5494414907e99eb4b0c6a58ef70d3e4cac9088ca51946328464d8cf524fa2e9475c8ba299eb3bcc77b8d4b27d63cc467a8efb0d3e4cac908930f01963c4c786845f1eca375c9a694a118a63bdc6a5869f2656484460b952510522efc536907e98a73c446298cf51df6375c9a6930f171e552a629cd711b7a314c8968f6898a72fa46718cdd02da3dac38692609baf3bcc77b8d4b27d63cc46eb8cf51df61a7c9959211182e314c9799525164e4e9c6d48d7098a754945938db31c224d342c99254abfb2eec1d7907ea61f3bdc7b88ca51946476a995cef3265633d477d8f652a4a2c9c6878d0d261e2d144ad95fd26994c3e77993eb1e624c3c77993eb1e6230949958cf51df6375c7b29525164e343c6868c531cbe1e349f18e190f424d349d38da91ae1314e77993eb1e6233d477d8f131e1a3d946878d0d18a6393cae8800b0cda0d94a3d952507da343c6868e670ca63894726547ba8f64f8a987cf6916620ebc6294da99bae3bdc7b88ca519464dd48ad87f8a6574b0c7798cf51df6375c77b8f6527d63dc46878d0d194a328c6508c9b1746456ca2487f90fce4cac9a68e110f423c3c9f18b451e621e3462983af1b523da2712ce570b42) (ReplayFast.packedGroup 6 0x51069f594411f1a05cc81c54419f0631c49f395db1e6e5102ab1c74125b549ae6878f1aa7d735d422f8f0d1afa2cc4784823b0d1a3df401e8f1aa8df3cc46988f6d1f0605cc9d58c710c6e343aabbcd7d1e363bfc794934c9f8712bc6624f29aa1a353c63e8f28a073304c2e69268a11f424c847893f0bc2404ea9b8d0d04c138ee71d9268aaab0e4c5e8894ea6b7326c9ad52c3a5865552adad2c32b69448664d9120a917522c7795321a5864c82785cf0b2025300e81c8c02a723326c9c853dfa5864f7a78acc9b0ee63c549b392109d67326c7594f319e623bca79bcf371de545ae7e1916a994f326c653510b9936442a8d1cc9b2345486696192189dff40e477f510d99364432688cc9b1a21447664d911ca23f326c88f51a5993646928b2cc9b22c9443e64d910e9a673f0c6994d6d993635b28aecc9b22b93d0e64d8f42a43b3f0c90e4f659eca3bca78ccc9b1e3135d664d8d749a1b353c63e8bd317b24a92a9bcd4f18fa2f545ed92a4ab233044503538197864e02687cdbf183649426d5cdab071e343cac88f8d1e4605cca9b8c9b2072353c63e95911e463e346878dab071e35d422f8f0d2a1a35f49b28d0d1936353c63e958f1f1a2c9c0b98f231aea117c786950d2aee12f42e69268aaef31c4784823b2aee1a347e5950b1efa36fc92693971df62fdc6ae92a49a1b3c6c77f93ab269a3df4346823b220e3c24a7a9213289a55446978f7f2a1623bc9cb946f1a1954de6988ca12a6e326c6988d4f18fa563c7c681731e4635d422f8f0d2a024e5c9f5934d1f963bec11d91071e1249ac7c681732486558a935d3331e3e18dc64d8bd517a603ac0b98d7508be48bc2578cc504c23d749358d2f10aa236ca8f903eaa6f4f9ca0b9011220e08ec3468f7d2a6d3c7e64d8d7508be3c3478f9212a4d7371c393926b1766424a9f5cdbf1836310aa1ad4350d19328681c8d4f18fa54346be8f1b1dfe4eac9a69501272e3ca614683132549343614692a4a9eb3144a7a544d993635d422f95512a5a23bc7bf55919de6343c6d5838f2a1a353c73d8c7d1f063d949d593e718e236fc60d863724a205cc80d8f6d2816248c0478efb249a2fdc79692a5051a3bac84d8f312b2250443a081cb173e3a6a687cef31b560e3c68792a7289a326c6d5838f1aea117c7868d7d1f1a3c8c4d383ed1c0234c46868f1b27563df4a6a95290d1a4e5c697823b1e1216c457887271d8631147f9544d9f063d949d58c710c6e510480e944d18c2583c1f6835f1fe61c9c7948eeaa89b3bcc9539441203a3d94a268173248551367b68f6f01263cc2b07cef31eda583c7d4501d9de63d94a508f312a5234baa20c637183e510462b8c4f203a05cc4d39269057641e280ecef32026307c31b8f6519ce16cc7b784990e523c2c7e485b12972407484254419de6404c60f86371eca339ca208c61289a3bcc80986371eca339c3d086a5258a3c2aa26d44d0b3e3c2c2d88ca1134e023c2d9901b29723f22650c4571d8551067798c9b1eca3e6451294b925961ca435281bca89b3ea47bd81731b8e5132686cf232a5255da687d0391dfe343c7918e012a5255dc6984d0fa0723bcc8098efb1eca502c1f681731dfe339c7c18c711aaa18dc68790391de63bec7b2940b2bb63bfa687cf31168a52847858dc70e4e49ac6258ff29b573bcc9618fc31a9e36ac6878be92756343477d8f6528da502c0b9944119c24e2c6e28ca09a1b3bcc5f493ab1a1e353c63e922322d2371496b8d0d2a524faa686cf2319c23bac7b281732a292fa681c8d0f1a9e31f47c18f8d1e4605cca6a9529272e510477f94989a1f40e46be8d4f18fa343c7798d4f18fa307c5f4916924463bec7b2940b02e64d346df8c429a1f3c6c77f922322d2503c9a651459de63d94a05817327ce51b46df8ce097d3307c5f4817322892fa67798f8d1f063d949f3940b1df6503aa4cd2d729313fee6a7916918fa4e62a8bcc9b1aea117c7869527242551067798f651a9e31f4abb8f2319c251046e29516aaef55dc9f5544199363e0c6708dc7259a3c64808910704761a347be53eb9eda05cca268d2e99c33e0c9d5803d29c54fc664d8d7508be3c34a7b9212a5af54346a78c7d011a04249524daba07236ac7c18f231a6235f496b8f1b1a9e31f477f922322d2503c700934ca5af36ac7c18d311e4638046a78c7d1f063e340b992d718263e0c7c6817322894b5e8b492231df63b549a6540faa1a353c63e8ac713964a92692cd4f18fa54340cb808d02124d346924dabaa1a353c63e93ab1b56505c7918d312022441c11d868d1efa3bec9119169281e32549998ac71c024f9aa07cf7d1df654346a78e7b18fa4b6c79689cb2a9a4f9a9d5d0391a9e39ec6be8c7d1e363bfc9d5940f25b536ae7798d4f18fa36ac91191691eca543496b8c95266602349f88eeb1eda426c79852d79a9e31f46d5922322d2543473d92db1e5a04244e58eeb298a4f9a6d5cefb1b563bdc64d8efb1aea117c78692d71e324044883823b0d1a3df277bcef3258636ac7b2940b1a9e51a490c93f122d136ae7798fc31eca502c6a78c95234e36aaa1cd2c32a1a50e46a74ca1a7be469c90e4c9b9de640e464d8ca11dee33847478f8325b64faca2094111ff63bcc961903919c23bdc7c1944128223d946508c9b25b63a3ca868d4f17d2343c6868e6319be)))) (q (q (ReplayFast.packedGroup 6 0x2a943088f8a99c33bacaaa837b0a9650448dd9572a9c7151c3b3902b25b2250496d504b9b564e1c9d5957f27ce393c82593ab1b564e1cabf863729c6393c670817318264942670cf6d1e62338480d808f2b62393caf455b1a8221eecad8931aa09731c4235931b209600f47988f6d02e63fe480e5381807a3cc47b681731ff24072825cc1324a205cc80d8f6d011e56c479854e39f1a34c40b994e2aaff4f9c7278d4f18fa1df4275941118e2304cabf904b18264e0477d8f65281605cc82253819b8a36e46e38da51b66369c6be8eef1a9e31f491192a722d23c64808910704761a347648ff50fce3a1431b8f65270216cc7e4903f27222a943088fc30aa23e2a825d04b1df6488ca9b8d0d25ae45a470986371eca49440b991c70b6635bc22c87e7198a561c74293910e4e51daabfcc1309d631c4731957f1eda05cc8224f8b9f1645cc1d15381982605cc9c095d520254e1e6d58d7d270e3ca48248f1b1b7e306ca7388a919b9539e6d593871e5235f48248f1b183636fc66e8dab270e3ca46be90491e36539c6df8e4f06f603a4a088c712bd251baa73cf83272e444c4548d30a0933ca48248f83272e3df41bd88a901d21a34698823b182a539a9c3cdab1aea117c7868efb1dfe36fc60d8f65281605cc59393871f06444c7be8d310d1a13ac11d8f090c6e547a9c3cf652816269c60d8dbf28da355482580e909d611ac2b68eeb1e624c6c9c39410aa3f4934058900e9b57353c6d5951f19424eac77b93fb2a3e32849d58c1b1b7e36ac6a78c7d19b233549728c952c12306c6df8cd719aa499c60d8dbf19ae33547b2940b02e63f147af80111e72417472f92509f8b50443a090ef0fde004474a8f39281a50bc7e2931b1cae283c5a492e12721499e77d8f292ac6004479c942f20ba3bac72f8f8d02e6499ab04d04b1df63ca49998cdd2c123d7c75087ef159a4a8ab04cdbf183631c48258efb1e523374a0896092026076c99b817321363d92972d3fb2a3e32849d58c1b1b7e36aca868d4f19ce4b946678c8725b64b0c77d946d20963d94785940b285e05cc5938f392076397c72852e5a7f6547c65093ab183636fc6d592e51a7e004479c8b911d32335c66a93531fa2417472b8767141e2d2472f93912766306c6df8cd919aa340c5038ebd1df63d94a05817324cd3af679492db1dd655e47c68f2327f239da9d9d411299e4c6c9708efb1e523bac7c68f2302e63fe469752e5a5ca31c460d8dbf2a1a353c79492c31df64ecc0b9863724a14b9666e904b1df6530c96d4ef7a81e3bec77b92e51eca502c0b98dbf1836412ca868cd719aa272c90c8fd91cbe417426f8e8b1d794b969728f192022441c11d868d1ff53bdea078efb2a1a353c8b48ac71dee3ad2a07cd4f18fa488ca079168a09731c47b286372096502a66eceeb1f1a05cc62152e199ce51b47b28f0b281615443128aad25c242744e18d6ca7f73284a8f8dab1a9e31f49fd951f19424eac60d8dbf1b56353c63e8cdd191245149118f29281e45a487492db1ffe05cc80d91d71eda3e340478eeb1e0231c49c4874103963a6c5cf8ef29fff32849d5803d2a3e32849d58c1b1b7e49429fdcf311a62355477d92231e52503c8b48eeb28de50bc26f8e8b2ac53c06a1789151ca63c0426f50e99a9e31f49d58c1b1b7e54345f292a517ee00f492891d7a036248c9265049a54e3c64808910704761a347be5145aa3e32849d58e43228a3bea66fd2191d693376a8f8ca12756504466e951f19424eac60d8dbf1b9636ac6a78c7d19ae33ac66a8ce719be2f1c8248efb2446503cab191690022475c79c8fc520ba1d9c8744cdd98e221b46df95e8a09350447b2904928153286a8f8e431aea117c7868d7d1a9e31f47c18f8d134e32846988c2322263c6c77f95771efa488ca0793970d1a45a411d910719ba353ca8f8f83194234c48898eff281e31f491191691c8655dc9cb8dab19ae335464493fb1cbe4fac82e8fff122a3e8a9fdcf831afa547c6508d3122263c6c7be868d0476441c7c689a71aea117c78693fb1942547c7c18d311846444c6be8f1b1efa1a3411d8d7508be3c34a7a8e8d1e114feeaa88b4f1efe3a3476188ef1e113376909907129ea3dfc62e8f08a2273e0c7918fad18463e344d381731b7e00f480792751f82313c623907899433e0c7918ca127d234bc7c18f8d02e63fe2650cf831e46547c7218ca0aa3f36ac6be951f2226547c66e8dab27b5337666e93e6a2273c6c9ed934c99bb3e0c79193e91de234ba9f4cfad11b621549f44ef19f063e340b98ff8a7b754945d6cc7b18ee082c69f90ef190e1d048875525834e024c6884be98fde510663d8c772a9a069c04992a32345547ea8f8dab1afa510478d8eff27564d34ab1820b1fd654945f4551f9e6234c47b68e751f064f9c6aa8efb18fa488c9d581731b56353cab1820b1fd6547ca928bad22d218dc9ed55259d22384c74b947325b634446438de31a2e49daab1cd3f21de321cab14fa389be394c96d8f019e023e8aa8fcdab19ae33ac66a8ce700223ce48eb951ea88351046d58cd719d633546738f652bb6502c77d8cdf190e4b6c3a090ef00223ce48eb951fa0ba547c7e24cdf9b56335c6758cd519ce337c69f4e8d9b56335c6758cd519ce32249388cdf9fa2004479c91d720ba156c874551f8efe43a2921cc111d35) (q (ReplayFast.packedGroup 6 0xf460e8c011eca52e47478c951a9e31f40b9816b2036502c047805f1df63b949998c27204214c483651139b064f1c7c193ab1b564f749cf8c1d209608e4889901b011e4f647988c51038642129ecd3c71b563d940b9940b1df648dc84d8eeaa2274f1c7c193ab0472371c6d593dd273e30749284d83a78e3e0c6d58d551df63c949f3923729aa3baa9e3cdab1d1e39c47c68f2302e64f1c6c18dab22264e5ca5092371df64d3482593c727b23bfa6c1d3dd275650fc9cf8efb183a3c949f392511b8e54a46974d0f9d1e3254a868c7b1a1e3a929eccf8d134e3c8c7008d3118a21afc9ec5113a78e3e344d38f23209636ac6be94d52a02444c69893a518a24d940e19084a78f353c63e8dab2b1e35f49e3910704761a347be8efb1e363c947e5803d047240729e3ce711b56404478c93c71efa444c9cb923729423bfc6ad8239007a4072889cf231b565354a808d5b1a623c948898efea78f3c8c6d58d7d1df63c6c91b803d272e54046984d0f811a291468754a19d1e3254a868c7b1d4a164c1468d0ea973412c6d58e8f192a543463d8ea5177e2fb4687cd33273955d67478c952a1a353c63e92232666440caba91689e4b3a3c64a950d1a9e31f49119333220612449cf557f9f9a48bc809504b9a9e31f46d58e8f192a54346be904b1b5655fc7c18f231e4a08e401e8d2f27d234c2792cdab2afe3e0c7c681732071412e78d8eff2756488c99992371f06440c9cb8f23273e1244a6a934caaff55fc7478c952a1a353c63e93dd18e24e7c825957f0c6e31c2825d04b18263254a868d4f18fa39c47c68f25287e20a40b98efb1a1e52e4934933327ce21cc5f6906d075e5284698504ba0963d94609940b02e64112825cefb2666412c24893e6a0974f749cf94111d1e3254a868d4f18fa488ca9b9333246e2fb43908eeb22d2412c72789672636380c41487b11eda462c7d28c9b278d412e7dd800b23ba3e24a088cd919aa3dac2838499223d55fe7478c952a1a353c63e8cd719aa55fc8258f831eca4f749cf8d8320963e0c9ee939f1eca304c747950d19d648dc2c98a451df64d349f5940b03763eec7098173171e0f7c6ff8d7723b2505c8e18d71128238ec3b3890916923ee46f98d4321ba183c693926e9b073bac5138d831cbe00f4a2b8a27192a54346a78c7d19ae336466a86970922487499989151df642bc6aa836f12363cc474c8acd1ed6141c8d25457a7ce515c01e8f831aaa2d1479854579df6488c999872122d22454a2b4d83992a54346a78c7d1b06405c0b9859f09323ea280bc1bb182635f47778d4f18fa470c80b81bb192a353c8d38d711fb23824aa5921d171e24549c350179df6488c9538f191fb240448b491071c263eec11d8b8f0d1a37fc6bb90169b074f9c24893331df6502c0b98d0ea8af515c7dd4d279a4e436aa0bc03d1ff24072825ce7120961a3411d910720223c64a0b93971e46360c7478c952a1a55dc7478c952a1a31ec7528847051a4e74a778d5aaaef34cc9cf85932a52356a6c1cd831a5d4e1e6ff8d771c7548de7478c952a1a353c63e92232666440c91b4e3b928238ea9f5ce8f192a54346a7921d22d648de423939e9b073e340b98ff8a82f39c4346823b220e404478c8f232a0234c488994d51ab5412e791957f1d1e3254a868d4f18fa4e947be8efb2666211c248904b1a9e31f47be8efb2446543464a93330e4245a44238bed1f1a05cc6098d7d1dde06ec7098fbb00162e3c7938dff1aee505c7c681731afa3bbc66b8cd5144e245480b8e5f215d505e9cb94171b063e344148f231826335c66a8e5f246e24243b3905d1a5e05b405a8d309b07470c76389411c763e341f68f231c92395c48487671b0640cc6978df31b8e374c86e8e65212d412e9f39397209608e4a858d2ea0973e340b990389c7738ec860523799ae33548578e4f0b5a48daabfcd4f18fa3a3cac78c951aea117c786950d2822484c7c1823b1e461a349d28f7d1df64ccc4238491272e53547e55017922a304c8e18ec71282405c71dcdf31c76350a6d5cd7508be35f46d58e4f2afe3e0c7c689a720964fac07484eb08d64e5c69895272a2e3fbc11d8f7f0d1a20447be8ec3007a3c6a9f5d57f1b563e0c9f58d3111524e5c791938718263804abb5387aafe3e0c9f58d311a9e31f4ac78f23270e35d422f8f0d1afa3bc4abf8dab11524e5c7c18f2327023e0c7c6817320894e0670095769de33c2411d868d1f963df478d8ef1073a34ba9f5d57f1f063e344d38dab1c9e30649f5938120963064abf8f831f1a05cc6ba845f1e1a35f46289215242608ec6dc5381969e3b926dcc68d1efa411478d504baafe3e0c7c689a71b56393c3be856d1a624fac5a78ec2aaff4e1c6d593ab2afe412c6d38db31b4a371c6dc8dc527023e3469894e90ada31c460f8173208953a66a793ab2096371463e8dab270e369c6d98da51b8e36e49c094172022441c11d868d1efa3bec91191691afa3bbc7638f8d2afe34c479193e71c9e552c5c78d7729d2538c69754e9a82231449d58c1f27d653a29c0d57f27ce4e049f3901d27ce38d4a8695db19c23d947278d7d1dde353c63e85b31e6e502c7e48f191df64044911910722d208ec3468ec7198a1eec2b6931b18e2307c4088ec3011e406c8224cc59c9e5044aa587e7171e3a146bb903f27221544a718c71198a) (ReplayFast.packedGroup 6 0x34bc9e387951cae41f488390111f5a3d94a0583ed19ae336466a8ae121de1fbc0088e951e7243e482e8afb06ae397c73994b3242d418e81e93c720fa37ac66b8cd91c92418c57094cf191243c43f78b910022082c74a8e9923aa43e487d814515f60d5c8b28e1f1a12357c66890f5056a557aa67d063290a40f49e395371df6353ca1e8f831efa1a3411d8f2329d6533ca0686f7199e29ac783905b043e4fe46975063a90a54dc77d8f7d0d1a08ec8838f65281622bc5dc8bb71aea117c7bf822b20c5521683e8c952a6e3bec6a7943d1f063df4346823b220e35d422f8f0d1e3e484caa89484a07b4f1c5ea8d4f20fa325481e921d1296385ca9b8efb1efa3d94a058b27175a3cfc748923d1f760abc6ad8d71182a36dc211924ca07b4f1ca9b8efb1a9e50f47c18f7d0d1a08ec7918d7508be3c3481e8d3127e2353ca9b8efb287a3e0c81e8d311efa1a3411d8f231aea117c7868c892a8e3c24a26952929aa34bc9cb849718895136a9b8efb1a9e50f47c18f7d0d1a08ec8838f231ab63494611939729ea542ca268d2ea7e353ac9f88f091a5e1e54a41503da07a54dc77d8d4f287a3e0c7918d252a024e5a81ecd4f2a6e3beca1e8f831c023c8a83ecd4f2a6e3beca1e8f831e462f6c5ea8e8f24323ad483e903d20c234c48268d4f2a6e3beca1e8f8320c234c47008f22a09b4b648b48d251af354049cb52d9990e4f1c70b894b1af24b62830cd7508be3c34a9b8efb1a9e50f47be868d04763a3c5ea8bdb24323ad4643907d207a551c7849061278e4134a7294f518464d3470880a721e22e441058e991d2255e47e38d2ca9cb35d422f95371df63df4346823b220e3dfc3d48bd51a9e2f6c90c8eb52a6e3bec7478c8720fa40f4aa38d7508be3df4346823b220e3dfc78694e51e1141366ba845f1e1a54dc77d8d4f287a3df4346823b1d1e2f545ed92191d6a321c83e903d2a8e3c2483091072aa23dfc40894e4a07b418474795371df6353ca1e8f830ada1df41bd87bb1a6251d49cb5061a0fa3a3c5ea8d4f17b6486475a8c872a6e3beca1e8f831efa1a3411d8d7508be3c3483095371df6353ca1e8f831efa1a3411d8d7508be3c349098e8f220e3c8c7d68f65281622bc2788bb9176e2ed481e8e4f115219cc9dc9396a07b54dc77d8d4f1efa1a3411d8d7508be3c34909907d1d1e2f545ed92191d6a321caa3903d1e11418669894eb2a2e3c249cb80e92a8d4ee67bf93b91f8241847395547aa8e4f1a68acd3f26833a0c82e54859efe34c440894e4a07b3a3c5ea8d4f17b6486475a8c872a6e3beca1e8f7d0d1a08ec8838f65281622bc5dc8bb71aea117ca7594cf1efe08ac831ca150d0e418a782d5371df6353ca1e8f7d0d1a08ec454837b29d54fe6a9b8efb1eca502c1f68e571a9e50f421a8ff31f063df4346823b220e40447918fad1aea117c066835f242e39cc7e0943327f24e5c14c8f5ca0fb54dc77d8d4f287a3e0c791907d1a5e3a3c7be868d0476441c6ba845f1e1a3c149cb94d52a021adc6ad8d3127e2308c81e95371df6353ca1e8f831efa1a3411d8f2320fa34bc78293972a0234c49f886b715be3a3c5ea8bdb24323ad464393c7220e3d94a0583ed1aea117c3ca94df24e211448b48b9100223d749448e9d209e37e4a42503d9e1253d4a264f05aa6e3bec6a7943d1f063c8c83e8d2f1cae2f545ed92191d6a3a3c7be868d04764f1c6ba845f1e1a3c147008d312a2e3114784856d20793c16a9b8efb1a9e50f47c18f2320fa34bc72b8bdb24323a3c7be868d04763eb47b2940b07da35d422f8f0d1ab634946e191691e0a518478484351fe6433c6e793409e0b4f1c7478d4f17b64864a9b8efb287a3e0c69291691296385c7918d2f1efa356c6e18e5d17aa3ad4643868d047635d422f8f0d1a62545c78285b12a593c16784856d276a397c7c18f231a623e341f68e4319b233549cb8f291df63df4346823b1e0a342c68b8d15089a243c8ee83649e0b34bc6ba845f00a239dc2a98dcf1d0a3c148674c45aa6e3bec7b2940b07da269c21a85b11fe6311476153419f824d02a30d3c71c2e13aca30507d97aa353c5ed92191d6a54dc77d943d20fa45a4826938b1a4a4e5aa3acd7508be54dc77d8f7d0d1a08ec8838f7f1e1a3c247b2940b134e51d2889d3c71c3254dc77d8d4f287a3e0c7be868d04761e544ef8555276a4e5c275856d2a2e34c2a72d5371df63d94a0588af17722edc477868720c541f672b8bd51a9e2f6c90c8eb51d1e54dc77d943d1f063df4346823b220e40447b2940b134e03ac9e38d7508be3c344a5876706d2378c0aa80551e124e5c7ae921720fa4f1c70c8e8f17aa353c5ed92191d6a321ca9b8efb1efa1a3411d8f65281613c45dc8bb51aea117c786821f24761fe474e9289002239647af8d3f2426393c5528a48a0fb34c42d895171662060ca3a907d1efe2a94aa8c7bb2aa150f65ed8bd5287a539466f53c7a78e3e0c7b2911320963beca148d8327563cc46d58ce7203a256c9f394a11e1550a69668f7d1e3250a2a5cd3e70d2e4872825cd8327563cc49e38f831b5648dc7928eeb168a4f9a9d5d3c71f064eac6d593dd273e30748258c51038600f4a5c89a71dca30046239268a9734f1c7c191131b563d942d9940b1f923bec91b8f251dd61e849f34c01a09636ac9e38f8327ba4e7c0e18c512756))) (q (q (ReplayFast.packedGroup 6 0x397c4ef8d2f1b7a374c26890aca9d7125ca93cb031fe5418e60c8f231f5a3e3407593c72a1a353c63e90632a4e51b477d922329d642d4697951d1e4642d469794eb20c6549c9e38fad19ae336472789e90d7e21b45d0931b18e24f9c05387951b8643bc93a954f0fdd5476a8e9333254a2fdca9b93e7283a45a4ac28c7115e2125c8475585a78e384464387952b0a102430795071fe954de7c68b2718bb370c92650b5a9d6418ca93946d1df63c8c7298c7110da418ca938f2328da3beca758e5318e2314460c8f8d134e2cc48424e53a78e38644ef8795180e1d9ca07952927cd53ae831952728da3bec9ee8f231f5a353c63e8e8f273e3c9464a81c327ce4ccca8e95291a5d54766288c191f1a269ca8e8fc11ce6115c843506398a23c8c7d68f8d134e418ca758e53216a31747aa8f272a6e30649e38f8d134e35d422f8cd719aa38644ef8555247642bc59b8e4f16c255d47728efb102250ec7be55379a5e53dca9b4c5da16a3c8c005943529ee542c6975435a8da3beca8450b59ca653ac8318c5118324f1c7c689a71e4603a4aa3879529be155469f8d2f0fde53dc74a946d28ba3bec772940f216a4f9a729d4eb20c64f1c7c689a71e46335c66a8e5f1ca63c8ca1a94f72a1634baa1ad4eb20c63c8c7d68f8d134e54da729c00b2a1634bca7b946d20e23bec98d8b612a12029c3ca8e5320b954267478f252aea3eec9f35537a7ba3e7c7f58c1920e24c6c5b09537250a070c9cf54eb9e46535479d8f231a9e31f4ac78f8d134e2c9c73194eb2a12314460c94f71b8631c4926886d15e250d2a84d50b1a5d50d60e58ee4a0c7314460c8f231f1a269c5e3950b29aa41c46979063286a53dca3693e726363beca84940f10da31746385435978e314479d8c191a9e31f4ac78f8d1cc650d479d92571bc21fe45e38c5118324f1c7918f8d2a1a31ec7528bb52a123c940e18efb273a51b469994f7158e34bc81e916aa86b50d4a8494eba7ce3f2ca75823aa86b35d422f8f0d038621b4a1a93a4976b4f1c79193e7269a53dc77d8d2f2aea40f64ef9419966e4c7a831cc5118324f1c7918d4f18fa563c7c68d7508be3c34727950927ce3f2c9a694f720c608ec77d8d2f1e12386407489df0aaa5064aba5257992a321c74754eb9aea117c78694eb1e112ee65df93c3263550f666b8cd92879418e7c68b3118a2269c5a78ee4a87b280487e553798a2335c66c9071210e4c6c730845721fa28047395527aa4e4e5a7e9d3c71e4a503c644949d12963f4a83ed07d1aea117ca9b8efb1a9e50f47c18f7d0d1a08ec88390631efe2ee492b94a1272e051481e8f2319ae336435c90f9176a35d422f8f0d2a6e3bec6a7943d1f063df4346823b05563ce4a7a8bd51a9e41f464a8d3317724e7ca8692570d2e4874a9b8efb287a52849cb8bb72a2d53d6784886b1d322ee492b94a1272e2f5483e8c951a664e7c6109517207a3c8c66c8cd529ea0ebca668f6b189e141c73b4bb5aa0234c25dbd3c7166e540a92bd5371df6353ca1e8f8317aa41f464a8d3317724e7c791934d24ae34c45db87bf29aa4e5a5dbcbd520fa32546998bb9273e353ca9b8efb287a3e0c9a692571a6230947b2940b10522edc5da906ca4af54dc77d8d4f287a3e0c7008f22a0c72f5483e8c951a662ee49cf95371df6353ca1e8f831e46543483180a9074e34c4a809396a0c7353ca9b8efb287a3e0c8318d3117aa41f464a8d3317724e7c7918f65281620a45db8bb520da3084700934ca0c754dc77d8bd520fa32546998bb9273e3d94a058829176e2ed4612906caa2f2f5483e8c951a662ee49cf95371df63df4346823b220e3d94a058829176a35d422f8f0d2426545c9e18f7eaa2f54dc77d8d4f287a3e0c7be868d047635d422f8f0d242640f45ea907d192a34cc5dc939f2a2e4e5c83181c324ae34c2831d07d2a6e3bec5ea8c951a662ee49cf8c171eca502c4148bb7176a41b2a8bd5371df6353ca1e8f831efa1a3411d8bb91e465284a8b934d1c0234c281ed5371df63d945dc8bd520fa32547278d33273e502c4148bb7176a305c8364bb9aa6e3bec6a7943d1f063df4346823b220e3c8c7d68f65281622bc2788bb9176e2ed46ba845f1e1a40f472790631e125214782939728ea1df433993b8a8eb353ca9b8efb287a40f46ba845f1e1a3e0c7be868d0476418c7848f05272e34c4a7587bb28e9418e81e95371df6353ca1e8f831efa1a3411d84eb01d215b46989517272d40f69e3907d192a54dc77d8d4f287a3e0c7be868d0476441c7918fad1eca502c4d38d7508be3c3481e90631e121e548898d2f29663dfc6af8e731f82373ca678e5720fa3254a9b8efb1a9e3df4346823b220e40447b2940b07da2f549e38d7508be245422885a1243a3d7490b8dc9209e425472f888f276a382c6b854cfa72e533ca1993b51e3e397c698881123a9357e6ba845f2a6e3bec6a7943d1f063df4346823b220e52cc7bf8f23207a3c348318f09222634bc9e387951cae41f464a90111eca502c1f68bd51abe54dc77d8d4f287a3e0c7b2940b07da269c9e394cf276a397c30b8ff31a62319c8ea4d5fa72e245422885a1243a3d7490b8dc91ba61d7c84a51d58e863b0aa67d07d192a353c5ea93c71c22385c692921ca96754dc77d8d4f287a3e0c791903d1aea117c7868f7d0d1a08ec8318f092226) (ReplayFast.packedGroup 6 0x51a664a8d4f293245a477d946924314e169e38e1124ae38746f58c7b24f649e49c28e911a5a3fd468982a72835336e67390631d5e3c2c92b8f831eca336c66a8ac31bce4e0c86593e70a663ca470290cd1df6395c6da8e2b281650a41f68dc3219d3abe64a8e8f24ae418c7c18f65278e336466a88c906f63abca1e879518e22cc493b8c951d1e0dec9e392571fde418c7c18c951d1e4f1ca1e879518e22cc4757837b1192495c7b28d4f19b233545c8820b1d3254cc9448e911e5e55e49c88df910da34b47e393e7281e53c477d4fefa1e2418c7c1943d0f2a31c45988eaf1eca353c6f39391298a4f9ca078efb281651a4075921922d22364a9580a7263549de93b91dd1e5e55e4628886d1a5a4e149f38c23281e3beca0589a7210954ae4778687212553c6a05946901d64864a789168a87b3abc64a8e8f06f623249e3925720c63e0c7b28cd919aa34fc3f78b910022082c74a8e9925123a747488f2f2af237e491d8c511a5a397c7e38d1f27ce50f4611940f26363bec4f4940b134e1ea47724eaf91924f1c64a8e8f24ae378c944894b1722523aa64c94b299139c668793eaab6b54346a795b527bd53260dd8c890e8253229c1d257278e2b0c6f390cb270a14cc9c18d2cab2b4f1c7088c951d1e3874aca5063a78e3c8c7c689a71bd635d422f8f0d19b230648318e711d5e387464a92571d1e54ac7578c951d1e495c83193c71a9e31f4ac78f8d164e336466a8fef1d5e325474792571c3a39c48318c19278e3e344d38deb1aea117c66c8cd52a6e55441bd88c91efe3cbc40882d1111a3b6474590cb21e237e430783b52472334472f8c1120f154de79195372a1634ba7f7d1071fde08ec1bd868d1e5e3df41688efb1db23a2ca628edd2aa63f2aa95d3972a7208ec88392132aa23dfc40887431fee421ca958e771822123474d83b5272554e664a8e8f1a9e31f4ac793c70d1a3df477d94991e5250747e55537aa1a353c7578be518fa418c6ba845f1e1a484c11d868d1efa3bec9528bf718323c8cac7953729aa3f2a757ce7120c63c8c6a78c7d2b1e35d422f8f0d1d5e54e47578e8f1ce2418c9e38f231f5a3e344d38d7508be491c79193a52a5a3c8c7d68f8d134e370c93a8fc1189e3fa2a96d50b1a5d4e967918e711d5e53547478d4f18fa563c9e38d7508be3c3466b8cd91f964d346ad823b1df64e9488395752a1634bca968e4f01520ebc7bf8f090d72051459b90f91e7a540a923d397246e52846878efb27d63df49a68e171f761a3400587e7047647747aa8f9f1d0a45648839247216a40fc6f28d2f2ab654b48b28e4f0e86500c7bf50b5a72e42d47279242a16b441c9e38d7508be3c3466b8cd919aa3dac92d8d0b1ce6115c76187430b623dfc78486b921f6275cad25539a42608ec3468f7d1df648dc792939729aa3f2a923d3c71aea117c7868e5f16624c7c9cdcb371e11474e9e38e111d1e06ec7fa8b8f23a6002c7aa8cd919aa5694513939b055e183c7b585a10062491ca9c4eaf9ce2418c9e38d4f1e4635d422f8f0d2a1a31ec63b8eaf1ce2418c7918d4f18fa563c6ba845f1e1a42d4909823b0d1a3df477d93f7272e3d1c73890631aea117c78690b5242608ec9fb93970d1a3fbc3a08c19278e353c63e958f1f1a269c5938d7d1dde385c4a593cb29aa3c8a9e5cfcb27964f1c4a58e171aea117c7f58f5521de5274727826b1cbe2f247bf53cb92c20b1c9a78ec707520abc4a093ca9e8f503ca6a8fca9d5f4b6c886915d1df63a745c88f7d0d1a08ec9098c891dba4f7cada9439272e53549a64d7fa78e03a48cc53f78d1a3df477d93c71a9e31f4ac78f8d134e52647948e1712963f2c74b800b1d223d545d6949d1c9e397c921cb4f1d8542d63a08e71278e322485a8741278e385c644894b21da004474e949d1cbe418c60c8f8d134e2d3c76190791c9e490a85ad0b51ce2418caa8874118324f1c7c689a71e4635d422f8cd919aa0dec74f8f591d3639dc5c88c111d323dac72c8603228e4fdc6e78f5d1afe34bc4088eaf20f22cc47a350b5a72e5114a4c8e111d2e3bec0058f7d1fd61a34878823b1c9e54aaa4ccd4f18fa5262a22cd4f18fa54346929169243a488c14694449ce3418c60c93c71f1a2c9c7388d7d1dde51b478c94111df64044883823b0d1a42d49f38f25281e32249d093c728da3bec85a93e71e4a503c4a59063282232247948f23192a562c64d8ebeab17378cac58f750c1e4dfa9d0d2db0e82557c157934f1d8d42d6a368efb20c6504485a946d1df6418ca088e711e324f747c688291e464f1ca868d4f18fa4e849e38e1118fa51b477d922320c650446a78c8925ba4f1c7088e711e324044883823b0d1a31f4a368efb2446418c7918fad1f1a0fb46be8eef1a9e50748b492d726be3254a08958b19124f1c66c8cd51fd647749428f2f26362e84664535f801654a4aa58fc71a5e3b1c7398af129d54b7696d874125ba3a5c0058feb1eaa43c47ac8edd0f7645a498d92d719914e867479435273e55d464a92dd0fce4ccc7428c2717d62fb47e690131b2e4e84891935f07c6313c9c8955b1ced42d663890b5278e3844a368efb03763fd40058feb198255d43ca958ca16b3a3cac292da998335f47778e711e324044883823b0d1a4f1c70881bb1fea002c7aa95a5055e3b1c7918f8d07da2cdc660931f2722)) (q (ReplayFast.packedGroup 6 0x70443582ab1f123a6479c950918063bec8e991a72971551e98d80a911de4e746388c890f2a551c69f8b911d322b7c7b5512b99ae336466a80a719124a143f78b911d2a3a6487c82291ed555ce72793c72842418ca9f8eeb1f064f7466b8c7b19b23a940e1886d13d24e74638931b014e32243ca92992a8e1fbc74a812521f15086831953f1dd63abc7c193dd278e335c63d8c7719b23a94a0894211c9e070c43689e9273a31c498d80a70f2a43bc3f78e9521f205148d15421969e418c7c18eaf1a1a54346a78c7d28423bec9998bed2ae535fe9e387951afd56567c193c71cbe2cc4aca931ea843418c7c1941118a230647b2940b134e421a686cd4f17a62f646868eb52432508477d5573a0c63e0ca088c5118323abc9ee8f6520fa4f1ca868d4f18fa31ec752957320c63e0ca088c5118324f1c7b28e351d1e44ac7728fdd18e253cc59b95751df6502c278956aa9e71e3472f8e3520c654fc7758f831eca4f1ca8694f31c721a5caba93e71df63844a148555180d55ce9ce95731dca269c3918ac9011e1a6ca05918b22e247f477d922326662fbc24a82911e6a47144a5879522d231c42f0908f0d0e404c49d842715ea47328e2d07d1832418c7c1941118a231ec9ee8ea5273a55cc772872323162b248b8950d1d5e31f46a78f65134e502c77d933317de0a4479a849525b6488c04791fd2a7e3bac6bf8c710bc2423c3439013084e2bd48e29205127645a26bfd42f1afe4176a0793e6aae74f1c831953f1dd63e0c66b8cd51cbe2cc4638879501d255cc82e8efb1d0555aeab5943ea25738d47478be720fa54344d3872315921a6c9058f37231645c48e0912b27862fbc79a8290aae7418c7c1941118a230649e3953f1dd63d94a0589a72ae63b947ee8e5f0f1a31c49da8e19285147168318f83254e3c64808910704761a34a868eaf18fa353c9998bef18f64f74752939d18325044a9f8eeb278e35f47778e391c2e50bc6388b311fba1c8c564869b232a45c48e291c91cca35acaaa939123564d3c1d28ec723e60ea4157894121a550be074942f1d073a0cab154f39d1e418ca9f8eeb1d5e3e0c7b293c71cbe1e34a798efb2aea385ca5a54f3a78e353c8d39429243a3864a79553fa78e418c7c1953f29424f9c68793eb1cba355c8318f832a7e3d9491b8efb2816269ca8693dd273e0e9c5a78ec2a9e74f1c4ef94f29aaf2cc46ab9595966e31c2a9fd3c71cba3abc8318f832a1a353c63e8c192a7e3abc8318f831eca4f1c6a7940b01d656548cc95951eca502c8318f83293e31c42d8959120c63e0ca4f8c710b625654ab38f652816269c4088ec2ab234c6c3dd8f8318e2559c9e3894b1912269c60c8cd919aa34fc5c88e99169e3b947ee9590a33356d48d39445243a4664a8680b3278e38446448f8316621d0474b800b1fd643c43dd952b26354666638856d233154fe77d92a725b64ccca4c8f2917de385c4a593e7299250446ab87411d2e314435f800b171e3a447aa8f9f23d247ac6bb8bad293a3f8c4eb953f1d5e4b6c7318ceb19ce39248348f4d208632cc3bf902aaa7f31c4235913912ba4c6c9c8902b071242146b6920b14ea270c196909ca99353249e3549fa0c65654ab393c71296385c6448f6528160fb47c1856d276a551c7ea89df1cae283ca1493911ba6433c6e193e70812527aab3d3c71296385c7c18e5f1662559c63855959eca502c4d38c19278e3abc8318f832a1a353ca088c510d7e56548318f8328221afc6288f652816269c60c93c71cba54fc4a58d571a2954fe9e38e111eca502c75790631f06353cada91a728423a5c90e800b1eaa3e7ca9f8e5f1662302491d553f9f06504435f8c51134e03ac60c907d1dca54fc408945d18e211ac98d5595a7ce0a340cb921d210a41c470b894b1cbe2cc498d8c7108d64ed268acb4f1dc9355e9e38e111d5e418c7c18e6318f631dc72f8b31263e31c47aa8c0700160d943b38fbb28e6355c5064eafa0c63e0c7b28eaf282230646288d152b2a1afc9698efb2816269c8425595a0c63e0c7579411192a3a3c7b28d4f1cf6543463e8eeb2b2a393cab9826b01d2269c391931b18e2502c8c688111df63cb45fa8bf90d0e4222acad0631dd634547c18eaf2822314460c93c7192a3a3c92b95950f2a31c443694c5134e3b94408945d29564c6aa62d0631f06325474793c71dd656544a58f6528163beca0794c527cd4b4e64a8e8f278e5264794941d27cd565668a90631f063abca088c5118324f1c64a8e8f24ae3d947318ceb19ce34fc5d687ef1722004479f8e9123ea465c74a8d772b2a51749f392d31a2a3254747925720c63e0c7b294df2a8e503c72b84510aaa3becac29390a5a731c44368ee5134e502c77d940f263e3f7c9698f4cab0b50a4a058dc31ba60fb48674d15a78e3254747925720c63e0c66b8cd51cbe2cc463887951a2a418c7c18eaf192a3a3c5988c712b0a4f9c9e387951cbe50447b28d251e5251a477d8e1728164ed44d3846b20e24c6a68aceeb01d23452757d3c7192a3a3c92b90631f06335c66a8ce71d5e3c2c66d8c951d1e495c66b8cd91c9e1afc3a1953d2635336e66d8e5f166231c42b68795268249c266dd0631f06336c9c88ce71d5e3c2c7b29385134e34b29c2c5b328163beca4c8f291bc64f9c9c28e59091a39bc6278dd522f62b24696cb4f1d85) (ReplayFast.packedGroup 6 0x31c430b9418aaff54345f688292afe5042a05cf652986339c7c6940b1e163bec91b4d4192b62b34a0894c31a823e0c9ee939f177e3a3ca3293c7296e35047c18c7129863a3c64a8d0d1eca2f9ca08907d2a1a20a43d8881916b216cc79b8f6f1f5246d48b98fc917c634445f58bef27ce3c740dd9391138e38bc7655465977251940a286f7201629447cf911c9a8354047914c7b8d8648e2688cdc31e65530e9e394c31296344463d8d412986495c70e93c7129637ac3fc8e9d1e7e00445d690ed076a16648af4d41a4ae38749e394c31296418c6f58d41263e3b743618b9122be066c9404c7b98f63bec95394c3278e35f477792db0e8231dc7948c15272e3bac78c8f8d1e4640445938fad220e08ec34693e9269e34bc7638dc307520abc4a08f331fc639cc1f58d2121b534464548bad159a29446884c7798f63bec96d8c772a1a31ec77d8c7d1a9e4ccc5f792db298651846a78c7d2b1e50446ba845f1e1a51049f38fcb1f0608ec7c68f231e122ab41f68fad27d234bc2578727286610d47f9909d1f8257fa63bd39728824f9a63dcf6518f631dc757940b164e5074a9293c72986252ca868d4f182a4b0c9a787411ae20ea41578fe32abe0fac79f8cc31df22eb442686a0aa4b51b49a69525221d50769e394c31bd6387492b941d269a30549a78d71055e3f7c7f1955f1d3a0ed42cc9114a987530c82e8eaf27b651b4ada954d2699417677d94991dd641747008f22a8db4d34a20d44107be551a9edd50d1a9e50fe189828d032e487690e9168a98731ec63b8b451eca530ca808acd14a23c8c6888f83221e4f9ca07943f1df533568b48bd317b2487690e9539992a48629bace0b26e9504683195731aea117c786941124263e0c11d8d310d1a3df477d953920c650447c18d7508be3c34909823b0d1a3df477d8d4f18fa563cab98d3119aa418ca088f831aea117c786921304761a347be8efb1e46353c63e958f1f1a0fb4ab98d31278e35f477793db09d622a490a93971e5252647e5894b2a8e4aa40058ec71eaa51b498f53dba0c631f4a088d7508be3c34909823b0d1a3df477d8d4f2b1e4f6ca4c940f272e3f2c831957328223e0c5a28d3099ab48dc7929397168a3f2aa9cd2db2a72530c9cb546d9cbe087c9558d2ea7b7418ca088f831aea117c786921304761a347be8efb1a9e31f4ac795731a623c8c9e3894b27b654047e58f29272d418e831946d19aa340c7e98e1d1e763a6a7e9cfd319aa418c9ef8c95288a4f7c64a8cd528da418c64493c71c6a37ac63d8e1712963d7c7ea8b9104163a648ac82af0e824ff49e2928b1a2e496c6f28d7b08ea3ddaa22d44527fa4176757939720b94f7e66a946d20c632249e38c7b18ee4f7c70b894b1ebe3f543f78011232e468c6bb82af1bc64b649589032a7bf3f4c66a950d1a9e4f7c6bc940f1df6530c7578d25062648648b44d799fa633549a693e71df63e0ca4c8d791e454f7e6a78fd325b64f7c77d943926993f4e66a9063278e3f4caa68cd49fa73f4c4a5948f28da418c64494c917d23352a64c74121e1523e96d95b51df62d147574fd399aa51b49ed90629f57135c7d54cd5aae63cc473a8d311f063c6480891070476353c63e958f1aaa3beca36906319124f1c6758cd919aa339c7e995731a623cc4673948f1aaa3becab98d311f06418ca4c92d329924b6aa47d4d51e153f4e7e5940f1e52385c4a58f0b1fa6523c7ea8bad285e2e4430791f51d3e5082a36d0632ae64f1c1bd877d1a6235547c18eeb1df63ca4a4c93e72992507496d4eaf99ce3aba752d50d18f651b475250639d1e418c77d8e7122d63c8c7c18d551eca50fea82943ea2d754046aa546da8da1244563916b273951b67478c952a1a353c699921d0d2e4e7a738d0631df6339c73890631df63554a368f83272e3c8c7be94a11c02356aa36d0631df63554747950d27ba51b49cf8eeb0b264d347dd944107bd39c67388eaf9e164e5ca364d55aae634c47988f831aa9418eab98ce7246e3c948318f252ae63abcaba8e8f1f764a8c1ef4eafa7ce3e0c79195011a61418e78593971e4634c470093e6a8433d341909164a0bb3bec82e52a38b3e12649515573aae63ceca105573aae650848318f831d5e54fc77593dd1eca54346a78cd719b24c6cab993c720c654fc7758eaf1f064f747b2950d1a9e20446538e8f273e35fc77d940b234e20a44d38e0318e2301ca1090632a7e3bac7c1957327ba2044653939f1eca35fc77d940b1052269c7018c71144e3a3caa3800b23ba3c9c60191d2980f4f9c34b921d1c2e245459b8ec31cbe301a98dd31b12ce44ac747939f1afe051435c8efb21f2502c8d381c11052269c76c8f892a8e4f9c34b921d2b2a54ba701c81118322cc47018c0d1dc935fe8318f831d1e54fc77595091e4a0f7c9f384990b3e4a8a653cc192ae65084831953f1dd63abc7c1950d1a9e31f466c8cd506f63a6c6088d09194e3bec95392db26661d046bf8f5917de31c43f78b9116624a8c74c8ee518c23dac3918ac90c063e647439390aa8f4f1c70881bb1fe9329e7b2940b134e421a74dcc8918f631dc66c8cd5140e3a6c1688741194d55ce9e3942120c654fc7758f8327ba31ec66c8cd51d4a393cab995472ae6393ca1090632a7e3bac7578f8327ba54346a78cd719b244ac747939f028a1ae41d790f918e2))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc6cf8d9d1dd642b421a8c3d0f1a3c2479892db24ae339c98e845f1e1a484c386816d1cae341c8838f6d1e261a347be8efb241e3b4c172905b0c9a28249148f391c624dfc7db4ed399ce3db4907931d08be3c34789868d1efa3bec9f28e571eca4f4c79b8fa91ede317c71691511da62fec3ca8b3717c640049918bbd092244cc048831f24bd495e64c8c9723594b6e6738c9f193a46b29bfcf5d166e0c7c9914eeb99ce16cc7b68f651f924c7422f8f0d1e261a347be920f238e370c7fc9015278e15bc9ba91c9269e3b1a637c85518dd4f767318f650126583aa4cc8f523f644fa98ecf6d1e6e4d6a9e3cf1b244239ec9e38d292aad3356911916922ce3354af7931c9aa335448b48d289aab2f4c5ec8d4c9f6b3ed46a54eb39cea30c475954c399ce3c4a89bd00127ca4c8473ccc79273a39e2753cf311a6239d47a1558f993a325c77ecefd27c956b66738f612b1e56b283bd0771a9555866308fa91ec949ae8e3894b24d54f1e78d93c72442327c64e8e7b2bc94f0667387f907d6457c7d88c8320c6456a6a6d2a51a523534796914b993e3274af24f8d9a96483c983950b1a5d354e95295ef1a52354a9becd4b19d234c49be51c79a9605cc2d98f6d1eca471c80d89231a223f240918c1518c23ea479192531f1a352c60a91c70246406c491925302e63db47b28c611f5216cc6888fc91e460c4c14a92109f1b3e3414682952421471e0b98f6d1eca3dbc8e3914b02e63cdc5128f992782319460a901b124605ac6e595611a96406c49181731eda471c7b28f6f1e4627947538321242155867c68bef17e2494cab08da32b25452e46d8f30a78330540b98f6d1e6e28947cc901b1246481c9e08f8d13ca2fcc8a58173238e3d9446d8f6ea2973cc46279148a78330540b98f37144a3e6480d92072782352c0b98f6d1e460a348a59210a7834f046d38da52292303489b4c0b9a963db479185bd18623bb28a5c1731eca3dbc19091c697e7369c92651c7982a05cc79b8a251f323d9480d89230b66471c0b58dcb1f924d3c6e18dcf17e62f349268bf71f1a2fac5f7917f1816452a7c6cce702e63db479b935b08be3c34789868d1efa3bec9e98a2518422f8a992d5ef1a524a6a610cf6d241e2f6461053d399ce3db479b935b08be3c3490792d5200957be64f8c9d2bdd30869528ba4a0ef3c8c9be527f9a163dbc7b253d7811a4f5a62ccc5928663db49ad53c998b2316c9e45355985630a484e52cd9a5e4b349ad4ce59a9633947768eb31cea3c8a66fcbd717ba337aacecbbb2b39400e7218e63200551561539454a3f725ac4c891fa9b232ef46c85615982a5852880cfa722012f865f092c926a9366e6cd927e979b2f3483b50a9992242a25e7cc85179d392e6428e4a9a6334c434f4f239e461a7a8ddcc5110da2a9424a8b311832111c8dd8b4f1dc9538657394e0a8973df4a2554d1982a53429c7cc21271d4f3618993cc9cfb37b473e5271991249c2aaec7432ab950c660c9430a55710d4955531798324c5a6c8cd9127a54a763c68e22abfb3094afe504598264112a91cbbf2a45517e60c945ea9b33834a6c4d858b9a36129f7c49127dd333662791469c1f383c666534f982a4d3aadbcbbb2b6d54c65e2953099ab335494e529ba5364c9266accd5174948ce80292329a5340146945539a20654e46994f719ee23e340b98ff8a60b3dc49828ee0a7cb4f9473d5063991e32446a14d499e86352434f53c797a23df478d8e6a9fd3313c7f454279cc6509a6a5cd4b19cf339c9e38deb20c6530c6aa8efb29324f74775937f0e82183c1da92db1fc6387492b8de30ff243ac944537fa78e52649ee894b2986355477d90631bd6339c9bf950d2ae6530c6988f83273e551c9f38c151e6239d478c93c72022441c11d868d1eda2c9c6be8eef055e4d3c763550daa1a530c6aa8efb18fa353c64a933317de2fb45f5906319ae55cc7988e751a623e0c78c949927ba4f1c4a5942f223231c470b8f6d05f213c4a088ceb1fc6557c1f58f5519863be48d0896123564e449fa8f1d1cee34bc6858369248232c4815537fa5b6387492b8de321da557c9bf8b910d8643aa775d3c729324f744a58cd71c2e55cca618f311cea34c47c18f192022441c11d868d1eda0fb46aa8efb20c635f47778eeb1e524b4c9f392db2552551c763800b171e3a447aa91e91aee2eb4a4e90691cbe394c89c895d1a5e4e448158dbd1ba627641c49097111e35b2875c30f21d6457a658ccb10d414e7ea618d551df655cc798949927ba4f1c4a5942f1c2e33ac673800b1eaa47aca4e950b1e994f7666b94c32ae63cc47b688291a623e0c9ee941117724e7a66bd573298634c47c193dd1aaa3bec7988f6d1a9e31f466b8cd919ce3a3c9e394991c2e530c6aa8efb2ae634c47988f8319d6339cab1826b08d63bac79492d327ce4b6caa3800b1eaa47aca4e95291e99558e05393c72932252ca618d551df6335c66c8bad2ac63cfc3f78fe31d2a4ab2747ce8f2a1248dc9cf8c950d72002c78593331f3e051487c8e4f16c255fc6385499a986355477d95731a623e0c7988ce72932503c78594d527cd530ea618e8f1a8255d4752946d1df53506a618e8f1a82502c77d8eaf294251b2a05cd412816530c7478c95278e353c63e9223246e3c949999103272e3bac9f3939f286a2e840058f552afe) (q (ReplayFast.packedGroup 6 0x463e2b68795191241643078ecea35b339c7b6920f25b64c7422f8f0d1e261a347be8efb200244dcac78c99235951c67b6802520ed4bde6738d4b182a4c7422f8f0d1eda483c789868d1efa3bec7918f6525ee51c4841918f1a9a142ca8883771ffa4eec4b583af2422426c79855118a164f3a8c7cce71a963db4907931d08be3c34789868d1efa3bec6aa92f728e2420c60a8f231eca2ef4248918f2a22511c5ac907f2bfa25ac798909b242154466738f6d263a117c7868f130d1a4bdca3890830922483c7be8efb1aaa30548c78bbd2446440c9e991010c7a4edc86c544789222ef4a2393b796b21ec460a8dcb1e6e495492993b72a21463e67383771ffa15945de8f6d241e4c7422f8f0d1e261a347be8efb2446440c9e9944721b218f4880508399ce3db4907931d08be3c34789868d1efa3bec9119103200244dcac793cd993e4e745d154719a964bdc98e845f1e1a44cc9098f6d1e463d942d994711e622cc49e6921106f6420c7b694711e622cc460a83772416463c6278b4f20f1463e6738d4b1eda483c98e845f1e1a3c4c3468f7d1df6463c6a689e525ee555c899910728e23cc47b28b3106ee482c79c88ef1efe029c49192012392059479193cd2422484c79b85b31cde3e6422b940119ce2cc47b69133220e483c98e845f1e1a3c4c3468f7d1df6488c94e835f1cae125c28c91511aa23d7472d926b06f643caa00c2951f91420e84194011fae30546278bed1592578a841ce6f24fe420c7994fd799ce4d3c98e845f1e1a44cc9098c89182a3db4789868d1efa3bec9078d4d2aae2f9c4f28fd71dde4c8c9268ec724d636cc6df94fd278d2fb660a8dcb17de2fb48bd8dad2b262fca8c7cd4b1eda51c47988f6516620ddc9058f3911de248c9008165231e472479193cd24223cdc2d98bd12ade39bc7cc812308ae0a547e4929d06be007c8a88e5b18560632841cf650b66370c14a8fc8aadf0ddc9058c15189e2d3c83c540199ce3db47b28c151b964c7422f8f0d1e261a347be8efb241e16cc92a93cf24a6369c6d18d4d0262072c091927f1cde313c83c8ac922f62fc481053cd99ce2cc47b68c15263a117c7868f130d1a3df477d920f1e6e16c479c872315921a6c90591c9065a4f34a258d4d051a0344a0053cd99ce47247b68c15263a117c7868f130d1a3df477d920f1e6e4f346a68d5d051a369c6d29253205a048c606956ea8970c4c9e7547199ce4c7422f8f0d2266484c64492f71c923c4c3468f6d1eca483c2d98d030efa51c41b0864d1db23a2c96d91551d324564695944b210653e4a528e4b140e19242bf925aa9f3426c7b250839a963db47918f6524fe420c673931d08be3c34909877d1a0632248838f6d1e261a347be8efb241e53e479991c9014a52947bf94671c962314aa08648a107426c90854a58efa3224942547199ce352c98e845f1e1a44cc909877d1a064bdc60a8f6d1e261a347be8efb1e46483ca389211294a339c7b6877d1912483c98e845f1e1a3c4c3468f7d1df64f949b78741172243c2a52d14b29f252946738f6d241e4c7422f8f0d1e261a347be8efb29f2305493f812324a6248c8e49201014a49fc98e845f1e1a484c6818e491eca16cc841872710aa3f22841d107263a117c84193311efe519caac54a59eca16cc7d482e520b6302c7e48dc324aa52949008922a94b3d942d98fa91cde0b9482d8e5f18163f2439394a4a1073d942d98e5f18163f247dfc35f1fe544ce6738f6d241e2eac75d8ead2bc951c684d8f64a5ef339c6a58c151eda483c98e845f1e1a3c4c3468f7d1df6488c8818f231eca16cc64c8c9717ca34a45d191db22b6353497b8e7b00221fe44f2922128e23cc4a2590371cbe302c7e4924d02ca248c8e49201014a44cc6738d4b0b663db49078c99192e456c3fc8f651a5239ec910931d08be3c34789868d28e23cc4a258c151efa3bec5f28d4d13ca49341bb8ffd1e463efc4b5909b242144ce9ce9133263a117c78692131eda3cc43be8c8b1c92420c9429466a107352c7b68f311e463d9484d9210a26744cc79b83130e4e420c85290cf18c63e42899d09b242151c66738f6d241e4c7422f8f0d1e261a347be8efb17ca353464c8ba3192e488c881947119ce2cc47b6931d08be3c3490792f72426322c8838c99192e476c008913306ee497c6738d4b1c9e4c7422f8f0d1eda483c97b9213220e3c4c3468f7d1df62f946a68c991746325c91191031e464f4c0b28377231646347fe8fa51f7e4e741bd87bb1da6484292fd20b1e7223bc9428f7ea267339c98e845f1e1a3db490792f72426322c789868d1efa3bec5f28d4d13ca326464b915b0ff2476c0088c15244649348148dbf1aa23b749e35471a73a142ca3883af1f7d3ce65a78ec29da755747bf4fbf99ce3db4907931d08be3c34789868d1efa3bec5f28d4d027a142c837503799ce352c98e845f1e1a3db490792f72426322c6948e7b2442326464b915b0ff23c4c3468f7d1df62f946a691db1746387460a922322063c8c7b285b3289640dc727892b0efa48449ce88cd1d523efc9dd50379a0628247b6905b0f8a41dc6f69114a2eb352c6738f6d241e4c7422f8f0d1e261a347be85b31eca3f248e38ff9278e370c7588f611df635547918c311dda3b649ba8ec7006a108c268934f02ca159449191c9236a46148ba92011a76) (ReplayFast.packedGroup 6 0x41ac8ca8d3b02021c645d89258a3bb392c7b551e7a3ce477412387ff0dea392a68ccce71c262e3c6bb92ed191a323c8608c910fce45640058f5519a649e498e845f1e1a44cc9098f6d1e261a347be920f1a32352c899931d08be3c349768c8d171e35dc7098c8f206643044848c910016477c7b6927924263c8c71e900d251a1f9c8ac800b1fd6384c6698ded225239f48b083b51c5a43c41ae925aa51b3bb47b68c3320ed34669e38deb22c2346423a925b06d24a348948cf318f54bb6673800b1eda483c669931d08be3c3489992131bb2320c89490769f77339c9b787e71f7549e66738ed5263a117c786913324263db47b2920f1932325c69493591916476c5d3800b24f2339c9768f6d241e4c7422f8f0d1e261a347be8fc7278e3254a008eef1daa34a45d391332426441c77d922327a6478c8b452ed9a96339c7b6920f263a117c7868f130d1a3df47e393c71daa34a45d38c9528023bbc64c8c9723b600449ac800b12c21b4477d8be51a9a44cc9098c8b220e3554911910327a63cdc78492ed19ce3db49078c99192e39b43ac93590016476c6458f6524f2376a976d2ed25c645a494c90ed227a552c8598f7f1c6644047638a25146e2df40f59190a5db32547098de32a964bb293ccde328e649e42468fa89f8f339c98e845f1e1a3db49078ed51a522e9c64c8c9726b2002c88491332426322c70e8f651bd638447fa8fc70b6a3ea46848cd09dab339c7b6931d08be3c34789868d1efa483c76a93c71d161fe497b8c99192e456a97bcce71a964c7422f8f0d2266484c7b6920f1e261a347be8ed5278e3a2c7aa866d0ff24dbc97b8f09182a441c77d8d551e463ebc3ca8b3721064c8ca239075236a4edc6e0948d1efe159449191f92572395cae38ce71a96395ca468165182a3db4907931d08be3c34789868d1efa3bec91191031e464f4c4f294bb027a4eec88081eb26f6464c6c68e5b0a7e3d7490886032179571e6a68d89177a571c83f9179195a39640609211087e42f295ccce7288e3db4907931d08be3c34789868d1efa3bec6aa922322064f4c95c90091b16362488081eb1a993ebe673931d08be3c3489992131eda483c789868d1efa3b549e38e8b1db2137c7aa89610ff24dbc97b8f09182a441c77d8f650b663ebc673931d08be3c3489992131eda483c789868d1efa3b549e38e8b1d3a004497b92711e113ebe84194471f5e339ca23931d08be3c3489992131eda483c789868d1efa3b549e38e8b1db2137c97b8f0928e2441c7b285b3291a0ddc491920b1ffa47e4a4590b719ce3db498e845f1e1a44cc9078f130d1a3df476a93c71d163b64a23948d220e4bdc784892323f23edca38931d08be3c349098f6d0606463c83b4fb79eba0c7c6c692b8a16f3f2485b8f6d1b1a4ae472b8fb720ed42de7ae83030caa42da7d7d3231c2e3ebc7ae907529c2395c3b38fc91b86374c92a892324024052a70cf6d1f6e41da9dbcd4b1eda3c8c7b293b715ce02a4908909b1e614ede48091b5288e41ba8dacce7288e4c7422f8f0d1eda483c789868d1efa3bec40c91b5279e35345de93b6a0eb352ca23931d08be3c3489992131eda4bdc78491071e464f4c79b8e4f02da16b45138f311efe484448090750d361dbca458fa529c21ec283acce7288e30547b6931d08be3c34789868d1efa3bec90791c1239241d49e78bbd1a99463e6838e312449372e6738f6d241e4c7422f8f0d1e261a347be8efb24464c8c8b4914a9dab471c76a4e8b99ce44cc98e845f1e1a4bdc78492131eda483c789868d1efa3bec911910328e24dd47458c99192e2f9464a8d291b962e8c8ad91091a9a50040b2892317223bbc8c291f9231e3b1c9ce9447206e2cdc80f91689b97339c7b6920f1a5239ec9108eef263a117c7868f130d1a3df477d8be51a9a279464c8c9722b61fe460a934f249a3b1c6df9375278d3a2e673931d08be3c34899921325ee3c24a3893751eda3c4c3468f7d1df6483c7458c9f193a2f9c8a5936f2212353473d8b912442463c77790831d8e36dc211934f06ee15946738d4b1ffa2ef4a239133263a117c78692f71e1230546e592131eda483c789868d1efa3bec6aa922322063c8c7b293d30b66436447a863d2202365c6c78d872042492c61d8c651dda46b47374e8b99ce50047778e8b22664c7422f8f0d25ee3c24a389213220e3db4789868d1efa3bec7b2920f0b6641dc683870d244a36d46fd8e291c623bac91d937f1f9140dea388f6d247637ec82f9076a35b38b482f4e8ba63a117c786913324264bdc78494711d16463c8d6944719ce4c7422f8f0d2266484c97b8f091eda41dc38694711d16463c8d6920f25b64dd460a91071e261a3481b8bbd17a239acadf8eef1d8e45d46db96011c3238a494783772476417c7fe8b3701b2491486c916712023624ae390a31efe2e74656503799ce4c7422f8f0d2266484c97b8f0928e23a2c8c791ad1eda483c96d93751e261a347be8efb1aaa488c6a6903719ce30544f28f6d24a60ddc7fe816523062d3c907931d08be3c34789868d1efa3bec911910327a604f4ae494bd22023014213821ca06f3cc481b929b1dde5444763917502ca248c70c918523f248ec80f8b371aa1495e6739256a8033db49079221253639ec694544799ce3db498e845f1e1a3c4c3468f7d1df6483c28584911a99))) (q (q (ReplayFast.packedGroup 6 0x453c6e9848717f62fe487b90dea0673b54628927f08ae16cc7b293251f9241e4391931d08be3c34789868d1efa3bec9e98f3720663b5435f927f0b663d949928fc918a2115c83c808f240236b4905832d15921c8c801901b263a117c7868f130d1a3df46138bc5160e57bc7778f1b1d624b047b08e11220e420c8bc835f253a0d44393906b1e123904a38917f0fce3fd2af7cbd11eda483c9108e6b1cf657ba819cc2117c62b7438c835f20d5420e8178beb18d242026d6cdad06be42b2992cf6d24fe3b546289003263a117c786920f25da4b045d38eef2649472e9e98f370212472a908d2c11ae5472e0468be2abfb470476a8bc327a63cdc9de95fd17c62fac8e550038246400aaa1cce72a8546e667391b8a5ab339c96a4ba799ce2e9a960cce725813ab66738eacab7b339cade536f99ce4dba9accce726b1476e67391da9e23339c7884d4ba422352a983d3071a953c4e6738f12a237339c88d516399ce458a677cce719dd442667391089ddb3bb46a54dd999ce37627b4cce71ed1456e673915aa673339c99c4f6199ce3d82771cce71dc543166f2937300ee27c4862501ba03649fa928ceef2296500280dc4571daa314483c808f20364942a8ad5151ec944ce7b6897520ed42564ec90949f33248c90081651e6e370c7f990cf1b9e0d7c7cc53bf956a48a2b05cd090e1a582a5e6c16d1a060b9482d517f9a963db493f931d08be3c8c8bf8db51ba637447ae8eed156a3414914517fa2fe42b45818bcc98df31bc7b252798f1a3f2276acce7263a117c7868f6d241e3b5493c93bf19ce352c8998f6d1e46420c90885b31eca40cc73791a324f2384c6e5920f263a117c7868f130d1a3df46e28d4b22663db4791908324223d9481985b31cde468c93c8e131b9635dc96f8fc91b920244867920125c64f747984dc5a78e37149f2901b240e4b8c5148f3118163f246e78fbea77f4b045d38eef247f452c94d51339a963db47919083242216cc7b290331cde4c7422f9133220e4f747988c4f25be48fc3918ac9277e339c6a585b31eda3d948198e6f1e46420c908931d08be3c348999213241e3c4c3468f7d27ba3cc49e9918b1f4a463462792791c26372c76a91071df63cdc8bd8e5901a235349998be72aba46e47bf8c890f7642ec7768f6d186641da9dfd3bf22f548fe2d98f6d1eca40cc73793dd1e62313c60c91a3169e41e296fcf650b66373c9768fc8a177341c03b8e3125be42ea971cc4f1832023c5a790789f7f024486750839eca40cc24c8fa8a067339c6a591a324f2384c6e5931d08be3c348998f6d241e3c4c3468f7d1e4649fc81993c7182637149f2901b240e023c514908319ce352c7b6920f263a117c7868f130d1a3df493c8e131b96468c81993c727ca481c514927f1e463d942d98e151f92167c90880911f7d420e84192e30b3e4842841cce71a963db4907931d08be3c34789868d1efa49e47098dcb234640cc9e38dc5182649fc79190831dda4f747988457247d4b8e7b68f650b664b8c7608fc918163cc422b8c4d20f14b8e6a58f6d1e463d942d98eed0cba4b8c98e845f1e1a3db460587cb29463cc2971ce231f913b060488dd1219d388e0488e22a7cb37146099250a47f352c6268f6d1e463d942d9859f0d4a41e49088fc9011e3744048923ea107339c98e845f1e1a44cc9098e131eda483c789868d1efa40cc9e390831912342493c8cd31df637b471693e519a632747608e96a7cb4f948ef92e328922e8c641922b054e3c3aa51cf090b623b0a971cded19a63c349098c8d1922445c89485b51fe9477e6f691dea107339c93c8dcb1daa4c7422f8f0d2266484c7b6920f1e261a347be8efb1aaa488c88193d31e6e420c9718be71a9a528cad79100a067339c98e845f1e1a44cc9098d0924f2384c6e58cd31daa3db4789868d1efa3bec9078f371bd6384481990771c5a331c7b6913324f2384c6e591a320ee38446f5931d08be3c349098d0924fe441c7b285b3077e35dca388f311f923c241af84971fe628a49058f391c9e0ebc47790831efe32240538e9321e1331e91c937524761b0c9158c7f1912331c6738c9d26de442457e905f1bb948ae8949115245642a403b8de9222d40ce6738e111bd64c7422f8f0d2266484c68492791c26372c6698ed51eda3c4c3468f7d1df6483c79b87f91eaa4dbc9f291b91912457c641910b191a32446899116a3473db47b285b327ba3cc43c692ed1f91331e9f291b8a5db3d9439486a51f5135de7b68b6d20ed477e3f38ec128e732346489160a30b46146de8f37006a13448568d9f1b9e3d8c7cc4e1399ce352c7b6920f1f7650047778e131c7249e498e845f1e1a44cc9098f130d1a3df47918f650b6651cc6738f6d241e3eeca008eef1c26334c93c9133263a117c786800b0fce2e3c1ef8f5523be35dc9768c7f198e550c8d18c8d191e32448b090332182395c4848f09201a41dc6738db5263a117c7868f130d1a3db47b285b31c5238b46798fc91cde4dd421a8ec709a236f484b8a2924163fa49ee8f30a5db002c3f38e1319a64c7422f8f0d2266484c9768c8d192234648c48ded1a0e458467b91e6a3133db483b5473a8e6552c7fa8fa91ede3b1cb07859f1c82145c20486a508ae48447e48b030f1a00d48c48a250e4611b49968f3925564f1c3df8f09262a420a8c4d1852312) (ReplayFast.packedGroup 6 0x54548018ba698433b5435f8c1918a230847b293d31e6e16cc8bd8761160e39bc8c0917d2862115c56e87190d36482caf3914f065a47fc598901b180a558480186e12bd6439a8ffcc191daa1afc8bd8f370ec246049e98c21160e45f422b8c5128621c649058add229e0cb42d98f651cde47fc08490a520664f4c6108f371daa2c1c8be810918321afc3b0918108ae3144a188723011e47f48c18da31b421e2481088f51f1d40ce61f9032a3ff306476a86bf27a6308479b917b160e45f46288761230250c434d84570e46023c8fe91830e32482c56e914f065a47fc2d98f651cde154498e901b1b46368481090730b663d9476a917b0ec23cdc8c086bf18a250c48018ba7011e480444092ed253a3f22839c8f51daa1afc60c9073214a05d4870878d15ca406a839c0df042641ca602c1091596429298ed003174e3d942d9878d25da3f228c1d18315ba2f9c8018c211eda483c98e845f1e1a3c4c3468f7d1df6488c8818ed527a630145e1850f2b5a44045d39401069e3bbc10e81db175e2ecc5be93c71f1e3b1c8e5888125523354846939aa2f73b5435f8c511e6e45ec8c0943124160cb434d85b31eca39bc8b8916f22da306461093d318622fd48be8bc52a623b549e98c211e6e2fd48be8bc5184e1afc628917b230250c434d85b31eca39bc60c9003239e4f4c6108f3717ea45f476a8bc50d7e31448bd918128621c8c22b917122de463479a8c49118a04c48354f359e6a3cec148518da7a6308479b8bf522fa023476a86bf18a245ec8c0943124161c8c8c68c1908ae579c34d85b31eca39bc8b790031c923cd446290890c5e453c1af86e1187e406caf590e69c933b5462886bf22e24f4c6108f3717ea45f45e28f3b0521473e8e78da31c9249e48195531aa6240b48408da51b1e23148198f351662498c2cb4bf59daa1afc6288f3722f64604a18920b065a1c8c8c6918308ae45c48b78c1927a62b7438c9081229e2fd46258c492112087479a8f3b180a0a428bdced518a245ec2d98f651b9e3f248018e49a5da2e9a807c5cd201d3e6668e90c8a0073db476a8c1520063e641bb8e4918de3dba724d20b1e622d3c7de4f99a0063e6461093d31e6e512c724917c9edf3d948018f9918423b549e98f370b663f247b791c922f245f44f294810ec2460438c9150a903400c7b285b31f9230847b789e523923e64a40871922a319741af9150a9033d9476a8f3724fe52048c051799eda3d948018c211ede47242d98fc91f324c7422f8f0d1e261a347be8efb241e3b5479b8be5178a2c1c146953122f236bc6ca8d8929f63354ad68e6f2302441c70f8d012ac2471c7ae8f09278e38bc5079133166e37ac70b923b0ff23d549b7916112c232446cd90bf22ba250c0c58c7f2781308698e845f1e1a3c4c3468f7d1df62f4c61050039eda3c8c6a58f6d20063cc484d8f64a38f471c7fc4f6f8b663d947e48dc31f32305476a93d31e6e3dbc688925513ca46048be8c551b9e2fbc8bd50039f32305498e845f1e1a3c4c3468f7d1df63d9476a93d31e6e16cc62890030d36482c8e48fa91f923dbc68889e52302373c8a486eb184245f2801cf650b66400c3c68fa91f91400e76a8c51182a2d3c83c4f999eda3c8c7cc90031daa2b247b68e631e6230545a78fbca007352c7d4cf6506420a547d44e6398de3e667b6931d08be3c34789868d1efa3bec7cc8565182a483c7b789e51aa53dbe7b285b318ba3f227cccac90aca3db47918f650b6639246a58f991e6649fc7b78e6f1cc63db47b28fe921363cc2731c3211f913e667b285b31b863f247cc85b31eca370c14a8fc89f330c847d44e499daa3cdc5839131851a44c2ab0c4351daa3db4ab08f3118a23e5c04792011c924a72ab0d5611cc63e627cbcc191f2d39267b68f230e4e352cab084351c923b5498e845f1e1a314460c90031b8e370c6de8bfb1ae654549604e639eda3c8c3938d4b21363d927ccd27f086a3e645d38d0b1cc6583c7b250039eda400c93f920f263a117c7868f130d1a3df477d922322064f4c6aa865d06be46547b68f231daa406c7989003240e4c946e88eed1c5a49fc6808e1f22ee15bc8e48d11174e38448ef8d6ea32b440449f8427232a11b47f94f999f3234425d3d31d08be3c347b6920f25822e9c92851779daa17845e190cf1b5e45da992d27f104a0d7c7f95207a006406c903927f06be3fca903d27f1a164c7422f8f0d1eca28a42b79207239234446c28d732c1e4b02801cf6d1eca406c7988f230e4e426c6a54d6f9ade3d9280dcf6d24fe3b5498e845f1e1a3c4c3468f7d1e463d9490785b318a2115c80d9003264a3f2483c808f240240cc6a59185174a3db493f8f232066352c76a8c5120064c7422f8f0d17c62f447359515258139ae7b6920f1dde48847358e7b22952f8e93f85b31eca4c947e490331daa314422b90790e464c7422f8f0d1e261a347be8efb27a63cdc6108be315ba0d7c8fc4ba5a53a4f1c5fdced518a23db493f845720f21a6c391931d08be3c34789920f17f6545477192c11f962e9c7848eef1dc22e9424b85191c164004b028f5d129646ac69581b49ba337440f88d98974b3b544368ba523822efc7e692330bc257f25fdd1072a2a3b8a8c2ced518a2115c83c808f2402461439151f99c9249fc76a8c5120f2023c90091ff23f2482c7f990ad205e)) (q (ReplayFast.packedGroup 6 0x483c7b68b271f5a35a43469601182a3b1c9298e410246383c7394ebb9d764c1a740cce90f66383a674d20f19d23a04a8093069d03483c7408eb11ec233a46978d690d1a3df47b68b271ace117c78692c91cf632ec8529213243a33a4700920ea43b4b046e1934f1a7a4d1ca258c151d8e3254a9c921d24aa38342c98e791ee21df46449518a14b483c7408ce91ace117c78690a51c024b0284acdd3212942969078f6d1a5e50cc73b920f1a5e370c7b68b271f5a342c7998e72a6931c649a4895121493a06674920f1d0238047734e819dde44148818ce9241e34bc7b68b27259239ec60a8dc324aa2fdc95b921b192a4d2c73c828d260e22a47b88d731c2e252c3a08fe69dcf33a49078ee72a024c1a773cce91dc6359c22f8f0d1dce484c6818eef220a440c7408e79182e483c69792c9266630745de88471ae652fc8b48c17220e483c7b688291ace117c78690d920fe24044b58fa8a66733a46818ee3220e3bbc9078f6d1052359c22f8f0d259239ec65c8cbd2666325470e8c8b119a46bc1b093bb1c9e2b9c4b58f7f1e124cc430b94c71ae552fe423920f1eda09c46e48d89297d3b9e777910522063a0473c920f1eda20a49648e7b177e3b9c6749501241d3b9e9838a6d1d7649fe93f8c949d77305c9078f6d1052211c75d4e819dc63bbc8828ce9241e34bc6b3845f1e1a3eb47b692c91d0235a47e58ee31dde483c6978f6d02e6359c22f8f0d259239ec773921321e23b8c6b3845f1e1a3bbc9078fad1a1639cc6748d011c3e35a47e591051a5e3db41f692c9197232ec65e8bd12666321c88a8e9d2a2a3f8c8b494eb241e34bc6e48f6d07da09c46b3845f1e1a1e547848435092e433c6d78fdaa9d748f47678e0b1cbe185c77094eb1e1143c690d8c9521e2483c6748d011a5e359c22f8f0d197638f472f84351e1213ac3ca8ecf1d3a40ea71ed20f1f5a342c73991051a5e3db41f68d6708be3c349648e3d0f2a252c7849169092e467271ece3d17a61d049078fad1a1639cc8828ce91a5e3db41f68d6708be3c349648d4519d2483c7b68d8927ae54049834d45a2d2351470b83eb1fce3ec445484eb29b24c1c7848ee10e4e549a878cff91ae53a0673b8c571b9e3dc47398d731d022f4499990f1190e387467482e5241e34bc7b683ed259232e465d8cbd1a061df48d7954506c245a4566905b1b924c1c72f8fbea1e3484ca199501260d3a06674920f1f5a315c73982e51a5e373c8828f6d07da359c22f8f0d259239ec65d8cbd243632543a080612b1a1a8490989591df2340c3be8e811d3a09247848fe320b645a472f8dc9092e433a8cec35f1fe53b9e6748d011c3e4b2465c8cbd1e7632243be92931dce2e448ce90f117a24ccc2469393250a392a878cc8925262e44674877d259239ec90d874121e1563637593f29d031e5430b8e812b194fce6e793f2983b371c9078f6d02e630746215515a41e3db40b98ff91ae549be49f8427228533a69078d2f26fa3db44d38ce924de54549078d2f26fa1e347b683ed134e2c9c0b98d6708be3c347d68d691976342c7398d1108ae3b8c9608fcb1d863bbc6c08e4f1ff24a747b18d731cae3b847058ced252632246458e7925361efc1d793071e12141cad382c70cda48c465990bc99d33fa473b4ced9c1633b465d8ce90ff22184ad28f4d26e949bea8a920f1a5e4df43c68f6d134e31e465c8c75197632f46698f3b262e3fa45a7926f182239dc7618c8923de457c8d78e4f2b522e443f1910b091a4e4c9428e4aa4df483c697937d0f1a3db44d381731f5a3fa45a78ff91cee3b0c6858e731ec649bc6b4868d1efa3bbc78d8ec71c2247ac16387c11a8549be88291031cf21efca6a93069a8732fc6768cbb054e350aa8ad37d241e34bc7b68b2702e6359c22f8f0d1f5a32fc6768cbb2a2a39dc6858e731a2249bc62892131ec23b8c758878d1ff235cc7b18e111dc20a9c8f582c70f82350a937d20f1eda269c98b4d43a0a2350c05c926ea3d738446768cbb19d23d548f592392b463d32a8ad20f1eda269c7f451319daa2c9c898552382da359c22f8f0d2426441c5909307220a440c9078f6d1052359c22f92c91cf601a42758f7f1cf23644a9188cd19293f263088faaabcb483c7d68d0b1ce63db44d38c111a024df435f94309d6f483c7b68b271b7e3cca64ad21b192a555a999d34d1df64ccc75a8d69220a3f2c75b4ead9bd6445275dcbbf14da41fa5d5cbab1d763ab4af24fa99efe509c78450cd80ee433293fc8cd271934a603b922897ef49545fb924ca47f40945d15221a44239ec694923e9f9b2efc1568fcc9b3f3b545939028a6d33d0c7a493691f0239ca7b1c35f07da1e0401a8dbd1ec6367c85653d3993e32746ec4c21990631fc8af52cda59a3d92649cc93191a431a82bcdc32029391672280771e56146482b4f73993e32747b94ba7852a0c849f053dd8b623b0a9f0cf6527924d6c6a493e11f593ace7599076a0071f2c7599076ac033b545939600a31f01dc8c74ed59eda3b54798900327ba2e9a76acf651daa16cc6288c2115924f4c93f8fa91f921e347cb4fa9a7a63db493f845718422b2460c8ed51e463ef47d48d4aa7a730845648c191daa3db47918f650b6639bc9e9878d2a294f4e7e48fa91a961afc5a78ff6aa2b30845648c191daa31445a7907898433db47918c211a96) (ReplayFast.packedGroup 6 0x542c9834e7ba41e3db45938e7b279e0c4c7c693069cf7483c6b4868d1b663df478d8ce9259239ec64a93d12a164c1a706d20f1eda269c70653d1982a483c7b68b271f5a0a3492a92531b4e36940918e731a164f4473b5029a41e3db45938e3920524d2ca465211a42232e49be5211a4223b949078fad1b6e487469b8e72a6c336cca6c8d6708be3c349608ee51ae548466d994d9214a3d546748d6708be3c3465d8c1526c24842740cd7320624df27c6cce92a16483a6dbcda71b6653646b4868d241e3df47b68b271ace117c7868fad259239ec7728f1b1ae644149608dc11b6e45a47638cb926fa3e347398d0b1d0239dc8f98c4f228e2fc472c910522064b2495b8bef1cf2555c6448de324f52fc69e79253192a04c45f894d29f1b33a4733920f1eda2c9c9648e7b02463e34929944b051a325265cd20f27d233a290ed4d91ace117c786920f1b6635cc9608d690d1a3df478d8f6d164e4b2473d921d24aa325465c828d260d34de9078c571a6e304c73b4ee5a14a3d546748cbb26c1304e64495ba9a6f36cca6c8d690d1a483c7be8f6d164e359c22f8f0d25923c6c6b991052582440c69b92b71cf132e61908ce89b67483c6748db327d24df26d9d20f1eda269c7d6803d1b6632e46d9920f1eda00f460989a7189e2d3c7724cb99cee342c73984571d8536ce01e8c13241e3db44d38fad1b6639cc6858e77189e2d3c83c4db39b66483c7b68b2718ae39dc65c8dbf1e6532e66748e1f29b2359c22f8f0d241e35a47718fcb242636046848cb91cf21efca8593069973429465c8cbd191247ba6d9d20f19d2430ca8593069ecb31449078f6d134e2d3c83c53c9a7923d92832cdb320c95416a828f64a58b4b147b252b3a5663d929f1d3e31ec93dee7bd8f649cdf39bc7b252cba5963d92addd0a5197232f4add54d999d254a49074e0d969e3b0a861cc190d7e31449078f6d134e3eb4a188e731a1639dc7fb8c3d21094296674920f2a5242948618d7318263bbc70693071ad25364afd955728463f2c9825423a41e3db4593828d284557ee86190a51dde383498392c91cf635a45f28c95260a57ec1898fcaa18742947779105220633a48618e1b1c1a4c1c4b086d1241e3db44148d6708be3c349648e7b29b23b848528eef29b244148818ce92186386c4b086d124fe39e44a592ef214a3bbc882910324fe39e465f8cbb21863f8c3fc894b19d2386c4b08c79197231d465e8c892aca3f547f2910b148e32bc6fe915e997f32ec861894b19d2386c706930712c2483c65f8c79197231d488595570e82557c7f38ccb2162383498390a51dde555c583920f1cea44c477191071c9e31e463a910b218625847b68aad1f5a359c22f8de51eba389c6b3845f1c1a4c1c583920f1cea44c477191071eba2f148528eef220a430c6748f0d0ece4d8c7848e77237621549be4e27a0560e246568a751c4e441c882920f1eda359c22f92c91b2a37547ae8de71bca555c9eb91689c4f39dc6858e7302024272858d1172162389c71593631ced3b8677091072426364467490c31c3625843688c7918ea32ec4a58c8925de3f943a0910a9b2339e460b8d9117ca4bbc64a8b37119a3d6a6c8cce92186386c706930713e20c044b0920f1eda359c22f8c7918ea442caab8d911eba38ac0aa90c09dc3483c7b68b271ec23b8cb0a8ee0a4ff3834983920f1eda20a49648e7b14da2efc93f8e0d1d75536667490c31c360b1c65f8c79197231d4a6c8e812216447470e8de31c4e445a852d0c31c1a4c1c1638d690d1a483c7be8f6d164e359c22f8f0d259239ec65d8eb125823d84b0a90a51d8e512c14685932a72325473c95e5241e30541638ce91eda2c9c7d68dbf1d6e49347398e411c1d579678d8fe30ff257949098e8119124a4c88e55e59976430c7f187f91c1a4c1c1638c79197231d465e94d91d02442c88e8e1d190e57948af50c39c1a4c1c1638d6708be3c3496490c31f924b04a1f90a4a18733a4907952925923bbc8829169218635a48638ee31f96441c6c68dbb1dc24b2488291691c1a4c1c1638ce9241e3db41388d6708be39ec65f8cbb2c32383498382c7241e3db413892c91cf6359c5e8808d243648c471b8639195a2da48045619aaae3254b0c93091eba045c5f590089b1b430c77190c71dde44148818d8d241e40647b64d8d9b1a35cc706930721423624046920f1eda09c408b8fcea143483c7b694631b1202343fb8ce91052359c22f8f0d1976441c9098f5d1c56428472b8acb1e12277cad28f990ff24fa488e937d252630645e38c89225e39e4060907ea143483c7b68d89011a09c48514d8d9c1a4c1c1638ce9241e3db41388d6708be4b2473d8d69197e32ecaab8c952c3204246cf8ee31f96441c7ae81171b1a428471b85df132e43547704fc9a41e54a46744beb9c6e265c86a50c39c1a4c1c9078f6d164e4d1a86accad06724352863cce9241e3db470c90191ae543066f290c107123bd4863857f21854d8e674920f1eda0be46b3845f1e1a4b24a3191690ece4d8c1468beb1dc6441c7848fc91eb94d8e5e28761241e3db48978daf26c5518e04694629bab1d849078f6d05f2359c22f8f0d1baa3eac6668f092a464df2706cce92a16483a90ed20f1eda2c9c6118bf6ac3338746748cbf19725862afdd20f1eda2c9c6b493051ae657ec7e550a599d2)))) (q (q (ReplayFast.packedGroup 6 0x306484252339e862cc47f48b4f19764da47cb929d06be303420a926f205e448c91956178b62585aa27c7290d4a4f22b0bc72721393f6e6c58dc9092e3f6a6ced223214f1a347be8efa9db73d543fb8ed9052a447c7cc8e291d6541fe42a88db27c12eee5dd8a4520fd32b65a7878d1d853f363e2905aa77f38c49df5395886a1c9c6208c491acd35a64ba8eb2a69338040d3809327924d6a7b6c3bf1d65364e0d3809322c94e36466938c9bb300947594fa780c63e9c6ec4ea3a69a4d3c6b851fba3f63a8a76acd931da954bea978ed4a80b3db4a02537da6fa4d22722cd691c894256964909498bb4e5462e526fa4de3b5285fd0bf1f995706ae08ed4a8c7518c76a5479a17e51e29eecf6d27b93d8e7b18ed49f2f3db47cb53699eda4da29a7d395269d563e907958e9f77483c7dd53c1a41e4f02883ccad220d4b6e90792daa4af483c92b4d55a41e35525f9d39517e5546ea8d8ed49c474b247114d4da41e35326a9d20f1aa540e68fd90389a234e546885355a6fa4d52a25d395289533569078cd4a6334c6476a4fbd9eda3ef2aa1d20f2a854d1e9ca9346a373483c8dc529da5924a726ddced50bbe36ec13887811db636748534ce7a41e339cb0b5399a41e4e62832d39520c9565e7b695969fd33db47f4532da3f64cb2b0ad3952c2941168fd90449d534e547545377a17e4dda9ded0bf27794c8e9079322ab6f56dc76a54d1a9a23b52a2fd1fb28bd534ea698ed49b0b47ec6c25453a8a63b52a18cf6d286154d6a9a8ed4a6df483c9b753eda72a4fb29e7d395279d52bea578ed4a71b42fc9c65433a8663b529f7d3ef1da94d6690793589d2f3a5ca27548da72a5232955d2c92555476e90791daa247448c76a4ccd999a3b52897d12f1da93d467a891069ebb3d748834f33a72a3cca94fd20f253d2eae9098baa9a8f351c5d5511ba41e446a8b1d20f22c533be9078ceea213483c8845143a2863b528a6d14d1da93fe68fd8ff89bb3483c6ec4f7f9efe441a784cf091755456e907915a9e5b483c7965223a41e488a98bcf6d262d3f6e74b8fdaa28f451c76a4c43a3f6310a80ad2c9202940be964902e9a7b4e5469e4ff79eda3fda7c0cf6d1f0135769ca8d5ca4ab4e5492a5253a72a494a86cd0bf21b1434674b90d0a19f4b24867524da72a49327f9d2c91fe542b696490aca1473a5c851509da6fa427284ccd692131359e6b39092a123359c84850879eda421a842cf6d210942069be9080a0ff42fc83f4ec39eda3b0a83ccf6d20f141be85f906ea01f47ec60c803d201d2f866828eb297bb2f745f0558d9eda306422b907897ef4e549078dc3182a2fdc7338f130d1a3df477d958d2b7a4832ac6d20f1daa56346a9520d9a924d6c68594d89deb3c3469a845f0c4a3c52866cef5219957c67e595f0a20f441c5d54cbb99763c8aaced3952499365e59892c4a7e73b54798901d27e639da8f8c7211d2e3b5460b91f11b162eec6cb8dc92b3a428c18f920d227d363e85f8ed51b1e2f048918d97184e211c8978c1720fe526486c52a59a5e3c8a5eed20f17ae2f749524c5b92ea316c63093e11a0a344c9ad90892a023c549f492cd1f5a39d467f836118b235246d98d131ce648941af8c411ed23a040349330a11348943868f1098834b2439384351fe53a0676a92c90cba0d7c7898d350c4a23148a68a791d0231043438ff31ed2276455a8f2aa0af4b246e79056a19b38c48664e819d0234d450a9088a45f48bc76a4cbb99763eb2973cf6d25cd3d9676a8b4f1662450a65dcdb31ce5484639486a522393bf69078efca42b483c64c8c9722b54b261f68ed49edb269c76a537d955a3b526b4c2f91da93a064578ed49acf03ac76a5395964e3b528fdc1731da93a5e1388ed4a17f20a476a4c8d991a323c85f5221a41e48829e9d20f27a6002c74b4ea39b7e306c621513f984e305c414907f21b244bc47a913f23f63a8a6c9cd9317764e52674cdbd111e4252a97c9a710520ebca974baba41e2eaa876cc7f190243b2737ce731cdd42967918d4aa9b33b545938fad1a5e34447394db39a1639da907d20f1b6653648528f5519d2359c22f8f0d182a30649608e80a41f33a49078d6927d24df26b4cdb31ad21a349078f7d1eda269c6b3845f1e1a4b2490a92111b6653648528f551ace117c78692c919762cc47b28e0d24260ebc7b08ee31b023ac49888e791dde3f8c882902922d1485690a8f65218631448388e5f260e4d847728f1b262244148148f61220645a48838f091efe4adc5b090a51fd6029c1c790eea56f39e495b8bbf03864e3a90ad2111b6633a46b3845f1e1a484c90a8f612622277c77252119b6653648528f551fd633a46b3845f1e1a35a49088e5f23c24b047718fcb1ae6441c6c0903113be4df47848e0d1c9e0ebc4778e791efe322494251e1982a484472f8db3214a3d546748d690d1a483c7be8f6d134e2c9c7d691e11b8240a49268f331e36072c73990311a164df473b8c4f20f147869078f6d164e4d3c60a92111cbe42948f08f5519d2269c7d68d6708be35a434692c9197632f473d903113be4df47c694d9241e3db44d388291ace117c78693392a5e0ebc7844f8d9c1a3e346448fe32b7645a473b910518ae313c7778e7320f23ac476387b31cc220447b086a12912441a7c6cd6708be3c3473c8d811ec23c249078ce90b62) (q (ReplayFast.packedGroup 6 0x445c6108c9122b54256795855113b2425484e8dc9118a45a4a138d34a6fb4df4a318d4ca12b15444ec909518d242728cfd35b27d24b34a828f1518b23d0c65d9349233d57c642388cd1a99467e9108d111ff24d3478d4f3ba8c6354a5fbcbe127d24b34a828f152692393c3128bf7259a3c5462c8db31e76467a5fbcbf726623bbc91090451d62397c7b68d691ed21a347e595f11efa4fb478d85c318363fcc635959c97ef3bbc9668d3517ee4b028cfceef0492467c74a864d22aa0d8478a8a6d1c9e41147588bcf1a224d349608fcb1df63bd47b486f721fa18d496d92571d8a435c89b50fd84923a541b090fd21f6029c65b9257226d5416a82950126b534a67188d28a08b41149ee84af10da3c549738ea6a7bb4f74966843517b64114b0b84350e4e359c6248ff2ac2f4b9c78a4bdb97b64114b0b8ea718464d32973ca51159a4f82611cc51184642129eecbdb208a4f749a6907f1d4e2cc4628886d184642125edcbdb1df6411494f935b25ce4fa47534d55a446440c6aa8bd52202518c6a981091d2d45a69118d5122d2459c5e8914b1e592f6e9669045086a3bec94f8f4317b639147538efb253e54049ad4bdb9e2a1c9c62c8cbb06be3fca5eacbd517b6354a6b3cd6709f64242722d2e72089309e60c8dc3249a072c83c50459dde3ac49ee8eb31bda41146138cff077e391496684352632382c15793750ff20fac76c8e9d1f620d848698eef208a3acc61383bf26324dd476c836107d63ec474e87f9055e382c72292cd19fe37b49ee918f1bde3acc8228c27077e4c649ba8ed9231e0d841f58fb11d3a1fe41578e0b1c8a4b3421a8cff1bda30546e18bef18ba3d7472080b10396414462091431e2a1a1c49593311ea137be9608f0d1e5614646f7835f20a21ecc46b93e11ce6416c62f8a511c9e3d249aa8f149bdf4b3428c84351fe5434e5d58f111e1a3f2c60a90d3182a390462e50d3a0a2317462080b103963c548a186871a6a208c9985051a0c63994066905121a63c5c6f786391842485488653199dde4f7475893191dde4f7472292cd1b0a10d48228eb3184e0efca8d8f150e4e4aac5f78ea31fe6433c7638efb06be373c3468d5b19763c4c82b93471e863cac9b992baa6333c443468fcb269e3b1a82bd61520ae35c46a48efb17b9546e6138a51184e2b349f04d859dde370c6de8d5b1d8d391683f8c279dde4f747588ea7184e39147538d852a364c64789868d1efa3bec7b28ba7184d3d969668d1119762f747a14e459e221a347e5951b1c8a3df477d8d1119762f747a14e45974e4b3298ccc2726323c347538d852a36309c5a78c1916623acc6e18d11249a32ec76180b11e86393c4778c2d185234d47228bef1e563d9471886031a0e0a6421f90bd0cda207c13291e71d0a31fc64991da9ecb3c5c0c180cd1ec94c665d392cc97df374c28c90149b0b3bbc6138ea727ba4b049a68f0d1df6488c6c28f4317de3cac98c8ba7184d4c6696693190a324a7465d4bef9d66180c03b8bef1d6638c47a18b4f166248cc7f48cbb26d23e5c1af929d082a3034937902f092e007c8918fa722d23c5c4f88de51ca92fbe5d392cc9b0b4f749a68efb253d309e6138f14a08b4f74822934d1b0a3bfc5f78c6118be342c5f793dd208a4d346c28eff1e6639cc5ee8f4898c34f845ee8d492a363a9c566907f1e2a4b343938dcf2029546e60a8b31169e36725f7d3dd208a4d346e192cd20fe309c5d38f149b3b313c83c5045a442411478d4d859b7e3612a18c1231975309e7538b31169e16c4761523d89a23fca67cd23b19f248f2a4cd1032932117c7868c26a9332f5c9ad94992862440c9118efb29aa4d32a18d103286236745f7949917ae4d6c7a1951b18c24f8414a94d8aa373eb465d8e73159a3a9ca8d950b259950c622f8f0d24463bec7be8f130d19309e789868d1efa3bec9114d9d982a52648818bd724aa494c6e181231b3a117c78692231df63df4a61868c9b3b4d6c9668fad064239caa4ccbd72932367422f8f431e2a0a3460a8c269b3b440c9118efb1efa1a347868f12984f49549298da71b4a048c65d80d1225e30348a35499a2065264613910317ae3674786845f1e863c549118efb1efa1a34788935b286238047534d9da2063c4c6ce5499a69a3bec9114c27a206309c9a68f7d0d1a52647be868d18663c4c7868eb308bd5266a4c8be52642440c6728eb31e2a488c68393dd1ed21c348018c9d193e2f5c7fc8eff17823a9ca9a8d491c5a33bc8845003a59a38a4801922d2421526622f8f0d1e25309e77d9222978338049ad4cef9bb2417c67754ad9dfa4002640cc8118fe52b285ccc8d22113d0659b94191e8242e2890c6a522413bbe7779220a27f2d14a6a8f30a6fb04249be50cda54a3dec2cf8d4aa18b167c24c9164977730943df8bbaa8631afc60c8b4f1fee314435f9430a6e73794716871f26e6431418089f1035643327fbcff719754df662c809126fa32eaadecc511f2e32ea906cc511e21501660c8b4f280933466f68d0719a148fe6988f311a9634bca198e76abe3371c6e195f0a7bb4d24b0bd6171e864d6c75393dd29aa3c52849d093193e327491f5093a26e326464b923eac2f585c9e4c59f09324f22837c63d20dd585e7538f15185630a4a2796172599570681795c0a7bb2cc42d89213189e32ec32e93dca427) (ReplayFast.packedGroup 6 0x4ddc6c78d4c9b77305ca3c8b7d1b7635325ddca450f7e2eec8379100a10f4a7c6a4cc4f1a92582c7595213a42630f48435615a08a3ac47b48dd91e2a4a7c60a944b2c2a2fdc77d8d7126ea1fe41f58e9d1f620044a8293471d4e48549b792191d6a4dbc90a93471c160abc5eb8cdf1aa22cdc98a8c2918561efc2c99080a62b4c548004eb59e8635746a88eb5166e320480087bf0b26494c0e581231fed320670582af262b4c54640851720c6456a5fbcf15289654147538bdd1e8635746a64eb19dde3c54a278eb10d1a3f2c7be944b1df62fdc96690851e8635346ae907f1d4d357660a8d5d051a369c92994af286142163468f7d1df62f725fbc68d1efa3bec78a944f17ed37667778f15289e3ac48228dd9210a3da4966868d1f9634f47be944b1df63532767d29f19121e542b6923b1d9e37ec5388cef041634fa79dd22322062f648498bbf14da4e3479d515da42a3084a39915ca10b2db4759529fa89e4884777929f2a0a3a9c60c8eb1208a42146088c511d66351c5d58f111bda3c343468fcb1efa3bec78d8dd918ba3bbc91090452a0a3a9c8428c511a8e4a7c788868d1efa3c6c6ec8eb11f963acc6f68c4f182238a470c8e1f2a0a3a9c8428c511e221a347be8efb17b9387e6a48e1f269e3b1c9ba87f9184251cc8ad4c5da59a1e3462e8dc3241a53649a78e410ff20fac74e935b1d8e4efc7d89065055e374a906d2212a0a3a9c906878d1ff23fa478d937525aa2f74b008f432b7a3c42842ceef1d6241148428d4717563c443468fcb1efa3bec5f992211dde309c966929f1efa3c6c70c8dd91df64d3c76393751db63c549a3958d0ece3352ac6d5051d4e309c9668dd91c324dd476d8f152b1a3d543fb8f231f5a4d9c9308f0c97e72f747a1558d9832563483c92131976072c5f98ccd0dae494a930d5051d4e49845a78c3f1c5243247cc83391ce63c5c091810122993b6e2aa8eda984f5414753878d184d4f262359058a53f5414a2f8ea6a5ab50648b456019dde3ac43468fcb1efa3b1c6cf8efb2c02483e5638d4c9e773cec66a5085aa0a3a9c60c8c2d2a0a3a9c5d39084a89f30b4a94944f26b552667588eee97a7354c789868c9aa72f647be8efa97b32f645e98d529a6752646994bd597aa3df477d5005a00a483c96a50859e2a421461e8fbc985b30b4789868d1efa3bec5ee8eef244230b4789868d1efa411478495051d4e4b343c68f43253e4f24966529f9756438c94f4c2d985a3d0c9ad95051d4e4b343c68ea329aa3c5494f8c0d189e32ec94e83a106be3e0406085c30a7e40bc897914d215a488478695051d4e3d0c94f8c4f19764a743e38f1713b23cac72b8ff91d664f248228f691e2250b47a193c91e2241147b495051d4e1e346068c11189e352465d8eb31a264a741d08f6306be3e047fc870d0182170c29f8d71205e44bc8a695a515ba3bfc6a6542d8e1a3c6c6ec942ca15b2b743468f7d1df63532751ceef259a30b49e4935b2a0a3a9c3c690451d6253647e58d5b1ed23c449a68eef24423d0ca828ea70f1a438ca8293171d4d4a7ea8293171d4d438e6088c4f1a9232ec7598d131ec63fe43868ec72b4a3c6a9e4d5051d4e314498b54d9a9b2309c6278db2985b541475392cd185a3c549e490e3259a30b478a93c91e1a411494f8f6917ba3bec9a68ea32a0a3a9c60c8c5d1c82370c3c6900f184e3acc77f8c111bda1c346ec82af1c1656949ba8db50ff20fac74e90ad1f624142871d20d1df62f726e9d0511e56374c856520d8f1a3df49a6868d241a309a94fc68d1efa3bec94f4c2da59a5414753878d185a3cac78690451832438c7be868d1ed248f48228f7d0d1a3da4a828ea70f1a30b47958ff9262e3acc6088e31156a569477f8bdca47b35c491e932d1cae1f1c78b8bdd1dfe37648428f11060650b4a8293171d4d438e77d8bdca85b5414753878d18223accacb8cad277e34d4727836f2859421662886bf210956967058025055e438cad25455855e5152616cc29185a374c4ec90991b4a433aa82d5051e2a4fa46168c2920fe4b3467f934918b23a8c8228f7d0d1a3da49f48d691d6533fe67f8f2b1ba6276484c8da5202933fe789868d1efa3bec5ee4d699ad233fc9df87f91ff24dd477f8bdc98b34fa477d8bdca7d33bbca828f1526924114758935b27d2316468f905b1f963da49f08eef208a4d2475895051e2a4d6c9f48c5917c2347c82d8fcb1ed23c446818d69179a19349df8eb2a7c34f846898d171d6625d46828f110e1a582c0b6905f0c9a4cc444683d723b9416e966944b1a7a353268fcbe118b24d6c9f49349208a3bec7be934d0d1a53647b48f111a3e35a40b68d0320b619349df8eb297c34d6c9f492cd2a0a3c549a48be11df63df49a6868d1b8653647898db31e56373c4ec901497c348849a495051e2a4d6c9f48c5917c2340c9668fad208a2fdc7898f691e5635a40b6919f259a27646e98dc32029467e9a6919f1b8e361478d93750ff23b641b08ce71d66316c739519f93b2374c80a4bf79dde3ac47e5944b1a7a35325f0ceef259a3ac45d58f111e563f2c6e989d91b86405262cceef26b64fa49668f432a0a3c549a490451d6231646a48cbb17c2344c5fb919f1a224d349608fcb1df63da484a90451ed23db46f592cd1e2a31646a48be11c3e3d0c9be91692832385c6f287f91eaa))) (q (q (ReplayFast.packedGroup 6 0x1a347be8efb175652647e58cd31a5e341caf88d331e261a347be8efb17ba2eaca4c8fcb2476400496a8f1329323f2c91d8bab0e1a0094683868d1efa3bec5ee8cd31c2237ac6978f0f1a5e3c4c3468f631fd23b1c79195a51a2639da787cf0f174e506459b87f907d63d5476c90c52c1630848ae8d291f6225846a5911f22b637d47ae8d1d1a46323c64690dd1692441c76352d5982e4b5471c937726462f9c80252d59d3200945d58d071e261a347be8efb19a638446f58d2f289e4b547dd87f907d63b64862960b184245746948fb11a96447c8ad8db51bea3d744ec8d1d1a46323c80a90dd1b7957c678495f11756341c6998f130d1a3df477d8cd31c2234bc578952f20023224749944f1b92125c8678daf1b6a477caa58d2f195a34bc5788dc91fb6125c85190cf1a9a02346e78d4b253a39baaa5d00521a20f74aa58ec6abe33a6489f8d4b2be23a6489f8d4b1756341c6978d551d322eac6698e111a5e3c4c3469377289e3eec77e94491daa3d7471880771bd63b3412793951a955126a248ba3190631fc894911d29aa3cc26aad00119123a4ca278fdb1aaa428aaf8d0052be240046448e93289e3eb41df8d93223a1df43268fcd22513eb66e487271e623eb421a8e23202a39cc6e78db2abe325acaf8906e9d2738446f5894b1d263a7476e4cad95e23fa465693171976303494e835f2b8154bea978d2e97cf2f9ca3c8d4c9b7b36f476353779a5e4ddcadb91f11a993a666988e011e4548ee5d5870d004a341c708856d19121e5491d87f91d324564862960b1a52496c3ff50a39b16428a883d107259233a27b1c78d1fd23d8c65d4c5198a24c5a88ec1a701264472737c59f093239baa6ad4d51a964e564b59394aa5f2bc4a9750a39b92125c8514d2f9a5e47ec60a4d2f9a5e3bba60acf131a5e52647e593e30d1a30549a792551e2652647e58e19259e3054789868d1efa3bec6ec93cf24a6353453c8bbd21b14b3e9679000a4ab3df477d8ec71c164b3c8008dd9279e49549298d4d0262048c5de93ef25963194a694f3f9fc6252c74ecf551d3a3cfc4b0801121d94b3e9a78f130d1a3df47638efb055e483ca278fe312963d5474e8f3f12c20044876d0ed259e4422800cd331e261a348008efd2b1e4f325dfcd331e261a345df8f73295934be69791b9207135560468d4ca8a7514c5658d5497a72f4c8494f0d9e1a530a883cc2d220d3bbe78692c11ddd3d768078f5c97573c345d5502597a64092789cf0d1e25488678d92209e133c347845005a00a2f4c8804ec79d8e3bba764cec91ddd48be91793bd1a994f8e78692211e261a347be8f1a9a5f48847868d331e261a3469793e324423c346978d331e261a3470a901d1efa1ca43d095291e3645a477e8f0d1cbe429461e8b311e1244848028bd31e1a30945dd8fbd289e3d045d55121a24240029f1cf7d1e36384480e93e31e1e3bf47868e5f187a2cc478493d3200a2f4c7868b311e1230f4789868d1efa3bec72f8c251f7a2eec5d592d524521fe29e9d0010f2a48ec3fc9229175630647de4d2fa4423c34789868d203a3df478d8d2f1e1a1ca435295290f423844789868d214a4f4c77e92b320024b144ef8d971e114b1639486a5258934be69792a5186641da952d00f1e1a4a947088f130d1a407477691691dfa42e480090cd2b2e3dfc0539543004a3c242d88b4f1d85550e786901d1e261a3477e90b92002550c35f9404aa87403c78695971efe2eacaa18c19169e41e47618c4f0b623dec7848d130f2a417c10593c8a19b34bc8668c5f21494f8e95290cd18be352a787d36f03761f9c7874c5f98be12649f150b9a03a30945a790791d86313c3df90cca2d34dbc0dd87e71e1d4b1678692c522423c22a27cf0d1e261a34a279168a24338543ca912124753d064ef8deb1c2a334ca0c8767166e1fe47aa8f3f1e82258485c87a1184232144468c111a0e34247da8d091a0e2cdc1d28a8122c6459429c81cf19f633f4a0c83eb1df240d43d9927320553ed63fc941913be146c1938fb520ee39dc6978dcf28663dac72c9146974f3c34789868d2646513e7be8efaa37300f480e52299e1a403c9528e5f18622cc47768f091a0e34a4386960b1eba48a47bd8db5189e244c8a353239e1a403c789868d1dfa46e49914bd39e1a2f4a802d0051e1b3c34807c45f185b30b4910900f289e2e9c9a68f1b20fe517c753500fa01e5414753520f9b3e483ca46500f974e403c01e8eff17ba4d6ca85900f174e00f477f8bdd1e863c54a258d5d1a99403e5d3900f1dfe390c5ee8f429c872d3c9108e43174e4d947998dc1208a403c78d8f7d0d1a3da477f922322064a7c6ce90791d8632ec6088e4f02463acc929870d249a37645ec8f79071e424a926cba71dfe45a26ecc50b1bb13cce799924d1976072c6ce500f9b7e403a6ecc4911a992e9e6168ba7289e4a7c8228f151bb23ac47898f692c2a4d3477d8bdd1ab6322476787950ada1fe474e80112a0a416475380a71832421c69a87432425356e777944f2c2a4d3477d92232206356c6a98bd5208a3ac47b48dd91e2a424c6dd8c17289e58549a68efb17ba41147588f691bb23c5494f93750ff2541475387bf1a92484a6ddcec71b764b5460b944f2c2a4d3477d8bdd208a3ac47b48dd91e2a1fe4a828ea70f7e421c9094dbba446440c5228dbb2202) (ReplayFast.packedGroup 4 0x3df49105001a0023c4c346934f1d8e3df470582af1df6483c79f944ea00334bc8008dc31e261a347548f7d1df53aa67548d4d1bb22ef4a684c3198623c4ca4c93e31f96341c7338eed182e34c47008f229a0f3c4ca4c8fcb1a0e3bb489f8d071dda3c4ca4c8fcb2a5e341c7768bab1e2652647e58c191912334c7088deb1a5e3c4c3468f63262e3b1c7648c11055e4f04ad14c199832341c6998f130d1a3df477d94991f9640048028f130d1a3df477d9377289e2cdc9545005a00a2f7459b92a8aa5f34c47008f22a27f3c2489f8eed1a662eac708952f200232246e48cad1a5d37268028dc9289e252c74e8edd19f2458a89fcd311c023c8a733cf130d1a3df477d8e111bd6399c3fc87e7182e44fc74c8d4b26de30dc7849453289e3f8c2048ff4a6df34cc789868d1efa3bec800936f1e261a347be8efb177e40040128cd31c2237ac79d8c511a5d3cee89f8e991a963cec536938d1f7650646a687f9160e364c68293f2a6df42fc7844c37804a30da733ccd31a5e399c9b790c51b263414628923e982f314469750bfa17e305c91790049a0b3414716915ca2c7458c5c84dc99a5e2bc4789868d1b92125c7f990cf1cca36bc8688e3707ba51547634bdda0022f745d5944f17ce4c8a954ceed1a5e3c4c3468f6325523b1a683cd331e26)) (q (ReplayFast.packedGroup 3 0x326460d8eee9b7f32646df8eee993332649f18eef1862513c6cf8be51e2530c661892150ff24d644b086d11c2e3f8c4a582af25dd326664c8be51746325c7898eef0a164f3a789cf13214e353264bcc971e1a4094346939922053bbe77794991ff24074a2f94999e2652649f18fcb192e326470e8c311c2248543fc91db2212495c9ac8f130d1a4e648818c3519a2322c5d58ff52b4648e47848f7d22363bec67890bf1d5a321c5e94ff59c22002c2048ff499a330c47089359001616d47fa4c8b986238746458cd122352f965f28c30992f325c6184e1d9c3a30c264ccc99186330c47fc8d2e986330c48008f130d1a) (ReplayFast.packedGroup 0 0x6df8c991886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20004040000000000040180010000004100040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20004040000000000040180010000004100040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ _s 63 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
  exact peel_all [8,34,47,58,66,103,106,114,128,134,160,175,176,186,234,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b64,b67,b80,b87,b88,b93,b117,b121,b128]) rfl
