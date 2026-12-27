import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473337)) (leaf 4456887)) (.fork (leaf 732911281978543932467369525284) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 69823216607263)) (leaf 103915996749877)) (.fork (leaf 110511187435657) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1178586625400023222798062420060)) (leaf 46843117578)) (.fork (leaf 44) (leaf 442032743119))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 458677773053)) (leaf 4391281)) (.fork (leaf 4440461) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 76424849481731)) (leaf 4309253)) (.fork (leaf 70927023349823) (leaf 4522461))) (.fork (.fork (.fork (leaf 4374829) (leaf 65427317907527)) (leaf 53582199)) (.fork (leaf 4424129) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 56875785)) (leaf 62128917192777)) (.fork (leaf 693292364427837485998026178580) (leaf 58384657))) (.fork (.fork (leaf 57056031) (leaf 1168690358751333830316596461656)) (.fork (leaf 1119166712108040132263515553860) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 40266702889)) (leaf 54876693)) (.fork (leaf 623) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 57629541)) (leaf 871577492225609516479488393296)) (.fork (leaf 85214097530891) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 58219437)) (leaf 436126442177)) (.fork (leaf 4374789) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489665)) (leaf 476799378221)) (.fork (leaf 4342105) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 87421577420827)) (leaf 53332690018385)) (.fork (leaf 55528894341157) (leaf 54483429))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 51129505521691)) (leaf 54680061)) (.fork (leaf 101716973494325) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 4506093) (leaf 87421577519247))) (.fork (.fork (leaf 17043571204103) (leaf 5021748)) (.fork (leaf 68726792233005) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 688339999733990172990103502854)) (leaf 68725718556749)) (.fork (leaf 4276503) (leaf 55777923))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 119311441272983)) (leaf 96218475782191)) (.fork (leaf 128107132035209) (leaf 4538761)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62126769446957)) (leaf 4522491)) (.fork (leaf 14844279480323) (leaf 4243813))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4473333)) (leaf 56351433)) (.fork (leaf 455456154355) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 66524279136309)) (leaf 58006419)) (.fork (leaf 96214716899367) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 713101823203226734181224775704)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4555177) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 58384737)) (leaf 55958169)) (.fork (leaf 439213826761) (leaf 4555189))) (.fork (.fork (leaf 44535523156041) (leaf 58384727)) (.fork (leaf 139103053652125) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4243717)) (leaf 124808194449539)) (.fork (leaf 62125695672361) (leaf 4358465))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4309347)) (leaf 4473301)) (.fork (leaf 4211023) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4571575)) (leaf 4342043)) (.fork (leaf 45636067449) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4571585) (leaf 58384767)) (leaf 4555191)) (.fork (leaf 792339658304644129070137081888) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440571)) (leaf 53332555767885)) (.fork (leaf 99515801968661) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 732911281978543932467369508872)) (leaf 4522389)) (.fork (leaf 1163737994057491022556762914902) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 86322064891931)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384693) (leaf 56335047))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 62129722466349)) (.fork (leaf 99517413531813) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 841863304062557166928214507588)) (leaf 29140078370853)) (.fork (leaf 58384665) (leaf 4235779))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 58039191)) (leaf 112713566560333)) (.fork (leaf 4210951) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 822053844696854088489839919116)) (leaf 4276521)) (.fork (leaf 70926889607261) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 33538661785629)) (leaf 141304224751809)) (.fork (leaf 139105067245805) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4522453)) (leaf 123710025179351)) (.fork (leaf 58203051) (leaf 4243789))) (.fork (.fork (.fork (leaf 4571541) (leaf 70927023824991)) (leaf 4358451)) (.fork (leaf 4497955) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 990414902064898750246649167888)) (leaf 96214716899343)) (.fork (leaf 25840603750407) (leaf 51272843340))) (.fork (.fork (leaf 119307280507017) (leaf 127008828055651)) (.fork (leaf 4522421) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 130306960629963)) (leaf 98)) (.fork (leaf 822053845287203943693542834188) (leaf 56711925))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 18144022454287)) (leaf 473980461859)) (.fork (leaf 136901614297269) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 70927023808609)) (leaf 469282267927)) (.fork (leaf 35737416622125) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4506065)) (leaf 1124119076506712518494186946630)) (.fork (leaf 69826572574767) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4227369)) (leaf 439079592649)) (.fork (leaf 99509896388629) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4588009) (leaf 4260113)) (leaf 72018749874179)) (.fork (leaf 1223161534459014884902752075886) (leaf 70926621139033)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 130306155323589)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4243811) (leaf 120406925860891))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 66526963769417)) (.fork (leaf 54303183) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 85222151577731)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4473237) (leaf 53746059))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4456841)) (leaf 70926889394241)) (.fork (leaf 62127843385361) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 461630923525)) (leaf 47833655336967)) (.fork (leaf 53008689) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 138003542139035)) (leaf 113811198828687)) (.fork (leaf 437603017411) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 119311307448473)) (leaf 693292364427837485998026178568)) (.fork (leaf 457201197817) (leaf 4227345))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4309255)) (leaf 125909315919971)) (.fork (leaf 4555201) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4243781)) (leaf 111610833232003)) (.fork (leaf 136904298930329) (leaf 53188935))) (.fork (.fork (leaf 4440533) (leaf 18144022437911)) (.fork (leaf 822053845287203943693542785036) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 56154801)) (leaf 35736342749201)) (.fork (leaf 1010214688548219814063071363096) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 54696447) (leaf 137997098901595)) (leaf 25839664226311)) (.fork (leaf 4210975) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 69826975031351)) (leaf 1188499817268446144018875940960)) (.fork (leaf 58022805) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 134702591025205) (leaf 827006209390692394298373619726)) (.fork (leaf 72019286728707) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 43435608825863)) (leaf 136904835801289)) (.fork (leaf 137997233119323) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53332287348761)) (leaf 767577834835439091427274276886)) (.fork (leaf 48933703852101) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 1010224360840251973481320742936)) (leaf 1153833264669796396540917596242)) (.fork (leaf 118208171548823) (leaf 62127843418185))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4342113)) (.fork (leaf 62129453998121) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58384753)) (leaf 4505993)) (.fork (leaf 4276601) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4506029) (leaf 123710025113807)) (leaf 123709890928845)) (.fork (leaf 68727597867061) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53328528744465)) (leaf 4588001)) (.fork (leaf 95115071037453) (leaf 57826173))) (.fork (.fork (.fork (leaf 4407775) (leaf 871577492225609516479219892256)) (leaf 57269049)) (.fork (leaf 473846227747) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1257824460501553204927940493436)) (leaf 66526426865737)) (.fork (leaf 44535388905489) (leaf 53401953))) (.fork (.fork (.fork (leaf 4325757) (leaf 34637770743847)) (leaf 470758843163)) (.fork (leaf 46734143692805) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 64328745918563)) (leaf 58383297)) (.fork (leaf 53823291506) (leaf 4260119))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 57731139264581)) (.fork (leaf 55401045) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 52642485)) (leaf 1247920940039705215139034103928)) (.fork (leaf 53330676293661) (leaf 4391243))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 99509896421429)) (leaf 4505997)) (.fork (leaf 119307280507029) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 140204578889967)) (leaf 130306960629957)) (.fork (leaf 66526426865689) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4571561) (leaf 55531042086981)) (leaf 70927023808625)) (.fork (leaf 4243763) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 46574649350)) (leaf 35737953542169)) (.fork (leaf 57662313) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 87421711769627)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53025075)) (leaf 56892171)) (.fork (leaf 464449839883) (leaf 12645390409731))) (.fork (.fork (leaf 31339772813353) (leaf 18143888220177)) (.fork (leaf 139100905971885) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 50064736314)) (leaf 52229017165851)) (.fork (leaf 51407077454) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 455724622579) (leaf 643)) (leaf 4489727)) (.fork (leaf 105015642808479) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4555241)) (leaf 121510330736837)) (.fork (leaf 53332689936415) (leaf 4424081))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4243805)) (leaf 106115691372703)) (.fork (leaf 35737953558581) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 438945358537)) (leaf 4440573)) (.fork (leaf 1124119076801860423673539772486) (leaf 4571545))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4292941)) (leaf 87421577486363)) (.fork (leaf 140204713140347) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 68727732084829)) (leaf 653)) (.fork (leaf 53332555767837) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4424109) (leaf 4325717)) (.fork (leaf 35736342732817) (leaf 70925010280481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 70926621089889)) (leaf 139103322218701)) (.fork (leaf 4210971) (leaf 58384695))) (.fork (.fork (.fork (leaf 4227393) (leaf 4374849)) (leaf 118209782210711)) (.fork (leaf 583) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 85221748859011)) (leaf 673482905652376172523805573128)) (.fork (leaf 136905775308983) (leaf 4342033))) (.fork (.fork (leaf 49796268086) (leaf 85221614641283)) (.fork (leaf 114912858284177) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4292989)) (leaf 136904298930377)) (.fork (leaf 48051224604) (leaf 55990941))) (.fork (.fork (.fork (leaf 476933612333) (leaf 931005867666333557036501762104)) (leaf 24740957888517)) (.fork (leaf 85214231748619) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 812149115899509319876720754696)) (leaf 841863303177095435342177665044)) (.fork (leaf 1158785629363652716749034520660) (leaf 54319569))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 1010224360840251973481186525208)) (.fork (leaf 141304358985975) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 95110776004621)) (leaf 827006209981051255601953816590)) (.fork (leaf 4292909) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4555261)) (leaf 4424093)) (.fork (leaf 123709622509721) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 469148033815)) (leaf 141303956283625)) (.fork (leaf 50601672770) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4440523) (leaf 53975463)) (leaf 114912455598217)) (.fork (leaf 4538821) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53286355050)) (leaf 4260193)) (.fork (leaf 4342103) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 42145980485) (leaf 110512261243017)) (leaf 89620063739907)) (.fork (leaf 58384761) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1247920940039705221737177874552)) (leaf 85214231765019)) (.fork (leaf 31339638497305) (leaf 55417431))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 55024167)) (.fork (leaf 615) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4440477)) (leaf 4440531)) (.fork (leaf 469013799703) (leaf 4276579))) (.fork (.fork (.fork (leaf 4292893) (leaf 464584073995)) (leaf 846815668756404478836625424406)) (.fork (leaf 112711552868493) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 15971647750865510403)) (leaf 141304224555201)) (.fork (leaf 68727060930605) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4292987) (leaf 841863304062557166928214392852)) (leaf 136904835915977)) (.fork (leaf 56531679) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 70926084087889)) (leaf 1138976170883411369896697167948)) (.fork (leaf 1134023806189555049689116655690) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1188490447982663666200514658400)) (leaf 4309293)) (.fork (leaf 48934106505241) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 53332287234073)) (leaf 55056939)) (.fork (leaf 4358441) (leaf 4456937))) (.fork (.fork (leaf 67626206978075) (leaf 26941189365777)) (.fork (leaf 70926621122649) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 134702859460661)) (leaf 46732801122309)) (.fork (leaf 42334217707533) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4440525)) (leaf 56138415)) (.fork (leaf 58399683) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 445120127705)) (leaf 629)) (.fork (leaf 911196409186092210184164016208) (leaf 4456873))) (.fork (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 86322065875085)) (leaf 4506063)) (.fork (leaf 4538783) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4211019)) (leaf 1005271996146377638875499642902)) (.fork (leaf 647) (leaf 133))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 99517815234611)) (leaf 792339655980340863884071403552)) (.fork (leaf 55530505150469) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 23641312026627)) (leaf 861672762837928402911926845468)) (.fork (leaf 4374813) (leaf 130306960662733))) (.fork (.fork (leaf 4587973) (leaf 4424117)) (.fork (leaf 141304358772929) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374839) (leaf 62127843434573)) (leaf 4522397)) (.fork (leaf 673482905652448238364382035976) (leaf 4440517))) (.fork (.fork (.fork (leaf 58384681) (leaf 58384705)) (leaf 123710025162911)) (.fork (leaf 56908557) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4563499)) (leaf 114912858317001)) (.fork (leaf 4489725) (leaf 4505999))) (.fork (.fork (leaf 112706183635021) (leaf 68725718491165)) (.fork (leaf 940910596906454227163330347068) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 42334217674757)) (leaf 120407194820635)) (.fork (leaf 1049843277800734667185862017064) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4374809) (leaf 70926889590881)) (leaf 35736342700049)) (.fork (leaf 665) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4366867)) (leaf 4571537)) (.fork (leaf 631) (leaf 141304358985967))) (.fork (.fork (leaf 4489697) (leaf 123709890961617)) (.fork (leaf 4407703) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1049828770395719859609753681960)) (leaf 645)) (.fork (leaf 123709085573265) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 113810124972175)) (leaf 4358453)) (.fork (leaf 437334549187) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 53221707)) (leaf 4260161)) (.fork (leaf 140204578660475) (leaf 4440565))) (.fork (.fork (.fork (leaf 43756789853) (leaf 106115288703129)) (leaf 122606218076311)) (.fork (leaf 4391247) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4489645)) (leaf 105015105675311)) (.fork (leaf 444985893593) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141304224768237)) (leaf 1138976170883411369896696709196)) (.fork (leaf 48856629288) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1109271653573455062323789299776)) (leaf 4407799)) (.fork (leaf 66527500738601) (leaf 4243757))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 1109271653573446052925511303232)) (.fork (leaf 4309317) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 139103322218709)) (leaf 48934106603603)) (.fork (leaf 53205321) (leaf 4473289))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53332555702301)) (leaf 671)) (.fork (leaf 16079734143533146123) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53332287348821)) (leaf 53330676293649)) (.fork (leaf 131403384741935) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 122) (leaf 4276581)) (leaf 141304358985919)) (.fork (leaf 1267728283084202655529647472768) (leaf 4211039))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 14844950634499)) (leaf 639)) (.fork (leaf 827006209980988204657079271438) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1129071441495734758279226654792)) (leaf 732911280207620468745741565960)) (.fork (leaf 4325725) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 121510330736797)) (leaf 52231030431771)) (.fork (leaf 120406926319643) (leaf 57252663))) (.fork (.fork (leaf 42682916941) (leaf 139103053717709)) (.fork (leaf 1010224360840251973481320841240) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 124807791796355)) (leaf 99509627953173)) (.fork (leaf 1119166711812874212685653246020) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 43433863536647)) (leaf 53332287332425)) (.fork (leaf 53331750035473) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 16084304263614980227)) (leaf 4358525)) (.fork (leaf 1079557465668652625655670014100) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 473711993635)) (leaf 673482905652448238364382052360)) (.fork (leaf 635) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 140202833862863)) (leaf 4555181)) (.fork (leaf 4276505) (leaf 4276553))) (.fork (.fork (.fork (leaf 435992208065) (leaf 66528305913909)) (leaf 139104127393965)) (.fork (leaf 841863304062539150880236142612) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 72018481422339)) (leaf 101717107974313)) (.fork (leaf 123709890896077) (leaf 41743278143))) (.fork (.fork (leaf 4588021) (leaf 172)) (.fork (leaf 434515632827) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1163730740281207899548793618518)) (leaf 40669405231)) (.fork (leaf 123709622509781) (leaf 4374825))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 47380054034)) (leaf 118211393167559)) (.fork (leaf 861672762837928402911926845516) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 649)) (leaf 4473241)) (.fork (leaf 44535523123217) (leaf 463107498759))) (.fork (.fork (leaf 4391269) (leaf 43488321625)) (.fork (leaf 4424161) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4358445)) (leaf 4456961)) (.fork (leaf 64328477483107) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 123709085573321)) (leaf 55433817)) (.fork (leaf 70926889525345) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 68726792429613)) (leaf 250)) (.fork (leaf 4588027) (leaf 5014111))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1208304440598833875863278518376)) (.fork (leaf 58186665) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 139105067032699)) (leaf 4506061)) (.fork (leaf 1252872095844639916863203786938) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4538837) (leaf 4268551)) (leaf 911196409186092209084383756336)) (.fork (leaf 4506031) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 105014032031887)) (leaf 114912724066449)) (.fork (leaf 117111747322053) (leaf 466194883345))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 980510172086854270676569718796)) (leaf 35737416605713)) (.fork (leaf 61026049810471) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66528037642341)) (leaf 56171187)) (.fork (leaf 4334095) (leaf 4555183))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 633)) (leaf 136903762026697)) (.fork (leaf 4424105) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 55040553)) (leaf 70927023743073)) (.fork (leaf 641) (leaf 4440469))) (.fork (.fork (leaf 136901614280873) (leaf 990414902064898750246649135120)) (.fork (leaf 69825364418591) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 911196409186092210183895384112)) (leaf 95111849811981)) (.fork (leaf 105014032031895) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 120406926254107)) (leaf 4440493)) (.fork (leaf 655) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4342041)) (leaf 851768033450251791294591041608)) (.fork (leaf 128107132035271) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 140204577906811)) (leaf 15976151900248694787)) (.fork (leaf 86322065793051) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 123709085556937)) (leaf 4342049)) (.fork (leaf 4530727) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4456857) (leaf 140200551833759)) (leaf 4407803)) (.fork (leaf 121506572230797) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4260209)) (leaf 42336097181701)) (.fork (leaf 4325697) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 53565813) (leaf 141304358969537)) (.fork (leaf 4407759) (leaf 70926084202577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 55237185)) (leaf 464718308107)) (.fork (leaf 453979579121) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53762445)) (leaf 85218258313243)) (.fork (leaf 4473335) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 673482905652448238364382052364)) (leaf 866625127531766708720460546126)) (.fork (leaf 53330676293663) (leaf 4522489))) (.fork (.fork (.fork (leaf 450892194535) (leaf 112705378295877)) (leaf 54335955)) (.fork (leaf 68727329169461) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4243741)) (leaf 62129454227497)) (.fork (leaf 4522423) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 57285435) (leaf 4571567)) (leaf 46440415236)) (.fork (leaf 4358501) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 117110136348821)) (leaf 53942691)) (.fork (leaf 4432411) (leaf 53328528777233))) (.fork (.fork (leaf 69827243728991) (leaf 117110136316053)) (.fork (leaf 66526426767385) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 35738356146207)) (leaf 911196408632676376074215096368)) (.fork (leaf 461496689413) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4260137) (leaf 836910939368709853920291733522)) (leaf 31339772813337)) (.fork (leaf 59928820162629) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 577)) (leaf 985462536780692576485103419406)) (.fork (leaf 4235779) (leaf 4456929))) (.fork (.fork (leaf 138003407790235) (leaf 136905641074869)) (.fork (leaf 134705007239381) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 454113813233)) (leaf 4440557)) (.fork (leaf 1247920940039705221736103870584) (leaf 44025258081))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1262776220732490710621275799678)) (leaf 435857973953)) (.fork (leaf 101716973658265) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 106115557138605)) (leaf 4596271)) (.fork (leaf 95117218521101) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 681)) (.fork (leaf 54494462076) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 26)) (leaf 53778831)) (.fork (leaf 136905775554777) (leaf 4522493))) (.fork (.fork (.fork (leaf 4424189) (leaf 124806046703747)) (leaf 18144022437905)) (.fork (leaf 4407711) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 130306155323469)) (leaf 114908697059469)) (.fork (leaf 4522451) (leaf 39192829977))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 657)) (leaf 1064700371882249584611865968782)) (.fork (leaf 1059748007188411278803332268172) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 61027123585067)) (leaf 4588031)) (.fork (leaf 100617059377319) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1158785629363652716749034913876)) (leaf 67626341195803)) (.fork (leaf 935920755438411884356153589818) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 46734412161093)) (leaf 4399639)) (.fork (leaf 1005271995260933923337441165334) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 70926889525313) (leaf 48185458718)) (.fork (leaf 24740152582149) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 35736342749209)) (leaf 58384717)) (.fork (leaf 4358513) (leaf 4588013))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4465183)) (leaf 54122937)) (.fork (leaf 458543538941) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 96211495673871)) (leaf 822024830477183337389646970892)) (.fork (leaf 141304358969569) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4456849)) (leaf 4325657)) (.fork (leaf 80823433846787) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4538849)) (leaf 140202833862815)) (.fork (leaf 575) (leaf 4522487))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 56515293)) (leaf 58384669)) (.fork (leaf 51132727140365) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 35736342732825)) (leaf 30238650343447)) (.fork (leaf 29138736029701) (leaf 4587991))) (.fork (.fork (leaf 140202833862871) (leaf 467805692693)) (.fork (leaf 5014110) (leaf 708149458509379421723259224078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 802244385921482852506127581188)) (leaf 4587977)) (.fork (leaf 47834058006599) (leaf 4424073))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 66524279119897)) (leaf 4210991)) (.fork (leaf 1188499817268455153417153937504) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4424089)) (leaf 51944013910)) (.fork (leaf 139103322218653) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 585)) (leaf 5218911)) (.fork (leaf 970605443289509498214958530568) (leaf 141303956283609))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 67626072694811)) (leaf 69827243532351)) (.fork (leaf 4473239) (leaf 56498907))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4489631)) (leaf 14844816416771)) (.fork (leaf 4243835) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 48934106112023)) (leaf 4456927)) (.fork (leaf 99509359501333) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 96210421899303) (leaf 742796666782183246296282071052)) (.fork (leaf 4309361) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 136904835670185)) (leaf 52822711)) (.fork (leaf 4473321) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4563499) (leaf 54843921)) (leaf 455590388467)) (.fork (leaf 101716972740661) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 30239724216359)) (leaf 140200686117039)) (.fork (leaf 124805644050563) (leaf 734096635537178628))) (.fork (.fork (leaf 4538769) (leaf 440690401997)) (.fork (leaf 58384647) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4342039)) (leaf 4325661)) (.fork (leaf 990414902064898750246514917392) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 7129)) (leaf 41877512257)) (.fork (leaf 4506055) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 1208304440598833875863278780520)) (leaf 95115071070253)) (.fork (leaf 52212482138) (leaf 4456911))) (.fork (.fork (leaf 120407060602907) (leaf 44532435656717)) (.fork (leaf 4227353) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4358523)) (leaf 57645927)) (.fork (leaf 4243837) (leaf 4211015))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 693292363247137775041065943048)) (leaf 4227333)) (.fork (leaf 18143888236565) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 21442020302851)) (leaf 58384685)) (.fork (leaf 99516339658901) (leaf 4456897))) (.fork (.fork (.fork (leaf 4538779) (leaf 30239724199943)) (leaf 4506089)) (.fork (leaf 52883652708) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1084509830141125496230477217846)) (leaf 45501833335)) (.fork (leaf 141304358985951) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 437468783299)) (leaf 4227357)) (.fork (leaf 130) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1049843277800703140339202981928)) (leaf 48933703852103)) (.fork (leaf 128106594902153) (leaf 24740957921293))) (.fork (.fork (leaf 44964896879) (leaf 1247920940039705221737177612408)) (.fork (leaf 767577834835439090877182820374) (leaf 84122774184073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 57072417)) (leaf 70926889607285)) (.fork (leaf 141304224751841) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4424173) (leaf 29139004465157)) (leaf 139105067180253)) (.fork (leaf 53959077) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 48933166964805)) (leaf 4358529)) (.fork (leaf 1208302022488926717672722595944) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 4473257)) (leaf 4522391)) (.fork (leaf 4309265) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 72019286745091)) (leaf 4530727)) (.fork (leaf 4440475) (leaf 4407751))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 54499815)) (leaf 4268551)) (.fork (leaf 4432411) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 62125695688749)) (leaf 4456953)) (.fork (leaf 123709085556881) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 123709622493337) (leaf 698225385127853240133640929290)) (.fork (leaf 53331750395977) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 53332690001999)) (leaf 4391267)) (.fork (leaf 4571573) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 53598585) (leaf 69827109511223)) (leaf 136901614280857)) (.fork (leaf 70927023611969) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53331750395921)) (leaf 4210999)) (.fork (leaf 4571549) (leaf 58384765))) (.fork (.fork (.fork (leaf 4424185) (leaf 47832447000599)) (leaf 62128917192781)) (.fork (leaf 4374791) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1218209169838954549289179250796)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53795217) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4407727) (leaf 119311441666201)) (leaf 4522465)) (.fork (leaf 4506001) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4440501)) (leaf 99513654485013)) (.fork (leaf 4456905) (leaf 4334095))) (.fork (.fork (leaf 53017886822) (leaf 69825498701855)) (.fork (leaf 35737416605737) (leaf 861672761804897222335639683100))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140204444672215)) (leaf 57088803)) (.fork (leaf 106115691372719) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4489723) (leaf 130304812884013)) (leaf 970605442699177659059233914888)) (.fork (leaf 30238247673863) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4522395)) (leaf 931005867666333555936184696888)) (.fork (leaf 96214716899371) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 38655893521)) (.fork (leaf 4210967) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 625)) (leaf 45631544647683)) (.fork (leaf 58384725) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 85218258296859)) (leaf 121510062301261)) (.fork (leaf 35738356211759) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 46173003905)) (leaf 452368769771)) (.fork (leaf 4276535) (leaf 96210421866511))) (.fork (.fork (leaf 54663675) (leaf 96217938927759)) (.fork (leaf 457066963705) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec64c18b08975f19dc5844bad86522c225d5c7d316112ea62698b08974f05fc5844ba585262c225d1cb090e7e2c2a5d0cb09103a2c2a5cfcb090a022c2a5cecb0903722c2a5cdcb0906c22c2a5cccb0907e2174a5cbc65d00d12e5646d8b089727176c5844b91851e2c225c7c65d13152e3632e853e971719741cb4b898d462c2a5c3c39b16152e160228b0a9707254c5854b818c8e2c2a5bfc30516152df6585802b050128ce5198b0a96f72c2c33e828096f3245c5854b778c2a2c2a5bac2cd16152dce3bf8b0a96e311945854b6f82362c2a5b6c85116152dae29d8b0a96d307945854b67872a2c2a5b2cb090d122c2a5b1cb09066e2c2a5b0c7e316152d7e58584df16112d76585826916112d6e585872116112d66584841316152d5e58580b516112d56585892516112d4e585861d16112d4658582d716112d3e585895d16112d36585826105012d2e58587150501283e5078b0a96932c2c1388b08968f10745854b45817a2c2a5a1c92f16152d063158b0a967f0b9c5854b3d8f162c2a59dc65d03852ce630884d10a3a1bc411d8839028e1f4442c83ff00cd2cde589811e966b004c58cc34909652c06580852905892c363ab8b0b146628bc5864b1f963e2c6426d87db123602bc2a0894f160d2cce0e08ad9045a077a598cad9165b20bc44681de964f2bf44bb8a5b14b209240ba866916052cbe58c89f113de27a459789ef13d22c9c13a8a8f15262cb42e34b2f92662a4454b82750b8e1a040574b2d93721a041118b2b92362ca62a0894e964f2c6419780af0e261a042a085c7129e2a64592c22313712c8e45d85bf04ed26e647289b9136626d4432848100e210da4dccafb104a038c3a1807110ca26e42404b2184ea2a3c2e34b1f8c322c660f58b1d8f5a088c4728b1b163a26d44dc8b18963b2c7414c86d90f5a0c0c111893300e229d42404b1d81c610dc4128afb1366219258dc9b713762c6657d8865162f1d0c4124b1585720e142074b13880e0cbc07e86f512de158406388cb01b62052587c82f0b0a22343a68b0e96230f4c2404b0f871e2b540ef4b0d844a015a584c8e116112c2e2f08b098de60f9a583cb0713c627ac13a8a9112652c1e2e38a8f152e09d44f28932960b0fec52b870696070fec56f87069603242457fc8a115fb25dc18e4afb8cba156a57cc66b09e52bde3e384f295eb22942794af38b4613ca578c24f09e52bbe37e84f295db0fd42794aeb8a5e13ca574c38909e52b9e4a184f295cb082c2794ae389e60a0c0d14ae189e6202c0d14adf89e60d540d14add8aa6174a56dc7390e5d2b6639785c908512b5e39780c308512b56397879108512b4e27981bb019d2b462798365019d2b3e2798017019d2b362798999019d2b2e3978735069d2b263978431069d2b1e39780d5069d2b163978813069d2b0e47d85d295830e1c2e94abf8ba600c41404abd8ba624fc1404abb8ba618dc1404ab9869e024c3974ab7869e241c3974ab5869e180c3974ab3869e0adc3974ab182b2033a557c88b019d2ab62c180ce955708ac0674aa98dc2033a553c36b019d2a9600e80ce954726740674aa18832033a54fc0cf1256201a54ec0cf05c6201a54dc0cf08fa201a54cc0cf10c2201a54bc0cf0aaa201a54ac0cf03ee201a549c0cf0756201a548c0cf009a201a547c0cf12ca201a546c0cf0e760d3a545c0cf01b20d3a544c0cf10320d3a543c67f0ba52a1619685d295071f642e94a81869e13640674a7f869e22d40674a7d869e16d40674a7b869e04ac0004a79869e15340004a77869e1aa40004a75869e0e9c0004a7388ae068a538c1db034529be4a481a294db18ec0d14a6b80ca068a534c8d50345299e14481a294cb1ccc0d14a63885e068a530c1a3135613ca52fc1a30d3213ca52ec3470345296e0d1827909e529660d1893909e5295e0d1879509e529561f0828094a702041404a5191e60a02527c5f105012936156828094971d6c1404a49832a10a2523c8c5085129162e28428948709cc2144a418e4a10a251fc4290ab21cba51ec1f9085128ee0d18125100d28e60d18857100d28de0d18547100d28d60d181ed100d28ce4c48280946305841404a2f91220a02516c58b050128ae118828094530f7c1404a2791de0a02512c5ed0501288e154828094431d541404a1f8502018c2e94a1d8bae0a0250dc281050a174a50cc2810856174a50bc281101a174a50ac28109ee174a509c2810352174a508c2810d2e174a507c409050128362718806941710544034a09816e201a503c929100d2816310880694071aac4034a0192c2201a4ffc651100d27f6187880693f7201c37480ce93f3201c03e80ce93ef201c47880ce93eb17bc40349f3900e1d6406749f1900e03dc06749ef900e146c06749ed900e0dd406749eb900e008c06749e9900e25fc06749e7900e0c8406749e5900e1f2c06749e3900e133406749e1900e11fc00049df900e04c400049dd900e218c00049db900e155c00049d985020bec2e949d782960a024eac87d0501274e2ba828093a3087414049cf8d9e0a024e6c3c70501272e00088dd100d27260008291100d271e0ae8000938b223c00049c38dca00024e0c01f000126fe0008841069d26f60008799069d26ee000886f069d26e60008569069d26de00083b9069d26d60008061069d26ce00088d3069d) (q (ReplayFast.packedGroup 6 0x15ea68dc171149e08a268cc7f716b206cc59d84c70541345e48586c31439345603a8d138aca1222688c4890aca1e3a687cbd50af134363d083e29667273435b4b03858a29ec1468b2f16061b3422885371326028c49087d1166620e446086f11a171e244b34b2f965e205462c80fc9a131bc441c4d07941e080257fcaff0589341632e81e896672ccc352884c9607296452d8b029a0711645ac860a99d32f4c6744b2193ce27b459080fd0dea25bc2b080c71196036c40a4d01889613942c88629075933fe0718437104a21944d98afa9807300c67ecb1518092cb653d8ad9194e0a3419e81150e1219d42258591075a18a420d84e505ee31745964cfb8dbe0eba67cc53704352ca651f8bd3169625c409d890b10621a4459d8b5f0fed2c9e2288a351472296452d8b271606181413f809f1706069a630cc610b352c86197891b0e261a045904b1b949a0dcc0734b2b95862f643fa4c07964e301c1624b0795862f644614a9d953e2a7454d8a95065e2c1c595888304ea2c6c3898b29126533de02e8b5b0f7d33d65e681170e8a1eda62cc0db18b133ce626881499e311bc1af4cef939e17943db4ced979a2ad455985cb19d7305c4014ce98f562c42673c0530fde161a672c425173a2332671cbd30f56337266fcbd916f6337a670c7750bb2043266fc82716e2157266ecb991006305c5914cdb97a2043266ccbcd144a14e40b64cd790f61cda66ac2490c09334e56185c302661fd264dc86b1935334656183dd0f72064a667cbd915861fd2666c34910012c5656f83fb162a0b12665c3af19931b7c1754cc782de32b2622cc4517492b2e42c8b9306961a74001835105b6249c13588bd01a207643da80b918c602140f98be702f22b2a64dcbd9158612b421a8c9a98bb21342a28c5d081d31b62108c6d068532be5ea8cae998b225c661c36f014d31765718c5c97ff2e4c42c85f498bb317452b8707058a2ffc660c38504920ae265fcb8713592c1622883f30b421f0c5824cbd97c207d265dc78311f132e657a8586996f1a941164cb58de203e2587cb0f09c932ce15d800914b932c641784e4995b2b0c6564caf8f421dea656cbd90fe932ae647840f0a8a2132654cbe906a5329e56c843f18a6077a652cbe91359328e51e8a5d0c5a15940d64ca189c206c264fcbf90df532762c8875f042931c6638884c993712e461685c29933205439e84ec95fb027c1fd8afd0c09325e3688ba4992b14c41a480b099272cc42724c9188a21c1c3e183f2991f131412482b9070a0b1263fcc030b0a10fc19e86290836139417b882f18fe1b8a646c46d157e0482626c4ff1899312e0cd8c4a963f090c58f4b019602179a629cc5309512c0e2628b02991724844c982c4990332044b14c89851a14dc3664c87976a17d44018c858f6a320e237800294df2fcc33c8a6f0399320620b8c47119d31fe57083fb058a21342d086a508a2264c4904c7d8fa20ffa63dcbe7159531e6219859703c531de1a4862298eb1144581c3f30b421f0c5814b8f97c21ac253eca7d171d300e60182c498bb31741624c678cea319a639c6a50dc531c6207854498672c7c121896f0ac230cc0634c319862232a637cbbd10892c465cc8b1098db04e402d889c96172f545854b09925a259a539ca7114e62c2e1e786d51616049c5844b0182b6314e6298b0104c931ae33a870898d316442254c6784b2019a57fc38515fe027a632c4e10ca9318e4a38ba30c713186210813900b5317e1b7815e98bb2b841fd8b15909a2bf458a854495972a345658ad10355316e07788c098b3232c62bc6f5018e15844b74c558e9a1392629c123109931460af836f0681313e0ea8ac0989b1734625c93703fe19841f48b1e98932fb43a088e30b81311e27081a4988b1b4409b810a988708fc620c815036a1cf43fe4c3f94be0ef261ec82b142a0a7261dc16d140e08f261ccc0d126530de37a881512de036c2b088cb018d30d62a0871304e930ce4658c3181b6205260bcc17135d30ae1a88c2b033130be5168bcd07aa08f2616c359026e219a588cbb510052c6e4de8b1116352c1e19786450732150448d87130d022c1a612cbd9184930ae45e81b698530d244d74c278ede2472612c16f0fe9308e0df882d124e1aec25c4c2186de0faa60fc8bd06b1307627084fc98371dbc0ec4c198d76219c49388bd105a0d640df8b9b0b85305e1a48012982b0d7c237800c982726bc608c34913412cae4f189e50b8e24cc3408b2a981f246c2a04c0d929e088a58fc527163e088c605ca77137130261fd82c515fa301e15c8384980b2ffc3834c0384920ae41c2840f0a8a2132600c4510b420fea5ffc9770cd12bf657e817495ff2bfc04a4b1d90aa2c725fec08d11fd2fee2fd82b097f31d842274bf78a46073a5fac37d00512fce4c3867a97e30cac3eb4bef89aa060a5f6c8b30b652fae12e870c97d3100c0554be7922a184a5f2c2cb0ef92f8e231811897c30e4c01d4bdf929618fa5eec2fd0f492f6e24e814c97b321fc2bb4bd784421b4a5eac3cd00d92f4e06f882097a3265c3434bcf866a1f825e6c8bb0b7d2f2e133871e9793062c5844bc78b762c225e2c71b16112f0e32e8212978319743634bbf8cba0f025decb0907ca174a5ddcb090112174a561cac316112ee628f8b08976f072c5844bb586f62c225d9c0251611) (ReplayFast.packedGroup 6 0x842572c1370f362b9264bc137192d2b0609b845315813ad609b88949d6704dc2d84eb1826e192a757c46f020a2b02756c46f01d53aae237858e9d5311bc4d44ea788de1fa2752c46f06ed3a8e23780329d4311bc1854e9f88de1af274ec46f08093a6e237840a974b0d240358ba49d330d2418d4e97869208da74ac3490fc93a4e1a482569d2303040a08a1c9d1f03041cf87b09a4b030416e8d249d1b03041508b3a9d17030449a4e89818218ca743c0c102f9297647e880f14b93a1647e80bf14792d8647e850316c13a0e47e8873143930fe47e8493187d3a0647e84ae9cff23f41134e7d91fa18c273dc8fd05d939e627d821f174939de27d876d158139d627d88b09ce713ec4ad4e7186de15ac5724dc786de0c1c6e34e6f86de130a736c36f030939ae1b7866e9cd30dbc1fe4e678c121e3451e4d798c120ce46bc49f58c1208d44fa4e658c120c243d84e638c121e8a730c6090661397e304885c9cbb18243074e5b8c120efa72cc6090e51395e304849e9cab182428b4e538ade0d5c52e4e518ade0ba451e4e4f8ade00545b04e4d8ade083c61f4e4b8ade216c6924e498ade20c459d4e478ade2652722c56f0e61390e2b786489c8315bc46c4e3f8e4e097c1684e3d8e4e101c2344d1d926618bc1cc815299ff24cc3178d1d19fd38ee3b7887115c938e63b788df174938de3b7852b15812a863b7826f154138d63b787a89c671dbc2164e318ede0632717c76f0c7935c64d88d709c5b1e7c61f4e2b90ea30fa714c145187d389e34f8c3e9c4b034c52e4e23835a2972710c41f1479387e1788b609c3b083450e4e1b891e287270cc0191af1385e0968d249c2b11dc6924e138f0a3492708c54f1a49383e2b38d249c1b12c44fa4e0b876e1ec2704c74f1675381e2878b3a9c0b017c59d4d658a2a3592701c4471ac9380609f8ae49bff0bcc5724dfd89222b926fdc5dd174937e61e48ba49bef210c5604df5873a371a6f9c9571b8d37c60248dc69bdf063c5504ded917e2a826f5c1c1118137a63e880a29bcf03f41974de5880e047a58fc96f163d2c5e2508b169a33220c58bc3d3162d31165f48c4502852ca668c8b2899372fcc64d4cbb97a232ea670cbd119c133be5e68cee98772f3461d4de397e625b25ffcbd117fd32fe5f48cbe97d72fac2964de197d200126efcbf300b137765f9831697c72f8c3b34ddb97a2243a6eccbcd1191375e5e685ca9bab2f343fd4dd3943e217a6e8cbe50339373e5fa85f29b9b2fd41574dcb97da12aa6e4cbfd00f5371e4fc87ae9b8b2f343db4bd597aa213a6e1cbd10ee937065fd84be9b7f2eec0df4dbd97f61caa6ddcbe90f3936e65f481429b6f2fa417a4db597e6197a6d9cbf30f7536c65e883e29b5f2fcc25c4dad97e625b26d5cbeb106536a65f583709b4f2f7c4b14da597be07ca6d1cbd10be936865ef85509b3f2fec4ba4d9d97aa053a6cdcbfb0b9d36665fd80ca9b2f2fcc4c24d9597a204326c9cbd1058136465f985209b1f2fa40d34d8d97be020a6c5cbdf11e936265b287dc9b0f2f8c2064d8597fa0e8a6c1cbf30cf136065f980269aff2f3411e4d7d97be1baa51fca3f0fed35ee5e6889a9af327e43f34d77979a12d26bacbcd0b2535ce5e6816c9ae329843b94d6f97c616e26b6cbe304c535ae5f187189ad32f7c3564d67979a06626b2ca6112f535265bd8d489ac72b345f7888098672b0c6194d61959e2fc43874b2597b22c92692ca331a492c9e5f48b269a0f2f4c6834cad976232b2669cbd919a529ce5ea8a7296232f4c5884b0d97b22c32631cbe918c533965fd8ce49a472f446914b9795122e5a59dcb4b167530fe5be8c3e99ef2fec67b4d0397a2340a6afcbe910122d7c27a4c2595863092663cbb1198d35765ef83ef032e23d26adcbe9146a28e45c487f9101135665f48a3514720d145a384f49aaf2b0c5d88c329aab2f8c489887903a216e26a9c147113220e26a8c71d1a99353e237859c9a9b293c46386f907b1352e5e885cb00260d7c1a4846f0966157c47c8aad0f7535265ec805704821572598cbd50ef534d65ea845e98b3316436685371a6930466088800994f329c19e86290836139417b8c5d1661351e4d08d4586921c2a6a1c83b1446337a6a0c49710721acc3784d3f81ca03cc0864d3d97c603fa67fc29919fd313662688149a770cf420d4c59902a316454f4d398cae34de04389bf8a3a30362688cf38c222bee57d83c519e52bee1c88a7b05192c5e58b8afa964334cc59085409a6734cc60689bf137134ce4de8d33126534d653d828c9a6734cc69a80cf11260d3a69acd35100e1f340674d35800222b41a74d339a6634d400085ab069d34d64038323019d34ce0678165069d34c62d3824b0f2634be5108bd3141e22dc5b485629a5b2fd416c87830eb934ae5fd827a9a532fd447b4c3397b2170a675cbd317322f3467587fa962729dc4dc822314f224cc4a78ab5162630cc234834316221c9a601ca5b14b2300a54ecbd10471346651f8b4b16b63462592cb7b01f6288c0fd4a9f81fa0cbc203811f153e2a745924d27875210ea680ca2316f61f241d4874703f6332666483d6965b29ec1468b2d022a296452d87091a02300c5984d019a0219d2625c0db189534964fb81f09a471bbc5cd88f89a432934336884b0a15347e51d8a35149e13ac2534d1d929e))) (q (ReplayFast.packedGroup 6 0x346418a8f143e2fbc6998c0f14f62ad42628b0318022c241b98d091c5238ac6f48ec51d923aec6448c3118ae3b747d08b1f1de23bbc1678bf51bf631f27d6ced318b53eae68e8cb51f53023c6ec4fa7965a15cc581813d19323e0c6978c6c9f4b2ae455a81031a6935861b98e269bf713042854fa194f62c246848de919122ae455a8fa117f220fc0818d37189606bc3b18dfa9f4334d46978c4a9bf722dc5854f3797662a945478aeb157a287c5668f931bd62fbc55c8ab315ae2ff432685eb1c7639c434782df0dee135c79b8dfb1656129441486dd16ca1e5c24684430ea23e846388c931f2a322c5828a2715d6287c5f78acd100a389c6008c0514b60ea4584874701ce34240b3860118fa32d46d08d3d0a663582582c4c516093e8e7698c5a9f43323c7138c089f3f3e4c7ca8f9b18062c227ceca8f181e3dc46188e3d18ae039476e4f9b95b23e5e6298ed09bc3378465f842313c12a467c18a911f2e31b27cccc711862323c58f8f97827a34ba7b8cde71862315a699cd331ee226dc4dd8ee69f2b3b3c56c8ed2996f2c54638802115fd37ae6f58ad9196d3e4e6858d391a122cbc6f48f809f2324f42628e8b180233540108b7f1c593e3e0098b190d2a39a47c6cb91151e2a747b38a8a9f172b646f58cb715232a446454f899ef226344f889ef13d23dc47c3ce3d1dbe2a3c76d4f85947628d47b28ed49f0727c47b78f709f0329ec6444a8b9722368a7bdcf7b18112a264f48f7913e227bc76d8c351ee129fe7bc89ef13d227ec34e8c291906004c3da8dd7164629fc54185ff1db62a8458e8a8915162a727bfca5b14b23df666a8afd1ef72b7c6024f7194f23dc253acf6f18ae30c45968cd699ff33fc53a862f0c8a054a53aca7513713de63b28c611eef2cb42b98c989eeb27c44f48b2d181615cc68e8c99189a31843b2898c9ee72e445438b1119c61a742bf8f489ee330e46054f6f981e27bc4f48de71edb3d8476e4f6b975e3bc27b4ca8f1db638f45c88a9d1b463d9e4888f269ecb055c50d88889ec72ebc123823f1de2304c5954f61951e30d27afc9f313e21ada548ca5b14b2131463a4a9395262a4461c89b89ebb1d944f78edb1bca27c468e8c0a95972a143318b229a972fcc6a54be997be2fa45654c8197be2e646404c2393ee2eec6114c8797a62e646434c1997b22b0c60c4cdf8afa2f345168cdf19961eda676cbd319d933765e98cdc9a330154240886512660e6468c4b1780aa1204432862f00822c5a686cbd117563432671cbb519c53d6e5bd8bd906fe1572617c9cf185d28fe5a686df001e28fa7accb4d0aca268c51f4c6f94be04dc4868c6e9ba711bc1708dd29b130d244c88d889eaf2d3447e835b147d2d3e5a788fd0a92193a6dfc9f709f60a7c6df4f55969e1824025864e9ea72d342b78691147d3d465a7856f074a193a7a7ca5f0ede11546374f4d8ede1a0c6c44f4b8ede11ec6e94f4993ee1dbc4168dbe9e8f2d340d98a3e9e8b2d340d08a3e9e87297c0838c6e9e83297c15e8c6e9e7f297c04b8c6e9e7b297c3038c6e9e77074c6c44f39805e362279bc12f1ba53cd63c38dd29e67189c6e94f3193ee14346df4f2f93ee1d2c6df4f2d93ee03b46df4f2b93ee10f46df4d1f8df2275468f4c2b97a62edc5428b99179a190c2458837185609f2668cbd919a13ca65458bcf058d3c9e5458bcf02253c965fc8172958f2f7456382549e472f7456387029e43283c5e986be9e3f283c5e989709e3b2fc456780ac9e372f740884f1997b6035a78bcbdb102d2e3e51d8b8e997b28ec65e4f15946a2fbc3ef4f13946a2fbc26e4f11946a2fbc1994f0f97e228dc24d49dd979e27744084f0d96f62f6435c4f0b96f62f6402b4f0996f62f641d84f07941e2f4c4b84f05941e2f4c2b14f0396f62f640fd4f0196f62f642ae4eff95162f3c22e4be797ce2b4427c4efd958e2f742d44efb97b22b0c2744ef997b22b0c4614ef797b22b0c0c94ef597ee0da2779cbcb14fe12ea778cb9917a6200a777cbd3173213c2776cbef159a05425f0cacd17de1b5a564cac917c22b4c3914eeb95922f84569826c93c32f9c4f0893a94fb2764237852514f92e5e5a4834904322e5a774cb4909f605245cb4ee780aa120443286451a313b965a4876f0d962e5a771c9d90ede0e0453e4ac5969215c45cb4bc197b62b145e04bbf97b62b145df4bc397b62b145e14c4b902a312c0da4b1f86862c7c06385609dc306d440d87fc9dbf09d439385b708d12c7613a87270e262c72626c2750b6e047a660ccc1058934ee1c780350e9a1fc2580c38f05ee2c0469d4c5598aa0e3a62dcc5b071d34de17b84971a6e24b40274c0d85ee10fc69d4b0996120bda69ccd3905ca0bda4dfc9bf0476051a65ac215196a303267cc28d0e6e33e46264c6b851a31ac08a4edd8b8e03f43404edb805a171a66accd5013d3b6635984969daf1b240338afb13020ffa76ac6c91302028a679ccf3064e1b2263ec06718fa2bea65bc84d196e077a639cc7310993b4e44681de98a7314c0ef4ed1806a10fc3454ecf806a20bc3f84a3d8dbe24c451e4a1d8dbe15b450e4ecd8dbe25643d84b3b8dbe110459d4ecb8dbe0f0a764c6df07ad3b1e36f80469d8b1b7c3c94ec38aca18b451e4ec18aca03c459d4ebf8aca081275ec5650ca53aee2b282fe9d7315941294eb78aca) (q (ReplayFast.packedGroup 6 0x288c41d8f089b033f8c468893d1b02177c5068c051e123c346008a1516b6389a7f1c519063e3f866028c009fbf04f46898fd70f1e3c2a7eec6af08753f6e08b8d749fb320dc6404fd7898a146418f8c749fab3d3c2778d98937b34744db89bb137a2c5a608cc531a752a4e5d9883f0bd634ac6088a929fa7314c62a4fd1944a045c6bd4fcf94560fe42854fcd89d638127e5cddb1f933ae43c74fc7848e3bba54bcf8318ae3104596857295333de44c689f113de27a458e8edb15322a5c54789b91dbe30e27e2cb411b85311630d85191c4d3ebe5db8eee9b3f263c6ce4a93896e3bea58ece3d15262c72729c37f1e0539565778af71bb92bce57c8af31bb93ee654d8e7094232c7c5da87ab156a337257dcac1036d3d866f38d33181e38f476e88e71ec133f63e481c719f931f663e8d090c522c241d68c5918d2319a59ccb3915f52cce53b8c89164233e45998ee714f230e44dc4fc1862a2cc2760ccc316613eee5b78f049f87322c6394de1970e37827b7cb711b292cce5908b7b18b229e46078b33127a0bac241878f191e3b1467d8e471862315c6f38f6f1eda34e46388c9316123f0c4f289e3139e3b7461781711f7630c462b89cf13ca2cdc7b68b211686346429c8dc49f77392c7d38b151f76273c4f28d0918e229ac5f78be5156a199418c8f951e2231f47de8ec11c793eee6e285390ee23eec35b4fc3981e30c462b8f6d1bce30d45478edd1f8624f409a848305d63b1467d878f1d7239f42fc8fc116e62fec6188c57181e379c61a8a8f1dba27ac5dd8d09166e3dbc69c8deb19162acc55a8ab71eda3afc72384c51642286c50889d913a227346798d191076045c7df8b151f72395456f8add192237dc6148e53138a263c7338d7918962e045388ba91f5e367a729c3a903893ee66008f9116fe2fbc7dc8e3d1722394c7a4869c9ca72ed455a8b131dde25345fa8d7518fa37043e084451e293f0e1758cfb022e3712599cb33181e30c462b8f6d1e162d5c5ac8fc318ae3db47b78de7151e30d44e78b7b021203ec4538dc50d6a25a47418e4b14d6394a7e1c83b1db92cce7848f6d1862315a7d3cdc50dfe3ec65b78f049f7b1e0c5da894d1de2311c64184850f6a36b45568cba9d833ae45b88ddb1b8a36544e187ff1d821ada5f4c28b17d13ebe5fa8eee9f8330c462b8c0f1bce30d45478edd13d6342459b8f6f1a7237ac6458f6d098a2c8466a8fc1181e30c462b8f6f1a7237ac64584c519aa379c61a8a8f1dba2eec6848ab915663db45ad8b6316ce2dc46258e3d17223ebc6008a571922040c5268e4d1f7a2fbc5c8841119e63ec47d34fbd937e2f1c0948e391d7610045798fa49f833f046f58c8f18e2322c52b8c911f7a27ac61a8b3716423ee471e8b3317222fbc6848fc317222edc5dd8ab915662b5c5e38129188a38e464b816b071a3cbc6d18a87129a2f0a7e1c9bf0f0210447ca8cf305b20a9c08b8a8718462f946ba4b33962a3c1408b8187166637127dec1171b8a286c7268b851ccd3f0660081171b8a27644e889cd19e6346456e8fc11bd6322c2628cd517762acc55b8bcd176e3ebc7de4fc1962a3efe0c38f049f7b38dc7da4fbb9696345a7dcce47022e27ac7db8d751b8a2cfc5a089d11a323c540c880a91a053ede4f58dc51bb627340c88d189f6b2ad448c869d1f673bc477782cf17193ec65438f489f5f2e446f58c8f18e2322c2628cd517762ae45598adf14be2f146488ba5172237ac6458ab915663d047ca86650bbe36045f78f2d13b235fa6fdc2d912d6040c1538fa51986225c0cf8d0d174634aa7d3c4010cb63e9275dce3909de34aa7a0cbbb19aa300414b822f178a325c5d28f41157e3cba7b6cde7181e10e41ea8f6c9ab710e41ea8e2b9db630d27d5cde5131a3b6c4f18c4c9dcf26dc4dd8ee69a73342c69c8d091bd23162655c84b1e8930fe2de8c3e962b30c458f4fa197123d12581c9d5168e3812653c629194e300c6494abd9a1232d467981d118f93cde5758ad717663cdc619868f1e962bac5668bb31e6e30cc3478e3b096e2ae45528abd156638e45e389a11a8a00346418cf1151e2afc50f8f931a66303c6058a7914f62ad43a086dd1606300c6388c8f027a18d44028fa1160631c46478bb315d62b3479b8c330d1e38ec55c8aa5157a2acc71c8b65143e2fbc6b08b149f433e6c7cf8d09137e37a46448f711862379462b8edd13d63e8458f8ef11dde0b3c5fa8c7d19561dac18c8faa99573b3c5138ad915ae142c6298d3b0ff22b647698cab162a298c7a24b038dba1d045668f931f2a2b347c98deb1916324c5d98aeb1e6e30cc3478e3b1342351425b8fa515722a9455e8ab31c722f1c5b2800d190633c45478abf143e2fbc6998c0f181629e4581813d0c6a033413f8d611c56130433286011ab618a41d68c69165a15cc75d8b0918822ad45978f811f4e319c41b8eee9d7729ec6848de9191230c26adcc571bce3dbc76e8de5161227ac7d54e2b992618a41d68c691f263e94596857315b22ad456b8e2b1f062cbc7c08c571bd231046a98fa71de23bbc1678c670a26356c7d14e2b951e2c244df8a7b161234246f48c8914c234cc6078ab51c4630c462b8edd1f422c7c7788eef059e2fd463e85131b161fe47614b03944e2bac5668bb31e6e30cc3478e3b096e2ae45528abd156638e45b289a11a8a) (ReplayFast.packedGroup 6 0x2c245908ab7156a40bc86e8b6f144232945b78a2113ca316453c8f011e0627f44ff8a0117fa41045f681ef137e434c68c81871e0a416c43450dd98fa0c043c18d2320822ab45558dad0b0e10d486a4f4da18e2a142ff8c8918b22b5c55b8ab515b22acc55c90751e9a17fc5428ab520ea2c548648d391bd62c245b790dd0bfe2a1455a9075162a2dbc51090c91a72414c1128ca521ad437663e848b0602376434a801319862c6481790dd127a04d417584830f1e13146478ebf18e23e546458fd71706395c8648bcf0f420be46258d37116e36745858b53117232cc51e80b314a239325c1cd2317da2ce430f8cd5170637041618a3ca1bb17fc542848b1bb21a54661902f0026333458c8301156a41d458a8b6f1442432469c90d71e0608945fe8f9518e2437430f8cb6a1bb323c31a813d144243246918bcf0f420be46258d37116e2c2c6838bf90e2e2fd46728afe9e9b33e45618bb1198e05bc856800d0d1e26841a08663091633c47508eab1d5a3abc7198c1b199a37346ea858711d21b7456e8ef515ee2bbc57a8dc705f207243e78c7b18c633947a650db951e434479f8c56a1b338f46994f4d9e9a38e265bcc7119822bfc65b817b1809435e2ff8a85156a41d458a8b6f14422b6455b8f011eb62f5c8178c4b04b635143d08cf11d423ab46f98dd90b0e062457b8ef4a0a72b6456b8f9518e2323c09e90531e0d43565778e3a994b04d41758ec5219a3c1a869c3451676381c2ea90d3194940be55c8ab517ae0dfc62587a117562cc2820c5ff150a0bbc6ec8c1d090a41048178daea1a72e2473350d19bce30d46995075976a41d2867c6a11e0543363068e66987338dc3474ee79dce30e2865cc89166d33fe53c8a7719fe279468e89b899ff32245908cff151e30d46f38f3f18ad33fe7738cfea19330dc7c150c78c520eb46348cf31daa342462c8b091f06315c6448c309e7f32246184f879ef226344f789e91f0d358e01f8ba31726358c79f50c5856635ca861ca4b18b52c0e0088b02a1832fcc3c18b91184542fe39688791c1609446c350bd993a42ee3bc8d72a17313246b950b794a63d1285ac8c714aa10441ec50b385aa383a858c4851bb93d8e5d88a830f56427c7b18b2b1f1e00346419092a15f283c09e8e1b03ae3c12856c5ff198e30546ec4b1b898a2c6c61e8c0109962b7c64850ab9246275c5278b4520ce3844475908b01cd42a615f843a9f43294c7d050a78c1a3e8a852d0271f45428e3b5843aa143043c7d1509f97622a0c221823f1f1e375284ec9011af1426e59f8e48a133183459450979aa637a2826cba7209942565ba8f049e3b36bc78e8ddca1271eac67485111ba942465bb87051e0d423e5a184eb211b2cec70a4f699ec63da2845c4cb06e632ca844c4cb0752039a843c5e91152365a842c61b14aa08a2841c4ad1c7542061ee84ad16093d0e21a8f42a0ff2aac65d507d8cda3022821d0431aad41ee43c8e64a0f328d451d822896af2d5c5aa8e1a9e1b323c7868c08a0ef2dbc78550758f5633aa839cacd159e37726b5c7790d5e35aa692cd25011541c62268d82a0df275c5118f0b1e122d6c5ac80fb1a4a38446598e2d94aa38b2709ce7d1c2530fe61f8e12a0db31d45178b7b1cfa39fc82f8f0901ce2d5c4238e82a0d72dc4780506988b63e8a833c71d168a392a60bcc171de13c762248f1ca0cb1eac66e4c75898a071c3e48c74988b29546225063927a3c2c7848b5b16e603ec7138f7ca0c31eac7b9505f898a28bc7858d49038e31d26afc753118e357a82ecbed0f66340c3468ed8a0b7071c3e48cb2a0431abc8138fa2990b2a2c6428b109af72dec360893d1af6229c3b89020a0b3330418f85191ef5415e5c882d9184541565148b6f1a91414e629860d1a7541463a08a871845413e5cd8f48a09b08fc5954fed998217ac2c48feca0972cf4707504996322a2a823cbc51e9d41166e38340a087307c797503da07a330281bcb7f206d41062ff84671bb236cc81fcc1d090940f6153822f1fd9407e80f8c40a01f275c807503b9f62026478050399a523bba7e9c84b1fa535c648083cb1ae140de3368e26997f231c65f5035984636bc5d181fd199a34aa819c805027a10ec1288f20983330646d75031972a0384611502f886a37fa816cde917ca1ef464e902b8ef235d2814cb9b1865409e525810f0875409678088a71b893fee7fd8da2a047132407350219e022d5c70d501f9a5e31b280eca252037045c6e250198eae2cf449189d71c2639f4809501789960dcc7f05015945e1d5c785501394462dc47855011811e3272807cb450e3a383a806c53919dd402e59e8fe8a013289c58d5007967e40164ea8fcca0070644681500196823dba64acc9518c530ae0478c2a9fff1f240e38fe09ffb39f44f48b3d16e2392c7858d4914ce29727fdcba31b313fe66018c5d16113fde6f48b091a1135de2658373106a3df2509c6af01cd35d66ba8a131aed3fd65708ae316093fce2de8fe49e1b2e1c7134fe5967a275c7074d81927a3f8c6c08edb186a3f947848f0d14262d647074ff19e1628a464c8c6c9fcf24f45718ae11fc63f9a7f6cfed18113fbe57e8cd51fdb295c6024feb931a3b7c71e89e31db53fa64eb89231c1d3f9e7f28a231e113f967f1893d144603ec7858c0516b62d646008a158166383c50d8e26941b)))) (q (q (ReplayFast.packedGroup 6 0x337a735ca87172a238c7a44f8f96ea34bc2738e7b1156376a5ccc82709ce3f2a7e4cb711a863f246704fcb96e23f2c78050dba1b62e646448fba9733436c5f48b9914f229dc7738c89164226e458b8c89165e31647c98ab315b22ad455b8ad7218e3e9c5dd8b911c022c4467c8f8f16c62ed45dc8bab162a39ac5118deb219a312c1bf8d2f1e0604f464584c5137539ae63e830117762e445888a870916341434a89a70026317c7358c211ce23d2471b8c771d2e12944148dcf1b4e35a44af8f23011e1fbc2c38af91a793e3e5118bbb156e2acc5c88b11150e34cc6078b2f1f262ae456b8f8f06021eac63e8b1516de30c462b8edd107643347808f0305362ff482982ef0e82308c7968dbf20ae07bc79d8ba49f1f288c5dd8ab715662e445888a87165e2c247c78d05164637545658be505de110c65a90d31852424c5b78c7d150e2e445dd8f9315722acc55a8ab71d262c646a28e95174a2a746d18bcf12222fb47b38d371a6a085c5fc820718923cbc5608a1f20a6207c5f585d1049a294473f8fcea127424c58a50d3950e2eec79686dd1bed34465b78a211a5e34447ad4fbb93c630c46998c571dba303a730ca8505de2c8a86bca2115b22b5c5b790a71e0d437e5428d0519e22ec40068b2a937730040108cd4993727ac64d50cd96de288c09a82eb1d8a43347834b179a3a26dc4dd8b169a0b122c5914f8f950e2e445dd8ab915662b5c34a89a700263e3c6618e711e9238e432d8fa51a092fa66448f399a663dc471e4b99a1b62e6464489e31a66303c76e8c3118ad2e6686d8c59218e2e646448e0097070f545c14a6b939e28946e28d7f0ee21f045a18b4b1466391c7258f4d1a2e29ac78850d9944a0c647ed4e0195722acc55b8ad717622b0c7d38b91150e43ac6698b111bfe38046df8e7721b239e2588ca8707a22b745608f2ea1d72a1c55c8ab3156e2b5c561800d0d1e26847578f491c722b7486ccf371a0b238c6c44ee79bca32247b84b999732322467c8a25218e2ccc8648c7d18b22ff45908a7914ee26e47738fa71a0a2a1c5c88bbb15722acc55a8ab715ae303c8648d39144a436452886c1127a43ac51e8be51862312c62b8bab1dba20ec7808b6f162a2534588869d0696311c6418e371c72330c56e8dff0cb63e9479c88e317d13416543874110d643025cccc8918b2431c5978b0919122cbc69c8a79164229dc4dc8ee719f228945998b991f4e2e4454387411e921aec7988f2b17762cbc5598ab717fa29e45908a7713723b9c6078c591d5e2b747388d0517ca0acc6ee8853196934166828c3118ad34167b690eb20b619625cccc0f14a21b0486c831921d5326e6188c571db93e9e61b90d0a1b330dc7b650eb944a3f6c76e8c3118ad436e8658c8921b643ac6188c571bce43646448fa719362f7c7d38cc71342351458c800d1d3a2ec44e789e5144a2f3462c8c8921922c2469c8b2114f22e645e98d05196e312c7cc8d2f027639ec35a90df13fa1b6c7ca90e3137e3d3468c831919b12e667d38cc7001a3a84641816f1762322461889cf13ca31648648b09164229e48638b1f17322ad45898eef17ea435c5d88cc7001a320c55a8eef17ea32842428c1f02de273c4f28c59161229e45fe8e6117fa2ec4663800d19062ad47778ad915ae32842428eab139e31645848b431f762d0c56c8ad7139e34e486986db1f2a31c46478e050d26314c69d4e619a32398469c90e9139e1b0418c8cd8a1d3323c6388f950db6434a86bd0d71a7237ac55c8ad915ae2f7c6638ca1090a003475589a117622b0c4e78a2516122d0c8748bdf17622b0c6528e05174a0d144df8bc71a5143a62628c8f18e2322c8748b43139e1b6c86f89691c92392c1a280b3137e30045c98bc9174943a67ca8ebf1f75435e68c831919b21ad473f90d71879326e8648c7d198e328424289a11a8a0034641868f176230c45128c591a72431c55a8cb71896439458f8f991a5e39ec35a90e71f2a1e0c64d90e91c7543ae54790d11e7e315a874c46707ba4372873c9cf0db619946bf50e5929a3daa871cb9303de368a7a6c3451c9139868708cb5056621e466c865900a2397c7308ebd197a36347a68bed21b9438608e859921ba07246fa4fbb9f7619644b48e5f1cc2392465e83451e9a26fc0f790dc9f772f7c5128d2906320b646b990dd0ef2047465a50c58ef2431286fc3191afd434e69c89cf144a2e0c6478c711f2a1f046bf908b0cb13e9e64489cf13ca289486490c719f22ccc1ea8fa7144a2ccc67c8c89219234e46f583d5170631d46454fa798fa28946448b2114f23e9c5fe8c31144a432469c8b1f176a2534589834b188e320c66184850f6a32dc6258a3d127a29443c190d319753e9e7d38d190a72061c6e290df1f613e9e5128fa7114e02646e28fbb21bf344c0284cb7862a32ba726c17b192129466f58c8f18e23e547eb8c8a947b2d9c7ad4b83939e289436083191afd32be55c8ab5195d3afe3268d28a1af2ad455b8bf70d5e161c2cc8cb49f4f27345b78a251e020bac7628cfb1f4d434e55690dc994b2d245c98e05068a26fa86ecdb305a636d27a6cb0917e2047429e8cb51a6e1de415982171add436e8658c8919fe436c6188c571bce43647a68c89218e2a1417790ad19f217fc54282ef1bb23074242801316321a546618c5f134e30c45088c592192) (q (ReplayFast.packedGroup 6 0x2ebc0b78ab520ae30a44d08b2a96372ebc0b78bd11baa00345954e639a32398c7e48c891f7605bc4f48d3921b637ac5598ab5156e2cdc62c8b09218e288470c813d1d12323c2c08c711916403467f85ff150a39146ec8be505de198c2458f95196a31f41fc8b1a9cc72c7c5d78e630bfe2a147a68c251c8a31f400689a1183e37646418ea11d563ab46a28be50cc63bbc2c38d29196a3bd45fb891310f22bdc7d28df518962f3c4c78e8f0706189465e8d6c9cc72ebc6448fbb02de2ad45e88ca920ae37540068b2a995305bc61489a1165527865b5833f1bb52c6e3578b1aa01b386473d86b514424032840c80508753ac64d08b2a97171b041048e051afe0de46ca4dd5956a320c74e8b8d1ed5415e5d7905695f332247dd816f15862cdc5e88c59162a2be467f85ff150a39146ea8dd909162e2c48c87111d3a38dc75890809c8b2b0c34a89a7036e33c462f8e372103307c2c38add1df22bbc6fe4a69967a288c47389d3147a0bac2418b3b0d26394281dca210276120c81d4f1193a62d2c4f28a331c8e392c7888a691b7f3d447274f1986da34da535cc8f18e1390635a8d1d1cfa28f257cca250bca274c5a58b3d14662dd457c8d2f027639ec7208e4b1c921ad44558dc514d636543b887ff1e32345a57ccb75144a17944e989b3167a278c68e8dc50dfe3c144348e7b1cb622ac7044f1994923c6268ecb3d13c619640288e5b1d7238227e4cc891f922a3c8688f3f18ad3f267e490db1dce2c8453c8d33181e326c68c90c71f4e2a1c55a8c5921922c245e88c3118ae3b7416481911a3a2be46df8d331f4e2be46078c3118ae3b740c890c7150e432469c8deb17a228840c38f05027a21a473d8d13098a323c72b88ab0f1e31c46a18cf91916369c62587631b3a2d4463b8ce11f3a2fb47ca908105de1d0460c8c7d0c9a0f6c66a4dbf963e36fc504882719f22ebc7a68da7159631f462589bf131e2d043a98fc507ee1c0472b8e591cca39146ce849916a6278472887f9195136fe57c8d33181e30c462b8edd03220b2486390c918b22c246df8d33181e30c462b8edd03220b245438ab521922c245e88baf1e9a369c5658c7d189626fc3b1898f16821d4c63b83f70e02395c72c8e631cca35e47228d9d093221e45398b5313c23c3c65987811b1d36fe67c8a231a8620ec49e81350f1e13146478d791d7231c469c8deb19162fc47e58d0316822fb44df88e31b7e23b403b829518fa33546158cb49b7f3e541778dad1cd61aea68ecbd11a3a2dc45b58cf91b4e312a68ecc31218e2c848648c59161234cc6078c9b14f2346462b8edd14ee26e468e8dbf163e141c51282c91c461b04104893d1f6e350c5a08cf9137e2ebc5654e23944a432469c8deb18b2322c7118d33181e30c462b8edd0a0e06441648bd1175e369c5658c4b137e1d8c4c78b4118ee0fdc2d38e571cba39946bc8cfb161625046ba90d901223c6a711ccf918ea2cca579caf3166138665108b751f7d367e5b5833f1b3d38a63a0904e9acb35146b25057a0ae3daa6dfc507144a06441648a8717762acc55b8d3918b229e45ba8fbf027a39ec6898ec5191e1ad4455878f18e240746ba8fb71a06350c50d8be516be2d245a08bed19f226fc4718dbf015211840c08e291c3224047114dbf9f2a36fc588903107ba37fa7e4cfc9151e434479f8c569f93436c7738fc89f832ae455a8fc0947f3bc482bc2cf1ddd413e5918cdd209e269a5d2cba51e5934c65f68753206226fa77dcbaf1f693d362458d689f9334cc7d389b7181e29dc4dc8c5921922c2469c8bd114f2431c6188c571dba3f246188a8717762cfc8648d391bd62acc55b8bd118b22f3451289cd022e141c66f8dc519f21b0402884c51d7231dc6258c8b047e2e9c7a68b7516f22c7c66a8fb51c6e2b7471d8fa50bd63bea7a6cba715722ad46ed8bcf1662330c1a08cce9f93347457c8fc91f3a209c67c8da718963d3459f90809e9b31f459f8deb19163d345438b3f144234bc8298d31027a0bbc3a08ce1098a2fb41ed90569e9b2c7c5d78acb137e1d4c67085a70e020d147a68a1b1ca22e240878a3e9f9334cc6078c3118ae3b748638a8717762cfc8648d391bd62acc55b8c5916123f246998c0f1862315c76e8a87167e2ad42458e871a66303c6188c571dba2cfc55a8bd11b4e312c6b48f8f16293a1e67c8b7b1446350c41d813505d6120c7628b9918622cfc5a589b718963d547278a43163e190c5d48cdc9f9331f47e48d33181e30c462b8edd167e2d2c8648bd11b4e312c2738c7707ee22ac2d387011d0e343c5a98e510d26392450d810f147d343e72b87631b3a343c37f8d791ca229c47128b7d170a2d827e4ccf91a863f2449e8bed11da0f6c3a984c5191e26fc6388b9511c63e5464582ef206233546df8b11054e37fa565ca8717762acc55b8b9511c643ac6df8b1119a637fa82bcc191847193466a50819f4e2a1c8648d391bd62ad42458d69162a3e646978f95027a39ec6458741115633845f6908118312be65e88b7116d633e46d38c4a9e472ad466e4d69975e190c66e4da795722ad411f8ba7209a26847498d45148f34d459880a11e513bee66183411df5388681f8dac94873c1c5218e509c1336546ed88d713b93a365ba8b3f16963a347048e8316c2291c7104dcf81ea3c0a63bcb6b09ce376a66fc1171076) (ReplayFast.packedGroup 6 0x2447cf8f7f193a35967d281030fde214c6b24e419c822a5454d8b2d0ae6326463087651f5634cc7f58b3f15c237a46848d0b1bd63fe46458ae3160a24f41048a9f18ae27ec5698ad1159e2b344da89b314ee26e453c8ad915ae432458b8d3318c21d947f58b3f127a04f43608b2d15b22b5c5e68a25139a3f247028edb17b6412461a8c6d0bca37146bf88a717ca41ac6468cd7184e3bea58bcb17160a04f46f48d091a1628845ba90691e0d2c5e6368b1716362a146998b2d0ae6326463087651fd62cfc6848d0b1bd63fe46458b0504122ad431483ad175e3d346d38c7d18822dac7318d951b8633844cf8edb1db230d44e980731c0a3e545ed834505de354c646823319292c6e66b8b711446350c76d8c3511ce3d6c6ca8ddb19fe2c6c50c4d69950a122c55a8d689cc737ac6458bed11da398c7ca84431a3139066f48d091ff243243148b09165a15cc6f48d09193231846858f8b127a04f47c18c571a663e1c6f58c8b15722b6455a8ad7075a39046998f87167e37a46848d0b1f1624f409e82090d823e0c62b8b2d0ae632646f58c8b15722b6455a8ad7075a31a45e68a25139a38145ed904918da40ec6bf8dc51b4a28946f48d09165a15cc55c8ab5075a31a46bf8dc517ca229c3bc906b193a335c5d78b8b20ae36841a58bed198634426d0cbaf165a15cc55c8ab5059e415c1a58c471cd2330c20b8da10a663b6467f8b6b1882310c6548f2916612e2e18c8c669b4b2f94453877920d6327466b8baf1baa3dac12d800d188e105c6d289cd167e2cb42b98b8b16d6310c6674da598ce36945f68d109b4b36946408533106e3b6457c8f7e9c8339046f48d091a1628845ba90691e0d39066368f5d1c82335c5b88a2313ba05546ac8ba9176e31047bf837f01ea3c0a6accde91a123e7c1778b71150a2cfc6858f8b04fe24f41048f8318ae2cb42b98ab915662ad455b83ad18d233743218c671ab2354c5788bed0466370c76c8bcf133e31045a7850517762e547358f311622100435d8af31ce12d3e54485ff169e3f02578c50505de288c5428f8318ae2bc454485ff208237645fe8695183a3c0c661848517ae0dfc6d68c41155a2cc26b3c37f1b9d2d3e6ec8cf104b52bc62828bbb172a39ac8188f3116221aec7388af11b5927765118b7116f62cfc49e82091f06315c4f78b4b136e26cc6ca8ddb19fe41ac8098a3d17da2f3c76c89dd17ae2ff4620887717522cc45a78cc31c3e067c5b283ed1efe3c4615a8d2a9c832a146f48d091a163e2c402827f15662ad455b8c69175e39145448acb1aa635647a68c669ab31d4c6ac4e45975e2b0c54285ff02de3094722800d1bb2320c7508eaf17ca3bbc2c38a1f17ea2fdc533ca2708753dd68268d4716613d7653c8f5d151e3dd257ccb7919fd40ee5e68b2d0afa221466b8f9f175e3ed46ea800d210730cc66990829bab2ad464190571ba934466818d95179e2dac6208c43166133fe6ca88d71bb541265ba8f071da6291462d50cf86fe433c7ad4f2d950e1d045c890491e59346654282ef1bc640fc6ec4a198d8a277272dca230cb21ad472d8e7d1eb62772812ca230d8224f48124e4f97ca1ef485e4e8596ea288459f8b4b136e26cc104813d1bb636547838d2f11ae277443b86c51d0a2d3c5218a451c9e28647025045a08a333a864d0c9161230dc54f4e6397da23b41ed8f951fde0bbc667864d194212146d74fd997da23b40798c7d137e0a2c24586431fb13f2651289cd022e141c6e2501b944a273480d50dba1b63f2455a8c89166e30c47dd89e9167a279c4f28a3318b229e48638e6319f22dc44738a231a323f247318cf91446436c4738ab519122cdc6188fbb18b227a45848b3d218e274c67f89d31446239c5b88b3d1a2240ec57c8a6716363dba67fcb1f19fe33e44738a2316e226cc72089d3169628cc5998dc51afe229c3b8906b05d6006c50e4cff99fe17fc8408f6f17da3c4451e82eb09062cec7258bdb17de1ffc4df8d6714d231f2788c9e918963c445d48c1718f9346668c8e8f1446239c5b889e91a722cf462c8e19201a04f473d8d1319fe22ac3c78f6f1e162fb45fe904114a13a3e58f8e8f1446239c29c89cf19de1ad47fe89689d1f33fc2ff8a851d1e288c19f837f1f953a3e6258ba9182e3a3c4558701210239f450b8d491e1629747a88a631c9d3a3e18a8b7115662ad455b8f6f1bb62fb446b8bcf1a6e3f0412d84011cea3a8475286e70b0e3a3c56c8af70fde2bd477e8da89d1f38ec5cdcbbd15ba3aba6b3ca850916190c60b8d6717362e744d38c1b1b71420653387009e2326cc4738b71167a278c7b78ddb11ae1d4c47689dd1e221b1260bca850916190c60b8d6694cf239c7fe88aa9637239c4e989b31446278c46b89dd1ffa21da57cca2316e23f2c6ed8099115639ec7824e63a1b63f245598ad9156a2adc56b8c89166e30c47dd8c5913d22c244f389e514f2431c0b78e631f9232247dd816f1586436c5598ad9156a2adc56b89e91a72316486389d315f22ebc58d85ff150a3d346128e45001a268460f8dd919063a847558ead1d5e35145f282ef0cc63bbc2c38a1f1dea2fd46948bf715ee3e946fa8c4b179e2dac53380731f2a31c46478a272101299e53089e9167a376c1fb88ab0e0232cc73f8e4b14ce30f258dd0c721b63f2455b8ab515662be46448fbb1636))) (q (ReplayFast.packedGroup 6 0x2adc56b8bd12142142c5fe89ef01ea3dfc16c9051151204742cc8db30abe1aec4338ea11df6339c57249ef97fa296c52c89ef13d2335c4a88c3308d600347408c831d5637247778bfb1a5139a66998b2d156a2adc7bc8fbd1cd2335a6dcc539144a37a46848d0b1f161b0455a8ab718d233646e283131f3e3ef418c8c6697b728946f48d091a163e2c09e8b2d0ae632647c18ad915ae31b40c390691e4135ae29c8a250e5a1b046f48d091a1637ac6458b2d15662b6455b8ad7075a31a45f28d6b19b235d46338a1b13b235bc64e87bd1f2a128c66b8ac317ca20140668d091a160eb4850850b17fa35dc3ea8ed31866362c6c68c5b001a1a3c5ed84990ff23abc60d8ed91aa61b740b18db89adf21e46b74db997262f1c6dc4d69830e429c7904d6b97ca12f46b58c9ca1ab16646734aab886a411a828cb9120a13ef64a68a3f0f061a741a58c4719063cb462f84850f6a2a246918fbd155a2aac554843521ba43542c34f69944a34246858be51c9e35fc734c4a31f2929065bd89cd144a04f45b790af1e0e3b4c5208c5a9ef33de44f78bd121ca25341a58c29190639a44d087b5198e3da45444ddfa04e3b4c62d4b1b944a37a46848d0b1f161b047c18c57165a15cc64c8deb15b22b5c5488c6d1882310c58d8dc51ae60c4c5958f9f1342307c6a28cb715122e4454387411e5d2c6e512813d1a12342c37f90691e41390645b8d06a18b289486250bd944a2f9425e90bc9533436c54c90c69e9b405c5094a479cd2330c5234fb389162a1455a8cdc953337a46848d0b1bd63fe46458b2d0ae634cc56c8ad721922a6454a8a9b15c22b8c54f8b0518ae326449e8c610eca3fac7d98c6d1e9a2cb42b98a9919322a7c6f48d0921922b5c56c8d331a1637ac7fc8c8b15362a5463087651fd63ecc6368ae115c62c1449e820918ae27ec5698acf159a390455c8ab51636377c5428a9b1a662a545968573193231843b28feb15c234246858ff915c62a7c62b89fb159e2b3456c8ab515ae35a463e8e6320723e541779073199e30cc2218dd9002630a474b8ebf1ddd398e6998b2d0ae6326463087651fd637ac6458b0504122ae455a8da71cc631048208d0309ce4172820cd031b2a2f3c5b58c4118863dd26efccd716e2288c6a18edb186a2cf44738f6f1bb63d6c835901317da2f3c6208bd717fa3f8c5988f9519860bbc1d98dde96373eac6998feb100a24f410486c114ee26e45968a79137a2c6c53b89b914f23eac4de8b2d0ae637548208d331fd63ad428385e51c553ad65128b6b1baa157c0068fb51bd234247fc8ab51a1618a41d68eb5144a2cac3a88443158637a46848d0b15662adc1a58c291842305c1a58c211bd240b469e8c9d012240aa60bcf9518662ff48118df713b237146bf877917ca305a75acef120ae3bbc63e8b8d0e223ad47188c271c5e2b6456b902d1bc632347228d289c633e5447687c11b2a340c6bf89db067e272435b5041801a310c5954b1b99ae2dc46a1857d1db62c6c8124f4d97522ebc6208cd706fe288c7a6507395b22ad456b800d1942320c75584851dde3afc839503981ca01cc715505d9db62cf461a4b1b939e30d2722c6a71781305e69e8c9ca047289450f8665204635d27d9cae115c62c1409e8de91a12342c5108b7520d23c1a7a6cd4320d63b6c4738c34953339046f48d091a1637ac7fc8c8b165a15cc8648629075a2c247c18f8b15323d7c64c8c57041204f431a893d18c238646368f4d165a15cc6848c991f062a647af8d0b1f1604f470c8c6d127a1b045598ab5156e2f345128539207635d46e289d91f662f345598ab715862ebc6ea8fb5001a38dc56e8dfd096e333a7d9ccd720d6404c51e8bd7152e2ea47da89b51c6e2eec5de8a891c762c5c1a586171f653d367ae8f4d19ae2dc45118c1717522edc6208f7f067e263c1bf8d9f1e062c2c5a887691b85305e5428b2d0ae637a46848c991f062a647af8d0b1f1604f470c8c6d15b22ad455b8ad7182e288c5b88a85165a15cc6f48d0919323e0c7af8d0b1f1604f470c8c6d127a18d41048c571bd6322c1d68c691c8a319c58d81551f3e0bbc3a0905d14b6296481c8c01180a1d046348c6714ee2b5c6f4865b208238bc7188c271cd63d246a98bc116921d4c6468b2715920a9c6b250418cb62b6455a8ad70d3a10043768eef1f4a34a282ecc41067e263c1bf8d9f1e062c2c5a88bfd17f2370c5f683db206a3dfa58dca2316e22a146848f5f1a163e2c49e820914b629647ad9013152e2ff43ab8f9f05de1d045888c01180a2c6c82e810320692c6e07a8f7e982f2a242ff8c17163605547cf82ef1bb21a544d3801319e239a462f8c291d2e3bbc77d8e3b00a6119c2c38b171be234a45778eff0f66410258dcde91a12342c7c58a2316e224f41048f5b20262a5c5fe8b1b0bfe2a1417790411bb22fb434a8d0319862f3c7e04b1b8eae3e5277dcab3156e2ef456e8e36a0731d045dd8ab315b22ad455b8ad715ba2c4471b822f0d3a1bb481c4b1197762acc55b8add16223abc5d18f3c9c8b2a1455a8643091633727a6ca85165a15cc6f48d0919323e0c6858f8b027a386463688050412315c5598ab5156e31a45d78f4d1c8a369c6338a8918822b2c5b5833f1aa63f163a98fc4962f2ae455a8ab718be330c7e08d35155232e24dacbfd1a122b7471d866501ea) (q (ReplayFast.packedGroup 6 0x309c7e48e2aa04f352c7ca4fbd9dce26f27a6cb67219d385e4768f6ea0ab2a3c61b90d0936f288c4db4e1187aa4232767c37f0192288c78190cf1d9d37862088de09d9f31d47674e0989d6275470486b512d239f47088e489ab7275432c89691ab6392275bc89f094635fa72dcb7100a23ae467f8e5b1bb53c066898f069c27384c7804fff968627542758fff1c0d31ce06483b518e632d24dbcb6f168628cc4ea88e7136e3adc82a8f011c2e02642de9095196621a268ccc7b1b75352e03989231c2d2f365e680c90f06352a848cb3f1c0938264ea8e08a17b288c51e4ae59fde2dcc7858d4915c9378e5108b6f188720ec7804a13949e289c5094e1d8a9634565e38db69c1309146bf4e1196b23c027f8cbd316de3fc24f4c9e91c963844241905b1e1541c672590709d6f344c75c8eb713662dd47044fcf949e28ac1fc8fcf1a2a3c1a68ec8691d12422c2c080e6948713ac59f89d514423ffc7035023967e275481149b785d63b1469789b69d9f3f0c7674cc9949e167c0734c739d9e31cc6458c91149e31d441e86af164a33240734d79814a0a546bc4dbf94462f941da8cb5149e416c50949b7967e2d2c4db82eb09063b145218dbea11b2d0c4eb908d1afe25a472487491c953c165128b431696275c51985e516ea3c145ba89b30d6a347473d8d2e9e0b371437f87711e0a3874724813aa11b2d0c4eb81bd133642326adc35d1ccd38266978e08a0671e0c6d64fff9cce426627589d514a642625a3c9d500222d1c72450bb944a040485d4f2d8f063cb280dc439203541ce512883b08723c02665cb6f144a20ec21c8f011996406a811c4eb167538765128d7f1b8a0cec37f8e1d1a263c126b5c6c113ae35aa613c6c11686275c2f28a251c0a35ae70787ed1afd377e4e882451875342e5d88cd2a18732245b48b6f189633e42ca8cac9947071c67e8c0095cb00847f04a99975e334a86dc68518e1431e86390db1bd22a6453b8a79165a26e42b98ae5152a2a6c5668acf15c22b8c4fd8a9f193231843b28fab194637a457290c3152a2a6c59685731a123264630876515c2342c7fc8ae313f62b4c5678acd2192377c6b58bb51a12342c6f58c8b1a662ad451f869d188e309c24290230f0636b2811cf95144a2c1440286c10cca405c58d90231afe27642a14d6b98fa2b846f58c8b15c62c1440286c113f62cb456c8ad7063242846b58f9514362ff48398fff19ad430e596857315ca326454f8c6d165a15cc6f48d0915ca3264630876515c2342c6f58ff919162b8c582893d027a2a7c62b89fb159e2b3454d8a951a662b6456b90c91a5e31045d590c31bd234246858ad915ae2f9481950c3a18628945b78d5b1f61430e66b90c3027a34bc6848d0b165a15cc56c8ad71886378c7ca86652065430e63e83192065328e4de8a85165a15cc6848c991a1637ac7fc8c8b15b22ad456b90c91946289c6848d0b1bd6322c582893d027a315c596857315b22b5c861848b06022a1455a8bb519b9430e63690691c82430c66b8b6f1a0e02647ff8f02994731f48508ca31f2a42f46848d0b1ff237ac6458c7d15ae2b648508ca31f2a18a41d68d091a16289c582813d206642443b58fef193a0b640478d18a17b0bbc85ccc6d176a4192651ca27160a201480b84c1194541ce5da90731865286e512850b187a286c85c4ddf9a123fe431483ad1bbe2f945128d091a1637ac6458b05100a1b0443584bd217a3e5464e8a1b1e99377e63e8be5144a34246858deb19162c1440286c115b22b5c8508d6b1f2a393c3de8a1b1fbb3f7464e4f79939a390258dc7450db638aa4e6c2c31f4540966218de29ad7289458288050cca405c651c50b187a293452583a9194539065b48e409ab702646ad8f009bc71e0c6678c2d1bc52b966f48d091ff22cb42b98d0b15b22ad456b8bd1219218a41d68b091f1632644028c6115ca37a46848d0b1f1604f47c18c57165a15cc64c8d6b176a2eac6368d2f188135ae6b58b2d075a40944e68a251bd234246858f8b100a1b046998ad9156a2b5c6348b1b1ef2319c18c8d73099234246ef8d0aa04b335c4e68de91a12342c7c586c1165a15cc64c8f8315b22ad455b8ad718d229046368f69204a128c7cf8fbd18ce0c6451288050d8235cc26490271da6316a812ca251a12342c7c5893d0d8237148128d7f114e1dc45ab801b1e1135ae7af8de91a12342c7c58a3b146e37ac64583ad18d235ac5ed8db91436276473485f713de28946848d0b1f1624f451a8d33165a2acc55a8ab7147e3de434e834b19ae3bec6618a3d1c762a5c32d8cb71f4a2a248318bbb136a38da4f7c31918cd39a61d68de91a12342c51b8a3b1f1635ac5ed8db913b2286c29c8a250e5a1b046348d751cd2319c6b78c9d13de0eb46848d0b1f1614e43608d75144a20140668deb19162cb456c8ad70946335c850850b17fa35dc3ea8ed31866362c6c68c5b0d1e12643fc8efb1db2354c71d8163178e2a4a4f7c9ef1f3d2b967ae90a515ca2ed467487ab14fd2b966f48d091a162cb42b98c991f0631b46308f5d150a3e2c09e8c571bd62b6456b8a9118822eac6738cd7209a42b45448b9121d5339e5108b6f20d23c1a861c3011886437a819ca2120d240cc76990c2a14b37a46848d0b18d22f94331848b193a319c51386af214927be7c588051bd6322c5968ad9156a) (ReplayFast.packedGroup 6 0x332c4e190c71a7226cc7738a9b161234246f48c8914ee26e453c90cb137a33ec6998a8f19962c845d386b7144a14e467790d11e7e315a4e1ccf9145a15f44e18b210cb21ad44b48ffd13e9270e6e289c3163a434479f8c56963b2dc459e90811bb52e9e4f28fa69c2b315c8684cfb9a662a3c66589d1164237ac36086b500a233ec2628a6b1cf63ae46188c8b18ae43444f285e5167a1adc4f08e151896248c2de8ba70b2a3e5460084ad1dee00346ea8e19163d3b9e5ae8c610eca26cc53b89b914f2431c7738ff51f561b044de89ed13a205c466c49ed9a6627ac76d8c3513ca279c35b49eb93d627b435b4ee7936634cc6078a77137229e48638a95161234246f48c891dce2c8464d89bd0d6e2c7436089d102e2336273eca2d16de3efa58ed0c714ee26e453c8a95161234246f48ee7137a27444d98c89164234cc6078c9b0d6e30c462b8edd03c22c7473e8d33181e30c462b8edd13a2289461d8bb1172234cc6078c3118ae3b740f08d391bd629ac64589d1164227dc5dd8a9515722acc55a8ad70cb21ad44b480511cf6390c75e8e01213a28942628ab9156634bc7df8c4b16ee08fc8268cd50d1e268471c8d45178a3e94582509d962a427426289d1152a2c2485a8bb117222a545848bbb14be12b47a08d57001a1a3c6418e391dde43945e48bf518fa26fc1228d8aa16b2c146008d0b07ba00343478ca119063a8c7198c1b090a439463e8bc3048a42d44df80e103de318c6ef8db4a13b3e5444f909d15722ad45e7800b189608fc7ba509d8e8a397c84e8c911966342c842800d171e320c6bc90e5013241ec63e4c3b82e230ea73eccf9145a3db46e286590d6a39f46998c3118ae3db46078edd20b6283258eca77137229e454a8b091a1237a477389bd191234cc6078c3118ae3b7486389d117d22c7466f8cf8a13b177c84e4ddf83ce31ea6c5c8c7088a362a5aecb2d0ae632627facd391bd6322c7fa8b091a1237a46448fbb9f763e9a58ed0c7136634e46998c0f152a27dc5848d091bd232245908c9b1ee21adc58e89d11a66303c512853916ba1b046e285071dba30c462b4b5d958637ac6998c0f15722acc2628a6b1862322c62b8edd0a0e064480e86b500a239ec75c8e191a062c546ea8baf001a3ed48418f9501e601dc4df8cd51f7b2e545e38df8a1072a5484149b39a7237ac596857314ee26e46998a79218e26cc7de8de91a1243245848a9515362b845718c8b160a32643608c610eca3eac7f589bd16ba2ec46f48d09165a15cc5848c9918c21d9431483ad1a7237ac7fc8c8b15c22b8c5828b031aa604f43608a9f18ae2b3c5668a9b152a27546998ab518d2289485d8c9d1bbe3b6c61a8b431c0a3f346b58c671636309c7ca8c6d12e634bc8124b5d99ae2d7461a901b1db53ef669989b319123ef45478ccb14ee26e453c90cb137a31648638a25185e28945478c591912431c7088a8f1612275455a8c3118ae43445a1908d027a2c0c7e689bf18fa2ce45c98cc5189634bc643508d951e34e46f58b091862315c8688a25211a1b6c5a189d5098a29ac7ca8c8b168e42ec65a87bd023a2cec5d88ac315722acc5c9850503de36b424286bb194239e46688ec2967726fc0088e07167639642ea8de1180210d42568c2d1aad384667c8e1121a230c462b4c2f985e2a3c58489d515722acc55a8ab715862ec4663800d0d1e3a8453e8eaf21ce1b0458190bb137e32d45c990d51d8638e2873ccc7194212140068ea1183e1a3c5d8816f158628945478b0913aa34e455c8ab3156a2adc5358c3118ae43445a18b472176439c65a8f950b32435408e8e3b1bea12b45748aeb1b6a0c9471c4c2f99f230bc6ad8c3118ad356e4ea90d11eda2d0c6ad4c2f951e34cc6188c5721a23db46178a8f1862315c8688b431a7237ac64589d50d6a25a47258e4901d21fb48364c2f82e230ba5aeca2d13aa2d0c1ea8d5a9bbf28944ea8171187533165d88ab9156a1e842ca8b31198a36c2616cc2d1bb93b0e5e48e3a968f275469c8ab512d22d1c72489bf09d631f47618c87984e2c52665ce3d186e379a7dec9b314ee26e453c8fbd19122fa462c8b09218e34cc6078fbb1f4e2eec5c88ccb144a2c246998c0f156a321c6998c0f1862315c76e8a2513aa34e476181711875321e58a8c870d822c0c4df8c2718fa377c76e8c3118ad321e5c88a2513aa34e46998c0f156a29ac6188c571dba321c69c8a6b144a275456c8ab515ae1ad44b48b47137e309c63e84eb048a39245ae8e7f13aa2d2c52790a121523a0a643cddf19ea31f47ca894d0f06321a665ccf919961b0480d8edd1862315a665ca251a7237ac6998c0f15722acc55a84c51862322c62b8edd1eda406c665883b0d6a25a458a8e091cfa2d1c5da8c7d20e626fc51f8b730d3a2ca466a4d5b9ad63812628cc510b0d309e5d890e5129a320c3da8bfe96532f1c71c49cd96ee27347834ec393aa2b6456b86c100a229ac52790691d860d7459449b39a7237ac596857314ee26e46998a79218e26cc6f48d0916122a5454d8ae115c6322c5828c990d8231843b28fab184e26f24d9cb3f17a2431c4d98a77137229e46448d5b151e27e486589bd1862315c8688f050bca2c5472d816f175e37540068b2a9cb733e472d8171185d356e53b89b914f23ef46448d33167e303c8638d5b1f923b746188c56984f))))) (q (q (q (ReplayFast.packedGroup 6 0x275c5ba8ad915ae03247ca8d4b20d23c02824d04902763a2468985811a2e409a84accf914523d848408ddb19fe365484a89d710d204ec73d8d131fbe419c1d0878f1966372a84ad095138a26dc35b4e0798fa34cc5478ccb1862315c8688b3d13ae28cc69c8a6b162a2e9c5908ad915ae4124510886902763a24721858119f52c1e37c8c751f9d33ee4eb86f919f5345e54d8b091a7217fc0b78a21141e293c8348d17057e10ec3a3883d17fa32d4583811d001a32846788ea71a9e12146eb8eeb17c601fc6d9504994422b6456b90951c3234bc0eb86b72092381c7aa8e8c98bf17fc0b78ac31536376434a89a7036e317c71b8c1f0b0e2c1c5778ae71c7539de5428ac31536391c7578ac11cee00340db8dd9155e2c1c1ee84ad1bfd391e56e8043160a1ee41ee8467185a2c1a656ce65195a31f45ae8c610eca34cc8638e47195a31f44dc90c7152a2c246848de919122fa484d8d33181e326c5908a43027a401c70c86b6948734cc6078c9b16422a0c69c8deb098a30c46458c5714863b7284dd09b19f1391e7fa8feb027a401c70c89ec9ebb34cc7ae8c0e9ccb2d746368b15153e3fdc6444e5fa14e3c1a7ddcc891f75290e5ba89f714861adc70c818705920644434813b1cf63a2472f8e651c86391c4558879171e399c529860d032e3d1c5af8b8517122e046708ddb180226fc66a809d099e01bc2c48f1316223d92656cb5d18c21d9469c8d33218e32b46f48d091ff22c2454a8a9f1fea3fac7028c6c995b34e48638c5919122fa45848b15195a32246ce813d1a5e369c6254d9d937232247dd8d33181e30c462b8edd1bd629ac64584c516ea2a0c6d38c4b0ec634bc27388b710d239ec72b88ab161636745fc8b511f1e370c0728bed1f2a032481a8bed054a247c4df8c9107ba40c281accd517662eec5598ab70c9a40d46198f37187132b667c909b1629277656c8ad720d23c1a702c13d15b22b5c5108e1913da27564ea8b3f2092381284dca2916ea34cc6078c9b164230c462b8edd1a8604d417584831d8a3c1c70c8e670d6e29144ea909aa1071a7461489a12105394e5b38e529ebb3b744f190d093732cb42b990c70c520eb44dc8c9918c23d744ee8cad1f062cb42b98c9913e227cc60189fb1f263e2c6308f5d13a23e248488c6d144a1b045978f811bd2342481d81711afd26e653b89b914f2431c4d98ee715362a3c5848d091bd232248658b21137a2e9c35b906d13663b9c54d8b091a1237a46448b21151e2e9c35b8a77137229e486589bd19b23b9c53b89b914f22a6c5848d091bd2432c4de8a251dce2a3c54d8b091a1237a46448ba71642270c4d986b7218e29dc4dc8a79219626f46138d390d8229ac4fc8a8f15362c246848de919122e9c32c8b2113ea25a486389d120ce1b6c7ca8e430d6a39fc56c8ab515ae41fc35a8e7b19122ec46978fbf1896430c2ca8d47195d41fe58a907f18fa091467d4c2795362c244df8d390d8229ac4fc8a8f174e196459089f512d2390c35a8e7f13a22b6455a8ad7184e26fc5c986b51cf61b045358ad915ae34bc6b48c4b16723312613cb15184e31f41228cfa99b3431c4e8817119b141b667c8a2d13a234cc29c906d1b8a3db46188c56995b27444fd8f931f161b045978f811bd234cc6568a751cfa2c0c5978f811bd227444fd8f931f161b046018a251d6e3e542138a3b146a346c0f78b93176a274485d8c9d023a2b647b485051b5a157c24286bb1d4a353c6328e33183636c487182f91552253463d8ac718c614245f14b039aa62c0c7af817119b139f64fd8f9318063e2c6998cad14ea2cb42b98c99027a3e0c4f989f115b22b5c6368e7d14821ada68dc9d11a3532b65978f8113a227ec7c98f8b0d8237ac6018b2d0ae62ae455a8c69195a32144fd8f931f16109c5978f811bd22ad46348b031aa6309c68f8c66990b3d7c66c889f048a3e5483f8c66995b2ec464c8f8318ae2a4462087a10b2a2cc46618341195927765448b2d0ae632646308f5d13a227ec7c98f8b027a1b045978f811f06300c6998ab5075a31a451289dd190a27444fd8f931f161b0483c8bb113f63e4c7c58427165e3e046f48ab518d22c0c6a989cd184e2b2c63384eb048a3e124e6cb2f1f0237a44fd8f931f162c0c6a98bb1172228945dd8b2d0ae6326409e8deb19163e0c62b8c0315722acc56c8ad718da2a44620904d0d1e38e45e389cd1efd41e67af817119b1321653a8eb71f2a32144fd8f93180627447c586c1144a3adc7ca8b2f1f02109c7c18c6920f227ec7c98c031f162b6456b8a40a0f341e46364c859ebe336473e824518da319c5da894d0f0632124eecb2d0ae632646308f5d144a27444fd8f931f161b046f58c8b165e3e046f48d091f06300c4f989f11a662ae455a8f89212231b47da89dca0f32ed44e88a4f02e2347c83c8c67129a3cb24eeca750afa37144ee85391ebd4246512813d15b22b5c70c86b7209242427dac9d11baa2ebc7da903b001a35fc841889f1f3d41b65478ba713a22c844fc8d391bd61b0432c86b513ea322c1ea8a4f02e241b2659cb731a923c2c0108cb2a0ff2ec451f894d1852320c4d087b520fe32b267dce5f1a72293c8508d27087632cc35785bd171e399c0cb84a6938726cc7738a9b161234246f48c8916422a3c5d386b7218e29dc4dc8a79219626f44e889f91a66) (q (ReplayFast.packedGroup 6 0x74443c8d8ca0e330748384d859852004c838c5ff173b2a141778dd89bef3fac54d8b091a1237a486389b91c0e32246998a8f199631cc7ec8cf918fa27e469c8df7173a2ea45db8ebf20e223446c28feb151e2a6c5848d091bd232248638c7318fa34cc66589b91a72381c7ec8cf9150a3bec6fb89f917523afc4d381551f2a0bbc2ff8dd89b0b2a1477d8473134e2adc5598bbd15ba3abc6c282ef0bfe37626c2cadf1f2a36141f788ed0eae360c5f78f3c9c2b340c7b7833f167a3b8470a50719bd6322c56c8ad7098a41c466a87771f453afe5d38d3319962c845358c310412401c62b86b721a22cf475f4df7950a3bec376869d15662adc5de8add1bee3abc5478d33199627e456c8ab515ae3bbc5fa8fb920e208246948add177a2ae45598bc51bf22d245cb85e31e7a08bc7ca81551c2d271e1f788ed1a06271c6c650719bd6322c6998ccb16e227e46188c571ec2293c51786f920be31d46e1c2eb1d92142a7dccd3319962dc45d38b2114d630c410480cd200e315c35b90d11ec22cf47f28ddb037a1d244e38d7c9fb32a147ec8baf15b22ad456b85951656003434789a10682320c7558efb1a8a3bbc7dc8fa51a513f665478ba7164231f47ec90070d6e08245d78a9b16122acc56c8ab5156e2b5c6188c5721a22cf46258b6b067e3f146e189bf17da0db469b8f5b189e2a6400689a119063aac6668eef1a522abe2f58bc7107e34aa627cac3150a2a6c71d8fb9134e1a3c6278b2b110e2abc6ec4fd9975e2b0c5428c7d15362c245478bd31a7237ac5598ad9156a2adc56b84c514d630c46458c5721a2275c59e86f91eb62c146008a990b7a00346418eab1d5e3bbc4438e471a523e547ec807306e641c27adcbaf15b22ad456b8efb0d3a1a3c3768eef186616246944c739a663fac5478a9b161234246f48c89199627e44dc8e07156a431c7fb8cf918e624f47ad8f611e7e315a7adca2316e22ae455a8f5b20d62f5c6188c4b18ae2ea48688a3f13ae2c741a58bcf1d8131ce5118d33151e332c5b885ff0c862a6c58489f91a7237ac2628c311916315c86889d7167a3d848408d9519fe2fb469b8c7315be30042de89e898e7275c6f58a6b1916288c64880fb1c262fbc4918f9518e614f47108dd69fef2ebc82b8c1318493afe6188c4b18ae3d844f04b99950a34127f5cb5d18c21d946998feb1372381c5ae8d391bd62b6456b90c70c520eb45cc8ebf1fee32246f48d091ff22c245708ae31916326c6f58c8b15c62b845698acf1bd2201463087651a662cb455a8fe119ae415c1a58c21199e34f47ca4c9b9cfe31f27fbcebf1eba30c462b4feb9fd62fa454a8ff69cff201452786f92142289c693850b180a3b4c6008c5b14c6065c7a24ccf956a415c61489a1175e190c0648ccf088633b269eca270b3e405c6648a1317ee32741da808f1a793f865b8893d1446350c76d8c3511ce3fcc6a48fe09d7f2e644dc8e07218e2a545848d091bd2322475f8a9516122a0c69c8ab5175e3ac463e8e7f16d6369c6254e7f9a66303c73f8d33181e326c59090070d6e0b240c882090c6a2c2c56c8ad71b4e312c3b18d9f131e2d4c5a88e0b19c222bc3388ed3216e316a73fcedd1862315a75fccf91a66303c49e8d431dba30c462b502197ca080c8108cb4948f2ea4523834b147d2c2e5858b6b1b4e312a585cd33181e30c462b8edd032231c45dd8ab915663f144df8b951b4e312c3b18d9f131e2d445858ce117f22fb41ed8aff1fda2f1c75d4b999372381c69c8d33181e431c2628a6b1fea2a545848d091bd232245908c9b1862315c76e8b99152a2c245418ab51d6231f46998c0f1a7229ac6188c571dba326c2628da718963afc51384e70ec62dac5908d3915b22b5c73f8b5f16a22cfc35b8d9f0f4e3944060803c9ca33944529819721423d1a73fcbe51a7237ac6458d3315b22b5c73f8be5175e2a0c5dd8ab915662ad484182031dde32d45fa86af149e10ec03a8eb919c20f6c3a98cd5137e2e540708bc7174939fe7ca8f9d1bb60fdc4558e7f149e42848454ebf89ce2dac55a8a831d622ebc5908d3315b22b5c75f8deb191623b46988f949d7f3afc2738763156a0fdc45585a71cae408c35b82c91b3e263c5a98ecd10f232d4733808f14a6065c7ab8dd917ea004c6148eee9d7f340c6708f9d16922d047ca89bf210603847778f490d1e1bb475f8c32973333e45cc8c7d104e37ac6458a8317762ae45598a231a8620ec175878f20463ae435b819120063f2c1ed875311da2d2466a89bf1f2a2edc5e380e117492e663218d33181e30c462b8edd19362c845418a231a8620ec09a82eb1cae3b246df8b9916a22cfc35b8d9f1e4538a65418e2897332a0c5cc8f2398962ea47914d3187b6308c698508ba116142a758cbaf0c86415c6758c2908863ac2703ce07195a2a6c5848d091bd2322458a8d331996431c5ba8a8f1862315c8688a3313ae288452790ae93ab04f456c8ad7144238644ea86b69c0f32b454d8b091a1237a464490c71c0e34cc6568a8f15362c246848de91912332c6188c5721a22cf486389d71a7237ac6458b1516ea2e9c59089f913722f7c84a8a8f1862315c8688b3d13ae28cc69c8a6b174e2c8456c8a7715ae41245478c3118ae434459e89d71bd629ac6458b7515662adc2458e771f2a352c6898a2b13b941265109049167a) (ReplayFast.packedGroup 6 0x30a47a48e3715d63cd259ac30115062e4459a4f7995062eec68289a71e92010c71b4ecf93ee38026c4d0c91a1237a47038d391bd626e46998c0f15b22b5c86384c514d630c46458c571dba427c5108cf916de20ec6c48bb9175633546258ecf05d63b147bc4ecf9bd6322c2628a831e063b3c5fe8a5113760a5c8604d899a7237ac645830115062e445598ab71b120c045418b91177604d41758ec91b7e2c8c4d380131e9238dc58c8bef143e2bac6d1861f1f2136267818a51166b03243c18b23166a368a84fc30115062e445dd8ab915662adc56b8bb1213e2cac006868f13423abc7a48e3916322bac79b8bff1b112cfe0648cec96a32d4459f8d9f13d53ac65418eb09c0f34e46f590c71c0e3fac54d8a8f13f22c246848de9191231cc63e8fd9175e2ea45db8cf91446322c7b7893d155e3d8479f8c569edf34cc66584c519aa30c41ed8c5721a23d844eb8b3d21023dba7eccfd918e631f47f58a8f15362c246848de919122e9c6998ccb164227e44dc8e071a72431c84780cd200e1adc7638a5d1e32363456c8ab515ae431c0aa8d5d19f22fd46098c249b1b3e546c68cf91ec23cfc62b4f1994ba381c7f58d33151e2a6c5848d091bd232246658c731fb2423c7638ba71642431c63e90070d6e033449e8209137217fc69c8ab9156a3c646448a8f15362ad486388ed138e2fd4777869d069630a471d89a100a62c5c54c8e1519f13c667ca8d8d19f2288c51e906b17ae312c78c8b31080235146f98e3a955f288c51e8c4a9827304c7774d8d8bfe2a6c56c8ab5156e2b5c0b78c25001a1a3c4d0834119063a847558e3b1d26333477790d5162e119c5fa8cb5208a36346948eff17da1d4c55789be94bb34e47038feb1a662a3c54d8b091a1237a46448ccb18e63f648478ec7174e2c848638c7d200e1adc39680cd137227e452e8e0d177a17fc5598ad914ee2ad455b8ad702de3094006868f1942320c7508ea51d4e353c75684851de23bbc2c38eeb17ea2fdc6ae8a6e9c1b33e47b08f3f18ad297652f8d391d8e2a3c54d8b091a1237a46448ba71642431c63e90070d6e201439680cd127a08244fc89b915722b6455a8ad714ba2ef42ff8ab315b229dc55a8ab702de3094006868f1942320c7508ea51d4e353c75684851de23bbc2c38eeb17ea2fdc4e38a6e94bb33e45b88a232026352451e906b17fa2f5c52e8c4b1c1a3c6459e8fe516623fa47b78bef19863e545f683b3204236ba6aec8ed1aba3eb2537cf95095a29bc71b80c517c632d455e8879122636346c38bed17e236ca763ca8f15362c246848de919122e9c59090c718fa401c35b88050e5a03344dc85ff156a2adc6388c3118ae43447638a8f15362c246848de9191230c462b90d1218e31f440289b90bfe2ad455b89e111ce33e40b78c25001a320c7508eef0b0e2fd45fb8a4f0df2299a4f0cadf151e2a6c5848d091bd232246188c5721a22cf486d8ba71642431c80386b7127a082455c8ab5201e27844df8c4b17920c5478c8b3119860d040cf8c2519f22dc45118f6f202633fc6a48bed07b62ff469b8c051e223352763cec711ce33e40b78c25001a1a3c6418ea11c763bbc86a858717ea32d455e8bf710f2244c6be8d6d0176299a763cff3181137ce2338df29e332a6c5e785351e32340a847c9b91fd63f642ff8c7318fa34cc5478a9b161234246f48c891996381c69c8deb15662b6455a8ab715ae29ac6188c8b18ae43448478d331fd62a3c54d8b091a1237a46448ccb1862315c86890c71a7237ac5358c8b1fb231cc63e8b2113f2381c4dc8ad915ae2b7c6488ec715be2ef42ff8ab315b229dc55a8ab702de3094006868f1942320c7508ea51d4e353c75684851ed6161c7758d2500e63e542568a6f1c6e03145f18ef49a4b2ad4612800d190617fc0b78ab71d42161c7b58ca1090a3ab46a78ea50d1e2b7c5de8ab315b234947ca84ad14de38dc0628be31de93b1e67c8b7114463d846a4813505d63b1c7648cfaa11f2c14029908f11ce01cc67c8f95158630941ee8467001a1a3c4d08341194241146418eab1d262c5c2428eff1de23bbc7a58d291c6e1ecc0628db2a11f2a3c6448d331862315c86890c7098a30042de8b0500a6332c59e89d7174e2c848478e4b0d6e120c38089e118962c5c1a08a9919f22dc482f4be395b204745f190451b66026c5634a6f95be2afc62f82031de9349659e89d707de23b44918d2514dd3f666398c7d1fd62a3c54d8b091a1237a46448ba71a66332c59089f91372381c69c8deb218e3f6467c8df71b062ea45db8c8b187e401c35b8afd1ec23cfc62b4afd841238541ed8afd1fe63e9a6c1cdf71fd62a6c5848d091bd2431c4dc8e07191234cc5478ccb18e63f6467c8c7d13f234e46c18d33151e332c4fc8a9b156a436c5358fb91d7e30c41048bf518ae3bbc8688f610d3a0d2c59e8ff31c76330c7b78a6112d63e941ed8f7c9b07360c6c28f611e7e315a6c2c20915362c246848de9218e26e46448fd919f234e456c8ab515ae361454d8b091a1237a454790c72032434479f8c569b0b3e541778d851dde41c424281691bfe34a423382a71bba36cc2828bed200226fa6c1cdeb191634cc6658b71098a30046188c5721a23d844eb8b3d0b7a392c241905e987f332c2628c01137633546188a5516fe315c8688f6113ae2cf42de8c3e9b1b))) (q (ReplayFast.packedGroup 6 0x1ee44d38efb1c752c4e5ae8a9b161234246f48c891c0e26e45478d391bd62b6455a8ad7218e13145358c311916315c86889d7162631f46c485ff1d12288c5288deb19162dbc5834a51962a2ed467487ab20ea33b41a58c831576330c3da902f196e312c5b38a5113ae408487188eb137e390c6a84a5194a23e5468e8e8b13ae29ac55c8ab31f2a347449182250906384c8338b49137e2f246fc4e8b924608947458c011c262d7c7164e8993722d745898c7d218e2a3c54d8b091a1237a46448c3118ae43445358b211c0e2b6455a8ad719f22ec4663800d1342320c6a28ce9196e2c7c6258a211a5e21a409d8e891c86160467d4d89962631f45ae8a9b161234246f48c891c0e26e469c8ab3156a2adc8638a851b1232446f58c8b16de2c1a6c4c9b9150a2d7454d8b091a1237a46448e0715662ad455b90c719f22b0c5d88d89218e2c4c63e8d391bd62d7454d8b091a1237a467c8ac314d6322c4dc8c89150a381c5d886f9098a2acc55b90c3001a1a3c4d08eaf1df635144438e47160a30047ca87b906e632bc5b48fcea1871be48618d5717fa3f3a648cb15176a33a43d5907519ba1a746418aa9110e38dc3da8a9d973e2a726fdcbab1bf534765358a511f2a08947854d899b122c525b4cb6918952c4e5ae8a8f15362c246848de9191230c462b90d11a7229ac5d38e0713722f4486383010bfe2c4c2ff8301186234e45358ad9156a2adc56b8bb11fee05bc6638b1f001a26845108cf11d4235146eb8587195e2f940648bf718963e545b488b7149e41a468e8d06962733e45118b13060234e46f58c8b098a324469c8a6b15b22b5c6804c9199222b7c6008a5514652c4e58a8b13176a320c59f8ced0f6a3e545f283b517fe089465a89bf0d5e42aa63acbb519b928ce5148b6f141e2a3c6188c5721a2275c5198deb14d6322c56c8ad718ea41a47628b0d0b3e370a762cf9519763c0c1758ec51d922874683838b0e8d32ee817837f1986312c44b87a1175632ea680c0fb16de2f6452790691a012d767038b5d18c21d9469c8deb13722cb456c8ad7218e18a41d690c9191237a46848ff916122a545668acf15c22b8c54f8c8b1fea24f44028b2b19ae39fc59690c91656335c6448de91a122c2454a8ff511a204f469c8deb1ff2322c5718ae115a22b347038b5d18c21d944dc8d33156a431c31483ad1cbe26e45428b2d21922cac66b8c891bd234245848a951fea34e47fc8e0716ba2ad4180848b1cca122c1808a85127a37ac6458a9f15c62b8454a8c610eca3fc47ca90330abe33c46824e659cca2ed466e4e5f98fa397c7328ce90f561a746148c1b002639847ca83ef1fc638ac7f38d81186a11c430d8edb1aa630045c98c050bbe365c8438bed1a2a3fba73fce7f14462dec49e813d1a7237ac6458ad915ae2dbc7f88e5f1f2a31f43c18301019236b42af8cf11646276462c4e7f9cca39fc55a8ce9188e121434e8c1b1c5e1eac5118deb19162b8c5708ad1159a2a546998cc915ca2ed455a8ad70c3e20dc6408bbf17263872572cae51c5640cc7ca4e7f9cfe31f272fcad915ae2dbc5148e5e9fe32cb42b98d331fc638ac7f85033959e2b348194b2ba19232246f48d0916122a547fa8805027a34e46f58ff919162b8c5708e0716ba31843b289b915b22ad456b90c70c520eb45d88b2b1a122c2454a8ff91a722b6456b8629075a28844f68a21153e315c5718ae115a62b3c566901714422ec46f58c8b165a15cc56c8ad720d239046209025209a3e540068d4f1a7927b64f68c7c9657399467487ab1852004c4d08b2b0886375c6648e7f18f9332651390179bd6322c06483b51f2a327480b86af1991362667487ab19ba1a744438e36a19343246848de91b123eea715c29b044a38aa62cca0f027a293c8348e1b03ae341a853cad915ae2dbc51490a71e0d27b66b489ed1da6426684c8c5a9b1343246848de91c0e26e455c8ab3156a2adc5dd8b911506362463e8c591d9e33e45088cd5027a288c5b783f91e0d33567328bb519d21eac66a8ce2942343246848de91d9e33e44dc8c591b1231f46998c0f1c0e2a0c5c88bbb1a722ae45598ab5156e431c6188c571dba284441d8deb14d6322c2628a2315062e4455c8ab315b22b5c5b790cd21ae3c0c434813b1d122ff45288fd70b0240844dd8bfb05b240c44df88c71cce18347a98bb91e8128467328a11176a33a43d58cd58d3a320c71a8f491c6e38e43da8aeb1b460eec2fe8eec9ea729545318f52937713144dd8cd515be3932767c9b918b2362463e8e0715062e445dd8d3915662adc56b90c71ec639945108ecf027a34bc625904d001a1a3c7578f4915d63d2a767cb91177637ac5598ab7098a322c7678b7716d23354625904d001a1a3c7578f371e913b3e6f58c8b098a2ec45c88bbb15722acc55b8ad71d9e2ff46ab800d0d1e32847578f491c723cdc5758f3b19aa3004070897d20a53b3e37c8fce98b3362463e8e07137243246848de918b234e455a90c71d9e33e48308e6514522dbc7b9813d07f23c1a7b9cdeb19162dbc5834d899c0e26e45418b9117762acc55a8ab715ae431c1808d8919d23dcc79a4d89a19234246f48e071a7226e47328d89027a24f484f8cf921822eac6978c4aa18334cc60790c1166a2dbc5108de310760a6c7818f9518e233f466050c19dba30c462b4f358d3a) (q (ReplayFast.packedGroup 6 0x32aa509c83d142528ee5d9864d186528d659685731a662d9c5b88c411c7a315c6f349fb981a31c42c24cd3975e3d243478cd298c326347bbc7651eee318269ccc71192729ec64990c69d973b2c1b14fdb9fb61f0463349b9986231ac66b4ad595aa314a863c629075a431c55a8b2d1a6615cc4dc8d3913f628d451d8f831f263e2c2138c99151227cc7c38bb51a662cb42b98c99151227cc7c390df14ea2a1463489fb1f263e2c402813d165e3e047c18c0315b22ad456b90a5214e2b5c5978f8113f63e4c7c5880518062b648528a851a6627cc7c38b2d0ae632647c18ab5060231d469989f31f0e2cb42b98c991512437c53a89fb1f263e2c09e8f8318ae300c56c8ad720d231041808a8515662adc6828afb0d2a39c46618cae98eb31d463650a798ce429c85c4bb58bfe2ed46998f871bd629d44fd8f931f1604f46018ad915ae339a5dacc6d176a1eac83a8ced13b22f9452782289a7326e456c8ab515ae431c69c8e0716ba2a6c5848d091bd23224589813d127a109c4028a3d16262d7454d8b091a1237a46448e0713722acc55a8ab7218e2a146488bb115862a145598ab7189e3bec3478cc6989f313c685800d1d5e221c8564c9199f2324409e8d3916de28a463e8b9906022acc55b8afa97330c0454d8b990d2a30746618e71090a32bc6258a2916de24f48678a2916de24f486d902f19463c0a867c37f219e3c0c7ca8bfd0f063a2263ecc7d07f23c1a51ec5ff147a2ad45d88cc7001a26846418d4519d232dc58a8d2f189528f667c8a23147a288c09e8a8f174e2c8469c8fb116de288c5bd8a8f15b22b5c1808b0d1b122dbc5118b7b151e2b6456b8a5113ae3162586cb0d14a2275c62c4fb198fa3ec40c386b71ffe415251ecb15176a33a43d5907519da0d2c64189d9198632dc6258b6706fe433c51e8f0320422ff455a8ce919061ed46238007176a1eac6768be514462cfc1da8f95196a436c3578a4f0f9203d40e3843b1efa2fd47fd502198fa40843da8a8f21b630c462b90d11402071c6a65021a0423e526f5cb2d0ae632644fd8f931bd63e0c62b8ab51762331c00689a1190635146748cb715223102834ca2320d2390286fca8518d227ec7c98f8b100a2cbc7c08f8318062b6455a8ad71762437c8528c6720ca27ec7c98f8b027a300c56c8ad7144227746b48b59200a3d7a832d06518d927ce5448b2d0ae632644fd8f931f16109c5978f811f06300c4f989f11a662b6456b8c6914b629d45b88f851a662cb42b98c991512296c53a8b2f1f0231a451c8b71165a15cc64c89fb1f263e2c49e8deb19163e0c62b8c0313e627c451189d518da190c7d98ba9176e31046b38f7e9473319c5978f811bd228e451a89fb1f263e2c13f8d5f1aa634248038f5f100a1cb40668c03147628dc56c8ad7214a288c6aa8c9d12063e4c56c8ad7149e1be4850850b1aba2ff47cf8b9d0a0a42c27c2c9d50bfe31b47c2864313f63e4c7c58427127a37ac6458a3b146a2cb42b98ab5149e373c6768ceb17ca27641144f859f0a319a6e7ca231f06315c5d48bb718823dfc1bf8dcea163047460e90b094b727ec7c98f8b084e2cbc7c08f83180627cc4f88ad9156a2b5c63489d518da296c7c189f113e6300c4fd8f931f162adc55989d518da2ebc63488050e5a2cbc7c08de9147628dc56c8ad7150a3d6c5428ab3156a2adc2458c5e9eb7319c8038f5f214a355464e8f5b1206313c6ec8c151531296e7fb8f8518cd2a266998c691512296c53a8f891e6a2e445968573193227ec7c98f8b027a2cbc7c08f8318062acc55a8ab720c231b48538c6706023de279acb9115062eec596857319323e0c5598ab5156e2b5c79a8a2313f63e4c7c58ad915ae2dbc62d4f3598da3cd46744f899a66296c53a8c69165a15cc64c89fb1f263e2c2138b2f1f023e0c56c8ad71f12427c6368a471f062cb42b98c9918d22a245dd8a831a66296c53a909f18da27ec7c98f8b04fe1cb449e8b2f1f0237a46848a3b146a28e451b8ab3156e405463390071ebe357c6a98b9511c639ac79789a71582221c6ec8bcb011e1be46b78c9c948f291c59685731f122a2454189fb1f263e2c49e8deb19162cbc7c08de91a123e0c62b8ab9156a190c83581551f3e03248278cdd01c22edc6a98f7f16820a945934a479f0a319a62dc13d180641a478f4f8598061be47c28ed3032e316a835ca2320d628f45eb8a47188140565b88ab50916190c7148f9f02aa405284fc9fb1f263e2c60189f313e2275252dcc6915122cb42b98c9913f63e4c7c5813d165e3e047c18c0315b22b5c52d909f1ec6319c6368a211ad23b4c84c8f5e94b731a45448a83165a15cc64c89fb1f263e2c39682091bd6322c5978f811bd23e0c62b8c0314b6296451d89f313e228dc55a8ab71f12369c6208b6b13aa31b47588baf18ce401c7af833f1aaa3f1464e8d53011e30045ca8bbb15722acc0378bc9174930066008c0519a612dc3f78c509a9b1f2407a8d4d1efa26fc0948b931b453fee30f8ffa9b132b7c6388d890f9230146604a51a1a230c462b4b0d94522dbc5078b7b127a04f454790db1862293c62b90d113ae2c3470d8a5114522dbc56c8ad719762514683845b182129466518f029d13119c86e4caf975625ac6574d8996de24f45928c0519812bee56e8bbd150a2bec5cc50df950a2a6c18090df1732) (ReplayFast.packedGroup 6 0x2b5c56f8c0513e6292c6298c5496ff30245be8b7f149a40dc5bb850b0e8e2fbc6298177057e31545b98b4d195629ec66b8e1b18ae2c7c4ec89c11406379c61b8f171fa62de45b68e3d18962e447a48ba915b22ad456b869d0dda28fc6948fc69d972b6456b8ecb1a4234e457f8a2718f2334c59685731932323c1a6880519822ae455a8b4d170232ac525850b0e8e27cc15f8c0515be12dc6048b7d206e2ddc70d89c114063c5c7e98cf716c62de45b68bf91a16379c62b8c6d18822ebc82b4d0b9a6630d471e8b9121d6342a765cc5318a9415e12d8d3499a72b6456b8cd29a4334e457f8ad915ae34845258c5318a9348669c8cc11a42302456f8c05191e201456c8ad719a627ca5d7cbaf15b22ad456b8c831d563bbc82b8d2899a7314c4258c549a43289c69c8c8f100a24f465383ad18d233046998ad915ae2df452b8b7f149a40dc5bb8c0517de314c62a8b4d1956212c6908aed0e8e3b5415f81771912386c6188b1513b227045018c5721a2379c5b98cf91e2e3f4c5bc8e3d1722334a78bc7ff06f202a478b8ecb1e292c5e5d98ac314f22acc53b8ab715ae003434789a10682307c6508e3515423a4c433816f181a2f145e38dff1ba62f8458b84671d5e36d46ee8ee30f66121c8224c0d934233343478ab9156638e46cc86a7172d41be5d68bb71f313d1e7a3893d20b241ba65fc513197d40fe69c8cc115be30146478805143e167c8444c979a72323c49e905916de2c92774cc5318a931ae76e8a8f21a128ae69c8c8f100a293c6934c37986a2cb46f38cd7186d2ac64e8889f1afd3f463a28fd094133c2c5048f0293f73d1c49e8d42a03f315c7a3813d1932407a77cc4b71df13e6e64c8f47027a315c6368e41188142f67a3893d21793a465538e370d1e3be2576cb4d149e289c2858aed06ce1fb47484aed944e293c15f87469b7b36645768dbca0df08948374f4f97e63d724f9ca2713e52f265e488231e9d26e658f8a7b94f626e25f4ca7b17d1431e7cd90c698ab31548634b3394f62cca644ca7b191133e653d8cf89f872b747a74f47991e34e2748ce911e8d3e5e14d8a0c9f171ee477c4c7195be31c46608f8b15fd29b65fe8bf515be2ef45e285ad106e11e46388cc1180a29b426587c91da23e5c7e180c9176627ec6198f7f0d1e268460f882310ce29dc5598a79157236cc5508e3915622f345cb4fc394f631c47e183ad18d2323c402813d178a293c5de89b918ae2c7c5158cf918d610ec6f48cd717ca20f464e808f1c82312c5d68a5f052e208c7ae811d179a36cc24288671dd22acc55c8c9694bf297c55f8daf207e3ea252fd0470d7636ba7cbcf97218d3b4653d85ad18e23f0c1d68c69191e201441b8bf51da231ac4de4ed18b5a31c456f8cc1180a323c4028a4f17ea349c33985ad18e211e45fa8be502e2167c7688a5f15be323c4028c0717ea303463f8c0518a62c042d68a53196216945138a889da30eb46388c8f18a6431c62a8ed11f42302c53d8b37191237a46a988231efd2f9e53e8ab715663aba828cfab181527ee14b8f7f9b5e12146508a3a937b29ec52789b919ae2c7c59b8a2b087605c4605ca79137a302a7e1cc53180e30327ead0c714ae34e47cd8c0915fe10d481e82d915ba2f147ea4fe980e63fa2658ccb11f862bfc7bf89fa983327dc60c4b11950e0f445884bf397e6414269fcbd1168234fa693ca271a4d2d164e78b449e9b288c7a64a8d951a29ec5f34a8195022b22638ccb118e23b4a7c3ca4f0df2231c1ec8955218e109c5358f87161e2e247ac4e4f944a393a5e6c30117992c5e18a8b169af728b46bd4d639722358a714c2ef1c512d463b18b50a113289c8444cf5944a33d25a2cb4521652eae5d58cb69ac329346b04fa5975a3e92729ca231ca53b6e6f28edb18992dde8638c9314d604f456c8ad716ee314c62a82c31e3d2e8659685731932302c53c8a21144a31b44de8de71bc93e666498f991895435655a8adb1d422adc86a8ab315ae3aa415382d91772119c5478adf21ba36cc6da8a7d1786374c7578ba1173e366400384ef18ca38d46d88be1178e2e4c86a8bb900a62aa417c858715ea34ac6e884ef0b1a38cc60d8d1897870c446e84adb854e0b645dc805308ce2a3c56f87b5050e2124320855f0d3643746d98db517c22e4c8718bc71b6236646958aa905f20c4457a8c7b1b762b6c5e181dd1ce62adc55a85869b83273c05986db1c1d3f4e8638c9314d60d3456c8ad71fa63702738cb91150e1d043de8f490d763772737ce6f1ce22f147924b01981a2b545804cb19962431e53d90c69eef0a6c11281551dbf38f476f8edb951e3b6a7e3cba91f8d32fe2088cbe939314f41868db2a08b3bfc8224fdd944e2f941018fdca1471abc8514b7396e63c0a555ce3b15ba2aaa4e5c9cb1392386a4fdcc5d13f53eae7bb8faa960331745804e3f98c238fa6f6cc5d1bd93b6e7bb8eda9bfb31746fe4dff98ba37fa738cc5d1ce138ee62e8e3a9bdf31746f74c4d98c23132550cc5d1541303662e8c0c9dbf318476f49db93b6277c70f4fa1934a3e8281bca4d206d29165228a49169539065108e40a1671b6c8594b4b94422d2c09e8f071e422d6c5aa81d71e8a270470d4f87821e2c3a4f9c5a515130ea43a34f8b8b4a30127c9ca2b1e0d42de0cb90b69f0705548094c5d98ba324a655ca4b1702)))) (q (q (ReplayFast.packedGroup 6 0x330455c8ab315b23ce456d8bbd15be2f1479e8c05206e2ee45d582d91bf236646958b9317ea327c54689c905f214f46d58be51a462f74155906f191237a476a8c671aa6231c6be506f97ea34e464788050d82329c1d68c69166e3e643d58c0b1456286c76a907d19f140de57f8d39207a2b6c5e28adf177a3ce4547869b0cce157c12d8ab915662b6481b8d3919822b6c56f8c05191e24f45968cd720de2dc483e8b24a0df2bfc56d8bc5177a3ce45478b2d0ae634cc55c8ab31c7a379c83786a7158a37e45d68bb7203d41be57f8adb178a34e46608adf180a2cb466b8f39177a2a3c647893d15722acc8378823158a37e45b1907d164941be57f8d39207a2b6c79e8ca7075a31a46448ed51bd22cb466b855f191e20146da8daf120a327483e8a12a06f40dc8378afea06f37e456286a7104634ac6da853d155a3f0464f4adb9e7227e45478aff1a72096c2d78ca7075a31a46478d33165a37f42338adb206e2fb435384750f663fcc6f48c671aa63be40298eff1be216642ff8c9d155e335c51a8edf1a72323c1048b2d0ae62d0462688e719b531368688c4d18ae302c85e8c409dbf3b7c71f8b82955f34e464786c11a662cdc5578c0b218a30da7f9cc89155e33e281bcaff1a7240f479c8dfd15b6119c6048a8f0d36157c2d78c8f100a329c1d68c691a662cb481b90dd1b66014c7f9855f15fe34e481e8f391bfa119c86e903715b627e412d8c8f127a329c1d68c69165a15cc5578c891daa282462b8c4120fa394a504caff15b627e45478a089fe729ec67c8cd7186e315c6f48ed5166e332c7f98a550bca302c7ee85ff17ea37c4672883f1dfd2e0e5c18c0aa17b15f485e4aaf9a7230c462b8c8f127a3d8477c8aae94133d847f94f3d978a2b7421a8f3c945f34e4647893d145e41f45044f3994f229dc69c8ded15fe323c49e8f39175a40745bf8a2717ae40a457f8f39175a29e453b8d391bda40745bf8bd71982196c60283a9144e2ad412d8ab91e522f5415a8bf913ee323c49e8ca71a6635044f9907d1e0635c45b88ede93e7329c79c8aff156a096c55c8bad14f229dc69c8ded203a3ca45ea82b51a820eb47de8d53207a2dfc32d8dfd178a0a5c79e8a1f15ba2fe44f98c8f0ba231a46998c0f165a29ec67c8cd718ae2cdc7b88edd140a282c71e850718163b543e28beb151611d46339007093227aa545caff1a7240f434d855f191e201465383ad1b3236bc5fa8fdca05337a467c8be920fa2dc4781501d95fe2eb45dd8ab915662e4481b8df9178a37f279cc9f314f229dc6f68ca7075a31a46998c0f165a3ce457f8b2d0ae634cc6078bb9176e4074814901f1db9407657f8bb7165a335c7cc4f399e7229e453b8d391bda1ed457f8c8f127a2cb42b98a23203a10e483e8e531412310451a8b6f18ae0b6458f8de7151637943d58c0a9e7329ec67c8cd718ae37a459b8edd1f7a354c79c8a0b140a281c69c8c4b166e323c31a8209194e0eb4634850716a22dac7cc8c0b1c52190c670875318cd38a65418de9194e0eb46348d39191e2ad466e8e2917ca03241018ed518ce327480390bf13d53ce679c8d2f0f6a2bfc16c8a8b0f563e62697cc0b144a34cc6078c571dba281c69c8c4b14f229dc6f68bbb15fe40f42af87b50b5e323c09e8ca7075a31a455c8ab30a0e34bc79c8b1f05b22e445458db11bf225347938bc518ce37f476581e721ba3b527decbbb15fe2ae45598fbca03b34e4647893d1a66303c59685731dba315c6208e5320fb34e466081c70f923dea814cd39165a15cc647893d1a66350c71e901f1bcd27ce57f89f316c62eb45db8c4293e729e453b8d391bda2eec57f903d0abe1ed42d78ca7075a31a455c8ab313e60b645c88a8b1bf236c45e28dfd206e3c9c8148ca7075a31a4596857320fa34e464786c11a66303c62b8de71dba37946f187ab203a302a814c1e721ba3b5481449f39a72323c31a82091a66303c59689f318ae379c76e8e3d13f6335c6ed8d33181e27cc62b8edd1bce38f44fd8cf91bd229e453b8d391bda2eec12d8aff191e082465383ad15722acc55a8b7f0cb637f45e28df9172a354c7948bd5056a35043e287f31a05376e6258b6b09ce2d446ed4c439a72323c49e8d33181e2cb42b98f99203e335c76e8a23188540de12d8ef89bc734e4647893d165a3e6458f8de319ad3ca657f8d3916fe196c6fe8bc5207a1a6c2d780391e521ecc6954b7f84b616bc57f8ab9156a2dfa4f9c25b0b5e2bfc65383ad18d22cb42b98ab9156a29ec85e8a2318822dfc69c8c8f127a33045eb8f090cb61f246024b7f9a6a2cc415a8f2899a72bfc69c8c8f127a33045968573217a288c82c8c411e122f5c07d8fa51809348655890c6a0fb310485e8a7a985b34e46478635041234cc6078edd16a231da814cc8919f242f46254ff39bce34e456f8c0915fe323c6998a7914ee37b48688adb1fe638f277ccaff0cb63e92543cac315662adc5888a871d5e003477c8dfc9e572b0c5598ab7150e1d047578f2b001a40a27e8cfd118d52ac65128d39191e1b0436d8ab0a09717948254f8b9f16119c616501d93a24072765c9d11a72323c36082451ae543164e790c495ff34e457f8ad91d9631c483e4ecb9d96289c6908d3915fe334c6478805127a329c1d68c691a662cb456c8ad718f22dfc69c8aff19a6323c4028cc115b2) (q (ReplayFast.packedGroup 6 0x2ecc619868f14ee2a8460f886719422b0c7c18ea915722acc55b8e3b096e3a4469c8aff1fda2ecc6198ca115ae3cca748ceaf1d222a8c71c8ddd1b6a3e0c7508e9f156a2adc4298af7144936d66da8475040e380c3f78dd09bbb3e0c7508e9f156a2adc6ee8e5510a628967798586968b34e464786c11a66303c5a28de71bca302c4e88a2521c62d146f38de5181631e457f8d391fda2ecc6198c1f10ce26846668b190d1e38d45618f831d522a3c8688be71562431c16c8d2321aa38ec5e28aeb1efe36646da89051785438e76e811702e235ca691ca8f1a46438c5568db515d62f825a2cd39191e20143608a4f168a28c457f8d391fda2ecc61989a11a8a32843478b451a72315c6188c891bd22bfc5d98ac31f06320c65383ad18d22cb42b98ab915662ad455b8ad718f23eac63c8b45149e34e462b8c3119122bfc5d98ac31f06320c6478805194e0eb46348cc1165a15cc55a8ad7151e2eac5f38f9b1ba628fc56f8c67180a1be46934fab9f562e4471c8bc5178e302471d8f331aa63be475784111f3627647c38a3f18cd28c660589d102e228c421d84c91ae53ce65968573203d3d3657f8bb315862ae453c8ab315b229dc55a823f17563be45988d35154200dc7378b911c71334e86390898b3e42225a2cf8319062bfc596857319322ad45fa8c1b1f5e31b260dcad915ae116c7745089949e34e4647880519822b6456b9089180a2b7c604861b1ac22e147744e3395fe34e47f68bb3191e329c1d6868f134238cc60d8b1915562d148634aab983e219c3478aab15fd2ee65c88aff176643aa555c2d921ba119c5554f8395fe34e40068f831772334c7f68c3299a7334c7a68b1f1442315c79c90c7165a37f46f190d120b2335c7cc50599a72323c49e9059044a41da6f1cf4d19a6315c79c90c71a66303c59689f718d63e646f1829b19ad3d366698c571bce379457f8f8317723ce486387b50b5e34e464786c1194e0eb46348d33181e37f47a68cd318ae37f46f38de515fe3e0c5dc87b50b5e3f4460587ab1f1a334c62b8de71bca3f446058c47156a3e0c674869d0f562bfc5dc87b514f22acc53b8ab7150a418466e8ceb1bda221c5548a9d1c6d311e55a8f8319d2311c3d58aff17723ce486387b51a722ae453c8ab314ee37b486885ff20ea33b455f8abb1bf23ce48638cd318ae43444918d39180e3d1c67c8de917ca29e453b8ded1f061ed464788d11982329c1d68b931aa6350465383ad1e72431c4918d39180e3d1c67c8de91aa6275c7c18aff18d2187c7c38c669a83348c17c8d411146358c6f48de71a72323c65383ad1a662d245c38d53172a2e4c8688fe91c79358e6048adf1ac630145fe80dd1b2137e66fc8da3178a2f1c8078c089e9b3d346f48ed51b622bfc7c18bb90f6a16bc53c8a77156a1eac5428f8d19d617fc6f64db1981628946d889f71f1a31ac4a687451fb536c657f8f8317723ce48638849050e1ed469c8c8f194e0eb453c8a771bda43445a2cb451aa62f1c0948db09e9b3ce48638d39191e24f46448cf91e9a312a7e8cf39218e34e464786c11a66303c44f89d11fa23ce46904dfd95fe3e0c5dc825b157229e45598a7717563be46f68dfd17762e445e28df899a73e0c79c90c704b62cb42b98d391932323c49e8ca7075a31a46998c0f156a30c453d8c891e9a41646698c411f2e08942518edb18d6302c6db8f39218e34e482c8a2304b62bfc647893d19822dbc64b8f03180a2f5c7d24db798da33a434e8db71daa3be45428efb1bf936de55a8f8319d21a7479c90c704b629e45598a77156e2eac77c8ded1bfa2eec541903f1c6d3e0e79c90c704b6329c1d68c691a663e0c6db8a7b1eee334a7c1c00d15fe34e47c18bb31fda30ca7c1cd3318ae379c71e8f83165a310c67c8cd71bd22d045b58c4b1a66379c71e8f39218e096c57f8d39191e082465383ad181e2ae455a8fbd1e72431c12d8d39191e08246998c0f194e278c0398edd1f822f3c29a8d4112f2340a7ded0d118d63ef47ce8d5301e636ec6814b419f0633e46218c571bce37945a08f39218e34e46478209194e0eb46998c0f13f634e4647813d1c323ce44f290c693f743446358fbd13f634fc84b4b4196822c7c79c90c720162cf40398d39191e08240798cdaa01734e4647900b167a01cc34d8aff0d82329c1d68c69156a37a476a8d53178e36545f688ed18ce20dc51f8dbd0d3a37f477d8a2713b22a147078c0b015235fa6cacd39191e2cf403982091b292d0679c90c704b62bfc69c8c8f0412329c1d68d33181e2cb455c8ab521a231ac7de80e513f633e466b8de91aa603cc5a08d93179e139c3f98bd5189536de69c800d15fe2ecc7f68c329b772f3c3f98bd49f073ce48638d39191e24f482c8f8297ab350415a8bd4a12f425c67c4c4398ae3ce48638aff1a72323c09e8b63175a2edc58f8e1913ca3ce48638d33181e43446358a8f01ca310a4f2c9e513c6279c0398c7b9d0a1ada6d8cb931b620be463d8dbb092a36da807caff1a72323c13f8ca7075a31a4699900b1c7a187c807822513fa33e46f48c67197e354a807c9d70c3634e46478ca7075a403c7078d5316be37a46228cf8a01701cc8054b878c3634e46478b871ac13ce60068aff1a7240f479c8bb318653ce657f8d39207a1a6c333855f00f20a1c12d87b5191e033465383ad18d2) (ReplayFast.packedGroup 6 0x30cc3478ca7075a31a46f48ed5150e2c447358a1f1812354c1b987811e19307e58c90c715fe34e47f68bb319a630cc60f868f194e0eb46348c8f1a6629e453b8def13f23ce451f8f3919a629e457f8d391fda2ecc6198c1f14ee37bc0b789f91632431c3478f831d42323c09e8ca7075a31a46998ab5156e17fc2c38bf7164217fc7c18cf11a72323c4028a851df640246ec4b219daa32245908c31174e332c62b90d100e631ec6698f831d422adc55a816f0bfe161c5fb8b19218e320c57f8d39191e201465383ad18d23fdc7d78ed717ea13047bd8c3c98f72c5470c8c7a947f28fc6498c891daa3bdc80f8de721a2379471e8b3d181637044e78c0920962b745f790469e73334c53c8aff1a723fb45d98c33183e29dc6f7816f1632431c3478f831d4233c46478805194e0eb46348ab5156e3ce42ff858717ee35146448ed5150a3bec8048dd89a8b2bfc69c8fed176630cc4d08d450d1e0d047a68f8319062ad46748f989e732bfc69c8fed176630cc4d08d450d1e0d047a68a79183e29dc6f78a3f1e72379c8688de5181635fc57f8d391fda2ecc6698c33194e0eb46348de91c663b526bfcc891f3140266048be5201128fe58c90c715fe2ecc7c18c831a72323c4028ca7075a31a456c8ab515ae3ebc51f8bf5144e35fc6448c6709823dec5f04d7f9a72323c3608b371862302c62b866521a2273c36d8d7e97c3142c5258ee89ef734e466084cb06e63dea58ccaff1a723fb45d98cd31866307c43389a1163235143478e3506823e0c6418c8f100a329c1d68c69198229e453b8ab517c229f450f8ccd1daa322459b8c0b1a4634e46698ca7075a31a46668ed5191229f455f8be115fe3fb45d98c330d1e3e0c5478f371e922e446ea8da71f31348e6f789f919263d3416c8f991a463ebc51f90d517ea3b5c60283191a4d324e5d38c3118ae2cdc6058f831baa2c546498a6b027a34cc6f390d11c7a279c2f28e191d0a1ada666ca7d157e2f8457f8d391fda2ecc6198c1f10ce2684666868f1f063aac7508e9f15b22ad455b8ad71df638ec25b8e93151e3cdc5dc90eb1bba37545d1886b0f7a37347798cb91b353a4e57f8d391fda2ecc61989a11a8a1a3c53e8abf1df638ec77c84b7183e219c7498ca106822b0c55c8a79156629dc6f78aab08ce437435387b3172e3bfc71c8dc7040e0a8c7014a7d97c22bfc69c8fed176630cc60f868f15863e0c64786c11a66303c53c8ab314ee2adc75789d914fa3cac6f789f915563bdc6ea901f1742379c635904b1bca2fbc5008c0b1f162f946bf4a7d956e2acc5618f831d5e2f8457f8d391fda2ecc619868f14fa2a3c55390471d51412e69c8c8f1a66303c6f38c6b1bca38f48258c0a97c32bfc69c8fed1766334c61989a11a8a307c1a0868f15863e0c7508c83194e0eb46348ab914f22acc53b8ab5156e2f846698aff17663e0c6418d39191e201465383ad18d22ad450f8e6d05de3b546798c891fba2fd460d8eef162939b655f8aff1a723fb45d98cd31866307c43383411cda1a3c7c18ea71d463a6c6788a79156629dc55a8ab715ae317c7d48aa115023cdc60c8f1d0d4e11d456f8bc1191a374a5f0ceaf15062a146f78ed502de17fc644858717c229e460f8a771a722a0c6f78a85134233343478aff1fda3e0c7558c8315b22ad456b80c5019233947b58dcd162d2f867c58be1178a2f2471c8ee519d23d347cc4cd399a629e469c8aff1fda2ecc5a28c330d1e29dc57b8aa115062adc5598ac31f063abc79b8f491722287c60f8867068239b4647880519822b5c63c8be505de374c5138adf180a0ea451580e71a7233046028a5718122fd45fe8ad9151e369c6388bb314762f144d08e99199a36646cd87b3193d31e653c8a7715422a0c7c18cf115ae31e46e98fa915be3c72669d089218d2bde57b8cd3168a2bfc69c8fed176630cc3478a8f13422b0c7c18ea1191e201455c8ab3156a2adc5278a2702de17fc63c8587162e2bd47c18ea1156e2ad40b785ff0b0e3ab45598ad915ae2afc6e98c5f15be40fc77a8203218d2bd65fb8bf508762f947c58be1178a2f245cb8e3895ef42248634be1983e219c3478e3515fe38ec5f08af70d4e36ca7c5caff1a723fb48238f8b1c75334e57f8d391fda2ecc5a28c33134233343478f831d422ad455b816f0bfe161c6698ce59f06320c55a8ce915fe34e47f68bb31d562b6456b82d9179a37346cc8ce5178a2bd471d4b4595fe34e47f68bb3186632847c18b4515862b5c63c8fa5151e2f9c5ec8c7915ae40fc7994bd997b22b7c7994bd9a18e1a3c7c18dd515fe34e47f68bb317b22b0c7558cc115b22b5c6028e3b178a30346e683a91da13e9663c8aff1a723fb45d98c3319421a3c53c8a7715ae2a847d28aa315fe34e47f68bb315862ae45598bc5207e38e455290469547302430d8f3314f234e453b8aa115fe2ecc5618f83191e2ae45598ab71d5e2a8c71c8b651ac13e9669c8aff1fda2ecc6198b451b4e31e44d08ccd1f0637545ec8eab19822b6456b90c71d522b7c5e28c0507523e946668e9915fe34e47f68bb31f063aac56c8ad708ea1ecc6e68c9f1b353e966cc8ed11b99407e5968573203d3bde5478aff1a723fb45d98ac315722acc56c8ab50b2a3bdc34789a1068235147d28b311a6a38ec29a8e6f1c723f0c2f18ee49d5329e469c8aff1fda))) (q (ReplayFast.packedGroup 6 0x26e460d8fed1f06320c65383ad18d234cc55a8ee9170a2f8476a8319191233e459b8c31162a302c62b8ce91bce350c71e4ed79dae2e148448a4f14262fd48638faf1c8231b458a8de71a8632246f28e3d1bd2319c64e8f6d12e63e0c678808f0602375a7b6cc0b1eda27440b88d7a9daf26e460d8aff194e0eb46348ed51dae322458a88371c8126e660d8fed1f0633c457f8ca7075a31a459689b917ea288c53d8cf919ae2c7c6f48b37106e319c5138be515fe3e0c6418c1b1fda329c1d68c691a72288c53d8b1f1ef6431c5138cf9137220dc6338bb71bd22fd474e8cf1191e201455a8ef11ae62f445c68a8505de2e6c7d48c09193a29948514d7398363fb465383ad18d234e45118a7b163e2bfc5db8f8319062ad47788f7b218e289c67c89b9106e319c62b8de7165a335c59b8de917ea323c40286c11a6638f43d58c0b063235cc69c8fed165a288c66b8b371836329c1d68c6914f62c7c57f8bb71f06320c55a8ef10f56302c7bd90c705b22ff467c8de9191e1b045e28add086a31bc5cd886713b2393c6d74d739812299421d86af099232746b98d750f7a27fc61a4be597c22f9418c876b181632745428fa8944741f451189b917ea34e46478805127a33047298b711e062c940bb8c0515be302452687469ca734e4647893d1ca6288c4dc8bf51f063a846418aff100a330465383ad165a15cc6998ab5156e3aac5db88371de240f47f68d39191e20143608ca7075a31a45998a1b0632319a81ecbe1207a2a146748b9b1c7a30246f38a57149a315c60287471862310432d8bf70d5e32242c390111bd140f67c18e9d194e0eb46348b2d0ae6302c5c68de5166e379c6448c5718ce310469c8c0b166e32246f48aff194e0eb45f284c10ed6431c64e903d05b22fcc828831517563acc43390e09d57306c59685731a723264647893d1a6631b46f38de51c7a3aac4f18a0d05362d9c8638c0b05de30d2755cd39191e24f47298b2d0ae6306c58f8c41193231b44dc8f831d562bfc6998c0f15b22b5c6358edd1756330c73a88971e16431c81e8d2d1bf634346ff8ba31e852f8669c8c8f100a2b6456b8be09e872b747a14f0b944634e4647893d198208947858f0916b62d6407d8c0515be28546044d439a72323c49e8bd11a863d8480949b99372390469c8cc116c628bc6a48c049f5f306c7f68ca7075a31a453d8e41163d26e660d8fed1f06320c57f8ca7075a31a455a8a231f5e26e25b3cd39191e24f421c8a0c9dd32b6456b810f1dd130d657f8d39207a34cc71e8c3505b22fca5b1cb6316b6306c7f68b2d0ae634e464c8c8f127a329c1d68c69198234cc6078e4118da2c7c6f38a7b16e22d9c71e8c4120fa2fec6028adf1df230247598a4d1c4e2d5c5f78de71bca34cc7b68a01181643445428b911e5d2d5e5068f0918d604245018b5697f72bfc5fd8d39191e24f46998c0f01f63f547848f97044a31aa517cfed194e0eb46348d3918362c7c53d8b2d0ae632646368c8f127a34cc607907d145e3c2c7298c6b177a08948634d499a72295c6a48d27181139067c18c8315fe2ad47d74d27950a2e6a6a4cc1b1fda2cb42b98d391932323c49e8ca7075a31a46998c6d163e379c53d8de51a923db46054bbd98362bfc5968573193234cc6078c6d163e3b747b08dfb1881298e5318c08983734e4647880519822b6456b8c1b177a349c5de8d39191e04f460d8e411442283c7f68805194e0eb46348cc11a662cb456c8ad716fa295c5268c051396142c21d8bfd20fa3dec53186af14f633e466b90c718a6315c6f48c4b18aa379c64e8f45148a38644298aff02062eb46f48ca7075a31a469c8c8f15722acc16c8dfb1eba2eec5c88e711d763b545e38fa11aa5386671e8e1916ea276c35b4d2798122b7c6028d271496314c62a4bbd9836288469c8c8f100a04f46608bbd180a2b7c6048a4d1e4234e46608bbd180a2f4c5f28c8f027a306c7208fed15fe329c1d68c691a662cb45fe907d10da29ec67c8cd7218e315c76a8c4b1bce3e4c5ba8e3d05b237ec7a74f939a72323c60d813d1f253c863a382511e412ef65e98d39191e24f452b8c09177a2dbc4de4bbd95fe2f145de8be51fda329c1d68c691a722cb467c8cd71daa2cdc56e8eaf1816199418c90c718ce40f421a847518de219c6d749bda0fa2c92757cf8315662adc5428eae97a72f9469c8c8f027a306c7208a2117a63fb457f8805194e0eb46348cc1165a2ae455990890df220f4863903d170a41f43f58a7b19f2335c4de8c571bd2319c6258c9d08ea2eb452f8aff1a7240f44298db3090a39d477c4a5f980a295c6048bbd178a297c5368297104636640478f5d000e13bc5e68ee51cf12e165278d39191e20146608ad915ae1d1c1d48c0518a62b7c62a8c09170a2df45768e2697373e0c5598ab717353fb657f8d391fda2ecc5618f83191e08246998c0f15662adc619868f1632431c60f89f7151e334c6448b371862315c6358a83183e27dc6998c0f1a72334c6448c3118ae31ac58c90c715fe3fb45d98c330d1e38d45618c8f0d822ae45598da719ea31747004cf5972233d471c89d9178a2f1c77690429b4f334c6448c3118ae307c5478b19218e34cc6d38be91f3a30b46254a8398162a0c7578f371e922d245c88da717d23e7463b8c4a99a7307c58c90c715fe34e47f68bb319a6) (q (ReplayFast.packedGroup 1 0x330456c8ad714f633e47d78b1f1daa2fd441b8c670df2314c5158c55180a42dc56f8a62965b306c59685731a7232646478805194e0eb46348d331dae) (ReplayFast.packedGroup 0 0xa27165a41f45138b2d1372306c7f68aff1a72323c65383ad18d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000000000040180090000004000060440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000000000040180090000004000060440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j15.mpr trivial)
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,102,106,113,114,134,160,163,175,176,186,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b56,b57,b67,b80,b81,b87,b88,b93,b117,b120,b121]) rfl
