import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1158778375661147563935220793428)) (.fork (leaf 62127843385361) (leaf 54499815))) (.fork (.fork (leaf 4440523) (leaf 57729796874311)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 4358499) (leaf 132506789404873)) (leaf 53331750395977)) (.fork (.fork (leaf 4391295) (leaf 70927023808609)) (leaf 1119161876109595754168954421316)))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4456873)) (leaf 4260215)) (.fork (.fork (leaf 4227361) (leaf 53286355050)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 96210421899279)) (leaf 4260193)) (.fork (.fork (leaf 136905775308983) (leaf 693292363247137775041065943048)) (leaf 4325717))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4522487)) (.fork (leaf 4424105) (leaf 4489665))) (.fork (.fork (leaf 109411004637315) (leaf 124807791796355)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 460020114175) (leaf 688339999733882083300511727622)) (leaf 46732801122309)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4587987)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 55417431)) (leaf 54532587)) (.fork (.fork (leaf 42334217707533) (leaf 625)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4325659) (leaf 4391293)) (leaf 4456961)) (.fork (.fork (leaf 4309329) (leaf 34637770743847)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 52] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 757673105447744466510940487698)) (.fork (leaf 4211023) (leaf 53975463))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 466060649233)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1134023806189564056888371396682)) (leaf 4505993)) (.fork (.fork (leaf 99509896388629) (leaf 34636696870927)) (leaf 51533949)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4342033)) (leaf 121509793341517)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 46574649350)) (leaf 54122937))) (.fork (.fork (.fork (leaf 50419701) (leaf 68725987057749)) (leaf 62129454227497)) (.fork (.fork (leaf 128106594902153) (leaf 4506057)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 134702322065461)) (leaf 6425)) (.fork (.fork (leaf 4588021) (leaf 4522495)) (leaf 4456953))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 26941189365801)) (leaf 53332690001951)) (.fork (.fork (leaf 53008689) (leaf 1010224360840251973481320742936)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 901291679798411096616602468428)) (leaf 434515632827)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 16084304263614980227)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4374811)) (leaf 58384685)) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115955198962762645616)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(limitC h false)⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 53401953)) (.fork (leaf 132506789388457) (leaf 135804116066455))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 39058595863)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 154) (leaf 4538829)) (leaf 127008023044231)) (.fork (.fork (leaf 647) (leaf 30239724216359)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 470624609051)) (leaf 131407143526567)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1138976170440675999679115264076)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 4227393) (leaf 455858856691)) (leaf 4555181)) (.fork (.fork (leaf 66527500738601) (leaf 53762445)) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 55990941)) (.fork (leaf 4555201) (leaf 4473257))) (.fork (.fork (leaf 119307280507017) (leaf 139103322218709)) (leaf 56892171))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4407687)) (leaf 95111849811981)) (.fork (.fork (leaf 411561599739) (leaf 53025075)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 822053845287203942044074016780)) (leaf 51138609226)) (.fork (.fork (leaf 469013799703) (leaf 141303419347177)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 54352341) (leaf 121509793800333)) (leaf 45631544647683)) (.fork (.fork (leaf 128108608643271) (leaf 4358455)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 140200551833775)) (.fork (leaf 56908557) (leaf 138003542139035))) (.fork (.fork (leaf 4506083) (leaf 4473337)) (leaf 55958169))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1247918824308831417896466317432)) (leaf 99509627953173)) (.fork (.fork (leaf 99515801968661) (leaf 46734412161093)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4243757)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4292909) (leaf 4358445)) (leaf 4473301))) (.fork (.fork (.fork (leaf 435992208065) (leaf 54712833)) (leaf 35737953542169)) (.fork (.fork (leaf 4342091) (leaf 125909316690019)) (leaf 44532435656717))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 48990863402)) (leaf 4506055)) (.fork (.fork (leaf 135805190037703) (leaf 1143928535577249675704961974350)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 96216999387271)) (leaf 4309253)) (.fork (.fork (leaf 4407767) (leaf 53331750412305)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1242968575345848894931856703606)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4489679) (leaf 53331750395921)) (leaf 4301323))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4456951)) (leaf 454248047345)) (.fork (.fork (leaf 76425118900227) (leaf 89619258433539)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 42414448713)) (.fork (leaf 96218744217647) (leaf 7129))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 43891023967)) (leaf 4358529))) (.fork (.fork (.fork (leaf 49862577) (leaf 43354087511)) (leaf 141304358985975)) (.fork (.fork (leaf 4473239) (leaf 457335431929)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 64328208916533)) (leaf 61026049810471)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 66524279136309)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4243787) (leaf 118210990497927)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4489725) (leaf 643)) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 66526963769431)) (.fork (leaf 841863304062539150880236142612) (leaf 140204577906811))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 134702859460661)) (leaf 4596271))) (.fork (.fork (.fork (leaf 4571533) (leaf 116008879808643)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 140204578660475) (leaf 134705544192197)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1178595087880760525202285363292)) (leaf 52232775721031)) (.fork (.fork (leaf 92918464454791) (leaf 53221707)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 4456857) (leaf 42280214599)) (leaf 425253479199)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 135805726941411)) (leaf 57731139051561))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 16 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 128107668906121)) (.fork (leaf 101716972740661) (leaf 103916265447477))) (.fork (.fork (leaf 4571585) (leaf 48722395174)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 59930430972003)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 59929625469003) (leaf 4325653)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4260217)) (leaf 4538783)) (.fork (.fork (leaf 4276601) (leaf 141303956299993)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 55450203) (leaf 56695539)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 99509359501333) (leaf 464584073995)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 466194883345)) (leaf 105015105871919)) (.fork (.fork (leaf 4440533) (leaf 136904835670185)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1208304440340565946931072008296)) (leaf 52822711)) (.fork (.fork (leaf 131403384741935) (leaf 46173003905)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 5014111)) (leaf 35737416605737)) (.fork (.fork (leaf 106115691372719) (leaf 140200686117047)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 2698708711537573147103288501221146424141955106)) (leaf 51944013910)) (.fork (.fork (leaf 4210951) (leaf 4571567)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1228113899115955196763739390064)) (.fork (leaf 655) (leaf 106115288703129))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 52451565)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4440499)) (leaf 4407703)) (.fork (.fork (leaf 4587981) (leaf 577)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1129071441200555326253214793800)) (leaf 35737953558581)) (.fork (.fork (leaf 4374801) (leaf 119311307448473)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 58384681) (leaf 119310501748873)) (leaf 4587989)) (.fork (.fork (leaf 55761537) (leaf 4588033)) (leaf 4473223))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 35738221977645)) (leaf 55204413)) (.fork (.fork (leaf 44964896879) (leaf 57072417)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 4538837) (leaf 4342021)) (leaf 44535388905541)) (.fork (.fork (leaf 14844279480323) (leaf 62125695688749)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 26941055115281)) (leaf 4522421)) (.fork (.fork (leaf 123709622509781) (leaf 62126769446957)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 70926620958809)) (leaf 4588001)) (.fork (.fork (leaf 4276535) (leaf 713101823203226734181224775704)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 54483429)) (.fork (leaf 46734143692805) (leaf 62129722695761))) (.fork (.fork (leaf 4342109) (leaf 139105067032699)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 4309295) (leaf 4243797)) (leaf 4587977)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 1049843277800703140339202981928)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 51272843340)) (leaf 4309265)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 43435608825863)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 57285435) (leaf 72019286777859)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4243811) (leaf 58384705)) (leaf 66528440295513))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 451160662759)) (leaf 101716973658265)) (.fork (.fork (leaf 31339772813353) (leaf 1257824460501553204927940493436)) (leaf 599))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 136905775440055)) (leaf 123710025179351)) (.fork (.fork (leaf 69823216672815) (leaf 4268551)) (leaf 4276563)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 96210421866511)) (leaf 96217938911367)) (.fork (.fork (leaf 58203051) (leaf 53332287348821)) (leaf 4309293))) (.fork (.fork (.fork (leaf 400822870753) (leaf 140204578824415)) (leaf 110512261111943)) (.fork (.fork (leaf 53331750035473) (leaf 56515293)) (leaf 4374825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 128108608643239)) (.fork (leaf 100617059360903) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 4538779) (leaf 55974555)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 55810695)) (leaf 99517413531813)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 15971647750865510403)) (leaf 4522389)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70925010083873)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 4424177) (leaf 55630449)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 945862961526514563876414799934)) (leaf 87420906365063)) (.fork (.fork (leaf 58022805) (leaf 119311441272983)) (leaf 18144022437911))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 478410187567)) (.fork (leaf 130) (leaf 4407779))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4588003)) (leaf 861672762837928402911926845468))) (.fork (.fork (.fork (leaf 673) (leaf 50467438656)) (leaf 54876693)) (.fork (.fork (leaf 44) (leaf 125908377215173)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 41743278143)) (leaf 58384647)) (.fork (.fork (leaf 623) (leaf 1178586625400023222798062420060)) (leaf 53582199))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 100615985504407)) (leaf 136904298930377)) (.fork (.fork (leaf 130303739076653) (leaf 70927023824991)) (leaf 693292364427729395758477246472))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 80823165411331)) (.fork (leaf 99517816021045) (leaf 926053502972490749277473914966))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1109252612881106658073752371264)) (leaf 4399639))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4407707)) (leaf 29140078370853)) (.fork (.fork (leaf 4530727) (leaf 4522395)) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4456929)) (leaf 397601252055)) (.fork (.fork (leaf 54663675) (leaf 4227369)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4407683)) (leaf 44535523123271)) (.fork (.fork (leaf 4588017) (leaf 140203907735783)) (leaf 4456919))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4587979)) (leaf 57039645)) (.fork (.fork (leaf 139105067245789) (leaf 70926621089889)) (leaf 250))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 85218258280459)) (leaf 139103322218701)) (.fork (.fork (leaf 57105189) (leaf 106115557138605)) (leaf 47415999)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1010224359954776731096469012504)) (leaf 66526426767385)) (.fork (.fork (leaf 461496689413) (leaf 461630923525)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 50976825) (leaf 673482904471784551806394269704)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 57432909)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC false 3 6 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 66528306044981)) (.fork (leaf 458543538941) (leaf 136904835899561))) (.fork (.fork (leaf 4342099) (leaf 4473305)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 4391291) (leaf 827006209981051255601953849358)) (leaf 54494462076)) (.fork (.fork (leaf 53795217) (leaf 139104664461493)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136904298930389)) (leaf 455456154355)) (.fork (.fork (leaf 130307497500845) (leaf 67626072694811)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 54696447) (leaf 1084492905179650891422031331382)) (leaf 4440573)) (.fork (.fork (leaf 4473319) (leaf 69827109511223)) (leaf 65424633258007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 871577492225609515379708264480)) (leaf 4473315)) (.fork (.fork (leaf 136901614280873) (leaf 52642485)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 4506029) (leaf 53328528793617)) (leaf 70926889607285)) (.fork (.fork (leaf 50601672770) (leaf 53332287234073)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 57252663)) (leaf 55401045)) (.fork (.fork (leaf 141304224751841) (leaf 851768033450251791294591041560)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1025081454921766890906921844766)) (leaf 46843117578)) (.fork (.fork (leaf 95117218521101) (leaf 110512261243017)) (leaf 140202699579551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1188499817268455153417690808416)) (.fork (leaf 4424129) (leaf 52631811))) (.fork (.fork (leaf 55220799) (leaf 26)) (leaf 53332287299617))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 58384719)) (leaf 4497955)) (.fork (.fork (leaf 48051224604) (leaf 55040553)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4260119)) (leaf 132507057627309)) (.fork (.fork (leaf 4243837) (leaf 4342039)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 137997233135739)) (leaf 439079592649)) (.fork (.fork (leaf 464449839883) (leaf 137997098901595)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1193447346517305449837751713954)) (leaf 136905372803273)) (.fork (.fork (leaf 55614063) (leaf 76424849481731)) (leaf 4571537))) (.fork (.fork (.fork (leaf 53598585) (leaf 1143923699357457876775989264462)) (leaf 66526426865737)) (.fork (.fork (leaf 56187573) (leaf 124806046703747)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 476665144109)) (leaf 139100905971885)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 127005338443943)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 478275953455)) (leaf 629)) (.fork (.fork (leaf 4538777) (leaf 4309321)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4522461)) (.fork (leaf 70927023611969) (leaf 53332287348761))) (.fork (.fork (leaf 48453926946) (leaf 1238016210762704572061983604852)) (leaf 4358509))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 440556167885)) (leaf 50796579)) (.fork (.fork (leaf 4522423) (leaf 649)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1228113899115955198964373520496)) (leaf 52883652708)) (.fork (.fork (leaf 123709622493337) (leaf 970595771292620742025836265480)) (leaf 4489727))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 48934106505287)) (leaf 136905775440087)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 140202699514015)) (leaf 452771472107))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4227433)) (.fork (leaf 4243835) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 57729796874309) (leaf 40266702889)) (leaf 47601309))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 134702322327605)) (leaf 58384717)) (.fork (.fork (leaf 4522451) (leaf 69825364418639)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 53188935)) (leaf 4210967)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 48338679)) (leaf 4456945))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 92919001391241)) (leaf 120407194820635)) (.fork (.fork (leaf 4424133) (leaf 455321920243)) (leaf 4506087))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 56498907)) (.fork (leaf 4210975) (leaf 585))) (.fork (.fork (leaf 49796268086) (leaf 990405230067978467210733617168)) (leaf 48933703852103))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 54893079)) (leaf 4407731)) (.fork (.fork (leaf 4440475) (leaf 64328745918563)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 58384657)) (leaf 123709622493385)) (.fork (.fork (leaf 130303739125805) (leaf 72019286745091)) (leaf 4440493))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4292929)) (leaf 53332690018385)) (.fork (.fork (leaf 4432411) (leaf 47380054034)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4456897)) (leaf 4432411)) (.fork (.fork (leaf 4587973) (leaf 45099130993)) (leaf 4325755))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 679)) (leaf 121509793849421)) (.fork (.fork (leaf 141304358969569) (leaf 113810124972175)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4456911)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 113811198697607) (leaf 445120127705)) (leaf 54680061))) (.fork (.fork (.fork (leaf 55941783) (leaf 931005867666333557035696324664)) (leaf 131407277777123)) (.fork (.fork (leaf 141303956250817) (leaf 99517815234611)) (leaf 4391243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4555183)) (.fork (leaf 112711552868493) (leaf 657))) (.fork (.fork (leaf 122) (leaf 4506059)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 99513654517813)) (leaf 645)) (.fork (.fork (leaf 57662313) (leaf 4563499)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 139104127590573)) (leaf 437603017411)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 87421577420827)) (leaf 671))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4555249)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 31339638497305) (leaf 4465183)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 134702322573365)) (leaf 4276533)) (.fork (.fork (leaf 49108821) (leaf 131403384938543)) (leaf 55056939))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 48933972287513)) (leaf 98416693764227)) (.fork (.fork (leaf 53332689936415) (leaf 68726792429613)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 950815326183454880137596502112)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4210971) (leaf 128107668906181)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 136904298930391)) (leaf 4391289)) (.fork (.fork (leaf 437334549187) (leaf 66528305913909)) (leaf 69827109511255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 405521064685)) (.fork (leaf 935920755438411884356153589818) (leaf 56924943))) (.fork (.fork (leaf 4325685) (leaf 4358523)) (leaf 926053502972486242928262037558))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4473299)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4243795) (leaf 72018481422339)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4440549)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 47834058006599) (leaf 454113813233)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4555259)) (leaf 4530727)) (.fork (.fork (leaf 4325697) (leaf 65427317907527)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 139105066262651)) (leaf 665)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 69827243663455)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4571565)) (leaf 57730333810761)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4555261)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 66527500509225)) (leaf 4407759)) (.fork (.fork (leaf 141304358985951) (leaf 96211495673871)) (leaf 4268551))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 891386950410734484999266664520)) (leaf 53330676293649)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1105924)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4440517)) (.fork (leaf 4473335) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 140203773452463) (leaf 132506789388489)) (leaf 39035280089091))) (.fork (.fork (.fork (leaf 4399639) (leaf 4456855)) (leaf 135805189939383)) (.fork (.fork (leaf 4276505) (leaf 4342041)) (leaf 4506085)))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 58384765)) (leaf 473846227747)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 118209782145159)) (leaf 112713566560333))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 122610110881991)) (leaf 45501833335)) (.fork (.fork (leaf 124805644050563) (leaf 118211393151111)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 127005875364007)) (.fork (leaf 58384761) (leaf 55531042086981))) (.fork (.fork (leaf 57056031) (leaf 50064736314)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 4227425) (leaf 124808731320451)) (leaf 4391267)) (.fork (.fork (leaf 58384725) (leaf 48934106112023)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 69825364353055)) (leaf 831958574674898568059919368208)) (.fork (.fork (leaf 4571573) (leaf 767577834835439091427274276902)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 135805324288227)) (leaf 99509896388659)) (.fork (.fork (leaf 58384693) (leaf 1158785629363652716749034913876)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 136903762043081)) (.fork (leaf 473577759523) (leaf 30239724199943))) (.fork (.fork (leaf 95111044505613) (leaf 47830836387863)) (leaf 58383297))) (.fork (.fork (.fork (leaf 452503003883) (leaf 140203907735759)) (leaf 53778831)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4407755)) (leaf 4243739)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 734096635537178628)) (leaf 68727329169461)) (.fork (.fork (leaf 4489697) (leaf 4538849)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 123709622395033)) (leaf 53554823278)) (.fork (.fork (leaf 439213826761) (leaf 51132458688581)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 91818415939715)) (leaf 4342047)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1163730740281207899548793618518)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 136905775325399)) (leaf 40669405231)) (.fork (.fork (leaf 53330676293663) (leaf 56302275)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 812149115899473287231209766920)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4522393)) (leaf 4522491)) (.fork (.fork (leaf 4227405) (leaf 4489631)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 713101823203226734181224775696)) (.fork (leaf 119307280507029) (leaf 70926889590881))) (.fork (.fork (leaf 450892194535) (leaf 762606125262424593148619816980)) (leaf 673482905652376172523805573128))) (.fork (.fork (.fork (leaf 4407763) (leaf 66528440148023)) (leaf 62129453998121)) (.fork (.fork (leaf 4571529) (leaf 69826975031351)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4276531)) (leaf 100615985488007)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4489713)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4563499) (leaf 43433863553039)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 53823291506) (leaf 4440525)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 106115288703145)) (.fork (leaf 55530505150469) (leaf 58384767))) (.fork (.fork (leaf 56122029) (leaf 109411541508227)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 475054334761) (leaf 432904823479)) (leaf 4440531)) (.fork (.fork (leaf 117111747322053) (leaf 57219891)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 87421577519247)) (leaf 4424165)) (.fork (.fork (leaf 21441483431939) (leaf 469148033815)) (leaf 4358451))) (.fork (.fork (.fork (leaf 4587983) (leaf 53332555735117)) (leaf 4407743)) (.fork (.fork (leaf 118208171548823) (leaf 4538845)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 133)) (.fork (leaf 30238247673863) (leaf 109410601984131))) (.fork (.fork (leaf 4538769) (leaf 1049828770395719859609753681960)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 4276485) (leaf 128105521160329)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 64328477483107) (leaf 990414902064898750246649167888)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4227453)) (leaf 4391241)) (.fork (.fork (leaf 134704738771141) (leaf 4292989)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4309289)) (leaf 140202833862815)) (.fork (.fork (leaf 120406926319643) (leaf 54843921)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 55530236715013)) (leaf 48933703852101)) (.fork (.fork (leaf 118208171532423) (leaf 57990033)) (leaf 4555235))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 54155709)) (leaf 105015105675311)) (.fork (.fork (leaf 51353703) (leaf 140204310323383)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 125906229502117)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 44535388905489) (leaf 1242968575382764907675556167798)) (leaf 49682331))) (.fork (.fork (.fork (leaf 4407775) (leaf 127004935774343)) (leaf 866625127531766708720460546126)) (.fork (.fork (leaf 4260169) (leaf 1129071441495734758279226654792)) (leaf 4276579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 4325687)) (.fork (leaf 140204578824383) (leaf 11545744547843))) (.fork (.fork (leaf 59930162520133) (leaf 441898509007)) (leaf 4342043))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1183547452611514839356069363806)) (leaf 135804250415255)) (.fork (.fork (leaf 457201197817) (leaf 4571575)) (leaf 767577834835439091427274276886)))) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4391245)) (leaf 4424149)) (.fork (.fork (leaf 4325683) (leaf 140202833862863)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 56679153) (leaf 66527500738633)) (leaf 53331750412361)) (.fork (.fork (leaf 4211071) (leaf 66524279119897)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4407751)) (.fork (leaf 140204713140347) (leaf 50042823))) (.fork (.fork (leaf 70926889525313) (leaf 53332690001999)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 54139323) (leaf 452637237995)) (leaf 128104447402121)) (.fork (.fork (leaf 95115071037453) (leaf 4440501)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 84122371432583)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 53205321) (leaf 53328528744465)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 56367819) (leaf 4440541)) (leaf 4292939)) (.fork (.fork (leaf 70927023825015) (leaf 118207768879239)) (leaf 4211015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4571545)) (.fork (leaf 83022322917507) (leaf 4243805))) (.fork (.fork (leaf 4391269) (leaf 55531042054213)) (leaf 135804116164759))) (.fork (.fork (.fork (leaf 52828443) (leaf 47782756376)) (leaf 57645927)) (.fork (.fork (leaf 140203907735727) (leaf 1109271653573455062323789299776)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1044890913106860332580175134758)) (leaf 4243763)) (.fork (.fork (leaf 58384665) (leaf 58384671)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4211043)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 136904298930329) (leaf 4309347)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 47830433718279)) (leaf 48934106505241)) (.fork (.fork (leaf 69827243728991) (leaf 56154801)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 460154348287)) (leaf 35736342749201)) (.fork (.fork (leaf 66526426865689) (leaf 69823216607263)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 54319569)) (leaf 4538839)) (.fork (.fork (leaf 70927023349823) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4522465))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 1188499817268455151218130681952)) (leaf 47833655336967)) (.fork (.fork (leaf 4506031) (leaf 141303419248833)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(endC h 14 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 470356140827)) (.fork (leaf 4522463) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 58384741) (leaf 708149458509379421723259224078)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 50198970428) (leaf 38521659407)) (leaf 457066963705)) (.fork (.fork (leaf 136905641205941) (leaf 141303956119769)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 817101480593356630685620125706)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 107212249784323)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4489723) (leaf 1138976170883411369896697168012)) (leaf 69827243532351)) (.fork (.fork (leaf 25840603750407) (leaf 99509896421429)) (leaf 53002939))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 442032743119)) (leaf 101716973494325)) (.fork (.fork (leaf 35738356211743) (leaf 4243717)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 414648984323) (leaf 131404458745903)) (leaf 134705812644067)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4473303)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4587991)) (leaf 615)) (.fork (.fork (leaf 4227457) (leaf 4292891)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141303956250849)) (leaf 4276521)) (.fork (.fork (leaf 110511187435657) (leaf 112713163448397)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 931005867666333557036501631032)) (.fork (leaf 55073325) (leaf 112705378295877))) (.fork (.fork (leaf 40132468775) (leaf 119311441764563)) (leaf 53942691))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 95115071168557)) (leaf 132507192058031)) (.fork (.fork (leaf 137997233119323) (leaf 58384737)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4342085)) (leaf 80814775779332)) (.fork (.fork (leaf 51407077454) (leaf 4555237)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 4407727) (leaf 95118829920301)) (leaf 4325749)) (.fork (.fork (leaf 47111585806) (leaf 130304812884013)) (leaf 140204310323415))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 95110776053773)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 140202833862871) (leaf 4522453)) (leaf 4358453))) (.fork (.fork (.fork (leaf 4506097) (leaf 475188568873)) (leaf 70926620958785)) (.fork (.fork (leaf 443643552467) (leaf 4211031)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4260121)) (leaf 54303183)) (.fork (.fork (leaf 4334095) (leaf 140204578889967)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 70927023743041)) (leaf 436126442177)) (.fork (.fork (leaf 105015642808479) (leaf 4260113)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 100615582834823)) (.fork (leaf 58399683) (leaf 127005338427527))) (.fork (.fork (leaf 17044108140551) (leaf 101717107974297)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 54860307) (leaf 4473271)) (leaf 58186665)) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1138976170883411369896294056012)) (leaf 139105067245805)) (.fork (.fork (leaf 67626206978075) (leaf 1084509830141125496230477217846)) (leaf 4227333))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 693292364427837482149534138376)) (leaf 443509318355)) (.fork (.fork (leaf 4235779) (leaf 43433863536647)) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 131403384971311)) (.fork (leaf 4555177) (leaf 4456849))) (.fork (.fork (leaf 66526426882073) (leaf 85222151577731)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 128108474425541)) (leaf 48934106603603)) (.fork (.fork (leaf 4276565) (leaf 4243781)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 767577834835439091427274178582)) (leaf 72019286728707)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 92919001325703)) (leaf 4260129))) (.fork (.fork (.fork (leaf 4588009) (leaf 4211039)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4588027) (leaf 52480950366)) (leaf 127008023109831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 51714195)) (.fork (leaf 583) (leaf 473711993635))) (.fork (.fork (leaf 47832447049751) (leaf 881482221023039860632889884708)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 601) (leaf 683387635040034771392100712452)) (leaf 4506061)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 56875785)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 732911281978507899821858521096)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4325753)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4588005) (leaf 4424137)) (leaf 4407783)) (.fork (.fork (leaf 57613155) (leaf 120406926254107)) (leaf 950815326183454877938036244544))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 70926084186217)) (leaf 37934560485379)) (.fork (.fork (leaf 96210421899303) (leaf 57730333745221)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 62129722662957)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4374789) (leaf 4366867)) (leaf 51132458688525)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 56335047)) (leaf 141304358772929)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052364)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4374809) (leaf 140200686117023)) (leaf 121510330736837)) (.fork (.fork (leaf 4407711) (leaf 4309255)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4243789)) (.fork (leaf 136901614297269) (leaf 458677773053))) (.fork (.fork (leaf 4424185) (leaf 78624276406403)) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 139104933028021)) (leaf 136905372803303)) (.fork (.fork (leaf 55528894341157) (leaf 4571571)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 89619526868995)) (leaf 635)) (.fork (.fork (leaf 56548065) (leaf 4374835)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4260137) (leaf 66524816023605)) (leaf 61026049810447)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 57629541)) (leaf 139103053717709))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 44025258081)) (leaf 4506001)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 35736342749209)) (leaf 64328209031237))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 467671458581)) (leaf 124808194449539)) (.fork (.fork (leaf 134706081079523) (leaf 141304358904033)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 141304224751857)) (leaf 24740152582149)) (.fork (.fork (leaf 62125695672361) (leaf 141304224686305)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 648721082183211673325238550535)) (leaf 4260161)) (.fork (.fork (leaf 631) (leaf 437468783299)) (leaf 4424073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 131405532487823)) (.fork (leaf 48856629288) (leaf 4292895))) (.fork (.fork (leaf 134702591025205) (leaf 841863304062557166928214507588)) (leaf 653))) (.fork (.fork (.fork (leaf 4555263) (leaf 226)) (leaf 52229017165851)) (.fork (.fork (leaf 127008828317795) (leaf 1247920940039705221737177874552)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1119166712108022117865006071876)) (leaf 56531679)) (.fork (.fork (leaf 4276503) (leaf 51675545682)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4292945)) (leaf 4342049)) (.fork (.fork (leaf 29138736029701) (leaf 836910939368709853920291733522)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4424081)) (leaf 458812007165)) (.fork (.fork (leaf 42682916941) (leaf 4489645)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4325665) (leaf 70926621139033)) (leaf 4588031)) (.fork (.fork (leaf 45636067449) (leaf 58039191)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 141304358985967)) (leaf 5014110)) (.fork (.fork (leaf 100617059377319) (leaf 58219437)) (leaf 4407803))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 48934106603545)) (leaf 4210999)) (.fork (.fork (leaf 56482521) (leaf 132507057823917)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 110512261177481)) (.fork (leaf 16079734143533146123) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 55530505183301) (leaf 99517816152117)) (leaf 4473241))) (.fork (.fork (.fork (leaf 58384713) (leaf 29140078338053)) (leaf 4227353)) (.fork (.fork (leaf 70925010313297) (leaf 85221748859011)) (leaf 110510650499207)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4571551)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 107211712913411) (leaf 438945358537)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1005271996146404661023355322390)) (leaf 58006419)) (.fork (.fork (leaf 127007083520135) (leaf 4456841)) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 136904835899593)) (.fork (leaf 47830836371463) (leaf 4555257))) (.fork (.fork (leaf 136905372803241) (leaf 4374837)) (leaf 4571547))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 69825498701903)) (leaf 98)) (.fork (.fork (leaf 70926889607261) (leaf 5021876)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4334095)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 105014032031895) (leaf 822053844696854088489839919116)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53385567)) (leaf 464315605771)) (.fork (.fork (leaf 52212482138) (leaf 633)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4227345)) (.fork (leaf 59928820162629) (leaf 4227381))) (.fork (.fork (leaf 55531042021381) (leaf 451026428647)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 47961801) (leaf 4211027)) (leaf 68725718556749)) (.fork (.fork (leaf 464852542219) (leaf 48319692832)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 394513867473) (leaf 95119232573485)) (leaf 80823433846787)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4440571)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 127008962797667)) (leaf 639)) (.fork (.fork (leaf 4456905) (leaf 4374849)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4243813)) (leaf 85214231748619)) (.fork (.fork (leaf 53017886822) (leaf 35738356146207)) (leaf 4596271))) (.fork (.fork (.fork (leaf 42817151055) (leaf 34638307647519)) (leaf 57088803)) (.fork (.fork (leaf 35737416622125) (leaf 443777786579)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 403910255337)) (leaf 68726792233005)) (.fork (.fork (leaf 444985893593) (leaf 4538831)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53331750363153)) (leaf 87421443301511)) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 7 15 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 141303956119745)) (.fork (leaf 53959077) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 4571561) (leaf 140203773255855)) (leaf 4407799))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4505987)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 575) (leaf 52271319)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 463107498759)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 7194383321030331514884) (leaf 14844950634499)) (leaf 4505997))) (.fork (.fork (.fork (leaf 4325757) (leaf 57596769)) (leaf 127008023060679)) (.fork (.fork (leaf 122609976598687) (leaf 18144022454287)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 39192829977)) (leaf 138003407855771)) (.fork (.fork (leaf 44535523156041) (leaf 66526963769429)) (leaf 4391251))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141304358969585)) (leaf 55253571)) (.fork (.fork (leaf 4456839) (leaf 812149115899509319876720754696)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 120406925860891)) (leaf 4571527)) (.fork (.fork (leaf 4227437) (leaf 4292973)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4391297)) (leaf 4407719)) (.fork (.fork (leaf 121509793800269) (leaf 4292941)) (leaf 399212061403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC false 10 20 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 62128917192721)) (.fork (leaf 4497955) (leaf 47832447000599))) (.fork (.fork (leaf 138003407790235) (leaf 688339999733990172990103502854)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 70926889607277)) (leaf 464718308107)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4342101)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4440469)) (leaf 4424161)) (.fork (.fork (leaf 453979579121) (leaf 42334217674757)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1158785629216065251710269030484)) (leaf 53332555767885)) (.fork (.fork (leaf 4358441) (leaf 141304224768237)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4522489)) (leaf 35738356211759)) (.fork (.fork (leaf 53565813) (leaf 127007486189767)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4465183)) (leaf 56171187)) (.fork (.fork (leaf 44535523123217) (leaf 135804250415303)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 54628696190)) (leaf 70926621122649)) (.fork (.fork (leaf 96214716899367) (leaf 135804116164807)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4571523) (leaf 16084238292916330507)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 1188490447982663666200514658400)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393e5448de29c9b1afc6f14e4b84f2378a724c4991bc5391e6f088611bc539166f084291bc5390e5098de29c83378c3238de09c7f378c3ae8de09c7b378c1908de09c77378c48e8de09c7337842988de29c6f378c0798de09c6b378c5cd8de09c67378c3f18de09c63378c1d48de09c5f378c2e18de09c5b378c5f68de09c57378c18b83449c53378c48783449947328c6f14e279bc60cc46f04e258a82378a711c7f11bc538861db8de29c3f20cc1224e1d97121f440854e1b9bc2378c3da85310c8e0ddc489883a9c3326441aa4e179bc2273423c8a2d0f5a385600b8e01887e183a6edcddb0d520e4a6fec41f1a3234546878dfd121a2eb43628c5f1be2204470085d49c2337bc31d80ed0669384e54087ef0ca23824367852b1c26376c6c18e07079e14fc1c984310d5215bc18e817d1c21384e1c2848307253846300826e9c1329646c18e089c1f0c444848d6f1ae6298a706cd851c172964704cad304dd381e6eb8c0919da33ac17c81db108a3772702cdef191632247028c891bfa0cd2702cbad1a7e0cd43b8885b01d9380e3628bd69c032b242704dff98421d5419a4dfd9bde107c076890d10b61b143b88bd71a820b2c6fc4dfb96321d6c19c4df996a237e462a8c571542175405685689bf3374c52a812b12a602b45508c5b0ba937de6f7863b01da0cd26fac7d91bdf09fc6f9c9cf05962d446f88df318ae316c6f74df39be60d8446689cf07ba0b2c5d680ad1a2217526f9c12b0ad229546e98c551542342468585d5175a1e6c1ee88cc9be3316462e8def97fa374c5508ded92a629526f5c385090614aa6f4c2a11289379652c871715a6255c6f24de789c217526f2c48d1afa09ba6f0cb4f1bc1378e3c98de191d213da6efc51519d223fa6eec5151b6223fa6edcb771bb32bdc6ebcc09080d375607b8b1f1432118461a4dd390661b9a6e8c40b0cc9373e4fc86649b9b077c3324dcb95f619926e4c73f0cc9371e17e86649b8b23dc3324dc38a1219926e0c2650cc936fe24386649b7b010c3324dbb977e19926dcc7ff0cc936de15786649b6b19941a4821c9b67199451c821c9b631994225821c9b5f1b743bf4dad852a1dfa6d5c89d0efd36a625a877e9b4f01dc3bf4da597ee1dfa6d1c271126d368624889369b3f013c49b4d9d979224da6cdc805126d36661e889369b2f270c49b4d958bda24da6c9cb49126d36463c489369b1f0d5c49b4d8d928e24da6c5c55b126d362608f89369b0f21d449b4d85926e1dcc2a74d83926e0cdc2a74d81926e04142a74d7f926e2ec42a74d7d926e26bc2a74d7b8cca08fc0884d798cca117c0884d778cca00740884d758cca30c40884d73926e250c2224d71926e155c2224d6f926e04642224d6d926e29042224d6b96ca1dfa6b4c4850efd359e3bf8041068935963bf8bbb0689358e3bf87fd068935863bf83c50689357e3bf89bb068935763bf82ad0689356e3bf88af0689356622280cd126d355e2228b75126d355622287bd126d354e2228383126d35460db81109a9f1c540884d4d859e04426a5c8d30221352629e81109a8f04445d38a349a8b04441d98a349a8704442e68a349a83044454e8a349a7f044436f8a349a7b04444a484449a7704442ae84449a73044409084449a6f044452384449a6b10743bf4d33888a18e40884d31888a07d40884d2f888a2c3c0884d2d888a1d4c0884d2b82521112694ca530889349e33f84449a4b09042224d2398661112690c8630889347e21584449a3b285c2224d1b888a06140004d19888a2a6c0004d17888a1b5c0004d15888a0a3c0004d13888a225c0004d11888a12bc0004d0f888a01c40004d0d888a2fc40004d0b888a20940004d09888a0fc40004d078b360872682ca7d0439340e359821c9a0309ac10e4cff8092087267ecbc5043933ee1e5821c99f30d3c10e4cf7927e087267ac555043933ce10e8c490cc933c610e887d0cc933be21e821c99db087419d866499d708745da866499d308744da866499cf13bc1a24ce581760d12671cb5d068933863d5834499bf259c1a24cdd8cae153a66dc20b0a9d3366596854e99af1dbc2a74cd58666153a669c9290a9d33462a786e5126d333e14e854e999b08740bf8a349997087454a8a34999308743688a34998f08741438a34998b2b641a24cc38e3a0d12660c2d7068932fe46c8344997b13a41a24cbb96b20d1265cc7a3068932de1b78344996b25841a24cb3868a02543bf4cb18f060d12657c34506961dfa656c34512761dfa655c3450aa21dfa654c3450cd21dfa653c34504461dfa652c34510f61dfa651c525068932863258a34993f2c8451a4c9d8ec628d264dc5371469326607c8a34992f2e7c51a4c958fd228d2649ca3511be0442648ca3501720442647c7a91469323651a89650221322e51a813d0221322651a86930221321e51a846f0221321651a802f0221320e51a85d10001320651a818d000131fe51a8a9f000131f651a86e3000131ee1a283d50efd31e655f834498ef0b041a24c7589ae0d12639c001014628d2638c0010f1e28d2637c00106b228d2636c603000131ae169800098d3119c0004c67804a0002632cc0b0001318e0008a750889318600086ab0889317e00089b9088931760008aad0889316e00086f50889316600084c70889315e0008091088931560008b3d0889) (q (ReplayFast.packedGroup 6 0x23527fdc5b91ace05e27b9c6771ee53dc61098f709f5b3eb40114f0785de3c1a7d7cfaf065d376e6ed879c9efb3df43004dfd9e7a0d026eec6231bb93f7e7ef8a729f272e5c61383929e8709d4383855f087624b44d884c10c363d0c7c9837b11821b1435c83551e663c246fe4fe59fca2fca7fcc0030b7a21fa7fbc3551feb1ae44604ff3887e1ac27f8cea10f5a28cc7f7c9e31fdb16f40014feb81c2281453588e717f226a45938243016236cc7f1851507262a0446a873b00ce29641d386511442108c3f7804d12f612dc06d87290b8a15fc7cf4fe99dca215467e82569fcf0e4c54084831f7d3f9629c8f6b16713f8e6d9851507262a0439d88910b1e309c5cb4fe1940a146a7d1cfa301c13f7e47f8fdd93ea23d27edc0fb1fb3064c2234fd79db23e227a1cf431e0d3f562b1872f04ed3f4e21f87ea9fa3163c6eec5070e7627d46ee4fcf864a1f027b4ce7d1ed13f3676a889a9e8b2d147a24fcb887e2d6a73acd2d1ce93bee77d83929f930dec42d4fc7834a026c308830b0afe21427c5cf8b07253f16308857e9e8b39f475d8a031ed13e7e4288f9e9e9b3c1c7a68df31e8a24aa7e1c32517413f0644888d49f7f14ac3674f419e822cd27decea714f13d166f88f45086d37c673d8df09f7712fc7dcc46d06e13ede1bd8195010a1cca7dac195010a2bb26f1cec91bc53ece5d48bf89bc334046838de389ba231c6f181811bc13ec676e82629f5f30f47d6c3651bb706e47becf7d1bb60c727cdc0e1140a3e6c5354fab90a224127c8cf910e653ea642884b71f4f1ca42bf4fa59ece1faa7d1ca050ca229ac3f788e7096e2fe43948ae5135215fc0d28a2110a2013418584ad01353e867058a2100993e7e185809a9bb3120c6ec80da9f3b2c744ce4f9b8e522b942bf81a510a23e5c185835301353e66324882a9f2f2f0c74788009f2b24b44d84f93972218ec2c38aed1f2302145218195129619742a24f8f8a8a06540424f8d88da06ea7c5cdb30a2a37ae5408dd71bd61b3a7a1cf4305dd3e2669e8d731af208927c3c131164d3e1670082a29f072cd47c0c8eb020e1bb46004f7f92ae19427bec17d15013dee0dd8f7988da10d27bbc4d106a2312a7b4c09d17e63da445e4f75814211647b9c7771ee32ecc152883909f63c1a7b7cbfd15413db60d2809b15ca146c5358a049ed7192410f4f6992fe0eba7afcd351af635d47af4f67887e2a4a7b2c5bd02f53d8e0318d6704213d8669a82109ebf1b2478e82109ebb39ec10c4f5b85d23d66521822d129628ba7abccf109953d5673e8d811afe10d443683ad173a26943568e6d1a5a34c46b44d218cc634841a04f53839a325c1734f519bee161c4758c010dda041c59a812314853d3e7848bac9e9b2e4431d85871e9723ac5218c0102461bb459a81069e9334242ea4f478d8a243419a4f4585de3d0e60086ed020e2cd47a0c12314853c5678a8c509e7f111c79882109e7b3cac5494f3b88a2064c5514f399dd62b5c3b48be09be33a845194de798be379c6f84f37883e2044362890d06693c967668f249e6b1ce45194f339a1e34546fc4f31963a08ca797cd351e5a3c745994f2d9a6a36bc2b2899a9e5710fc6284f299a6a35c46b68b331e3a2a42793c97f17253c960e78a249e4705ec2de86ea9e4311b427e4f1f963a114278ecb9312fe311a78dc6490ce93c664bf82689e2f1fac78ac43f002d3c4e22b85bd00193c466288f0f887e31026fecd19175a32146fe83349e1b2e443624f0b8296107c6f7890d0c76216c36285870ee208346428d0d175a37e4784cbd705953c1e3508e109e0b34346898df89e0712341378ad302613c0628a83931bae3bfe1c284829dfb3bd447f4efb85f20e14241852b0d9e2a0277cc58f0e76145277bc27501c2281453588e717f22ea432887171c1215bc218853f096e1ca42bf8851120a05a41aa4ef5981221126ebcdd703b537666ec80ce9beb282c6fa4def81da37ba6f9ca8f1be53bce4198aea9de3031c5b44eef8f6a0dda776c96d0b053bae0a28a6c9dd31a7412c4ee788fa00e2772cc1d10ad3b8e20c8a089dc318dc0f84edf961a1d3a76ec31112113b6e28e80e69db32e243e84ed78b5e05ba76ac49700ad3b4e5e788089da30f5c4e44ecf8bea06aa766cac10e113b2e16288c49d93136c0544ec7824e2932762c67904753b0e616885e9d83109c5084ebf96321d6a75ec31f12353aee3208de09d7307ec6f04eb7962a378275ac7591bc13ace18d8de09d63245c6f04eaf90661c02756c83305713aae41988b69d5320cc2674ea79bc213d43bf4d6b9ad63782752c6991bc13a8e12a8de09d4311e46f04e9f806a378274ecc191bc13a6e4298de09d33105c6f04e97940e378274ac6331bc13a4e0f78de09d230d6c6f04e8f9bc225346f14e8d9bc229246f14e8b9bc208dc6f14e899bc2116c6f14e879bc200646f14e859bc230a46f14e839bc221746f14e819bc210946f14e7f9bc2283c6f14e7d9bc223cc3bf4e7b9bc214143bf4e799066027a73bc78b1bc139d64198c1e9ce720cc5464e7190661b0a737c833093539b641985c7088939ae4448de29cd3128c6f14e6780be378a732cbdd1bc5398e40a8de29cc30f846f14e5f9bc600ec1a24e5d9bc621641a24e5b9716378a72cc7d31bc5395e1ce8de29cab265c6f14e538b62378a728c1711bc5) (ReplayFast.packedGroup 6 0x38127fac18b105a030c34b86310f9e37dc26a8235166a041c3768c0111d63c2c1e7818b105a030c34b86310f9e014c4608ff51eea0e640f6825316c6173c1fb4f75979a3dd2708c20d1bee135411a8b35020e1bb460088eb0b0e38426fbc053118212547fa4f519ea2230435c8d1906a9440e6fb91029ea33d44881cd1704193fd677a83549e133ccc1aa4c6398c63fd47844c639a2a0d526e9cdd31bef161c6fb4f099ea2374e689820c9bdb37b46e95101a2023c246318c5721fd440662f90fb175943fe5fe8df8a1fb346c1aa4ef59a363bd287dd0fb21fa04445708444a1fb43f451a89ff022143f60008b05088943ee87d90fd00021d1422250fd946a103c08850fb8222071422250f98e820bec4d990f7996a3b1c6518b111c961bba87aceef067d3c0e6c18d7f0b423c0a6f3cf330596346468a881117ae2b246f38baca1e737dc68d8587041943c6732836b0c3943be766876ca16735c46b690b2a1db3b5c35150eb9db635cc6b681831d6a26fa874c9710e72422e7638e7b1d7e422c51650e79d7e005c549877506d2018a872c78d0875438e6768ceb1df543867648ac2a1bf3bc446e4def9bde0cd286ecd2f1a621c62857cec305c5433e6688e291c76433a7a6ce5d028e32dc1504f439a1e0d5435c88c11d8634341068f431e9a2b1c21b4f0b9a8e35146a18f0b0669382e68d83551c1605a46758ced120a42bc77d8e0ca15f42bc42850db9aaa354c1278ea30cc53dc60918f709f133b6451d8f88a1b334d46d4821107ca435e7ce8232a1ab23947448b60a1a72f5c38850d1875e427a867ca271c7208ac70f862506cd43365bc88b11961432e03f84bb17fa3bca864c6f10bb5431e2ed86f113594316764870aa187271427950c193522fe285fce0514863e0c0a550bd91ce29aa6f4cabd128a39746f450bb99460a9a6eccdd9072542e6419827ca1431fbc25b87290afe21444828db518c20d540b4820d0e0e3d4446086b901c2281453588e717f22ea41e78e052142290a85bced71ade35c41be4ddd99d633b46ee50b58b3a38e43e250899d8e4222859cda9133542c638b856f086203fc14b81cb06ea00cc3a58a85132224141aa88511c1242be2bf86510e521fbc25b50ad825615a452a8aa118aa374a855ceef13b616348424efb9df642a66f58efc9c17346c6c2902306aa10c40b4890510a215fc39484b70fde14fc32883cf1f16382a853c8cf0971429635c82bea14733447638e291806065c5bc8a5b10de387c7208a269c0f163c6638ccb19d633b47038ddd0f7e0d0c06d8e65044142864a5837b0cba3e3e7c78732a13f3b4c5f98d230db1427620f890d0669426e6b58ecd144942666b88d6d1b5e1e5c4cd4eff9c0e3bfc1c9509793522fe44738a6b148628144a580e1212b09d43834ef59ea20832701cd6b1d9a2caa79bcd471a8a107c79b8ac9066a379c4868e031759377e0438e3b13d9375e6da8db305f2375c77a8ddea1273afc0b5895513c93e0e0918f82a1233dcc521508f8b7a115a846cebf1aaa354c3ba908b9e2a28ca844c9cd1be1421e03e8a1f0e3142162a48e8b166d32867668e5d193632843744c6d994631b4377507d9d9a397483e5083930e1e140ae50819dd636a419580b517c141fe7758da906562d5c5f0507d94ae394c374507b9cf628cc78a8dfa9ef33de427e5079a0da3c5c6fd4f3188a23cc46fd50779d7e32e435d81cca0eb2af44a2507385f21efa838c1eb13e62ce2837cd6b0eda063c512506d9ada35bc148506b86162c2442881690afe0d543948e13096d41a675385651b5e29e2833c3ad188a361a832cec1131d418e0e88b6ea0c33b346b58c41152619544ad8be0a0bf3b346b58a249f5310fc5184e19879e3ebc14b81cb06ea00cc3a58a851c3224147098fa89bd736c428a8deb0725417662b8fcca0b712e446783bc9ecf3d9c518505988da0f9a808c1cf205140567668d6b17d6404480a50579d9a35ac30a80b5065619545f090559eca00326fac5871bea1dc2829ce0118814146018878717e5404e7668d6b0c0a1594809504f9a7e35040e79029086a31041d68535134a314473687391be141363788346a0973cac151500783d6401a7c5ca810d9e3e2c2954fb58a8a3ed421b502b9d9240aa824c90502d1411e571904588da03927c5cdb51f15410e73b8a990f593e2e7c58ce911fe0e4c77a904189060be41c2503f9cd2313281ec58f0a0e1cec4fa8ddea06b2a046c19035048540ee76a8292a073268c5b050379b961c6281ac393184e09bc5cb903391220b426f2cde50ca140c61958718a05f0e1c0048ceea05b296432850299ad640a2815c9c5132940a67668a24a04f35b46b78898a04b3b6c2244f698f0e3da2811cd850ade3df413750219db6313280fc649045140762f889449bfb39ec3b486951bfa018a80dce090ca1406677688f0a02f1ca44b582ba9f7f3efc540501597d61862809c61920233cec3b6500f9486252c32e500d81b614546eb87be9ed33acc4278f68a0171ca42bf88510616026c0708c17117228145358ae51f36069435883530a6a03bc7fd50098f0e35ec6bb8ffb17262e744528bfea00f0e3c03950058d6210fc07750039c1a1942800c58f11fe3ffe4fa85069ffb188c17c838509060e4a7f3c56f1fce1c5a7f1cefb0e2e15bc21887ef0a7e19441e78a591fc6))) (q (ReplayFast.packedGroup 6 0x333a918c23d1c8548be6178e42a45b0f0c721522b856232c2914c5e11961489e61b913ca44b118c89e5223955644f2910cadb191d487e0e08c8ea43b182c647521b80d244fa90cc4c5227d485e4ac8e1ea42b1a1c70f5213811e387a908c68d2249483e2bb9124a41b2984892520b833636da904c3c71b6d481e2f18db6a40b03740b25203948a361a900c4d91d2147fe53b8d68a3fb12a48d851fb97c646c28fcc065236147de1028d48a3eb2c946a451f3815631828f8c35f18c147be3b08e6ca3db2f9446a51eb84862c9a8f4ca0501c1479e0a5841ea3cb148c0ba51e383ca14328f0c1090de53c1e6008f069bdb17ec6f650a3959237b62708deca1cf3bac87350799da641e2867d0cf214537f67638dfca0273b9480950619dd641827f5cfeb21f93cbe75f8f2ea2573b1c8954f639d7e3bac3b480c91ec5477e5f58eeb1b524182828ced320a140e676190389e533afc7944f699da633446d68f68a1073b0c84150f19dde43c27a9cebf1ea53b6e7728bfea0873b0c821503f9db640fa8eecedd0b25476e76d8004a3b33b7c29951d79dd62f828eaceeb1119474e7758818a3a33bac25351cf9de20a228e6cee50105472e77283fc9daf3b5c1be51c99dae16228e3ced712e9471676b8a70a3873b0c5c051c19dbe0c8a8dfcebf0cb546f675f8b32a3773afc3ba51b99d7e28b28dbce27124d46d676f8ad4a3673b240b651b1992227528d7cebf13c946b676e802aa3573b2454351a99d921af28d3cec3130d4696777861ca3473b6c2f251a19dde24c28cfcedb137d467676d819ca3373b6c1e451999dca20d28cbcee513d5465676184f2a3273b0c06051919dca18628c7cee517fd463676e8a62a3173b7409d51899da612c28c3ced317e546167698290a3073b4c03951819d861eb28bfced30db131866308566a2fb3bbc602517b9ab203c28bccec9035945de77887a6a2eb3bc427651739dce27f28b8ceef0ef545be777810ca2db3b7c3af516b9dca306a8b4cec302b9459e761838ca2cb3b9412b51639dca1a6a8b0cee508f5457e76d8220a2bb3bbc1ff515b9dde20ea8acced30179455e76984f0a2ab3b4c5af51539da60b828a8ce471419453e76b8528a29b3b9442a514b9dca00da8a4cebf05cd451e7698724a28b3b4c471514399a2289a8a0cebf15cd44fe63089d6a27b324450d513b9d7e184a89ccebf0e5544de75f81cca26b33cc4c251339dae1d5a898ced7122944be73e809c9e073b4c44c4cbb9dd6018a7d1cebf042144966798c0ea243397489050599aea3b845625011992217bc74e84f9039e40444ea9059086943be6b590eea25b35dc771890a9e9b3b347a64c6d9d8e31b2703cedb1c0d42ee76390baa0533a7481450279da6409a836ced320d941be766906e9bc33b246f04df19d8e37c27cbcedb1f2d421677790849def3b0c86a4e799a6e39e270fce291c3d3d5e72f8f569bbf3bbc6ef50b59d8642d2835cedb146e39043334f259ad63c926eece9d202143ee87d84baa12f3b4c280820f16bd40d676d8cc7199639ac5158a369c133b6c6638ccb087238943334dff9ad63a748774e059dd60f92886ced7170e2ae412f8756a13b427468d820d221a10ec49689b1098207445b78d431bce35bc6b68d0f21c638146ff8a431c120dec2da8733010a06542a2865d206a425c4a5858f164e1c1c6ee827520d63bdc0cc809b225a350c5218d1b041a343c1e78e0506f61ccc04281950a8a19744a5870720d6026c13a90351bce443421d892d136213040e88b6f1bfe16d48718e091dca3afc6b78d6d101e1edc89287751256005c21f87eb204e0a445348edf095a3e8a896c437225a35bc6b68ec307b6268c14885390cde20ac86a8d4b224944b6495912d213a10dc65d8f03225544b66d38ad7225a3b9476f84ad0b8a3e8a896ccb522563b9c1f28fa50db144ae6518e5718053e8e7d18e231c0d44a675f8d711ada1edc797509da21a10ec49689b10982186c6f386c51a3608341bd909c9f9f06945728a6aa0d333c46b88d6d1e5a41a47e78526a24f16f439a51259da63afc6b78d6d07b6268c3ba8f170521448e7618775002e115c21f85bd0c1e1bac5b08d4f13d54486766808105d61ba278ecf1d1ff5447e7738968a1d739dc875511d9bce1b1468d909d06f6083288dcd83203144667648994a22f34d46fd4fb79d9216aa79bcebf06d21dd281ad035164e26a45fc88e714d6281407082750e0e252c5214f09988235ac1f690eea1fb3e0c4608a4304ea1ae438390fd1e12252c165865d1e6e15147db820c9e6b39ec76382c91e6938366d48a909e1f3c3c5185023a04610c43f7853f0ca20f3c7c58e0ca0d7443c8358274a22b10fc483511388ee0c2a888ca6f196e41f2856c5e914d6227c4734f6f9cda11b44d24c5b9dae05327a4c79b06c215a47a48c5b18ae3dba7a4cf492159418e49689b10982418a887c0331eeb0dd46ebc1cb1fcf0a5c7d7cfaf01fe10c47f383851bae15bc7ba8716a21b42c43c68a429ee73dcc521510b886214fa7c1ca431f063c2a7facff510362a027facb531fe9442641691078186441634b8e198c6242463e78df79bee135484850b18352384670890b121c638627bad0e3079d38467c590b09feb11943b58ff5031620b406186970c621f3c7088d0d1bee135411a8b35020e1bb460088eb0296) (q (ReplayFast.packedGroup 6 0x145c4ee90aa9e7f3b1c7518d351cf63afc4078a691e7e0d02838ce7b1d8e17e4838539f9a723b041cb50659a7241929cecd391d82059a9cdceed0e6d4e6677682f4a72f3bb40eb53959da235bc182539399463b1c453539199463b1c601538f9dc635dc074538d9da2058a9c5cecf02393f366668fcca077333481d5389998e3b843225387998e3b840fe53859dda30929c1ceed0c794e06768848ea6ff3b8c66485f2a6fb3b846ba870c98ff3b0463f8a3ea6f73b0463f8116a6f33b0463f8940a6ef39747668080a6eb397476684bca6e7328c7638c02a6e3328c76386eea6df397476682a0a6db397476686e8a6d73bb457953699a723b042d453679aaa3b144554ed99db235e433553659ade3b443a153639d9a35ac32a53619d9a35ac595535f9d960a6a9aececd1ad608229adcee31aee1d429accee31aee147a9abce7b1d8e28ca7aecec71eb94d5673d8ec7167134867638e7b1a414d4e7638e7b06814d467638e7b0cc53d8675f8f60a69f3b846ba82c6a69b35d477088c89dab35c476a8d7b12414d2e6b88ed51af60c9a9a4ced919062eda73acc7b0b7a1a7c73a534798f619bc0a48e74a68b01fc2ea8aa11022428a73cce2712fe22fc73c53439c4e1c1473c50db9d8e436a70ecc831c393aae7678d6d1d553abe7678d6d1d5d3aa67678d6d1d513ab67678d6d1d594176666905ca68332cc5b3860d11c14cfe6598adf11c14cf665982df11c14cee72385bb050544be6688193157644ba99cccd10b7a1c0c897533799a225fc45e912ea66b3344269912ea66733440d3912ea663046c338883d11dd4cbe008825d03f14cb64388a290fbe12926eac5a3104e37542e450b1948608b4858878d10f13dc65218f710459439652190b121c93e5621b8f950982186a783c4371e0e041c3764fc9841a3f243b84df59bea0832831d06304194cae106837b083d4ca610685870c754c9e19a892b0eaa16d26f9c335125624346f94ff5866a1d540ba4fdd8726145406d88ff1fba3fd40a986429feb267c7fa5041a0820e4a992c39308460e9a885c48d009a255c5104ddb891a0f3c6ed910a9ee712340268ddb10d13dfe7bf848c9f0f3e1c2465107879e17a48838ba900f13eb61e7804d1f5a14fa824c3cf0ade442a7d9cfb3079d442688483b5079d38660d282bb1c322b940a05105a20a0b940d24fc5834a3f9c7e24dd79bae1ebc15d4f7586aa22e47ba84772091443e1aa809b221e2c240b450a586aa25148528f729f570d547d58168a64700f43b853218a2a036c39d897a9fbf3f7c28a4fff81b623fc7ff897aa0e741cc06d4faf9f5e1b842f4531f913e17a2889c8b901363dd4889531d9172026c6fb8c170a354c6e45c8c1701c14246848841511713f8604d8fe11bed40ce540903304dd3f067e08a80a6332a0403380b0a62f2b4c1374f7d9efa09ba98ac04d0ade21a2989c04d14b22882708c76507754076708901c999f233c5d58cce9963233c37c8cb0a27f233c5f3913e9c3f233c2b88e1ea623233c1e0530f919e0182986c8cf17e94c2e46789b2a6131bc43f98cce9c871bc422e8e42a60f1bc40998e1ea60b1bc415453038de21de2980c6f107b14bfe3788302a5fb1bc415b5125832604dc8924db7832626f46db4d87832619cc6c34d69832616446b452fb8326313a97cc1930e994bde0c9881ca5eb16f43e68164a5e716f41188d86a5e316f40aa8d689cdb16f448f8e6ca5df16f439352ed8b7a2872975c5bd08e14ba62de804aa5cf16f41f552e58b7a1482971c5bd0a4d4b8621f839502c94b7e21f84551b0d3a4621f80a51d21318621f879918c14b7621f80f51cd94b6e21f8402a5b310fc50a52d7887e24f296ac43f06114b4e21f80eaa5a3040c5278e42991f040c4f08c8ea59f040c1b38e1ea59b040c5d752cb82061fe2964c10303cd4b1e081829899df2d9c51e8ceea58b2d9c0808ccea5872d9c33d8e42a5832d9c5588cb0a57f2d9c30452bd96ce2f4295dcb670fed4ae65b383bea56f19bc1618e90a56b19bc4be8d68a36319bc44791b09a9319bc3278d48a56719bc26f8c60a56319bc0ff8e6ca55f19bc18952ad8cde2c2a955c66f17d14aa6236802922494a9e23686f71b6d4a9623685a702c94a8e23683e723614a8623689251a914a7e236895118c14a76236861ea53711b40f9529988da044a94bc46d16454a56236884aa52711b42e9529188da177a947c46d0a3144d63e1838b22694a363e189ab199d44f63e1842d22794a2e3e182dd191d4a263e183e9227d4a1e3e1803ea50b1f0c4e352838f862dea940c7c3084149fe3e187caa4fb1f0c266527b8f8624ba93cc7c30bed49de37e844d19dd49d637e83b9199d49ce37e801b1c8549c637e8723191d3d5e37e82b51ead49be37e8a5b1c3d49b637e8c2aa4d71bf449c52698dfa0cf2933c6fd102d499637e8188a4c71bf45a3526192560c541d1525f9256148c2da525d92562e446f950d3975a1fd424e81b09e932eb43fa90d31e91496e4bf8aaf1b6d49664bf80151b0d495e4bf8b4b1d2149564bf86ad1ad1494e4bf832d1a9149464bf87e71cd9493e4bf89caa49b25fc2a9524b92fe0802924c97f1005491e1809134a48b035489a524398a644d2920c9c11ead48fe5598f56a47b067c7ab523b91663d5a91cc8831ead48de08a8ceea46b19b467752338a86) (ReplayFast.packedGroup 6 0x4cac6f94d61a2e221fc003821725ce35829b2d0490e2e3efc8208b311b4e3c046748efd196614bc7fe8e6924724f3c7be86a7174a3bc46c7908510fe3d948e951ad95ea4d426b0cd651ac2389c71892b71a7645ec7b78831108643729b5cd7d1ef94f3e6d28cb32092376c38b8e6b1f7e3ff46ec898b2751363e82487171f7e3ff46598ee71b1250ac6ed4dbf9526412438b8fbf1ffa32cc7238dbf1b1e482c6ed820f27523b9c4c591d312be3762a47cc891f9237baa48ce451d3a3a5c94a90b1271f32dc70bc47f26dd4a5680e900ea6b337146e791caa927359c75089cd1bf6005c70093eb1d4227346b38dfb002e3cac9a98f1b0bb2311c92790e920f60bdc43b8a5d08d22bd43448d55292635c468a93591b4e2b4434a92951d7e4d3473b80471c2d4a568e58d77252a16cc9505295a5363c8494a948d271d4d6668a8ea11e564d4c96c8e01253a4d646da92a115a2093c34a94911dee0f4ca4753599ae23c846b78d731ada3a84795935325b23f4c700929d25363ee494a928f26b24f3c6a18da7254d4f3e9e790af049e4dac6b98d71049e1a548d653599e42472494e929b1f724a549478ef7230a4d646a18da7254d4d669ac939d26ca093c9b554939d423cac9a98d8920cd52366a192a6a9234a74a488e77082652348b65491a15e2e14a47cd4f2732483aa46c7d52545522e6d991f4a6cb316c9b2918aa35b39dc209916d235a260c8e49358a35b316c9b291aca71f46448e583ef271e4e548e45489a1e6374c8819250a90f45bc7b38e04a90b479ca428f4727c552169948deea9071da465d54818ed2475aa3fcfe1217a1fbc7d984b721fa3e9c7cf547d9f9237ba7b6c67d06a646147cb89891fad3f1e9948dee9fcf3f9c11788731f8d37de6fb80130cb23db2a3dcb7f272d51de40381d9158e3a84a3983fb28ed51e61fd9118a8ef37c4740844128eb411488c54738e723a8456393571fde42baa38d32b1be551be7289370a8bb51746f8546d9f263f02a35d0a728d34dc447c91aea8cf429c8d754179cd2505aa32c9a3051a3f3c7f054638f224582a30ced51ff5517e7299168a8bb4a7c220545ba35e23e4a2cce5126e1515e4d18ea117aa4d5c7b58fed0bb2278c8c78d4f207151567f79180a8a73b9c8be545183ee4dc2a27cd551a1a2e3c440944da6ae4d441d08e70a8973cac8ff5449a6563d1aa23cce1245151162b5943ca8873e9c8f4931b287e50a47e7544197720664728936f01a64dc2a1fcfa723d24c6c0098fcea87b4c8c7a3543ba65637caa1ccea31a4150de7518f34a86b30847fa543398b23174a18cbfd268944268609109217a47a487e542f9772339c3f085fd247238ec9bb542d9e823c1aa15ce6b275150a663c94279c4a484a811c7ef2046438c8015145a3d242f425b931f1f4e3f3c80b931b1f3e2cc412f82bd2289509695484bf232d508e06491bca84335646aa81511f6d40f6311903ca83f4c5c7c3541da812503ca0d90e31f65506e6c294199efa4c52a0bd1db207e151c9a45415a7a64f147da819921ed504e8f394119e823e029f1cd0d22024f8c62c8c5d2689503e9898d85262d50366f58fbf005a3762a05d1eb1b0a40caa04cd0d2182442485e90bf280f47a49fb54059772188c9668ef920e600b47309240a80736148f593c5206550064c4918ca7ff3f049e2d3c51f254ff69ef8c2119164ff499393e2a7fb4cac6f953fb9d76026433e919ca7ab333466393cd26354fe66638cc922ca22148b153d3991632249e993f91bde34fc645932927a64f529fcd3e31be94fde13a8ff70e0e3e4488e53f59bce4f8c92c53e5a7ca3c029f9cdef27be322c64493231e8e379c9f18fab1f924fc63838f90a7df3e3c7d593daa7db4f7c6448c9311023cac7f6801713c646ec69787b72646494c6f993eb9a6e34e485753e999da33ac9f3d073201a4f966d88efca7c7345c9ea4d11a03a403c7c793d31f023d0483a8e0b278d3d267a48d110fea20440d84d119a1634446fc53e1a64637ca9efd0e512e6418c7c793dd9c164f6e383900ea7b3322c7058f050e0e434c8078ff51f1e25cc61053d78b0a17bc8dc8e15215d4f567a78f04a7a7479c7a353d19d364d5a9e7cb8527394f360da8caf159d4f2e74d82f705d24f269ab8f1121354f1e9958f469de7323464590fb11460a7c77953c599da33ac3118fd0a78737bc6458c8926563f246a08d3f21fe3d1c7a751239dca448a7f2ced31cf63f92804cd7520113fc67638e7b1fe13bce5fe807f1de5385e7618e16a7831c4c75f8cc320fa416c4f2508d9d8e423283dcec720f54efe7758dfca02b3b9480a504f9d8e3a6c8274f4599a236947a250a380fe17545508bad093a428a6f6c07f0baa2a843fa805b1bd9430e7618e9721854ef672e8ecd08fe1ba282bceeb20ad401e2fc8ed3200d3d7e75f8da91ebd3ce66d38f38a28738ac467800f22854eee71686f1112620827deccf103262df47de53b99c5a040c54b8820a76f38b45b386d3104145ee3378b1722f54ed6236852d22f54ece71687c300da20829d8ce2b0dfa21bc8a153af9c5a1bf42558820a75b33c44bf85951f794eae4bf891922f54ea6715821b22854e9e716828b104146de63e8b29236d4e9667883891f794e8e67880d11f794e8667887c11f7945461309150a1ab3b0c46585ef21a943c672d90f0a157)))) (q (q (ReplayFast.packedGroup 6 0x377aab4d00f0e0e09d48f490bd1f6636cc6da94daaacf253c80b54f1a01e1c1c13a91e9217a3ecc6d994f0aacb39848d25563816a06f41f694e6aac33a6caae555f990e321415595332a6e0a7aaaec80f204d53c66da94dcaa5353c4a94555b895a19f47cb54078fde12dc77a9017280d55660c892bb0f6645ac8a687910fc240ba89dcd6f1ae2032489d5557996e394c9bb4e0d9a6a35c46b68e0caaab06f492d5553aa462bbaaa8c2d9263d553e6d49480aa9b3ad40ac954ba5f645baaa4c5bf2041551e3f784b71ade35c485e90171f6635dc8e388371dad53a680e94e8aa8b5434a93900eaa87542c6108ff4aa83405c2c58f9eaa7f407c9b1553d87da093ca9dd3632a733c44a5650278d2a5346a6890269fb73f6c78155379c4254d663c94b4aa67081c85a5531849e52b2a97d1d31e7a52b2a96ce5522424ddc77e802d1bd554ae6a195299f66403ca93d0bd2a4b549438354ff8fde12dc7d391e9217a3ecca8694bb15e22dc4a7f9016aa4b47a413a54cd9a36479480794ccaa473e748eb55219f3e09d2a8ad5151f29547e79388a4aa3b40147cb54ff9ade35c46ba8d7729fe1f6c3b48f211dad546e7e9917eaa332f546fe55179ad22442906cf6502a24832a8ace5126e5544e4568cc318ee05ac8d755119c72484aa7fcd711ada53faa87d1931d1e45baa86d0e31f163ecaa85cd1b21ca418aa84d1e91f6642f297bd2f715dd44ee3b491c8a31335bc6b694d1231144e689c8ca72275541ea5c94b31ffa4f147df900f20361c1c13a91e9217a3ecca82cdb31b6a40f2a81c24f290d540683f931aa9ff3fec98d54fd8a5e53ee7349238a9f3339c91c54f79cae0664a5c8d831afe32d49b881f7262e0a7c7c38e2118f2114c90954f59c420a7aa79d377197a403c7da54f19b6a36cca77d04129db539478054eb9bce346ca2454e99bce346c8078f8f2891539e806907329cb33a477e54e398424c9aa70ccb52255537e65b8a6f26e95376347840d29b73bf477c54d99ade35b48bf54d7833243247e889ad26ed53560b59138a9a73324663914aa9a33f6c9a94fd18c461a3c2068fd0a99f406c347840d1df553367c7932aa99734647998d0f2993434c62c8c5d18be37b2a63ce2129695316995900f1f1d530e7be8f7ea833360ca0c54c19f864b946b78d6d1a1e41b48bf83a11ce552fe70984b71dea3f3ca0354bd997205ac8a054bba972360c98b9312a9733bd486090bd280d52de6b98d6d1d72468aa5ac65924254ed671693b4a96747ac6c19032a963470ca57d2ff135952b617b9350a9574f4c7c090b11eb23e3c3838e0b278552a633e91cca94f350469f9250a94b35f47bf54a3a7be30846458c891be64c8c6a08d3f21fe4c9c7a754a19c46469aa4fcdeb0e2d52768718716a92f2ff403f90fb2561440e3f0868f24714f6e8b891771d6a21b47e293db2911374e7da8dd322064ca487f8f0d1e9d45de8b88d611d6a41d47e28faaa0bb001c330901f29123ed494a8e9f1ac136fe5fe91d320460e943668a931ed652247d49085112a3f147d58707201e36fc7da53cf9d464d429cecc7920921c5c9b58ddb19663efc7fe820f26ca399c9d4904119d23bf47be8ba51316376435387c91dce526c709939d0fc23eb41b692131c424f3c8e9539da0921c5c7df939d18f2316462b904926d6376c107949b1efa1c5c7df8ffd0efa15345dc90411966384c8118ce91cce3bf491c93a91de23b9c4c581611bb21a9c6d48ba511a2138c36d905d0a0215f450083b10b961fb48e98fad24264afc9818c8f152638e471091771c3a29bc7d48cb726da42148558ca1192a0eac44a91dd24ba3ebc9949443292e3e029cecda71e014f3e1d28a931ed63ea484293cf1b7f3a8c8d64d8f915a32e49148981226d4f3e81183ab112a49747e2932927b73eac9ed8fb4a6cb3efc6d38f00a92f3fdc7a0549ba0921c5c7df8ffd06862cc46d38f010a5e39a4a4d942920921c5c7df8b311b4e3c042978ffd0686525c9b290490e2e3efc8208b311b4e3c046748efd196614bc7fe8e6924724f3c7be86a7174a3bc46c78edf210a3ea46df5497a07e388c9b28e8b20921c5c7df90411662369c7808ce91dfa32cc2978ffd1cd248e49e7936b1efa1a9c6ed942b174a1f247788d8f21ca408ca4b800d10fe3584842939d203a1a3c7d683ab1be64cac7ca91ad1e5636fa9cecb311966412438b8fbf1b4e3c042978ffd1cd248e49e78d8f208233a477e8f7d0d4e3bc4a4b887f210a38e47188bfd1b5215343fd9023201e3e3c9958df307564e747d68ecb00fa20c428084e318de37bca2493291f924d147c08f59001652629ced0490e2e3efc8208b311b4e3c046748efd196614bc7fe8e6924724f3c9b58f7d0d4e376ca158ba51de248347c78d8f10fe421418689e30e924d947478e8b1b521f24777854d20460eac0378fad0a02138c63b8def28924ca47a48fb5139a2bd4857939d1d9225e43bd8e830b554e766a7939ca937320c63e91daa933308c8bc5497a0921c5c7df90411662369c7808ce91dfa32cc2978ffd1cd248e47be8ba51de2363c7b291d2a92b1edc8dc4d618c2a4d8a9b2d0490e2e3efc8208b311b4e3c046748efd196614bc7fe8e6924724f3c9b58f7d0d4e376ca158ba50f923bc46c7834321ca384c81193651dbe40fc7128e2317fa35847518ea51f2a) (q (ReplayFast.packedGroup 6 0x533c6f38d1b28923e3c94a8e9f21de21b4929924f001a3d948478f091fe64b4c80f8ee51a1e1edcadc91bb1ace415c702920908ea093c75893a32baa39ba7f4cdd92b8e37ac7808efd1b4e3fa477085bf1f9e3ae47de93a302b2407cac894b6abb33a7c877800d224e44ea7f4d57d1602406c6f38d1b28923e3c807870704ea47a485e8f471f7e3ff459d8f8b1c26542c6108fe9229602cc4248ee30f224c9c98f93231bfe0f4c0e787b72baf4a8c21a55d5a1d64162ae9d34926074c0c2e555d1a1d63f3aae7ca4b263d533eabe901b1f7e41047fe8cb7299e5724ae581471c763bf46f587e129f1573680d957d1f7e3ff4456950b18423fd4a658c7719722bc48a455cbaafa406c7df8ffd177232dca679376a283264c8a055c9aafa406c7df8ffd1772533c9ba55c78fc2339c60995c6ab7f56fc82055c79cc248e2ae2d08f240d570e3db85b3237a465cae0cf1b0bb155ee6b88d6d2af63feaa8fcd352166547c8e5552d996e54b2adfc36d05aa53b2ac9d593208156f602395bb9d724e8aadad1e9212b42548075577aaee3d62796caa31b4e3ac47de55b3874a074c80d8f8b0ed23ce485b8a8b2411430e86191952b6f0f4c9cc557da832406c7df8de71a3655f4a248f8f2b6e563cad99294ab6f406c6f38d1b28923e3c807870704ea3e2c70984b71f4e56dc796931aab272b5c5ab94ecab673bc480d8fbf1ffa2ee48208cb72a5a4dd46ec814706da3bf2a6ccde71a36512480d8fbf1ffa0664872950b184241b4a6c880f07b63b9c7ca93271cae4dcaadbcf2d2b6d54566d48f651c0a3b9c12795149e5b34d480d8f8b1e5a1edc89491bd10ee08ccad292a69e5b406c7c58d191a2a35c46b691f51a924b8c7b28f2d20fe4822ad2cf9d20fd56de80d8de71a3651247c7900f0e0e09d48f48f8b1c2612dc7d38fbf1ffa043c6c18d7f2b6e406c6f38d1b28923e3c807870704ea3efc7fe8bb92082542c6108cb72a5a3764ad2901b1f7e32dc7fe8bb9208254b46ec8de71a3651247c78f472a163084ad9901b1f7e32dc7fe8bb9208254b46ec8f8f033243947c5950b1a32345475295ab2b5a47d4991908f1eca56c4ac955b3a64e4444729932322424db49de8efd1d9656cc85855b7a52a56740e983a52276405cadc8d6723ae38144ad8ee726c200348478f372b6e20a476f8f9f04be455410794c2ab6f56741d295b91ace475c80d8f8b065648242ec8de71a3651247c7900f0e0e09d48f48fbf1ffa0aac70984b72a1630848c895b72b3a17648cb919103a644ec1d2901b1f7e3ff40878f8b1c26346468a8e9f21de0034436908f24a61edc2d986c1237a496c6b38a511c0a3b9c23a9144ab6f3764adb959d074a071c80d8f8b1a32360c68a8d7f1d3a37fc006886d211e494c3db95ad237a27341ed8d672b6956de9938e5b14a23f3c1b58e2322d156e6adc87b7039e56dc8de55b9a0363e2c68c8d1523ea47dc8478f1f237a15cc9b055b79e264d82adad11f1c095696ad283ab264d56ce19585b302a25092ad8cf372b5f359c8eb55ad9d7e1edc89155ab996e27347ca95a99ca2569ea2c80d326d9569676f91e920363e2c70984b71f4e3efc7fe83431772410465b95571ca654b48908dd91dfa22542e28deb1f9e3e7c67c8e232b472cc481f520d96624552ac9d01b1f7e3ff45dc90e5208232dc537952d26da37647228e491ca242c47ca824f295a3dac79583a5002e474cacac3692379488e78990eeab1737348cb558393460f6c83c557f9316530aad0d13b0192074c78d91bcaafb5064a858c212afa5684a0c957d2a1630846f3957f1e8e3fd4a6595832b16532aabfd4192afa542c6108de71fea4c9ca6595832afd56867fa94cb2b0632e4a858c211bce3d1cad0901b1f16384c25b8fa7201e1c1c13a931b244636a480d8f8b1ae235b474e8dff20ae003443692e32b2a496a911d29520363e2c70984b71f4e403c3838275263636a465c8fbf1ffa2ee445690411ae235b4a968dd90756488c80d8f8b1c2612dc7d3931b12223c9c7ce88a52a02564a911ca9118f6488c8d755a1a64e406c7c58e13096e3e9c807870704ea4c6c6b88d6d2b42406c807870704ea3e2c70984b71f4e3efc7fe8bb92082542c729952d222244849b693bd1bb24c8c77e8ecb21624834a8055a1a52a567418c83a51ff65404acf558fab1e4102acfc5652411567680d8f8b1a32345480f8d492b37073c9b0520d8b660cac906559988ea3814acbcfa522fd56562b28ffaab2746442b28db6ab233a24877558f89ce1814a76558d8dd6465aac5cc771d86406c807870704ea47a47c58e13096e3e9c7df8ffd055622b4a858cb92aea561c9918f9f2b1632e480d8fbf1ffa2ee44568e532b11562e94a81cf26c20034a608edf095a17147e78dd91c46396c8b45589a6da2bf48d7558798ee0bcc8a455858dd64642ac1d01b1f7e3ff45dc904117d6276c94a8dd9198654b2ac0cfc3230955fe63b901b1f7e3ff44568cb9235e488e65c901b201e1c1c13a91e91f7e3ff45dc8f8b1c2612dc6b78d711d7a2bf44c08993202e1da48e481d315de407c7ce8dff23ae4a546598e5d26da38dc9144cff99fa33fc911557d9bce346c7c79448aaf7547c8c855799d3643baabbd0f71f6955d665c957382d646baab8c3a52adf407c87751898d2a268c8c4556d9fde4d4aab5d31f0fba) (ReplayFast.packedGroup 6 0x3fd4a8994cb2be643946a18f8f299e53a465b8bb91cba35cc6b887b71c224394a858c211bce39147288e531f2a4c9c4e695f123762d5c56b95c49c234db49de80d303c22bf40ab900f21623844383960704ea58248f490bd1f6633246658c8b191a3334b058d43299e3e3c5dc8cb726da403c383827523d242f47d993bd21624ddc77880d321ca066474b95ab2b5a448caf889a327d23e54af188fd2175582e99394f71f2a3a5417b960b1ab6358c996932f266247847bb960d23c655740b987691baa2f1c39083730d215576a03825f2aba578ab06cab702b60682b05d4cf2b4241eca03880f04be578ab04cb2f159a02bab03c64d025e0082af9d4e9196e2ee4a858de726464394537911129be4db4a718ef11c8a39447ca8fd52be32734a4995f12be64d5aa89cf8f299e53a465b8bb9115a397463b82f3029e578ca898d43280e439489486852c0e4db4807870704ea47a485e8fb3191632348d786bb0d5e5822a89d50b1bce3d1ca7495132645582614f8e292451581ea858c211bce39147288e531f2a4624993512982e6350c6b78d710e62471c4768aef1e42493c7ce84bf1e72496c5ab9197239612b49a652f79ca64db2b01c5a1283d448e3db90e5177206641d58ea52b56448aafad4b929663e4c6f38d1b2bea541c7c79448ab073c8c70255a596ae2b5c81e4f2f9a6a35c46b687b71e5e46f443b82332b4a5232afad5f5297252cc7c994cf2b06580caa294bb299e53a465b90e51a860d0c5dc81992a1630846f38d1b2892409c6f38d1b2892533ca748cb721ca350c49a854d17720664a858c210f6e4bdc3db90e51a86533cad591bb10ee005c7908fd32276501caf395e32b9609d4383900ea5ef4c9c729936d277a3b2c0f08afd2162403c383827523d242f47d98cc91916323466694f722623e54a0382f72b421da489d8d5b25ee1c62ac1d4e9196e57f445694cb18ee4522813d0271a6a350ca6795832bc644a47d990bd23d209d4383900ea04f4c9c72993bd2162403c383827523d242f47d98c8b191a44a4a7b95e31f2a203c74a9026a25333ac676960519da33ac6638ccb21ca350c8948ef91dfa16cca8f867d297e2cc48358edf0aea465c9f395150dd558165ab8ad729b5572e3f784b71f4e572c8f455e79ade35b4af355299dfe54a2b01cde71a363e3ca2456019e2a4d5aaffcf990b3157f6a858c211fe957ee6f38d1b289157e64e6907aabef3a848c455f59faa53ac8728de72a1657d49918f46abeb53a465b8bb9033222b4a858c211bce29bc88894df1fea4db49938ef11ca23e54a6a94cb2b56524caf890892be7297434491d721ae46eaaf8cf6b1e560e9400b8f3723ad57be3f784b71f4e3bd498d93f6abdb339c88155eb92ba2cc48355079901e41e2af4c24b13f640baaf3c9a3230957964d692ff22cd3fbe7f78df0abc71fbc25b8fa71dea3e7c9fb55e199ce5012ae5d0bd1f6633246458c8d199a4f548868659053d46265ea9188a7cb4104206868f27c9533e80d8fbf299e5774ae555df9d0e35a2aeed041037a02d4a7655db85d2426aae4d0410f421c6ca76552da0363e2c68c8d151c1a36a418c8f290f6e3522ae5d4cf20363efc7fe8bb92082572c7c79295196e54b4ae48dd9028e257c77e55cb9bce346ca2455b9929e3bf2784c35d229553664a7916aa96f3fd4a6554cfa99e52dca91901b1f16384c25b8fa7299e4c6c13a94d8aafb287c8e455959c0a474c6b39594a96f533ca5b901b2afa3c247df95b91bb2567418c8d711ada572c7fd8ee1074a41048548ffd16763e2c70984b71bce346c6d4908123ae48243b487972bb6405c7e7863f14be4582aedd1e904ea1c1c8078f8f2891572e7c58e13096e3e9c98d82750e0e403c7c794eaab2335c46b68da915220c64488901f1f3a4c769b0895b23ad56e6a6794b71e1255f480d8f8b1c2612dc74f90ef001a3d94adc8f8b1c2612dc7d38d1b2636424413a8707201e3e3c99591e5299627bc5b8931d202e11d47de55b99b52475c702876908ea550413a8707299a532c4f78b712b7155067d3954123d13ef63b491d2a96f406c7df8ffd17724104a5b901b1f16384c25b8fa7299e3ef413a931b21ca3efc8208da92b223e3c94a8cb72b92572c23f81471c8a39448588efd1f2a0bdc195824f26a23cf48eb55919bce346ca2454b79bb254b494a8f8f29d53ef66f38d1b0e0e403c7c79448abab35bc6b68da92b3156e680b8fe09e13533c80d8f8b1c2612dc7d38f092a464c6c13a94d8a153304c58090a8a9b3346c383900f1f1e51246f355239b523834794891106d2548a784d01b1f16384c25b8fa7299e3c24383827526365364ace83192a1630847fa94cb197236a47df8ffd115a35c46b6914918f62a42784cde71a36403c7c79448a9b3406c7df8ffd115a542c6108de71a3651247fa8f8f29964a5465c95c915fa44e2aeccee12295426675c90990f2e4b8c9d04fe99b4e573675893aca99f533c80d957d2b9a3e2c70984b71f4e3efc7fe844321ca41046f38d1b1b0635fca248f8f201e4a54383827523d23fa428086a51f3e405cab08f95196a57646ec95c71cb237ac7be8efd1efe2c041c88e63234a3b7ca6c959d0a713fa680d8de71a3651247c7900f0e0e09d48f494cf252a55f4ae68f8b1c2612dc7df90411ffa3fa47ea901b1f16345468c957d2b9a))) (q (q (ReplayFast.packedGroup 6 0x27346b390af26a63a3c12793ad2019585e65a90cf8f92433ab0ccf190fde12dc6b98d6d1dbe1a2cb0c8d7521fa3e5cb0b56199a32345492956179f9e47a2aedce932bb5585663c9228a9eb42d4726843329ea45a2aafcb552abd584ea6794eb1f1e5514b0794baac23395c9b8560fa9d643940cc95f51a3234545f595fb10da407c2ec951524a557ee7c7936121de0ba474d90b121ee3e52afed1bb21ae474aaaac0e31186061c8a754ff939a422434491b8a3c3396447e9372ab1b533caa195f52b1a4784a658af116e257bca0394ff1a86073c3989554a9ff56348f094cf2a86532c77287ef096e3e9c9f994eb29fe3e3c13a8707201d5556afa8d6f1ae21da48e481d311da2bbc80f8f9d26c24204aaa51e1a3c222b46f38d1b297252cc7c995071f1e51228f0d1e12bfa532c65c95fb2292533c7c795132c1631d414f86bb227137560599168aabb43bc83791e3837a40f2b06c769280d4786a5c94b31f26542c6f39543299632e4a758f8f2a0e3d1c45694d52645534ea69917ea65b3a6c34a95ad21dd56ae34a8e04a6631e7c580916aa2471f8467382ccab1b533c6f38d1b2b1a448cafe94cb266257d4ad595f517d64cb2ad5c1cf2b56533caf78d711ada003443692e31eca47847fd55ab97d64d82ac6d4bb2a8a3e3ca245123a24652ec7df8ffd2b1a4cc4afa95dd2b55448ea5c94b31f26448ca838f8f29d5448eac693312bea2facad55331a97252cc7c98de71a364cc445695071f1e5122998d331299e57f4a6595fb1f1e544cb058cb922453dde302925aa65f139c302903ca66352e4a598f932662550ca658cb92a16379c4568f4729aa4c8a998d5071f1e53aa8f0cd432bea1594840925aaafb35bc6b887312af94cb699694cf1bce346c0a7940723c205cc6a19331265d4786a5d95451f1e5122998cda9001a21b480f8f650bb2475c8e589230aca496a997d5f5039e4d82996d5f5299e35bc6b895ef039e053c9b09407001a1cc489387692391358e8bc8f58a247452463a829f0d7644e2aa3cd4d207156b682a8e04ac173234a9555abaa16379cad588ad299e550ca6594eb1f1e5514a5d960b1912533caa194cb029e56b46ba8d7721fa472c8f486eb224e551aad6cf8f299e32247d990bd23d209d4383900eac1755ec65c816b18f646baad5d3231e8d55464d19014aaf75644afa556f9d3655baac6d4b929663e4cac688ad2a86532ca6795ef18ee542c6f38f472aea4c8aac6d5071f1e53aaad7c7692b5d534e7e1800ca9e3331c66682ccab3338dc71a9228a9f73ff4a7d8f00abeb52e4a598f93299e57d4af794e9196e542c6108de71a3635bc6b894491fea3e3caa2950717725664a5d94f121ca534ca5c94b31f26379c68d94491f1e541c5dc95f5299e5514acc94bb29e24394af794e9196e542c61087b71a6a5634aab9377264e39147248e51216255ec7ca54d3a996534c4f78b712bc6501c6d487310ed247245778f9d2906475c34a8ef12aa23e52a69d4cf1f1e541c59d952b29a6533ca748ef11f1e541c45695f52bde36a45dc8cb72a5656ac9b68afd227155467289376aaf70bdcb04c9cd211556367789522ab33542c6108ff5299e57d4af795992b1a56646f38d1b28923e3ca838bb9299e53a4afa8cb72a163084b048ef12b323bd4a678de71a3651247c7952b27ee47a485e8c8d2a26350ca83834317720aac456950b184257d4af794e9196e1fbc6d495ab26da2bf4abd8edf2aa23b7ca5c8d831afe0a344d194bf2bc640d498b8f86aaa34c9c8d7945f216a31d4711829f297e21acaa85609aaae4ddc9938e552a564fa41d589db2af5563679794caaaf73bd49fb8ced19d6533caf787ef096e3e9cabd85651df23bf4a8085b31eca5632acccde71a3651247c79507177222b4a858c211fea3d1ca6795f52bde53a468c8d151ae235b499194df1de236a4a9194cb2aea31ec54883191e4e352445295159aea35dc8e54e11938a4a8aad5d0e51f1e391472a8e491ca24fa48588f95049e52b479e8e04a04f16cc95155f5a97252cc6f38d1b1f2657d4a838f8f289154c67c08e451caa392472890731eb254c47da524199ce49029f3cef10af6381412793e6abeb533c5dc95f5297252cc7c9950b1842379c68d94491fea3e3caa294f1204e2bc428086a52996578ca038b6d299e379c68d94491f1e544c872913b03a654ac78d8c8d2b55409ea678de71a3651247c794b929663e4cafa8bb929e243946a1950b18423fd4a748cb7167606644568d6f1ada409ca658e111b5254ac6648cc727f2452c76f89d91de24fa4a8a8a7b2c0e5664af14e11a1ca379c68d94491f1e2cec49a8bb9299e384457e81e12a5633246638ccd229644c47789553280d581ea858c211bce2d54345932721d652faae2d11721ae3812aa9d5a10ed244ec6b395529c23379c68d944929d232dca858c2126ea4db47788e451ca2394c7ca95f1264d409e63b9148aa27322ca9554f19bce346ca248f8f1e8e533ca7487ef096e3e9ca8593f3264653c4a6f55f5a97252cc7c995f52a0e3e3ca7555f3a9ee4c9aad5cbb9033253a4a858c211bce46ecad5880f264e53dc7ca55f5abea52e4a598f93299e57cc7c795452a2652eaaf9cde71a365122a89cf8f299e53a465b834317720664a858c211bce3d1c7fa9513299657cc6a190e5204e379c7a3950b1842) (ReplayFast.packedGroup 6 0x3812acfc7b71a6a46f478d85d92b86567c8c856359cd64a32b19d32727c651c2b18cdef23ce4ca47a393e2ac133a84b04562fa6da58b6442936eac57232c75090e8ac1b4dccac8c7c92519563e7228e511e6a3ed2b14d4331e9d3d26a198f489f7b3d2c9e950918fde12dc7d39091263642f487e8fb327a63e047fb8f40aa173fdc7a053dfa7be3084993536780b23a3c73b9059274557fe73b95fe9deb3bd49b3950b1bce3ef4a858de71a32345480d8f8b29d6538c8fb8f8f1e3e58a480d8fbf299e542c6108ff5299615ac4aa958eac534c8c7a34fbdaa86532ca7594e31f7a3e3ca67856b29d255144aa94bb297252cc7c99507115a32e4af78da917d658a4ac88dff2bc631ec0068f531eca0dfcb0691d69f7b4c8c7a350f386fe44daad9c8f9226d563e94a94192b1e37faa5bd01b1f7e35bc6b68f1d22fd3bd6a858de71dea533ca858c210d0252da77ad3231e8d48364ae920ca853004ca145367a6ce533ca858de71dea1a049918f469deb542c6108ff52995572e49a8ab924320bfc8a75367aa16379ca7193672b96578caa194cb2a16379c77a962926463d1a77acf8f29d558a6aa294cf1a3234544aa856b297653a45f589a31d3a37fc80a8f1f1aea47daae5d543299632e4a8594b92966379ca758f8f1f26541c45695cb26463d1a9b3d50b1bce538c9b3962926ce32e463b901b1f7e3ff4456950b1bce0bcc7a993231e8d58a6a67950b1bce58a465c8c7720363e2c70984b71f7e3ff445695931dea3a74877901f2b6643cc807870704ea47a480b814f132644da879d5931d3a43bc0068fc318ee3ff44568de71e1a43cc68d8d6f1ada3e3c7e48f53029e405c7f089a32bee45fc78e8fb49deb406c7c58e13096e3efca67950b1bce3bd494a856b26463d1a77ad59318ee3e9c7fe88ad299e379c7868ef521e6346c6b78d6d1f1e3f242b5907504ea47a47cf89a32bee3ed478e8f5322fe053c07d90171f3a3ef2b14d41912aa4c8c7a355cb98ee0bcc7a9509d9dbe3f3c73291a49e5f264c89b5367a996542c6108ff49e3b3ff40cc8ee708ea4dcc72c8dd8aa731a545ea94d0a9eb1f24a6156079ace474288fcb310d164552977c98b2af733949d455d1aba23762b09cb312beb339c29784e2abff35cc6b6828d230257fc7cb558d8bb2472ab13c7b71d36203c7928f1323754a4665181992452099c9b854ff8f6e377478991bca99f533ca7f92912c4e52e4a59960b2a2644747c995072a8a4394ac695f52a1630846f3961329fe56343db94b92966533c94896271f26541c087911d2a8a55ec8728d432bea360c6bf8e9d1bba00344368435211e3d949778f19237a46ec6b389cd07b6415c7ca95e3291a583c0de96191c0a581c88f5613a64e53dcb09957b252252e4a598f932c4e541c08782ab299e53fcb059513223a551487295f529ee2d54b0e8f9529ea3b9c74d9538a52353fc6a195f52b1a533c6c18d0f2bde073c3db8d351e5246f46ae8daf10ee311c119908f24b64a447c68f1f1e3a380c74d8e931b8a4d9c38c51e39a6a073c3db91bd04663c7c7ce8e032102478ab13cde71a363e3ca24557ba9fe5634a67957b2c4e5514a5d8f2f2bea2faca5c94b31f26541c0cc94cf29fe4474872958d0f6e57ec0068435211e3d948de8d6723ae0caca46909d29fe57d4ac694b929663e4ca83819921ca533c88e8beb2bf60034893913b280e24d42a68d431dea097cae593f6a13b4274a9556279bce346c7c79448aaf755ecac656259d02446284ccfbf1e0236a4aee9098ac473a746ee9053208558765aa9618ac4327349a955399e4a54e4858561f99ca50aab07d4b91b0635fcaefc7c9283d53feac694ff2af7533caf78d352bea35ac706957b1b52244497181bd1e523c7420495de9e3b0034a6795ef1a6a57d46b88d6d20de426c2b99207237a35d478e54ffab1a52e4a598f932bea533ca858de729fe53ac8728f8f2a8a541cb0794bb0a02578cab08f952c3e533ca7f94eb1f1e5514b0794bb0d4a501c28095e313a61fbc25b8fa727e6379ca85958d2c42449c89d5621801a5884ac683db2bea3a74a5c94b31f26541c59d94cf0fde12dc6ff8ef12ac6571c80795690e0e518c13a8edf14be47a48368fcf2c3a14e2b10d3231e8d587ea718f472646321464394f6ac3b3e64821560fa97252cc7c994eb1f1e583ca834f319bfe0f6c79854ffa97252cc7c994ff2a0e3e3ca75561ba6161d02aafc7e11cc2304c7ab5619a972360c6bf9097262e3e1a806cb6b227933fe88c9398ac27578cab08f94a9ff379ca8594ff299e53ac7c795450fde12dc7d393f321ca379ca85961316765634afa8c21190a321c67f800d211e3d947e191272276501c1ae900d299e5634b0987ef096e3e9c9f994eb19fe0034893913b280e31047008fed211e21b4b0c955ea01b578cab08f95201a53dc1ed9326a01b41b46fd91bb1dbe359c1b4916b1de2475aa7fd3231e8d33fe7c794cf21ca2cec0cc95f52b1a52e4a598f932a1630846f395fb1de2558cae395690f2245ac9988edf0166578c9938e9d07b6426c83685730a723c6c8dd555fa99e3e3caa290e5167624d4afa958d297252cc7c9950b1842379c6c18d7f190a321c1ae80e32abe4c9c74e916b22ca3bc477087e12ad24cc4aaa8cff030e2ae47609131262e0a7c3b3832917463e1cb0b8f9529fe)) (q (ReplayFast.packedGroup 6 0x477484d8c41222a407c21a886d1d8230fc7ac964d2d463a0c6d796eaa3bb469c2878b030e824a0c95c8e1f23ba07a49b9569b896e3e9c7d58707201e3e3cb74909b001a3f0c4368e57196a33ac6638ccb1c42315c7cf969b294e51247a48c75159649d4a33850f16061d0495c8e1f26e6335c946569b896e3e9c9f956fda0ea39747298cb72dfa315c6a18def201e3e3ca248fc91e9231d4b4d56fd9f6632248078f8f278e3d243898c752dfa45a48e18b432e0246bc57e898125ee06441de8e1f1962336c9465701996e20bc450927d25764ef463f56ff996e56264568bb92b115bf665b8b030e824aec8539588a0a317e4828900727e951866a081730cfa5182b7dce9b1a8234fc0e79629213637e4b7cc00d0e723fb4b5f56e5a18211ac5aa931f262609ccb7256f78e72073c74d96bf1e56310484d56f593de45248b292c701895bce21c8e092de34b3c0494ed99d36388462b90bd0fde12dc7d98d431a8a351c6ba8d791e1637bc7c0900f1f1e51247e48f492c525b6c63a86811bf22fec03d926f0e724bfc767969d1eb23d6cb6e8f2b222a3fcc9e896bf1a3e51fcb26965b1d063a048d18fceaddf47a485e84b71f4e3e7cb7784b71f4e3e7c8f490bd1dbe3b6498f8f9b048e21b49b084e70c0a3f72b77d1a7187e4c7c3038ed984e61b048d8cd3f28d646c425f8b4111b6463ca00867d1db15bb67d393f2add718149d1538b9f4e4fca93acc75196a0664909927526e6335c9c592c51175519e27c909b1882445421a886d27a63e048f490bd21824ffc989946b263e3e6c8d38ec1187e3d64b51964d1b5e18142b28e83275951ae13986c125453e6e76f8f19249a47a485e84b7263e3f5c4fb8fcf0cfa3e6ab51c4f909264a8c2d9925aa4eb31d465a81990686484c9b893731d9e08bc1338ee724ea5a8c71f909f1dbe457ab74d1e9096e3e9cb7481cf27e55ba672b8cb51912315cb748d411a7e5124b148f491bf231d427c946b18ea395c65a8e2118aa42f425b91c322d23b045a1931f28ce4ae445091af1326405c1cf95d6add312dc7d393f2adcf31d48a4847324dd5b9636095d69c5f395c65a8e211c52316462a82ab0332470c8b4937321ee2d0c63f8ab5116a4b149db96a919ae49cc6559212abaf575c82f546b96061d0495c946aa70b4c4c05981352716336c9c290cd1c5e4382b4fce2118ae47a485e84b71f4e350c6a28d471aee35e47858def1f02403c7c78fb51f92512465a8e572c523d246fc96db18ea1a044508bfb00f65a6495c926f25fe3d647ad969f2106470c7498f9f1dbe2d0c76096dd263e3f2ca0056e39f7a3ecc7a58f0aadc33b7c5aa84e5281e539c82f881f203e17648c856df859234d487456dd9882426ab6dccb918ea05ac34091aeaae732e463a9572ac0334d440796011f455b6665b8e532962470c0698b0325724dc2b6bc1cf1e56310484d56d59c9a10cc8e156d3915a0aac909914908e645a2b68cd551a1a3fb497296cf9ce24f42b5fce9b2d7d5b366b58877188e08cc8478f8d24aa3c7c38c8daf26c2371490355a7996a065c2eb95a6ad974ebc939563b980e58eab64cd350e1e26248de8f1723095b1e7fe8fbead8b32d472b9450a93339342199498ad873764ae4942102a2484688a9210ad7f5afc9e854799ab23554a3c56c1a6ae5afe1d09350ad7b3cf49a856bb9d36203c83d56b99ab2355468682e91d26576c62092d5222a5ade7db911901be4e7ab5ad1a722ae3b04768929e9edb12b47b656b39f6a5ac61648e9b21d15abe33e86c11f465ab6ae0918ead571ce469a870f1f46005c1198f2b2d4a3d72b54d37319aa49d2b53d16923862d0c63f56a583d600c46c356a398ea32e4714819717f64dc49b988f919ae44dc984928d245630e499e56a19cae4dcc669928ca8cf32e487b937118fe23e4a3386fead3f395c9b98a6721055a76726865323855a6e0b58a6f27815a6672b90f70ca64ae458191c2ad2f295c32994b0ad2b26247d18c61002d5a4e7299111295e420aa58ce5329624db2b48c19926e55a3e7fb9410ad1b394465a90f7218e4ef2b45cd351bf55a2669a8dfb211e3a74006909aad0f3be401690729bdb434c62c8c5d1bd95a1676a86c8a827504c77b512f9b5a1e1c89754139a52460ab36cff72cda4f8ca09925eacdb59b492e56839a524612b40c9ef29a959fe403964cacfb3894b2d567b9d3a0ba4403909b2cf3414c85753ab9c5a4eaaad5cda92b5559de0af82ed253d59d69b98cd322155046a089630ace73d2cb185671a4aa1b32b37cf0d2cdb5044994566b958e1ce46f85669958e37c2b33ce252ccb10e490956639cd64b12b30cbd527a1597e5fe90a2acbb39dc1469180acb710e493756599b523812b2bc25123f943ce4c990f2acab32e4a2d8afd01a646bca3790c900f5594e1fd902aaca3078c800564f9c924ef2b26c405223140ae6ac8d552055592e96585dcac934dccb23c5130f924a3499e504f9a1a2b1c827545b98ea394465c936d077a4c2c853945aac8b2a6409f8ed515223fec6d7937c9fdf2b1c7f756439e46475a7f7c5ef0e723fbc77b56359c4a58d2b20c37f057a44ca885d3130e2e4c5c6be910aac7f3ff41a190211cca3762b1eccb528b23b1498b963b871e4a7aa06cfbf20823764a0681e31df958e66e2925aac6b10e470f92150f0258d481056379b52) (ReplayFast.packedGroup 6 0x311c00b8f59252e3c9c7958f5d1dce5bb471084391c121e04049930d25925ad2b76cfcf2dda0aac08791a71d8230fc94f931f1da236645c191571daa3b3c7fd867d1f415bb67938c5927fe4c4c33e9685060e4fd2addd0912dfa1fbc25b8fa71f561c1c7108c572d1e47a485e96e32b7641d47298cb72dda517c65b8e531cba38847148c5918ae350c6a28d471e1637bcb148f81201e37e47c78fc9222229bc1de85d7135a5a5c98593bb1eb249ccb5496dea8bf3ecc9e9900f1f023e3cb72897128be315c8078f8f2dca25c49e98f81191232dc69a90bd218212dc76f846b12ba2d5498f8fcf2d5e32dc7298e5d1c4238a462c8c552d1a569cb6c93af18fe49cc9138ab4ad5f3ed4164948f2d5e0b2474a90e8ad5f3d64b278bb927fe5abc989545fa8be51845818fb525760b249de8f591d2a3cd479580171ec15bb63f784b71f4e3eacb4791e9217a5b8cadd9075196e394c72e96fd0e0e38847148c5918ae42447cf96ed1a8635146a38d751aee35e46bd8def2c52403c6fc8f8f2d3e5a4c7e456ed9f664f4c8078f811f1e5b94b558fb52d1a569cb76870f12e234d4b4696d91eb23b045a184052d2a4c7ab76d3af28be49cc9138b02ad0b36b404c8886ad4725c469a91bd188e3c9c43b92971a120fecb5192a31b5e05ccb4256ef92e21014b77565bab82464299dd3730f92333c946933b274e48bab77c70f1a6a2a0cb4a4fff8c4633b46758fff1b624c82b73cef122c5564614095910b6d5ace92a8dad24b1463625b8fa71f561c1c8078f0b1a6a5ac47da89711b6a36cc6bb8d75217a430476f846b12ba5ba498f8fcf2626463487b8199207a51b2b74cd351db657048de561bac36420ab7dd00f25873e3c9e356df9f6a3a54b6f5227a5725aa2b55c9712d5556ee84896fd1a6a1fbc25b8fa71f561c1c62b968f23d256ec9e9900f1f1e5b9491384b71f4e3eac383900f27a634d47108e2918b225c43878fa3002e3cac76c8fb5196a395c96190bd096e3e9c7d58707201e4f4c4b88d350e1e3e8c00b8f2b1db23ed472b82331e3e3f4c62388771f02388476f96fb1d263d6487b92b91606470c7608b432c764c7c92c89892dd15bee7d38f2527e54b0e8b4850f16061d0447d92b926e643dcb54928d2766335c9618cab1c3d489e7cf922712e23e3c9e98c891a6a42f4860846b16aa4c7ca4781cf2df64c4c9ff8e2f2d65489ea308fb51d360b2487455bba1225bf469a87ef096e3e9c7d587071c42316462b968f23d242f47d98d431a8a351c6ba8d771af63c2c6f79629201e37e47c78fc92b76351c62b8d452c5237e425b8fa71f561c1c8078f0b1af635e46bb8d751a6a388462c91e9217a3b7cb4f846b12ba4c7c7e7918d2d323ed474d82c921d156eeadd8971201e3e0469a90bd096e1c3c7d18877188e005c7908f271e561b246d693f5180e0e3cb1d93d1238e3b047da9017216a32d472b969901c62c0c97f8f5925722a0c9b8931f01a6489aaddd47f2b76388465a8e572106143c58192b926e61f2494655bb9f6a3a6c16490e8a8c3388465a8e5722d2143c5819591a57256449b956fb9a6a51ac43b91bcadcb523c6a08d3f2c5237e2b74c78723093b6639c96bea44f029c913518d9e163e046bc8d771eb23d6c2028e93231a3b64436905e9db335e46ba8f1924b202647cb518d95061444281918d23524be4275569f9dbe25c469a91e9217a12dc7d38f9f0e1e3e8c8058877188e005c4fb8fb91e4e3f4c98f86c9131236b48c591831b2e4fd2b7ec7ef096e3e9c7d587071c4238a462b8c552d1e47a485e96e32dfa1fbc25b8fa71f561c1c7108c572d1e47a485e90c123d64244b4f8e9b1db2403c7c793c71e9231d4b748acb2dca315c7d396fb27e55b967cf948f1a8234fc0e79629213637e40068435203e13e439c92e31fda4bb49e88d1f26324a8cb7292131d9e21cc21c8fcf28c2438c85e910b21815b966768ceb1c4242f486084b727fe4c4cb7293250b665bcc7ef8fcf1b5e18142b295baadd331d465c84b71f4e3eac383900f1f1e33ac7108e2918ae47a4a478d411a7e58a46fc96f71f3e5ba445696d3242645248d78e3510e610044c0922926124cfab74c73909f2073c63a8ced19d6331c6648e9b1c4242f486091eb096e4ffcb7296f32dea3f3c989905f0cfa003421a901f1fda4f4468f931925464c942d98fdf1b5e1814add569f8fde12dc7d38fab0e0e388462b968f23d242f486090912d3e3ecc6758ced27a6403c7c08f8f1f6a32d472b96e91d123a7c7498f5921ee2c440cc8aa5032e4ae49ff9279250e228458193c71e9231d493796e715964c4ca478d411a7e073cb148df909f25bbcb2d88731f9e3e1c33e96ed1dbe11ac9fd931f28d6122ab76d1a7187e4c7c16c86c128d612fc76d56e798ae4f1c7a48e2123d242f425b91c322d23b0461f931f2dce5bb40e78edf24c633b47108e2918ae47a485e90c11f4e3e7cb768d411a7e5124b148f491bf231d427c926f235e2bf44c98981202e0e7c8d89384add312dc7d38fab0e0e403c9e98fb52d3e5ba40e793f2add312dc7d38fab0e0e403c7c796e91cae32d47108c5723d2426c436969b2716529ca248f4918ea2b2cb1a88ad0332484c9b8937311f2093489b563589f2426c21a8e5727a63e046638ccb1992388485e90c1096e4ffc989946b263e11acb1a8fcf0cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x387c9899149235e08bc41f8981267e4b02897d12f1d423a747da965520e944be0d78c751f4e3eac383900f217a43048f590f927fe4c4c98c90bd21824ffc7128c7519724f4c6638ccb264a3ffc732915f167e1e0495c90a71c3e45248d7822f16e223e49df8f86ad573e9c7d58c570e0e403c7c796e5035e31d49e98c591f4e5aac82993f2ad5741d4b2a8fb51d421ce49ab88811ed614e482855a79e9234d446589712b4e12dc7d38fab0e0e403c7c78c572dca25c44658d3527a63e0485e90c12d563e8c43b8c47002e3c9c9278e011e5644bc76f89a315323f3c7128c612d6a41d4ac790c72c8931868718cc719964c4c9ff834322be39ac88555a7a37258ac7cf8877002e3ed48228e011e5632d48978edf2b4e34d48dc82331e3e3e9c6ee93f2ab4f41d4ac795912b4e01748638f591d2e201c8578e812cfe0feca4755a7a7a63e04ad3968d24d63d647048e97100e3182b16c47f2c5a4ef2630cfcf1cee42bab22d6451eb1431eb468885218d59164d192971a12201c20296772c8a3182863ccb508fe43dc863936ead6b232c4b88d351f4608cc78f8ddd27e544be25b8fa721aa4fca66ecfff264948c68f088fd154a4ae403a915510e64a32986ce252de55bbe7f689e323253fbe7f78e5d18ea32e425b8fa72c1a59247e793ff1cee590477b85ef27e53fbe7da8fef27e55a8e7eb919aac8307247cc8f190bb2523c65c8ccd199242f486084b7262619f49fd8f870f924dcc55290c9250226b48c8918f1de205cc360936f202e4c7c57e9640ac9333ac0cc9649252158f62399212acb73fbca47533b9cee464ab64d00f1f1e4f4c6638ccb2c362b1c68f8fb52d923a7473b919507ea3c7c6ee948ead933f3c21c8e252c1a387c71d878123b5583621c967d1c4a48540cb960cadcf39947ee56b3a7a6403cb4ace511f6a3fbc9f952759cba06bc63a8cb91f1e4f4c8718ceb198e332c85e90c10332523c2f78fef1dee3ed44f181c925223f0c9268f192cea3db493a8e251f9d3e6e314931eac373e9c82993f2a77f405c9b88dad277e3ed2829c5ef1bba414c77b50f999723eac383900f27a622b40cc96ff235e41d447c93711f6a463682793f2ad631fbc25b8fa72d3e3ecc6a28d4721fe58a4b7d8fab0e0d58a6b148c5f1e9d5a7e9e18f8f201e3eac38356ab8e0e4f4c8078f8f1f6a5aacb7256ed996a4dcaaddccb523c15bf684896fd1a6a1fbc25b8fa71f561c1c7108c572d1e47a485e96e321825becadd96ed1a6a12dc7d38fab0e0e388462b91e91a8635146a38d751aee35e46bd8f0b1bde58a47c0900f1bf23e3c4b88fc914ae04b483a969f2d623ed472b918d210643e47ac95db001a423c8de569f92e2403c7c08d351c42316425b8fa71f3e5a7c8de801704663cac78f8ed92bb63ed47ac8e572c3643dab76cfb321c64f4c8078f811f1e5b9468489712dda25c425b8fa71f561c1c8078f8f27a6322469a8ebf1c4247a485e8ecd2d623ed465a8e571f3612dc7d38fab0e0e403c9e98d352d623ed472b8ecd1ad625c47c08c891d7e388438791bd10ee311c1198f1f2bb63d6487b92b9160616dc40980d7234e3b0461f963b263e5a5439e846921363a1cb594f9b9f3e564440980d71f3643e487b91a725723b0461f87b3263e331c6648d35291e073c8de887704664a8c78f839f1c065504b734f9b896e3e9c7d5870727a634d44b88f811eb2576c006908f23795bb683a8e5d1ca632dc0d996ed12e212dc7d38fab0e0e403c7c793d31a6a47a485e90c11dbe3e6c23584e512ba4c7c7e796c9196e394c72e89711a6a38847148c59267611fc87b819921924ffc4d6931326de19f4778965b23794cee4b8900f1f1e4f4c7c08ceb1a6a3d6499d819927fe4c4c8de8877291e0feca3556c99f6a1ce416490e923723a247518877188e4fa478c948f04e64a7c2888f9324b23f049fd93129f373b7c65b8e5312e24f4c25b8fa71f561c1c8078cc7199634d471091e9217a43047cf870f2d5646f47da8877188e005c7e98f9b13125b248c18ecf0f0e0d4c7738fcf26e606640cb93ff24d63e1c73591da9f3712dc7d38f9f1dbe438c8f490bd21824c7c7cd89f726263f3c9ff835303324614694963caddb5bb4729897127a612dc7d38fab0e0e403c69a8e21217a1c3cb5591bd1f6a21dc623801704663f4cb5189711a6a46f400b8fd3188e3c6443b92990e1e4f4c7c08cc7199642f486096ef1eb243dc0cc819727fe49ac9898f6d0c0e3f3cb648ecf20d55a8e98f96a321ee30fc95c8b03234d5a8e78c8f272532403c7c793d31f02438c85e90c11eb21014b5192971ca639746848cc7199638847148c59261a0664552819725724c2c9ff93b324d62c0c918906b234e39ac7678ec11f0e59dc6d68ed515214c3665b8e5321c6331c6659373261a394c65b93731dce0aac1a191a720d6457c7608cdd1c8e58f48978f86a61b47ac98c93251dce47ac9e293ff20664c4c6be838f1f0e460c1c885c51ffd5a8e7e78f6d291e4c4c24993ff033258f2b76cf9f2dda32dc7298971201e3e3c9e98f811a6a388485e90c1096e06640cb92b921924ffc9358b03135a4c4c70491a71f9e3b048de867d1e361764a4796a31eb211fc61f936f263e3bc436091caaddb5bb46758e2918b243dc8f0937326761f247048ccf0f015bb67da8739059243a48dc8e9510ee) (q (ReplayFast.packedGroup 6 0x502c7c98d591b0a35546c084b71f4e3afc65c8c7524263b3cb598fb51eee46bc7f28cb923d242f470587071ab2355425b8fa7229246bc57e899325ee405c83a8e9b2da65afcb6b84411dbe4114b0656d79d36382c3838d591aaa34341d096bf08823dac94790450a7245fc35a931f1fde39347ac8f5b2dae4e7c88c56d39d7e47a485e8d0d1f3e39c44f792d323be50727f2cafd13264bdc80b90751d365b449e8830d001a3dac29c8fe518ea388470587072da639347ad905e9fcb3e7c7f28edf2c193f968c28fe50d6a29a498f964927d14fee9fd8e2127a63e046638ccb0e0e47a485e90c11f4e32d472b90f72d664dc49b993171eb2034c7738f870f920e4466a8da91f3e4fa48ed8e991f9e3ad436a94871de2558c6f453fb9f6a4f6469a93fb20ea394c65b8cdf036659047428e951eb211fc9b78ef11b5235a492a82330d9a37ec4998e04ac8347a485e941d1ca634d471090c128060d0c5dc82ab27a63e0470587071ab2355425b8fa720f6203c7cf96411f9e4e0476f82d9234e4c7c7608c3f1eb24fcc3db937928f14e0633e8cb71a6a4f4c7c093f30f6e567c8de8ef110ee3c6c9b790450bb23b2c23f918f1eb2353c88c5379a37a423c1864cdf996e394c72e8e2117720aac9e98f81191238a462c8c5522d2470c7f792f72aae593c76f8ec1263e31fc7658ef11eb22ad474a9119276e411491682171c8e13fc9f4838121e94fee6a98d551aae3e9cb6693f2ac83257470456cd9a6a1edc0e796cd23794f6668b93d8ac93396c7f74f779d7e382c3898acb20ea507474d944f2da20034877906f1eed5b466aa8fed2d7e5b42b06d0b522d23b047268f591eb644627f7d1691686470ab59ce5726e64c5c66b8f86acb71c1c7c8943aad933a747ac8f5b2bb631047009115232a3a04b3f512f98ea316462b957524e15aae6da8db3207a43049898f931f8151a665c819717f651a2ad3d68f23d242f43f784b71f4e3eac38396fb2dfa5b8c8488fb318ae12dc7d38fab0e0e403c7c796e527fa4f4c7c08c8923d2569c62b84b71f4e3eac383900f1f1e5b949fe93d319d6331c66491e9217a43048f58cb918ea5aac8978c75197212dc7d38fab0e0e403c7c793fd27a63b7cb6490752cb617f4b598fef096e3e9c8078f8f27fa3b7cb598e5d18ea32e49e98f8119da33ac6448c55217a43045638d1f1f6a58347e78e772c924ffc989867d2c8246547458e971eb211fc87b8aa5032e4b2c864927924fa277c4d6936f1de24644452924d1e324fec8cd919d1f0e3f5c767961719be3b7493790df26f238c44bb90c4acb712dc7d38fab0e0e32e463a8edf2d9241d48078f8f27a65954b2d8fb4a25f44bc9868fcf03064e044f796f50bfa41d48c68fb5263248c466e88ad033244dc47c898126e24e4cb239598a7033e9c7d58707201e3e3c9fe8c75261a3f3c14690e3217a430498993ff270238e4909887322154e067d38fab0e0e403c7c793fd1cee4f4c9c08c7519723e9c7d58707201e3e3c9fe8c89217a4304ac8960d1f9e0a3498993ff21f2592472e8bd8a7033ed4a3985ef27e544be63a8cb9198e332425b8fa71f561c1cb649075225e397463a8cb9201e3e3c9e98f8118aa42f486084b7158e347c7da8e512caa5834b2485fd1f9e4ffc73b93132c8219f48ca8e8b1d2e3d6423f90f7154a4ae4864927f00ea26b49b78ef1232222949268f1927f6466c8ce8f871fae3b3c3e48edd22aa455c1bf9380a25f44bc9e98f81201e391471c8e511c925bcc7da8f591f9e1ce49ab88071cee5bba897d12f0bfa5bd2897c4b71f4e3eac3838cb918ea5b2483a900f1f1e3fbc9e956ab98ae12dc7d38fab0e0e403c7c796e527fa47a485e90c11f3e5aac89781af27a612dc7d38fab0e0e403c76f961b20ea17f4b4a8edf035e32e425b8fa71f561c1c8078f8f27a63e046768ceb217a430493a8ea11d4a3a5c7da8f5908fe43dc0cc90c927fe26b4989936f1de2523c2f78ef713c607247cc8fc3249a3c642ec8f6d2322465c7e785650d8216cc7cd8fdca4eb3b7c7c784b724ea42f486091eb26323b7c0d784b727fe4c4c992948f09f217bc81c89e303922b8c7e1924d1e3258ec7b692f31f9e1e1c7b491851ffe26247cd512fa25e403c7c793fd035e31d465c8ceb198e332c6648e29217a43048f58e9d2c36268c54c87e51f9e389470396e707f24efc71d8e3522be0d0c59f878124d6429c70f8581226e08bc8b1898125824d0498c8a651ffe4c929dfcc7527a6331c66490bd218247ac9df8cb9115a066459d913722c623e4778937121de5be47da53bfa632389463a8cb927a6331c66590bd21824ffc9928fff1cca457c59f87812572429c70f9137045e264c47c93bf1f0d5b9ea369312a25f41d42fe912f13462a643f293131f9e3894703946ca25f06bc65c8fa71f561c1c8078f8f27a63e046768ceb198e332c85e90c12d6644bc7508ea51d2e3ed47ac847f21ee06640cb90c927fe49ac4d6931326de3bc4a4785ef1dee278c0e48f991f86493478c85d91eda46448cb8fcf0aca16cc71296e722bd44be0d78f8f217a43048f5927527fe4c4ca4784f90bde40e4571963b278a40cab55cc7518ae3e9c7d58707201e3e3cb7293d3217a4304b558edf13462a643f28fcf225e389463a8cb919d6331c6658e291c7638d48af8343167e1e0482693ff214e) (ReplayFast.packedGroup 6 0x3f049fd91e9217a430463a8cb91af635e46ba87ef096e3b4c0d78fe51c9643dcb2d8aa5032e59041fc96ab1346402c8048e252d923e1ab20cc751972316462b8c931ea64a2a9fdd47f27f643cc80b95cf21ee065cb3e8fcf24e2424cb55828d202944be83a939f18ae3d2463a8cb91a8e3514b148df9201e3c2c7c08c930fde12dcb2a8fb5158e1ce46f888811ed63fb41d289e32d7651fc89788a117f64aecb3e964f1f9e3d6473b8807215d44be8d790f3225e2bf480b85d726ea3bc4aa74de986c651f29cfc56b28f958368218fceadaf22b4ab98fc91bdd5b4e7679212a8f3255493851ff8ed2316a8efcda91acb14ec65d56e19cee05ac4b796e9232606fc98f82270ac244f2b74cec1179644f42b0931e9fe339dc761828d1fe15aee7938c7518b2315c6498d7b1aea1fbc25b8ffb1d9e0d4c7e78e2524de48545fd95732515573e1768f0b1f0235ec6bb8f591fca576c691800d224e471a879ccb921e55b26117926e9fcb3c2c7c08f591eb6576cb3d8c411d024454b3f56719a86351c6a296fb2c5237e48078f8f2ce222b4ab98fc91bdd59c663a8cb918b2315c64991e90fde12dc7d3967118ea32e464993fb235e452489788f9032e51a49c98e390f9209347f256719f3e59c472590f72cb62a94ab9928aace33c2c7c090bd1eb210144038f5b18ea32e43f784b7035e59c48d796c9035e10144038c75197235ec6ba90bd096e2fec96380c52cb638e49378ecf1ff60c643ed901f255a3e64b3b93632cfe405c7788e8116e2464c76f8bef2b9e45aab64d6ab13465b227f2d28d24294fee4508bfb2cb638e49378873258959c66bd8d771d7a264c80b815f2566074c8e3565b91424ae45fd8e2926e24dcc13392c519a6335c9608e3d24dd5bf64aa947cab4f5a3c8f490bd0fde12dc7d38fb32b4e5a7ab66d68f21225b34b4791e9217a5ac43f784b71f4e5bf47d5965aaa2f545c36456b79eb23d6c947d28f208a5adaacfcd351aaa41eab66d1e9217a4304a05950d1f26382c38393e31b0a3604b7196cd1a8636cc6da8f0b207a403c5dc8f8f12e6538cacf8fb52ce2382c38396cd201e3c2c8f490bd2dc636046c293e32182502ca868f931a863e3c4b994e32b3e3ed46d98db5207a2ee47c08c931af635dc9fd8fe52d76350c9f18e0b0e0e403c7c7897329c636cc85e90c12a1a36d47858f81192635dc6ba96e928fe5b849f3940f1bda2fac87756e1a7c6382c383900f1f1e25cca71940b1f2640f415596b92dc23d6485a86531ac95aee83a911126463d1a7f2d3e329c62ee415588ad1c163f946868d131bf2345ca1a94c91c161c1cb6896bb27c6538c8ef86812879477e65c8e4d2da200348f490bd2a1a355468690c10fde12dc8ef8cb92136256c2b98d6b23d2354c6ab84411e563c846d491ff18f646bc4c99478a3bf4d5cb5f947f1ce24b4c8ef940f16aa27bc8b490b5229231f42198c6f11455aee0068f5b21353f9683a911126463d1ab38ce9b2ce241d26f6d01f0bb22faca8a53e7825a50f26b2d3231e8d51e662d9016ab3f1c1c8078f8f12e636cc6da903d177206647858f811a8647a485e90c1196a395c87b93731eb24c5c7738f87072236a4a738e99289e41d4b38d111277b4c8c7a3544f9e163e047ad9563289b56b49b156cda7f647a485e90c1281654347c98e0b0e0e5b8c3f784b71f664f4ca0194a31de6403c7c082ab03321fec5dc96c51f6a5b347058707217a403c9e994a31de64304a0181992d8a3ed45dc88ad1aa635546ab8d0d1f4e3afc65c86bb1eee46bc63d944d1d7e354c6ab8d6b1d365b44a27800d24aa36bc903861520bd513683a92f72c9e3b2ca558e95289e36a492a8ea727e6496c81b84410fae5132b66d3d92d9a41d47298cb7277a3a547518f5927d210cc611847f29324dbc6f18e3112ee469a9decd3523d242f4a5184b71f4e4fcc3db93bd036650748de8c4704663e74a9f950124b54ef67d38e0b0e0e47a485e900f27a63bcc860940303325b147da8d550f6e58047cf8cb71ca634d459d8bb9055633b4675940b1f26354c6ab93bd25ee555ca558ecb1de259c43db8d352b3e46f476f8877216a41147609478ace3503c5aa967127f242d46b28ea72a823b049f394dd171a37b2a9fcd531aae3a9c6d792549bdb3e748fe567199da33ac6d4967127cd5b366a98d551aae3e9cb6693f2a9432574a5050379ab235546ab8f8d208a51e47db8d4b206d4fee9fd8d431c161c1c8078f8f12e650d49f194e31b6647a485e90c1281654347c98db5207a2ee47858f81192635ec6bb8d7518ae34346898df91a2e36146c096e31bda4f8c7c7897329c622b4b6d93231e8d37b66f68e210e0e403c7c78973207a2ee40cc91e9217a430465a8e5721ee5acc9b993171eb2484c7c38c7b07223d1c6d494e726463a6488886c920ea0c647ad95632a7d37b67da8ded1fca34d49f18e0b0e0e403c7c7897329c6388485e90c1281654347c9903d0556355474d96bb2d7251fc7ac8e4d2dc2420c9918f469fcb41d488893231e8d5ba669a8d552d755b86a058f931dbe2d54b70940f0ae65ba29fdd1e9217a5434b7187ef1f66382c38391e9217a403c860940306862ee40cc93d31f024f8c9ef940b1f2635646a98d851aaa355c6c084b727f64f8c9ef8e2123d242f486094031772066415588ad27a63e047058707201e))) (q (q (ReplayFast.packedGroup 6 0x545c7508cb9217a4304a058f93207a22b49f18d5517aa5b044408f6b1e4e17646fe89a3231d37f6a078dfd197240f4456883f27f636a48a48c7b0d9137f66d48dfd0d92405c63d899316e244daa8bd47f1b523534a07951717d6515aa8bd0751e8e4c8c537856b2aea537c9b68c7b1de23954a8b94e71d1a0eaca81500b9c161c1ca7f900f1e163ed465c8e0b0e0e47a485e94ff201e3e3c4b98db32182502ca868f931b6a40f45dc8199115a3c2c7c08c931af635dc6ba8d4327c6354c6ab96e30fde12dc87b8f591d2e402c65c8e5128f25162805d0751ad63d6c805819921ee32e445690bd2182502c7c98e0b0e0e354c6ab8d6b1eb635a4a078da92a2e31ecae79380a01751fc8f08da92ac6545c9b18c7b001a43cc7b2954f202d44bea648d351b521b24a8b8319122235ac78d8f6b1f3a41d48448cb71f6a39449b991bd1dce0da465d55a7ad1e47a485e96cd2dc642443f784b71f4e569c6a18d451a8e3c2c7c096b118ae3eac38396fb201e58a47c78df9225e3a8474e8e971f6a41d47ac847f28b63d2446589711ebd35364f793fb29aa50f2a2bcea11bdb37b48775571a83e59c2ac1cee7283e539c4ed958323995aeeb5d91d6a7f72554a1e544f9b6636d4773941f29ce513cab187e51d924184a438e011fa64b6c7d48e8f230642148c98c112031507e1c8941eace3392cb38547981a651149b65381a26e0fe48d74d699346417c79d8edaa9ff47a485e950d1aaa3b0cb7187ef096e3e9c7d994ff23d242f4860940303324f4c7c08e0b0e0e403c6b48ea11d2e3ed487b8f589ad335a470584b7270231d48f490bd2182500c456940b1f2635547d3947927f63e7c8799571202d4e0683a8c7523d242f48609403115a382c383900f27a6502c7c98d851aaa355c6c08fa72c823ed49c085fd283a515c7cf90f31a9a405a9c0ccb9217a4304a018bb9115a46bcb7f8afd1326260472a959926ea405c9f48cb31de2436c79e94809ad33bcc8f490bd2182502c7c98d551aae12dc7d38d69270231ec80587b1255632e485e90c128062ee47058d551f4e5b049fd844120ea4114b2794ab2ca64fca955cf9f06fe27bc80b92ab2839402e25b91e9217a4304a058f9319923334a018d69270231ec35d8935115a35546ab8fa72272402c7cf9009202e4fb425b8cc9199a42f48609403126a1aec8049017115a44e4a058f931c1617f4ab89074a7db4aaca0e54ffa7b253fc7509089139a4fb2a7fd1e9217a43047058707201e4f4c7da93d91a6a500c5dc819919da33ac6448d851b023b0cb01907529fe4fcab01ccb51ca251649b9931701a63e1c9b6936f07222214b01805d21be4afc2db508787b63d6cb4452abac0a553c1d286cd255654fc843500b9c1635546ab93fb28ae402c83a53818d7632e48f490bd2182500c4568d551aae3e9c83b91af07f25074a2b8f9f21e6353480b4d69997247a485e90c1280606647058707201e4f4c7da94511ca251e483a56c98d9a3812804cab9226558e60fb95df27253536b02954f074a1b347b292ab0dd635342b290869a9b472c0b993f2a10f4fcc92d8731210d58166768ceb2c09515e5ea96c1134622042208f6b1fda3e342ec89e327e63bdca2b8d4f1a9a352c2b291972c721c62805c5fd281d590672e8c7519720664728929126e64c5c6698f86aae333b46758da920ae3bf477c81bd2ae252029fdd6611e5631046ee93f2a8f347a485e90c127a63e047058707201e502c7d394151eb23d6c84d8c41222a594c9f955cf997206644c988f91302405c9b893932b3239647738cb32ac6520cb5dd05526c5516e9cf945aace32c4485d50519a8e3514b148df90e7237c47958c411ed60e9429c8441253a22047938db51af635d47fd90510f0e2b7409f8bef0fca4964b3883691b5232eab38d29f100e4e6c84d895b254944bead387ef096e3e9c7d596cd212244bc6a38d450e0e5becb148df9119625c47af512fab4e5a3c8f490bd1a861fbc25b8fa71f561c1cb7d900f1f1e5ac462b96cd2dc642447a4912f2d1e47a485e87ef096e3e9cad396b11f561c1cb7d8c571e9231d46a38d452c5237e46bd8d771aea5b348489671158e1ce46f8888108823cac7f68f271e4231044f196bb115a426c2b9895b1ff6316c7679017242643cc712960d1f3d5aee6a38d4523d242f4b7d96291bf22b1c39c8df11fda278c7958c411ed614e42208f2111023c9c63a8cb918b235ec6bb87ef096e3e9cb5d909b0ae6256cae78c7518b2315c6498d7b1aea47a485e87ef096e51e4b55965d1f9e38949378ecf1ff5573e5fd8c5b202e264c87991371f3e0fe482889a32d555aee6a38d452c5237e456387391be21104790888118ea32e46498d7b1aee1fbc25b96bb28fe573c85e8ac70e7237c47f689e318ea316462b8c930fde12dc4178bfb2cfa3f3c7f896ab24e25b847958c411e163e047ad905eab9f46bc8798ebd23fe405ab38d5a71e16324c6da8db31a8e3514b4791e9217a5b343f784b71f4e5ac462b8fab0e0e5bec80796291e923ed46fc8c752ce240f4456819921ee3f940d7947f21e6573c80b567198ea569c6a38d452d1e47a43f784b71f4e3eac38396fb2c5237e464996cd212259c4456819921ee3f940d7947f21e6573c80b5671ace247a485e8c931a8e3514b7d96291bf23e4c63a8cb918b2315c6ba87ef096e) (ReplayFast.packedGroup 6 0x463ca8a83ef051a3bc498f8fcf26de47fc0c883bd202e4a04987825f057a584caaa8fdead575bbc8f490bd1f6637bc3f784b71f4e3eac383900f1f1e3f2486091eb26324c946d994ab2df6387cb4c96e321225aac6b196ef23d242f47d987ef096e3e9c7d58707201e3c2ca5596fb1c3e5a64b5a94ab2dde47a485e8fb32d5637bc3f784b71f4e3eac383900f1f1e3f24b7d8e1f2d32424465a8e9d23d242f47d98db31af635dc46587ef1fca5184588896f12e23f5474e91e9217a43048f59319264a232c63c8623096e5bcc43b801704663c847008f1f208637fc84d8fcf287e3bc4234895b0b7e316c80b86a506ba3c2464a83ed2bea3f7c9908187172a378c98092449e13038c4b78f0902863fc4b74822726815186a3f90f7219e4a3455256b59f6a3a744658f351e56005cb794d63a0ea37a46b194df14de42f47d987ef12e2064446590bd096e5bcc43b80171e4238048ff90170d4a038caac96e91dbe3bdab22c8cb134657028ffcd7b1aee47fa734ceaf266d57d667395f51cd24c3c91e5699adde47a485e87ef096e3e9c7d587072df6387cb71909129565a643f784b71f4e4fcab4ccfb31e1637bc8078f8f1f9250ec63096990fde12dc7d3909123d242f47d98f0b1f561c1c8078c611aee35d4b2287ef096e3e9c8488fab0e0e1fbc25b8fa723d242f47d98f0b201e31847c08d791aee5ad40969460ad6b3ed439c93d11e56005cb795645ad5659147108e571f36420c76f96b4ac8b3ed474d96451e563cd2b4cd07522220ef49558f9f217a43048f58fb31b6640f43f784b71f4e3eac383900f1e16394c72e8cb722225b2c7da96990e723d747958f68ab83463cae096f2ac8b005cb7956b5ade6570476d56638026598a630c2c90e1e3ed47cf933f8cb2388463c8cb52b224852826d3d5259e222ab7ccce72581387e3f784b71f4e4fcc7d98d451a8e4aceb148df8a80348dc3f09240a407005c78d8f2b1eba07ac90152ab9c4231e495556999f2607ac81956cb877a4c2c87b96caa8c338844b891e9217a12dc7d38e5728c25a647cf8f590e1e10147cd91c31fde45a4760931f280226249594f9b9c4231e428787411f36387aa00cedf181a4c7c5419400a6834c7c4c4929ea5674acc46d546196aa51829dfce53197a4dc2b73d46d26253ffe7958f69802e5bcab7ace271d76495a6b1c40d0d1e3f7a784c6a51e11591e74d96469fe3038c1ae913cadc325c47d156f392e246ea97cc1d91d2a5b02b77cff728215b2e7108e2918b20ef42eb930b2d525b2a79dcbeb2a2a3cec6ff55878cb2561c983807aa57706bc4d18ef6ac373a6cb5f8f2b2db948ae9159039a4de065aa55d4ab23d242f4b5890390fde12dc7d393f2a07352ac3f784b71f4e3eac38390911bde403c7c78fc9207247a485e8fb31b6640f48f490bd1f6635d462b87ef096e3e9c7d587072df63d248488c792dc632e4b0d8c5723d242f43f784b71f4e3eac38396fb1e9232e47d990c11f263f048078f8f1a8e3514b148df91e163e046bc8d75212231e4b71882f11422fec03d92bb24623f3cb778bfb2462228495c882f19721c1c86f90f720ea3d64ac892f8addf3ed4b7790bd1f66351c3f784b71f4e3eac38396fb1a8a58a46fc8ac724f23c2c7c08c571e92424463c96f328fe19649838e311c725b844aa8c99192a5aac7f88ec503b2358ab70cac71d4239dc85e8f0b1f0235e46ba87ef1faa1ce4b348ff1110211047f696ab24923c6482289e32dc23d647ad880722324b147418cd12de95bbe83a939f26f2593c71c8f5924de0764767865908a659a47cf8f871ed61a5475d96eeac3755cc8498e8d20ea5aac7cf8e9d2c3540e66f78707201e3e3c7e4943b18ae1c1cb7d8f491c4231e4b6d882f17f649bc229928ca61b4c347e74fdd91a233947a28f86a42f31e4983921717be234467292c4acc731e471292171c3e1e04b3191da9f37114c94656a7a1ee5a9a7b6c40d0d1e40ba93ac9a3231d5a564d1918eac37268c80a56ef9b4a4ccab79cac71d4241c44f19042a5f3201c74e91e91f9e39dc7d38f9f035e2a648c981c907ea3c6497c919b1d063d6cb3f50f98a72460c80392038062480a838cfed20e2348401892f2ab23433c9465647a13600346208fed20e2348401892dea19f196463c8ce5219d48c663c80131c4a49ba8c6c1af2cee2b8c8574f2f9972053c79756f59d5a468aab9c56b2ae54de665c8a6f257f15ac9b650df9ca232e4537856b26da416cab953ed9fee59baa55d6311f023fdc7a052ab8cb2387a905cf2b24154e068ce91a30e3e3f5a915ccb9229246bc21788f9245643249b855cf9fee59ba6b4cfc3213d51e62f7807d09f23a84b1587391e6a356c2208f8d2546373c38c5503a1c63e2c7d990bd23d23fdca084e8d98ee0bcc7a9545799ce48a2ad3ce972b4d37f674e906eaa2f3e7465d4c9fa35e327c9b6500b9dbe1f948108e6529cd44be75294e703c653fe01694daab4f201c85756cd8ad652f27c4d1a31f124672b47ce9b1a414246848968f23d242f486096e32d9a569c6868d571aaa344c6a98d171c16502c6fc87071f2653fc6ba8d7b1b6636d4785903d201e06647c78973286a44bc8f494ff20163a8465c8d431c161c1c85e900f1f1e25cc6d990c1281654347c98db5207a2ee44568c931af635dc6ba93e31aa6355cb7187ef096e)) (q (ReplayFast.packedGroup 6 0x470c9b68c7f01a659ec55a4e33a61605da805ccb9261e48ac3f784b71f4e3eac383950321ca418c61096fb20155bc675b9336a0a72bc42fe9148ac4737746208e011d3a17bc63c81af2c46414c8578fcf1dbe389c00996f0ad5731e4b4c93c52d56484a805cd411a7e58a46fc87ef096e3e9c7d587071a8647a485e8fb3201e3e3c9e996e31922424480590911faa1fbc25b8fa71f561c1c6a191e9217a3ecc8078f8f1a8234fcb148df927a631e47198fd51f4e5bdc7ea900f1f1e331c66591e918f23f940e78fd509f24f4c7c08ced19d647a485e90c123d632446a093131c423f548f490bd218231e464892132886114c6b45313a7fe4c649928fdf1ed24c4c3029361001a4bb4893934b2d42405c0af8173238d3f96b1981af20a6588c7f256f79f3e0bcc32c90cf27aa4a341f14e339f6a413cb198e211c66350469f96292dee37e2805d07520163f546488fa728de58cc7f585ef23d2332c66396631f9e394472e8fd509f242f48608c791f4e06bca098c69258e59d495d89e315c658ecb748199252259049b98cb31d762d14ac056e9a3d64f14819500b9f6a402c39c8ced19d647a485e90c123d631e462a8fa71c42394c38995871f3e17e4ac493c526324c947ef97011e5e45248d7901715e22bf4b4c94b10d2a369c56b8e051d8259dc142500bac665b9e27c85ef0e722b1cb348441253e3b447ea8ccd199247a463c8fa72502405c0af8f9f05e619649ea8bdf260e389ca395281829e264c7979133250220bab80ce5300f64bfc7f7970123853fae7cf82f30cb24f54ac8d59107c556067739338a58f2bc42fe93d522924b1c44556759ca23974b4c93c5033259d494854139996331cb318fcf153206bc7ea8ccd18f2485c767845328263cbc80b815f1dee56044f15413a51a20baac7d6992b1e4f12a37ce5d1c421c4ca3792fd00f538ce7cf82f30cb241327f2cedf1f9e50fc71296f1ade241aab50cc79029e3cbc41788a117f64ae493396a129e13da67108c7915962bc497e807b229159ee95c93be9c2b4aec70a96f2ac8b213c8b753c9839e4f22b4ccfc126254c867a59328a7db3884909522b9fee58c47a08f80a8df31e465c91af130223e47148e51245651baac3cc792b0d4c3e98796b1217a47a46318f5121fe4fb4b14514f857a453aafacce52451387e65b964ea61f1fbc25b8fa71f561c1c98796fb1c3e57d499088cb2d323a8479a8f2b002e5bcaa7fd4e71caa4ddc89094fea68330545839258ad3357d498787ef096e3e9c7d587072df6387c99088cb2dc63fdc8488c792d3206649a095f5261e1fbc25b8fa71f561c1cb7d8e1f2642232cb718ff723d24304b4c87fb27e63ecc6ba8d771b663c2cb228f81201e3e3c7da967b1ed259ec98787ef096e3e9c9f993211f561c1cb7d8e1f2bea4244b4c95031fe238940098fb31e163e046ba8d772c8a36cc4b888cb2dc643043838c9519323f9471280131f663b4c1a187fb0fde392c58891791bc638cca098edf17de408498f85bf0a5e2c4c4898efd1fd5504e0cc8cb52ce23b9c46594129fcb3d644038fe5193232d44658343177239441b1936f2dce4c4c805897115c658ec98b500b9dee1f9480594e70a5e078ca6d4fe59d2e3f9483a4f699f9e39dc54c8f6911965ba27b4d0751bd25b9c7b489e3211e5bca7b4d5a720863bdc7ac8ea51d822f2c588847f29ce378c489931ea6833e7c9f98fb31e163e048078fb5296a389c87b8f592b4e278c84796f2acf74c3c3f784b71f4e4fcc7d98f0b1f024c847d587072df6387cafa90911faa232cb718ff72cf65a62b74ce9d2086278c84796f2ab5332d47288a6f26d9504e8dd80171c023f4ca09567b996a1c1c5dc8199288643dc73b8f592cf656a483a4ff19bde3e447e453019b3a32ea922c5992d6b3e648c953218fde12dc7d38fab0e0e4c3cb7d8c571e9232e4b718ff721225a64456932121223f543f784b71f4e3eac383930f2df6315c7a495f51c3e5b8c7fb9699035e5ad475087391be23fb44f1904328855ad67ea91e918f2066445687ef096e3e9c9f98fb31e163e048078fb521ee3cbca218f59202e39dcb5a53219f3e3a346f7900f1e133e3c7e44d63972a490ab5ace97100e10148c655559eb23e02afad30f0fde12dc7d395f50fde12dc7d3930f2dc63fdc84896991f561c1c8078f8f287654dc7cf8f0b1f025554b7d8e1f17725ad47da8f091ac557d69f98fb29e131c3c76c8f2b002e5bca87cc5390e1e1a5487c81a31e05518636a8eb523355ad6383900f1f1e2ee40cc90f71eb2358c38795db001a423cb794d63a0ea4444a3e55558fde12dc7d38fab0e0e5bec62b88ad1e9237bc8078f8f28765b6c7e44d699c42484c7678cb90332395c87b8e2f26e63d645658ee72bb6442c00684ad1ad14c3e85e91e91fee5042ac7cc7924265aae229910aa28332e40a79140ad335a64b5890bd23d2318c7a893ed295758a487f56ef9d8e3944a7956a79e2a3d7297ed0c925fe4bf462a8e572d4d4f2616487391d364f22b4cc7ef096e3e9c9f996992dde47a485e87ef096e3e9c7d587072df6387c84894ab1bde403c7c78fc92d5642f47d990c123d64c649928707201e3c2c6d98d771aea232cb718c790fde12dc7ea89712b1e232cb7982331e3e2fac6ff558fa0ea32dc537964528fe5bcc43b80171e363c8479585d92b1e) (ReplayFast.packedGroup 6 0x354c75c81bd0f2e4ada987cff72ce5327e661856b193d546675095189ef73dec38c52b7a56e4e8ab30ce9d2cc22f547f689e320853fc691591092816382c3838d131a1a37e49f18d171fe247a485e8fb31a8636cc6da8f93207a403c4568f8f12e650d498794c89fe33fdc7a08f812c614c3eb6d943ca4571fbc25b8fa7245636d49878fb32d3e3eac383900f1f1e3fc4b7d8c8d2dca33747a493d321423ed4a3c93fd1c425b8c7fb909118f2333466396e72a0648ac6da930f1f664f4c3f784b71f4e3eac383900f21423ed464696fb1f1e5b9439c8ff119ba3d241648585240646eaa81cf9f0cb24c1c90a8bdf11a2339494656e79faa4242850d091245642846da930f1f661fbc25b8fa72d3e3eac383900f1f1e3fc4b7d8c8d19ba3d24b738cb72dca1614b718ff723d243046638ccb1b62540cb318fcf2b2216149e98ccd198e322c6448e2118c25a3499f81b31f3e5aac2d984ad2d5a485c03e8ecf237621dc00b92a31fa65a0aac8d3fd0bde232c8df8f9f0cb2433cac88fd527aa01f428091bb2216409c43b51bf9cee232c2f78585153243544f181c907ea2b8c8478f19249e46fcb1d8e151b0e4d3c5a28ebb233946fe69a91bead5b34d433e96ad237d5b9e987922b0fde12dc7d38db51f663eac38396fb191a33747a48ff1201e3e3cb7293d32dc641d4b73930f24561fbc25b8fa71b6a3eccb4f8fab0e0e5bec6468cdd1e925b8c83a8ff113ce403c7c796e51fee47a48488c79198e332cb11930f24561fbc25b8fa71b6a3eccb4f8fab0e0e5bec6468cdd1e925b8c7f8900f1f1e5b947fb93d31f0232248488c611f364cfc7cf8dc71cae388476084932386469c7ac80d721ee38cc4094dc79916371ab11d3fd0bde232c74e90291882380486a90af2c463b7c73b930d1f3d5b9e9e48fb499bb32e47f8922b1b6a4c3c7d98c8d0fde12dc7d3969f1f561c1cb7d900f1f1e5b94b718ff723d2424463c93d3199a322466490c12142540c66e84f900fa5b9c3f784b72122540c915930f21825b8c6da8fb31f4e5a7c7d58ff70e0e403c64696fb1f1e5b947f88cdd23d231e49e98ccd198e332c664906f1f6a4a0465c91e918f233346448cc91f4e38847b4933f2d425aac7cf901720164c92940d3fd2022588c3ea8b8d1f3e4c7c80b82bd25015b9e83a96e7197232247d3946f27fa3fac2f791e9198e332cb318fcf00fa13e465c8c791f4e06bca098a9918d23bdc9638ae3204e59d2b73cfb52dce4ff471095870e265c047cf91af1e5e402c57e901729622e3450f91c51d82449c8fc4cdd9faa4242837cff1245636d49878fb3191a1fbc25b8fa72d3e3eac38396fb201e3e3cb7296e31fee47a48488c79218247ac98c89e72c8e3a6c7cf906f05e600344368c411fda38046908ee72682531c9fe85ef158e42bc77b8e771dbe4c32a63c65918f23884a63926f19ba0fcc2729154ac5b3924b164ff1a61e1fbc25b8fa7245636d47d98fab0e0e32247f8568d9ca632dc72e8e211c523e6cb4691c31fde31fc55a88b524fa4ae49db96a9245d4c962738a8b143e0bb430a93611ef247126e3c07d0b0a0cac8dd8877188e08ccb1d92a31f3a4fd46e38da514064752b58cf411e0d4c86990925ca61f42f48f48ff72821505e2979416ab0f38843899586a45748ac98791e92d6242f2987d30f1a7e350491590ff2c523fdcb374f859dee3e148c7500b9da2057c9409016a4574c3c3f784b71f4e3eac383922b23d242f4b7d8c5720163d246a18fb3201e350469f96291bf24f4cb719325196e32d483a92cfa7923ed2992d0911faa4c3c3f784b71f4e3eac383922b23d242f4b7d8c5720163d246a18fb3201e3e3c6a08d3f2c5237e49e996e3218243948318c2118f2540c99290911faa4c3c3f784b71f4e48ac8f490bd1a863ecc6668cc718f2388496787ef096e3e9c848922b261e350469f8fab0e0e47a485e96fb2c5237e46a18fb3201e4f4c62b900b1e923184b71950328d63ed439c96f3002e08cc79596a51eb94b3e7cf8659259e222c4688ce524654c96b1985ef11964c944658cc7199647a4b318fcf153243544f1908f2de54c967cf8659264a389c71294731f9e3ed4b3c90752b224f5428096f32cea005c1468e0121a94c9632c8ced19d647a485e90c123d631e47d394b5259e4f14445931927aa4c94280825f1fbe5bccb4c901721ae3ce2b3cc1cf20523a74b3c546b896e3e9c383900f27a631847108fd5199a331c8f490bd2182324472b8f9b28d6397490b96cb1d9e50fc863958f095a5bcc43b8c47002e4a6478c8fd3230a26247eb8f9714a25232a35cf9b1cae12dc7d38707201e4f4c6308e2109f23e048f490bd2182324483a81cf28d63e6c72b8e211faa13e48f48d411fba035c8d38ec1209a1a94b79901710ee057c94b8f212cee29749a591c8a09b388463c8fa7209a395c7108ced19d6331c66491e9217a430463c8e2918b2114c9ff81990a9a2cec87b937329e2458c9469233195a338416d93b922ea032c91653ffa3d64f149ff8f871afa40ca7eece571da638847ea8ced19d6333466390bd218247ac63c8c9125fa38bc8b48bdf27fe3b7c09a80b326323f3c66e93251fba3a7c75a8fdf1d9e114c7928f8710da36ac4279336a8d75aacb798877046651ac78f931f2bb63fbc7ac88131c6643da863ce571c4231540d990c71fde)))) (q (q (ReplayFast.packedGroup 6 0x36d47858f932a0a110c9ec9075213a48ac70596e327b241d47fb91e9217a54140cc91092a1a598c7f88d552bbe3fc469a922b1c165b8c9ec90751fee47a485e8fb32a0a4424a869663214235541ed942d07b634d45dc940b1f263c2c6da8db31f1e25ccb73940f2d2a1bac8478dfaa85b50b4750907aabbf51fcaef942d2112273479580172d15427684e8cb717720664884940b1f2636146c08e512dce577ca07947f13460f6c8c786eb211e3d946fd91bb1ace0da4ac1944ea13b50b47509089139a3dac7958fed0bb22e644f194932be2439c7788ee7049e539c8e78e55231e597484e544fa3ae42ec778957181a64dbaaefcd851b02394465e95deadcf382c38393e329ba50f4b7756959aee35d4b4a53d9a4565b8c7fb91e92a0a0664b3190a11f1e25cc7f88d5521223a749ec90bd1f6654348848d851b0232d4b738cb51d3a3c2c7c0940b1f2636d470587071ab236146aa8d8107b655c46b3944f2ce23d647ad95db001a3104847911525b646ec7db911906d2037cb5d83ed272d55c61ed8cb51d3a3cc46fd82331e3e426cab195711eb55b9eb73947ea7b350b484489cd1e56005c620909b0ae646ea6b1c187129e358ab71d6e3217a47a49ec543d86c650f2a7ecce729f94e56914826721755b9eb1c96e7262e433c7c356518c465a1c8398db12ca14bae8398e651df25a1c2979240adab4d8c4ad91d2ab731a9459d8ef12b72558ab31d6631a863ecc85e91e91fee3d047c096309bdb097c55c9158a09734d48de553f9d3654fc43681bd21dd5ae674d96bf1e223c92b20cd351bf5598e8508f8f12e648ac9f194e31fe2598c8508f8f12e648ac88493e31c164244a8296411fee47a485e950d1f665ae47c7897327c6382c7bb904b20e95ae6a3f8f7720ea3a6cb5c93e7281e2fac6f656b9aa6e5b9cb188f8127c61fec1558e0b0e0e5ae47ac96d51c6252647a3896f26455906b188f411f01412e6aa96bf1e56310474d880f20be15cc8464cdd8192316aadcd5c722d656e477c4f77977244449918f4699bf295c9de544b9aa635546ab944aaaa32e541bc9242a053295ca99552f9d2a54baa25c6951b52512c7ae56b3833236146c08cb52d8a5acc4515663acc6350c7d990bd23d23fdc7a08f812c6154263db91ba9b771edc0e78d6b1a8646f443b8c4704663e3492a8f1f0e32380c6e28dbb24b550b68508fb5285a3c2ca848ff6abbf577c9b953d99fee59cab31d0a11f1e25cc915910927c64244b3191e9217a54347d98f0b2a0a538c9ec8fb4acc73fdcb39528fa51e0a129ecc1991b0a360465a96c52dce5ace63c8e212d66484a70bce491c2d3fc691590910fde12dc7f893d92cc640a47058707201e3e3c9fe93d918ee324ca049403115a502c7c98d0d217e4fdc8f490bd27a6438c6468c8b27c635646aa8cb92aa23ed466f93d31c161c1c8078c8b191a438c649940928063e3c9ec8c7727fa55447da8cb9115a502c7c98d0d217e4fdc8f490bd1d365b447bb800d22922bc4a07960521dd40a663b8c932812500c456940b1f26343485f93f723d2438c9f18d551f4e32e4797901720523444829940f02e633748258d0d217e4fdc8f48c7719265024a0188ad1e5e405c8718cb920a6503c0b9940b1f26344c1469641051a39dc7508c771e5e405c0b98d851a1a19f48c786eb0bb2229497591271f32493478c91952cba0f4c6a58bd51fae4e547cb8683238d590639887692c0a465c37592ed224e551a825cfcf28523bcc83b82f31f3e268c5ea9605209637c266ecc932812438ca0193e3205234447058707201e06649e98c8d191636146c08fb519ba5904451504ba096465aaa3d34b18b540a668690bf27ee47a463b8c932812500c4568f2f202e502c8718e0b0e0e35646aa8fa72052551c74e8c7719265024a01854d28163e4c68690bf27ee47a46768ceb199a331c6aa8fa728523f3c73b96611f3e196417985ff279a32cc95b55479de641dc57882f3281e551c7cf50299d3a403c9e98f81282a3d644e2872d2232411421a9028acc712dc7d393f299bf344438991af19be1aec7795551997206646c28d812d8a228cb5993eca407257c81e55039caa44849bb802d205d40ae74e872d2056411421a9028aa8f3a74b608bd51e563fb462089e32a8e40a27f8cff11a863ecc85e91e92c62542c7c04ff1a1423e3c4b98ff12456344c6868df927c6382c68b90912a0a50d445694c918ee5b9ca8196731fee47a490190bd1f6654346ba8c772aa241da901d0751986511435d91aeaaa33a748848af105e6503caa8947eaa0748ac8508f8f12e6344c6868df91a2e50d4a6493e329c65414456909118ee48ac705870727c6403c7c78973261e4c8c7a356e7a7c65b9c9918f46adcf321464388a299bb330c7289450a01b1e4480650a1a456382c383900ea61f1a04aba5505a4564424a058f932a0a3ecc85e91e91fee59ca7f8d22b2212502c70587071a2634346fc93e31a2e42447f8930f23d242f4b718fb31a8636cc6da8f93207a403c4568f8f12e650d4a7194c9214247a485e8e0b0e0e3ecc8078f8f12e61fbc25b9109281654347c98db31b6a40f4a1488ad1aea350c9f18cdd26463d1a850d0751e8e55cc9914cdd99723a7463c90931d1a503ca329014adf715948e55047a08e465295bd2b71df23bf44f38923016a5aea95bcd6b1ab2) (q (ReplayFast.packedGroup 6 0x38e4b59d3a92bd732bc9095297a6fe3c2c731957b1dce0e449878fb4ad7335e46ba92491e323ab67568f96a82b083cabd56039f1637948485403a9663e4cab1937f1b6a36cc8878f750f3e56e2b31d0e51f16400c7ca966328755026a4180c9050a3c848ff4d11919646eaa05d36308d24d42b31d0e526fe3c2c6a38d451f2a3ed4b40900f18ba3d3c383966321fd4f6631791c39d4a45ba7f8d3dd26fe2ee47c590031a8650ec7c79295194a537c9f04ca5a7ba350c6525663a21e54dc7ba4d058366555a652c36327c14c3e16487391eb9489646596f29bc335ec6ba8d3513354e36848938d1bc21c3c7c5902d262e0e3c48091830a723c6cb79538da1ca4f748488f8b0e2e4c54816937f0556400c6da8db31af235d46a38d451a864e3438790911f1640b498b838f1202460c29c8f1b2de54e369288df91cda47bc44086cd0cc21704b148a7b1f2e3b3c5a28f7f1b0e51b448096811f1e403c8e7870729ce3eac75a94611f4e3a247138e77235a4684a718f950b1a4f9c72b8fef1f5d473e872937f1b6a36cc7778e630a76474c65d91cf19664ea41c88f951d3646b2b40cf8b200651229bfd4b31b6a36cc81e8f929bc33e2c8018d771aea351c6a29251114a463a942cfa31ace32ea89fccb5072259c29a2ce9f103e43ba62fcda723ad48467789003281a3a640a8832b242250829fbd2d71fe63f5c7cb4f49a2023d22a66d4cd29953ef68248fbf0e2d3dee74d8f7b26c5432e6438c8512de5a747188e212932432a7e0cd35263650467fb94109f0f430481690911afe3e1aa59d0c1296642447e0902ca2134f74a1a506398424f764b98f8f27ba439483150c1a18242f48f4910927ee3ef2aa1d5432121317662e8c5917fa317c9a252bd9f7e400e68d90032121586e7d392bd2c355b766318f5129554af695e91011e9232e48468fa70d0205acb6e92bd22023d2471096db18ea2fec9378fa7115a5b1c84894111fee3e7c4398de4adbb2ff4a188207282258c47d590751fee3e043838f9f201e3ed4b6e896f184644fc287874124f24a14944913d214e2ae42f58de12d024dfa89fd69d216a38c4a4c880b214e44fc31694d4adbb3a6c7ac8f5b05ee5b749698f2b2d9d4af67d392bd2c373eac3838def1f92403c7c7527fa66e198295eced322023d2465c908d1f4e1a040b592bd211a3e9c7d5927f22023d2471086812db601ec97f969d1f4e3eac383900f2c623e04b0d8fb4a4ff41d4a0852bda862081ca0896311f5641d47c08707201e3ed4b0d8e4d12de308c95e850f0e8249e493f9289227a429c6f18bbd29aa1b2c9c652bda16a5a74718917910164af491288cf02714896853913f00aa489498794d50992329436585ad049234149bf561b9eb23d6c17b961a9fb70e3c2fc96bf03d63f6a846cfa7211a598c8e18ff0acc73e9c7d587072cc542368468fa727b23e9c7d58707201e3e3ca24508d9f561c1ca628df2a8671f246f253d9a2023d249ec8def1f561c1ca1950bf99ae37929ecce5727b231d490d96daa7b305ac3409101196a50c4b6281f7040e504455292b91fee4a244508b031f3e535431690b4acc7403c7c7932b1be5461665a8ca319ae336c9c982672199486e65a965aa7df4fbc9e353d39e823eac83a51c39f4e3eac383900f1f1e5122a19cfc9201e3e3a7f8cfa72c623e047f891e91cae3b1c8808f492866470c8808f491f4e58c47c094331f561c1c9e9921b22023d2472b8cb51d8e43dc9b991851dce388463a96db0d023d645fd807b2bb649bc97f800d1d9e45a49728fc31dbe598a8c2d00f1f1e3f246f7521ba0ea3d028e1cbfd28625b140fb94111f562a9495c90750e0e49e49458b030d761a0410391c3216a486c7188e231dbe3b447e7835322f23d6c7ac8e932dba4b4c7e98e73230945e64b79178a7a72a9495c88a12db64a2ab31d09f1ce6461a7f8cff728213dce7b99315245735f47be50918fde12dc848922b1c164f8c3838ff12cc64f4c80793d9217e4f7c3db908d27c64f7ca058d1119265024a018bb90332438c6768ceb19123afc6c28d812c0542367da8ea1139a4232a05ce0b0e0e403c649940928164f4c7c08d551d3a37740068c411fda44548449653282a3d62afcd5f91f6942fe9ec8e0b0e0e403c649940928062cec49a940b1f26343485f93f723d242f49e990e3199a32346458cc927c63e9cb5c8d11252e4f8c7058707201e4f64b5c8d111a1a42fc9fb8fa72bd634d47058707201e324ca04940327a6438c6468c8b2d663ed4407959f1d0a512aaf5cf9f1a1a42fc9fb91e91996331c649940928060d0caf58fcf217a2cecaef941d0cfa54dc779893528163e4c6668cc9221a405c5b6904b2c0a427294bd6b30f6e3ed494b8d55101e1a54b5391baa52f3e7ca9b95df1de650748869605202e05cc3b4929710ee0a14ad791bca52f344c94b8f212a8d577e2808b5527f142760b9958d9e365632b5ccc932812500c49a8d0d217e4fdc8f493d321c633346468c8b199235546ab8fa72d663ed474d96b91f3e1edc0e78f252a6e003477992e7221a1c643b49016a7b33e9c9f9550580fa40c2b71ce971ee1428623a8e04acc7598c6a18fb3217a47a47fb8f411f0258c2796cef12ca23cb48c85663acc642847c7897324564424a058ff11c1635543f784b72dc63fdc8f490bd2a1a3ecc6ba8d771b66) (ReplayFast.packedGroup 6 0x114c27185bf1f8a1b540c19662a6033e2c980558da9662ff480787071f5648947c9937f2b1a36a45fe8f8b201e1c1c7d59225212240b498e89db112a3f14ae08da91a6a4dfc6bd8d751e4e50a436455c18d9a4c04702531da96636a469a8f8b201e1c1c7d5922521223e4c9bf8bb91b6a36cc6bd8d7529ce3474623908f1e4e1bac6f086c92a2a3b3c7788beb252a39547a68efd1df253f47e28de5095a462aac6cf752b1a2254a148fc4ab1b2ff463c8e291aee35d4812929517d656348e58d670dd617647b2901f263940966da8db329ce3954a2b81e31dfa5a1aa2bccb71cba4dfc5dc8db51b663d349b78efd02ae515c77c53018a2e4c5aac6cd771aea563468e52259f16400c6bd8d751a8e35149129301201e1c1c7ba8d351b521b2418c8f1b1a3a4ac2980d0911f161c5c98093151a8e35147c7968118ba3d3c6fc902505925702812cd471f1e5a0462e8d451e9e43fc6fc90911f161c5c9809315205a4dfc0cc90031e163ed465a902511961c3ca1d8e5726e6379498b8cd72cc65a9c8c55025a1223e2c38b9301262a351cb408c5d1a8a3d3cae08df8a6033e2c84893011bc95bbe383900f1f1e4dfc5dc8f8b20063e0c7858d431de2558c83a8de92ddd4c069129301212240b47c5900321fa35ec6ba8d471a8a4c5c29d90251a6a36a4364831912224ac47ce8bfd23ae32ec05f8901213940969128f8b212240b498b853b260243f46a38d451eea4c6c3838fc5201e3e3cb408c5d1e9e37e481291131202580c1c78cbb1ace3c5a812d4b31a8e3e3cb408c5d1a8a3d3c87f8e25045e37e48808e6b1f264dfc1a189351f16400c7858c931b6a36cc6a1868b2b3e40848128fb513420c1c98782c91bde3be47b58f2b1f923bf41d280170f223d8c6eb858b01c6061c898914f2ba640ea825d4b327ba43941078ce51f163e4c9bf83430a9a400c6da8db31a8e351473585bf0d1650ac271902113161f2463c8e2329ce2ff487f92512c522204b4094e31f2a3a94b104e69a49239a2912d4b326023e2c8488f93205a4dfc87e8db51b66379498b8ce5244a3b9c48085172096539a912d0911f1640b498b853b244a3e2c848902d262e379498091cf29664f748488f8b0e2e489498a8de519a240b498b93011f264dfc5dc90031b6a36cc6a38d451a86580c8e98cbb1de2359c6d48d11071e29fc9288df91ede0ebcb1483cd2d023aa47c79187201e0f6c38394e31f564f9c6828fc51bae4a5409a95b89a234c047c590031a8e351478b92511ede0ebc1e68ea922fd473e8e78bfd1a2234a46928d231e2a2ff46b38da91f46005c7008f2b261e3bdcb314f1599760e9478d91ba9a2334446ae8d671b5225c46039297074a022c90291d31e2a25c46da8d4311963e8c43b8f8d25264a7c38c880717964d7c1f6939a9e2b598c1648f15261d34465fe8cd1260232ec1d286cd1ed63c6c9248f271d5637844b8930f1a22598a8e7d4b327ba42447c58717262a3e4c9bf8b3b2006351c6a28d4324a237e444086cd0b8258a48e996811de23e3c80787071f56443c7e28b310a021a2c2df91cf229a558ca1e9294a097398c9d494151886412a84ecfe723153c5678a8fa2a52f25c45fe8f6b1e364c3c7d188cb2cc53c5e387897123063c5c7d156039f16400c6a38d452c0548969129296ac070e9454992b11fa6580a94bd4b31f1642446f28db51b663e4c81693172d4e539c7318ce526024dfc87e8f0b1a8e351494b94b319ca3e4c9bf8db51b6635dc6ba8fab221e3f14598942b1dce262c84e94e6a52f1c1c8078f8f2d0231747a78df921fe3f9c9d4853b12e24a5c77383911ed63cac7da83a5002e0b2494256a79aee35d428b909d93b6473437582a31eca3ea48e98d9d2109412e7e28f9eab8335dc6ba95c0a21b3a849a9541d9c4a004c80255dfa6fe36d46d98b012b8e536aa25d5371f3d40167328a5f2a914e364079352ac071c3c756c38f230548967c590031aee35d46a38d45231e1bac8478e6d0e1e5bca980d301244a3ab469a9603271a35ec6bc8d751b52462c7678f97200a266a8c5d4b321ca36d46d98f8b21223e4ca738e6317fa40b498b937f0332400c8c58ee7060e4ea4abd8ca9195e25c47af88cb242638e471093731f2a50ea8c5d4b31b5236d46d98f8b21223e4ca73902d262e462c6d48e631a6a3e2c848902d262e4dfc7858d7b1aea0e943668f6b1e4e1b24b5c957b221e0e44383900f1f6a27cc1648f5ca31714ec65d5301a44a3ab469a8f8b212240b498b8d791aea3ad428b8da9260234d453d908f1a394c068cd8e8926023d946b2530190fe4c0486b8d1c994b06cc6524d1da37a34746fd5065a1ea365c8b74cc1998216849b951f199824dca912d4b31d5a3e2c848902d2c064c5c9c68f93200636d46d98d791aea351c6a292511bf239b496e86cd0cc258a453d80ef2d023e5c7c78ecf201e1c1c88796b929ce3ad48cd8e892603145c6d4930123415ae669a937f1af635d4731898b2af636a43644eadac0633449c68f8b200635e46ba8d471a8a3ab48488f8b271a580c66896b90f4a22044818c47205a4c5c6bc8d771a862ff44b88c07244a598c79a930f05923a546cb8d9923e2462c8324ead9cda3dbc53d83cd1d59598e9bf8f8b200643f4b31959f221e444c3838c7908a6403c9098f8f1c4250eaacfc873033232d43e493731c76))) (q (q (ReplayFast.packedGroup 6 0x3c2c7af8d472d0231746a28f4f21fe31d49bf8f8b197e379466b8cd3242638f49484f5f9f6a403c9988706adab439491290912212351c6a296d521ca3b7c7af900f0e0e5024a598f8b1dbe42447c9904b1bc950267ca9330adab2ff487f962929925a047ca8cbf229d500e6da8db31602304ca6d514f9cb24dfc0cc8f8b26e60e446f25331a44a5a047a490911f16400c38b9165262a599cac6943aaccf31d47d5937f13460a3488796671f8956369bf88ad1f16400c6a196db28f94596b4092252d723d2299accb918ea4dfc4569148ad7332e463a937f115a3e2c8018d43212651f27afd4b31f1642447c98f0b1f6a412c6f25225a9663e2c8488f931e1636d46d98d471a8a489476f8f5f1f1e5a0462e8f4f21fe5ae4a7393351f6a3794825ce5926fe110c6da8db31cc60e448d2915d19f63bf477c8cf720cf32d463353359f16424499a9005a05a0c1c98b53359f1642447af8f8f1a8e5a0462e8d451e9e37e4164902d262e27cc7ae8f6b1e560e9400b9334ad733e2c84896b91bc937866a3968118ba35147a790ff1dbe4dfc1558f8b2006350c3f2943b1c42395c841947cad7342447af8f0b2d72378480290911ebe3e2c81693170a2e351c7c7968118ba35147a78df9059227cc7ae8f6b1e560e9400b9334a00b32d47da56b99f16424481693171a8e3d7c7c7968118ba35147a78df91e165ae43e490051f695ae666b8f8b212240b498b85171ebe3e3c9128d7b1aea5ae469a8da920ce1b2429d9516ad73335c7c59091205a4c5c6a38f5f1f1e5a0462e8d451e9e43fc912937f200643f4b5c8c7920955ae6a598f0b1ebe351c7c7968118ba35147a78df91f1642448028fb5180e14ec28b8eef244a3e4c9bf81990e2e3e0487e91131eea17141c7870721ee4c547ac96ef12f25ae48e95517aa2e2442833cd472d0231746a28f4f21fe31e49bf8f8b200643f4825d04b1a8e5a0462e8d451e9e43fc76f937f06863e2c801871718f23dbca1d83ab03064c5498e8fc4a0973dbc7cf87e528755ae695282849edf3884909500592e2145c16494371ed63cac1d280171ac937867c5902d262e145c6a38f8f2d0231746a28f4f1bf23c2c6f08d472d0231746a28f4f21fe4dfc0cc937318ce38e46578cdb242537867da82c91d4627cc9ab8f6b1e560e9400b8d472d0231746a28f4f1bf24cd64b88d659f46359c6b24c679c5206649b993931c7638d413393a918ce48a27afd4b3201e1c1c9128f8b21223e4c80187171b6a36cc6a38d451ebe4b7407793351b52378480293151ede2254b5c94e69edf42447c593351a6a35148018d471ebe4b740778da91bc23dbc1e69251188e48946f28cd11d56070c6fd5005a9664f748728d451f16400c6a38f5f25ba03bc99a8da91bc23b3c69a8d7b1aea1b246fc96292d0249443668c4723de403c3838fab244a3b7c8488f9326fe110c1a18db51b664014a5993dd1b523e2c80787071f563b7c8488f93205a400c6a18eef2602381465d8ef12ac64a54a1e904b1f8a026429d8d86a00b539caef96b91f8a39948028e391c464694a7191171bca0e444e68f94ad733b3c9128f8b21221c5c04c81a31efe5ae4887504ba7ba4dfc59d8db51b66350c2df94fd1df23d1c77e946326454cd6a5993dd1a8a351c7af8df92c523e2c801925111da403c3838fab1f4e489476f90911f264dfc59d87171b6a36cc6a18f75266a375c82594b327ba3e2c80787071eea35146a38f5f1bf258a480192510d9a22948f78fab244a3e4c9bf8bb91b6a36cc6bb8d751a86419c848902d1f16400c4ed93011c0a474c6d2853b1b0d419ea7391cb1de22fac94a8e551eee3d34a718efd051a3be4a7e8fc4a0974c5482586a520ce539c36a87e510463f14a718faf0b7e4f9c5259164a09752cc9ee8f8b201e1c1c8878fab1a8e35148018f5f24a223b499a8dd71eea37e4b1486cd10da3dbc91290911f2640b49bf8db51b66350c280904b0a023e9c76f937f167636d46d995df2b8e3be477e894f2b1a418c9ee850126fe2cec49a8d43030e253c99893e7229d5636ac69162a097539c980904b0306538c9f38f77252a500c74f96d4a0cf4f743528edf26fe2cec6da8db31a86577cae38ef91dfa253c8b5916327ce16fca718a991f8956362df8fc4a66b03248ff514f9e8e4c9c99181bf01c6453c7d7504ba12240b498083cd1f161c5c7e28eaf20963dfc6d28eb326693d7e8488f8b201e1c1c8168d7b1aea3d7c7ea94b321ca2ff463c90911f161c5cac693151c52403c3838fab1f4e489476f8f93205a4dfc2218343200636d46d9906729662ff463c90911f161c5cac693151c52403c3838fab244a3b7c7c9937f06862ee477794091de2558c94a8d0528ae38ec71c8ff103063f140099548a81342448168f8b260225c438b94091ace36947bf93170a76474c1d28f1b252e1c3c7d15409a12240b47c58fab26022ff491294091c0a375c1d286a51ed650dcb318de4a0cf539c812941d2bbe571c94a8fc51df23bf48338f8b212240b46be9316a0cf3dfc73184532af64c5c4c58391180e443c0d18a990e3e3f6c7d78f950fba50ec72d915a9ebf3dd44b88d351b523d7c364870f0fb624448878f9d20ce35f498b50679b522ff4848902d1f16400c38b8f7f20ce21cc29d918b260232ea98ec4531c4a16fc7359020acc731e49bf854d19ca) (ReplayFast.packedGroup 6 0x3e2c848902d262e351c8a78f952d0231746a28f4f21fe48947a48c752daa4dfc801951112024fb4a1d8ead1b5214ec65d4edb9eea4094229929527da50ec0d78e9d2866405429c93151f3250748218fc4ad73443c29d90f32d72375c98a80d91dae449c3758edaa867351cb408c5d1a8a3d3c6fc838f21fe31d49bf8f8b200624049f69183035e50ea7afccc329fd54466bd8d751d9e114c7fd514fa9663e4c6da8db3229e5b547c5909126fe54447af90671bc954469ee96d5244a3e2c848902d26fe06648018d471a8a2ff487f940924a258a465f86612d023e3ca8893dd1a8a351c87f96292d023e3c80787071f16400c5fe9251114a4894a048cbf21224dfc0cc88ad0e2e35dc6ba8d43286635146a390ff2c525a047c78bfd1d4a42449129409284e3784b2290b126fe066487b5433a21e50cc6a69373262a394494a881f23315446a718e571bc24dcc98b8ee7210a25e487b90b0a29f539c65a914f21215bbe1749362a097398c1c884532751336e7cb8fc4a0cf335c66d90669ebf48947c59091205a4dfc7af8ee720965a047c7900f0e0e5bbcacf93170e8e443ab77d0911f1637927afcf5f2dde3e2c84895111bc949167528d791aea39dc9229460addf52cc9ee8ef11dde48947c590911f264dfc5dc90030e2e0fb44ed93152dde32948319225194e31d4a8b93271e9132967b794e328763d247c78cbf252a39446529376aa233e2c848902d262e48949bf81992a2252cc7af8eef1f1642447c987172866276c98a96ef1f56443cb318c791d4a42449bf8f8b2006351c6a29213217e38948c58fc514f616647368f99035e410aa88d59f20965a047c7900f0e0e443ca888e3b1c7a06649098e411c724ea465493729c7b329c9b94ff1996a59c2a88cf8b212240b498b937f2af6598a825d37f1e92412c63a9510acc73dd429d8da91d5a32ea7afd2251f1642449bf87171ebe3d2465f8c752cc63fc471e8ee71d9e335c7bf8eb327b2369493f4e3da42638f471c8de519a64a427f8d6631d4a3d7c7f892251e9231d465f8d4718b235147a78df921224dfc0cc8f0b1f0243f46bc8d7520964e4c71c8e4b1ca23b149098ecf26624a5c7529091205a3c2c7c081af2b823e2c8018d791aea361aae0cfc51f564f4c3838f59100e570400392ad1f32464c74082e9223157067c59457262d4a5e8878f9f0e0e3f147ac8f971cee201c2cc8f992329462e6bc8d751c4e38948cd8fc4a17f4dfc7c587171d6a3acc7e28f7f1c4a08bc90956639ebe598c9128f4918ea42449bf8f8b1cae4fb485f904aacc73fc49128f4918ea42449bf8f8b200635e46ba943b1f1e403c3838fab221e598c63a8f8b26fe1c5c773918b1c8a38e49098ecf19ae4a5c7bf518ba7ba3b9c7c590031a8650ec7c78c7526fe2ee44568d791aea379466b92131c4e38946f98fc526463ad4a308c9f02b24a5497d8e9f22dd598e8258e451c72484c76793311f8a361e75a8f9702b24bec8b79065109e361a94bceb31b4a552693f916e9fe348947a48c7521224dfc7c59433209638e490988731bc93d7e84896811f1e403c3838f5f27ba5a047c78ff1201e1c1c65a95169fe33fc4a714f5f9ebe443a7f8d091205a4c047c593171d5a14ec8e951659d663694a434ead9f16400c6a38d45074a2a4c75692b09fcf36a47528f8b2006351c6a28e05290e0e943668a931d664ac492c8ead9fa606bc75655179cae3e2c848902d26fe06646bd8d7526e6379498b8ee719ae3dbc63d8c791eea14ec6d495170d9137869ee96811f1e32fc7c5937f17721c5c6a18ef107da276c94a9315287a4ddaa13cd451a8e43fcb1496811f1e392c72890b1252a3e2c6a28d4720062ff4928866123de42448169301284d59166a38d451f16400c928866123de515c6c38eb32c89515e4bc87472109509e1f6916f210a3acc4bc8d86adab52cc7c98db51b665b54a73942728ae4f7471c922521224dfc4568f8b0e2e350c72b8de11f1e403c3838fe729c60eac3f29315221e3d7ca048cbf1a993f9e7c58fab244a42449bf8d471a8a31747a78f4921fe31d490993311f8a1b5488788731bc93786912909126fe3e2c80190fd1a8e3514b408de1287631747a78f49030643fc63a92131fce3792a2bd4b321ca509c71c8db51b663e4cb6a94e71e163ed47ca900f0e0e351cb408c5d1a8a3d3c87f92251e9231d47c58fab21224dfc38b921328ae351cb408c5d1a8a3d3c87f90911f161c5c21c9165221e171498a54579f8a22548b293149ebf4dfc7c5959f1bc94cc67c5822f1bc9509ea13933126fe066465a9372a66343947858d471a8a3ed47ca900f2d021c1c62e8f4f266243fa825d37f03323d2465f9372a84f43949129427296636d46d98f8b21223e4cb6a94e70e2e412c98a85c5244a50cc8878707201e3e3cb408f5f1e91509e7ca96811ebe3d22825d4b321ca4f746da8db31f1642447c996d529ce48949bf82ab1a86412c7af94b321ca36d46d98f8b21223e4cb6a94e726fe351c6a28f8f1f2a403c3838fab1f4e379466b87c9221e1b543f288231f8a3ebca1393dd26fe0aac6a193fb29c6388c7f7542798ba3d3c87f8c75284d412e7a496811f1e3e5480787071f563e9ca049433221e1b543f288231f8a538c7d78e2527ce3fbaa04d1091a8e35145fe94c921fd3d7e6a3968118ba35147a790ff2122)) (q (ReplayFast.packedGroup 6 0x49d48288f8b20063d7c383900f1f1e4894b408f491a8e31746a28f4f21fe31d49bf8ecf27da50ec8a78e9b1bf241c437590910e2e35dc6ba9275262a5bf45789334a0a34c5482896fd1db24c6c99a844116e23c846eb91ff85da47fa9dec787266d50266bc8d751cee3ad40c1919a9ebf52cc9ee92251ebe50249de8c791a8e44246a28c5921a637e47a48f8b1f56453c8488f9326fe1c5c6da8db328523f1485f94e71c8252cc9ee8db51b663e2c8488f93217e539c7d5937f277a48947af940928523f147a48fa705561c5c6a190c5095a2a6438f931529c63ebc9f38e212c914316a5993dd229e351c8848d45244a3d7ca048c5921a637e42fc8db51b663e4c85f94e71f564dfc9de8c791e925a047c78fa70ff6350c8628f8b21224ef49128f5f2812114c6f250c5a426389c7188e391c42538c7a38ea1264643148a78f8b200641c2862c9e323263b044038bcb21623ebc48990c49c83443c32c9537296a538c7208e271c723a84563940325de3dfc75d96d72315500ea598f8b1f264dfc22187171dbe0a3498a94032daa3792862c96f218942fe9ee8f8b1f564dfc9de92251ebe5024a148fc518f2351c8848d4518b2434c6fc8f49229e42448018d791aea3a8c85f962927ba3a8c63c937f1af235d4a9b94b529c6389c56381832dae466ab14d10f0daa58a453486d50bf23a8c6bc8d751cee4914a308d2726aa29eab14d4e31c42484c7678f9720e229ea9aacfed26a95b5e53d85991fda3e648c98d272cd14ef69ee8f8b1a8e44246a292251ebe502462c90d31bf2453c39c8f492d023e3c848937f1772350c80293bd1f163dd46d49091229e40148168f6b074a32ec29d9316a77b3484b348e9b29c64a5488893bc9ebf52cc9ee8cb921223e2c38b8f5f262a5b5c7c78fab1f4e453c7c9937f08860d0c6a38d451a864014b148ef129ba40949fd85fd1596255462e8f4f252a4c8c6fc90ff2ac637cc6908ac718ea3fb44f19445283a3f148218e77221e42bcad3879f179642c4a5a8e1b1f5d51168488f8b0e2e3d7c98a9025229e5b5c7c78cb92c523bc4a6e92dd188217f494a909b152640147ba895b1b5232ea812cf8b2122453cb6b8f8f0e2e3d7c98a8cb92c523bc4a6e92dd1526401481690251f16424438b8f5f262a32e49bf88ad18ee2bc48a45025a04a3dd2b6ac98b234940966d48f8b197614ec98b542fa906375aa6ed37f1772391474d92950bfa4ddab14d4b326fe2ee48488f8b0e2e3d7c98a96d71f1e58a494a85fd197236cc7c98db529ba4ddc72292dd15264dd48a79005028e3bf477c942f2cb23dd2b14d14f1d364b7462095789ebf32e4a598f5f2c525b5c7c7914f1f1642447c9937f177236d46d99005204a3e2c848914f200a3d7c74d92dd18822a4c82f895b23a5409694a94ff1d464b741518a93204a35dc6ba85c52399409688790251eea599e6d48e04a04b0bcc9bf88ad18ee452296ecf8b2122453c80290031a8e35147958d2125b93d7ea5996292dae3e3c7c9937f177236d46d98beb13b63d7c94a5629a7ba5b5c7c7914f1f16400c6a38d451a8658a4b6b8f8f229e3e2c8018d471a8a40949ee96d71f1e35dc6ba8d431b52599c9ee8f8b2122453c80290031a8e35146a18fed1eca39b47028d2117d63a84b6a56678dd6463c8e5966717d65b52812d0250dd617647f68e6d203e1ce4b34944527ba350c9f05445a52a2facabc502598ea38a4b6b90251f1d58a65fe90ff24a258a44369445252a2facabc5025a9663dd47c98d771aea463c8e58b1b204a2fac94a56d5a52a4f86389856b27c155beab785d8adaf453c7c5909120061c5c6bb8d751a8e3514b408c5d1e9e37e487f90052dae5b54a1d8ac7221a3fb437596fd262a599c8c756d79a8e5a0462e8d451e9e43fc9bf8f8b2006350cb6b56fd9f16400c6a196fcadab3e2c8018d430d0251f2b5cd4291f89453e872914f1f2a5a049128f4919724394b5c914f1f2a5a047c58f0b1f6a403c3838fab244a3d24b6a90910e2e547487294b3212240b46da8db31f163e4cb5c94e71e16453c7da900f0e0e3eac9808d471f2a5a0462e8d451e9e43fc9128f4918ea37e4b6a90030e2e42fc76d958d26fe23b41788f191fa6462cb69909eab1b56347c58d7b1aee057c76b80fd262d56366eb814f16e23dd498a958d13b63f9ca1d551da21e547476d8c9f13de4c5276dd4b3205a36d46d98f8b1f26539c9808d472d0231746a28f4f21fe31d49bf88ad2006350c85f9149273e4a5474f956322de3c3c87756b99f164244b5c8de49bab396c5658dd4aa3b43946a3914f1f2a5a0462e8d451e9e43fc7858fb5201e1c1c7d596d51af635e46ba8ecf0cb210e47ba8fc52a3a3fea64fcd472d0231746a28f4f21fe31d49bf8bb9115a3e2c8018d751a864fb4909943b1c7237bc7e48c9f252a405674e9014ad7343946a3914f1f2a5a0462e8d451e9e43fc9128f4918ea37e47c58f0b1f6a403c3838fab2daa4244816937f115a1c5c6bd8d771aea4c5cb5c94b321ca3e2c848902d262e3bbc6a3914f1f2a5a0462e8d451e9e43fc71492251e9231d46fc8f0b1f6a403c3838fab2daa3e4c9bf834320061c5c6ba8edb21ca3e2c848902d262e351c8a78f952d0231746a28f4f21fe3c2c7da900f0e0e3eac9128f492daa35e46ba951101de3f4c7f994331d9e08bc66d5511a1ca) (ReplayFast.packedGroup 6 0x53aa9bfd0e51f2a53aa7c5cf8f1f163e3c6d4937f2966418c7c995071bce582ca89932729ee1edc794537f9a86384c25b8fa727e63ecc85e91e904ea1c1c8074f8babde57cc6a18f8f1c2612dc7d393f31f6642f48f482750e0e403aaf9d4b320c63e4ca838de72c16544caf94cdfa7ba533c66f8de69a8743949ee8d431f164dfc0cc8f5f1bce3bd480d94eb21da57bc7068da912223ca47ce868906d2547c65d8f951dce32d489590b329c543b69ee8f8b1ebe533c6f38d4321da439486093dd1f163d7cab78d4329d6533c6f38d8328fe5a046bd547f9f2a51fcaff94e9287a3e82876d4e327ce43b4afd94baaadf43947af94eb2ade3e54b408d7aa1db4f747af94cf1bce350c66f556fa7ba3d7c7c594cf1bce4dfc0cc8d432ade43049ee90ed1f163d7c80d8d431dea533c6f38d83196a57fc7d0943d0d4a53a4a038d751ef244eaab7d4e327ce52ec8958cbd2bf757eca7455ff9ebe57ecaff94e8a1673d7c9bf819921660c649b9901f1ca235d4a7450eda1ca43049ee8f8b1ebe533c6a194eb1bce360c8768f952ade3e849f3943d29c653a4a3f8cb521ca43049ee94b31f163d7c80d8de7299e350c6c1956f1f4250f4a7493e729c653ac8768f950fde12dc7c9937f21fa47a46da8db31aea21b46498f192bbe539ca048fcf2c3e4c5c7c34c93a1ca43049ee94b31f163d7c6a18de7299e360cab78fa127ce538ca7590ed1f2a406c3f784b71f1e3e4c9bf90fd23d2324c4368f191af23f3ca7e956921ca43047c58f5f1b0655bc7d094eb21da3e542df93dd18823f2c00691271a863d7c6f394cf27ce538ca758f8f1f16406c3f78ef526fe2cec0cc90fd23d242f46bb913b2ce2501c858894f22c63b7c57c931f00a2383aa3fd4b32182350c7af8ef51f163e4c80d8d6f1b0635b46bf8c931dce583ca3f83db1e0614e4a0f901f2ac637fab0fcc432c3d35d6a598f9326fe06646ff95631cb24dca6bcd4b31ebe3e4c6b6937f088636d46d98d791aea43ac73b8f972346539c76f8e471cb24692859cd431ebe3bd46ba8d35216555be7af956f21ca3d7ca7590ed2bfe3e52ab7d4e92bf743947af94eb26fe06646bb8d7517d6472c2ec901f2bf557fe9ee8e51197a3e2c7af8d431dea57fcab794b327ba3d7c7c98d431bce4dfc6da8db31eee44bca71556fa7ba3d7c6a194cf1bce4dfc5dc936f19324c8c7a355ffa036379c9bf819919263ddca7195ff07b655bc9b955ffa9664f746a18f5f1bce4dfc7c58f931eee538c80d87ef096e53ac7c78bb921fa47a46498d752bfe3f3cad88ef11e9a53f4ab455b19a863d7c77a8d771aea472c375908f1eca56c46fd556fac1e51fa876d6811af752cc86093dd1a863d7c77a94eb1f1e3e2c7c994cf2036379c6b78d8326fe324c6bd8d7721da3d7c6bb8d752ade52cc9ee8d431ebe3bd4a8f8f8b20361fbc25b8f931bce4dfc22190fd23d2324c6da8db31aea3ddca7190891d422734a4995f72bfe57c4795947f1f9e3bc44ed90e729ce3b9c72a8e650aea4692ab7d4e917d655ba876cfa127ce50f4a7194e921123a844e684411fda4f2c790800d2162426c6ff8ecb12b615cc778956321da571ca038d632ad1547e9ee8f5f299e3e2c6a18ef51bce35dc6ba8d3521660c647b5908929c64f9ca5d951f17d6337ca745681a1824f746a18f5f29d63e3ca678f8b1bce360c17b846921625a0452e86891a863d7c77a908f1eca46f48dd8d670a9632eab40c00d0dd65a04a598f5f1f264dfc5dc8db51b6635dc6ba918f2a2a2c6c7788beb29ce53a4727938ead033e849f3943d29c653a4750909aaadf55bc8e55225a62e3e1a7afcf8b20063d7c383900f1f1e350c9bf92252d023d246a38c5d1a8a3d3c87f8f8320e241d49cf942f29fe50ec6618c751bf2453c4568f0b1f0235ec6ba91492dfe38e472492131eb23b3c61d81d91ff60c647b59668adff48947af8707201e3e3cb408f491f0641c483a8d431f16400c9cf8d4718ba35147a790ff18ea5bfc9bf54ff98ea394cb7f542fa44a3d7c383900f1f1e5a047a48f8320e241d46618d431f16400c9cf8d4718ba35147a790ff18ea4dfca1794b31f163e4c6d98d431ebe1c1c8078f8f244a5a047a490031f0641c483a939f1b6a4dfc5dc8cc329fe351c62e8d451e9e37e48a787392cd23fb44f184411e423c2c7c0964f1eb2201c56390ff266a43f48ff92dd0fca3bdaa17d43b1ca65622838cf8b20063d7c383900f1f1e41c4a1d92251ebe1c1c8078f8f2d023d246a38c5d1a8a3d3c87f937f115a3e2c8018d432db63f246f75071a0e2453c6a38f5f0e0e403c7c7968118ba35147a790ff1bf248947a490911f161c5c87e942f1ebe1c1c8078f8f2d0248947a48f8b21221c5c8028fdb2dfa3cec98a4fdb9a8e3d7c383900f1f1e5a0462e8d451e9e43fc91293351e9150be39c966908823fb4790800d23fe4b7499a96fd2af22fac98a52dda5ba053c1bf9112a5bb375c7cf82f326354016838914f1d3648947af8707201e3e3cb408f4921223e2c38b90fd200a4b746d48a931c0a2fac98a89ef16e250bc7cf5071a29e351c7af8707201e3e3cb408c5d1a8a3d3c6fc8f8b212240b483887391fb64c5a838cf8b2006453c74d8d471ebe1c1c8078f8f2d0231746a28f4f1bf241c437585f9244a3d2487f8c7521224dfc38b90fd1aee35d476793ed2876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51227d9ce811f664462a8fd36f01a642eaa5bcde7296e547cb19937f220e547cb19937f197a3944a5b8de71a365424a278f37197a39446b78d6d1f26541c0cc95ef222e005c7e98f031dce4dcaaf7d5ef0f6e46ec43b80171e423f4c89d95e720da501c76f8a9917de4fe4a5f4f379f1e53aaa27d6911f1e5122a84d51f2c664dfc65e8e51296e533c6f38d832a12359ca7593dd1f1e5514b488f931f42541caf38199177214e407d8fd31e363e748738ee71e6e513aa84d51f2c664dfc65e8e51296e54246fd80171fa635bc6b68f031dce32f472894eb1f1e3e4ca83819927215426b488f8f29d5441e84c8f8f220e4f7c7c995070332394465e9691299e35bc6b68a57264644ac7738f030a723c6ca8451079e8e379ab48d5e32a8a3e4cb0796912a0d4fe6a678d832a8a3e4c7d09507110a16fc3528b3b27f2458c52591069c274c8c7a35633a0363efca8f96331c2653b477d8dd89c27547cb1994b720363efc7098ce91e02369cb63819921823e747028ee71c19384e80d8fbf20825b1c0cc8efd1c263b9c7064e13a1820cac7ce91d2ab8b36a4ae24efba0365b1c0cc8e51197a590c85d8bb901a64dbc01681e31df558ce7ca94eaaa3f53a4a5b951ea9db41044af88d729d9412e672904aaa3f430478f951f237615cca779360a183346468a823323761edc8fb54ef837a02d46db551f9a32345443b908f2a464d840e791f4aa47346468a81bd016a523495054b7a96e4dfa875c501223d55fe6c18d7f2afd3eee7dd8e0eaa9b3a94aa690eaa16741047c58f0119d23bf4ac5832b23a5562e5498f651f521bacac590849f173ac46d39486a96f52dc7c583db28fe12dc7d390b32a463e7c13a951eac87360c6bf83912985547e383900f1f1e5482a7acd831afe53d2a91d01b2d8e0664a3f84b71f4e360c6bf8cb51efa3dfc3e493731c765054a908f8f201e1c1c13a952326353ece7629392a1673e2c1ed95e3296e42cc6a18eff1f6642f48f482750e0e403ca8f50b3a1663e4ca838f8f29d5570e19595c30b66359cb2191969f7b350ca778fbca87b350c7de53dda7ba50f2a0fd41f218158e6b1c90c0a7cf4f749f3520b9a86482aa1ad3dd2869418e83196329f433e8486050499a86412438b8e13204632cc7df8ffd20824dac6ed8f7d2936083c9b28ce91cce3bf49d48ee713161f246ec86a7174a257c9ce8bfd2bf631f46df895f174a3a8c8d68f6b074a474a6dfcdbf1f5a440c9ed8e9f252a374a9edd0231e0e3d0482e93daabf74e745fe90490e2e3efc9b58ddb19663ff410793651cce4ea44c58dd9208233a477e895f1efa2e9435387c91dce397ca4d8e2b1c26408c6df8fad0fc248e434795fb1d4646b44408f6b1e5652240038c411f0245dc7a055fb97fa408c7838f4120ba4f6c7228e9f245a4a546408dd2a97f350ca5f54e3a7ba538a872cd430fde3eb4a4e9314a967350c6ed53c5a78a52ca930d06324c135266a18d48a3eb350c8fa52a19a864a82991d3dd26453e568728f949b6f350c6db52079a86481a904cd4324114a9e6a192a6abff350c92d51f79a8647da7fad0631fe9441e6a19106a4a7350c92956819a864122993d063264d3e4e7c994b29af7350c7d9547f9a86384aab7cd430c2d42ce65a8fbf2c1e06649b98e3b1b064c5c7c394152a4657baa8fcf8f1bce346c9e355219bce346c9e3550d9bce346c9e354b598f252d2706ce51197a4dcaa5bcf8b07b6379c68d94b71c1a4dfca868de71a365b1c0cc9521252a3e3ca24550daa1a42f48f482750e0e403c7c793c6aa5b350c70984b71f4e54b498d55219a86384c25b8fa71bce346c6c18d7f1ca232f49b993c71efa3e3c7bf900f0f9254843834e0da96652dc7c583db1bce346c80d8f9326fe53a4af18e51197a583c9b981992a0e3e3c9e354b7a9663e2c1ed94b72bba3efaa5bd01b1f264dfcaf19563296e33cca7b81992b7552dea5995631f2652dc0cc95baa96f02d480054f7837a40f2ab1d4b32ac63e4a92fd4b31f26541c7c790989ebf379c68d93c69f1743947c58f9529d53e2e7c5901b2d8e06647df8d831afe3d7c65a925f2bba53dc7c5901b1f7e3d7c92f95dd196a343c8478f6525ca39bc78e9594a9ef00348778e451d3e4dcc6ec90ed9efa0e447bf525f9a8632d46518de71a36406cb6381991c2612dc7d38d831afe497c8768d43196a406cb6381991cae4dcc6bf8d831efa3dfc6698cd52d8a328c70984b71f4e403c94a87071cba09d494894f7263543b67c79098a4bf497c9958f8f201e4a543838e5d1ca2516413a937303ee3df498d8f7f19aa334ca7b9290a133379c68d93c6a9ef31bc63c829f20d331f4640922c9ebf350c7c5901b2d8e06647df8e13096e3e9c6c18d7f1b523d7c9ee8f8b1bce41a4a718e5720363efcaee904121de4d847458e9f1d263764a7b900f21621c1c13a91e92132185477e4f5f9ebe395c96194192b2643b480792950e0e32f413a93731efa3b9c7bf8e0507221f245498dd91f3e3f4c2e294b6a1db3e3ca754f5fa0c64c9c6f352c39bce346ca6781b3252a4b0a834cd431a6a346468a800d086a423c95087b7237942666a1901b1f7e577469a90412d8e110c70984b719d22e54780909920d23f3ca0c836b1cca42a48ad54f79f1e53aa7c5cde71a364dfc7c5950d217a47a413a8707201e3e3ca244f8b9f16) (q (ReplayFast.packedGroup 6 0x447c7c790e320364dfcaf99632aba35744871901b26fe52dcaa194cb197e583c9b88e45296e5744871901b26fe550ca658cbf2c1e5164a74912b1dce42e4a6995e2aa4f4fa48078d7b2a4d583e88f8f8f2c1e07dc9bf512ba23e3e3c8718f932a0e58cc6c1912b297e4c5cb0f8f86ac1f5a44871901b296e550ca6590b92bc63e4cb0796331dea533c6f38d191b06343ca89950721461534a1494bf22563b9c98b8f8719a6335c9f69327153254ac6638ccd27d217fcaa683f92c0a52ea895d0e3203652dc77a95d12d224dfcaa194cb197e42e4af18de71c1a4dcc89594e91c964c9cab190b1153237fc396906d18815a467c996910332541c7c79520aba33e4c0cc95071f1e447ab48cd8321c6406c9bf96911cb252dcaa194cb197e4dcab48c3912449438ea5b8ef521c65a44af38f95196a52dcae894192a4a3bd4af38f8f252a47847ca91071e66445c6ff8c4128fe12dc7d390b9201e1c1c13a96711f3d5a46a958f8f223d3ccea678d191e66343cb485671ad8e06647df967121621cb48368edf0fca57bc6ec5107abba3efaae8cfbf2b26574488391e12d8e58cca3f84b71b0635fcb1c900f0e0e09d48f49643095a3f3cb0f8f7d1efd590eb1c900f23c25b1c0cc8fbf196a59c485896431d263a6480e8efb1bb1590eb1c91072c864a5465a91e12d8e0664b3890b105d25384b1c9107296e590c94a935d29820032ae8cf95223d5386b1c900f220e4784b638199296e3bd44d18cb52ce242c474b83fb20da31046ee901d2c873efc77d8dd908ea42ca836ce9720d958e67c79638a9eb17648cb91910b6615949045107a17251fc25b8fa71f3e09d4383900f1f1e447a8f0d0b928fe12dc7d391e11bce346c88391e904ea1c1c8078f8f289147867cf82750e0e403c7c7911ea20f438ca5b90bd1af6441c8f0900f29ea5064af395251f2a4074b219562a20f438c85e8d7b220e538487190bd1af63b9c7df94b72ba2438c85e8d7b1dce5b1c0cc8fbf296e3bd474e95e71f1e3e54b218dd90fca43bc6208e011f5245bc74790f7232a271485855d1a03a57447ca96431bb23a943f2952521665062a70d00f1f1e5482883cee71f7e52dca678d191e66343c88f8f952c8637648838ef51ade35b42e2917f2982269c375884110fe465c84286c10b664a9c88d8eb11d3245ba883d4192d22445aa7ad5931f7d47867c795e6ad232b2cb485525a99e34647998d0f0bfa5a42a69cd6f1ada534c877560fac6652dc68c8f331a1e31dcb48cff5299142e66f38d1b21723e3ca2450b9a1724dfca5b9543299632fcb1982f318ee3b4c77a96912c16544c7c995451c72541cb0794b5115a06649c9829f18d644da85cd0b9201e549480d96c7033252dc6f391e1223e3e54a7a910720365b1c8f0911f1f2a53d40cc94e124c1441ea658cbf26e6395c99350b99bce346c7c79448a23f379c68d9448a3c3379c68d91e1223e506480d96c703323b4cb1994b71dea51fc25b8d831a1e35fc65a94f52ce23834858929507f63a5c84d800d18824b9470090b92cba3f3c7be961f1efd47867ca9448aba3379c68d9448a23f406cb63810f03323efcb1994b71dea51fc25b95e70a023e54a7a8e0d252a073c74e909b10da3c647fa94cb197e447c8f095d0ac674dfca5b947f096e3e9c6f38d1b2c66441ca8494f51f3e09d4383900f1f1e5122a84ccb5296e441c80d96c7033259c4b198de71dea343cb1c8f8f21620fec706937327264a547228e571d8a426c0068c4125ca445485c9327138a5894b3c56399bce346ca245107ac663bd46f38d1b2bc6441c6f38d1b21c654ac7c79448a20f441c7c99543196a34646c18d0f1afe541cb059513033258e498b90a32b3e3e1a883cf8f289158ce77a9633220e406c7c9954329965424883901b2a86532c7c99633196a3bd4a678d832bce17f45658f8f252a445ca8381cf1bba3a740cc800d188210d47b291151c024b6ca0f9671216227147d987e513322fbcb3c8e81223246cc34492a3272d5426a5d95091dce4474a678de71ade35c46b68713264e268c8bf83af01f6269c7938f9d20fe3fec2b292a6a23b53a40e78beb283e41549b055099bce346ca848de71a3644740cc95071f1e512288eccb52ce244740e78de7216244ac74995db264e31044d1906ca23b3e3c88e5509a9d251247c7950703323832951cdcd2545507e6c18d7f1dce507cab19636a20f58cc8718fbf220e1c1c13a91e9217a35eca84941926d63b9cb218dd91b5253b4aea8e050fca0e9488b959d25854dae87191070e0e09d48f490bd1af658cca8494191f7e5b1c0cc8cb526d6438c883870704ea47a485e8d7b2c665424a0c8fbf1bce3b7caf78dd90fca4fe472b9326a7f35b1c0cc8cb526e54dae9b58ef5196a59c4af38f8f21620feca678e991fea532c2fe8acb203a445cae493f8a6d7376472c9372a7f34d84620906da22a38047d955e79bce346ca244fb3938a3eca88bd3271bcd57be7df90412d8e110c6c18d7f1cb242a479bd1a51efa513e7318f7eaa13438c383827523d242f46bd96c703323efc65a9509289e17146ec8e5926e5513e871870704ea47a485e8d7b2a125b1c0cc8fbf196a564caea8dd91cb24dcaa84cfbf2c863764adf85c52ba9441e6f38d1b201e3e3ca244fb39f664652b19cde71a3651fc25b8fa7263609d4383900f1f1e) (ReplayFast.packedGroup 6 0x56f48e58fe90af24762a5dd2952a73533c6f38ff5264e1c4ca65556ba8fe12dc7d3901b201e1c1c13a8f9f1f7e3764abf8e5523d242f47c9950708864c7c013956b2a7237aaab5cf932a0e110ca3f84b71f4e406c7df900f208237643838efd04ea078c8f48f9f217a55fcab55539805a55926b7d2c31f1e360c6b792c31f1e36a47c99507088652dc77a947f096e3e9c75095392976406ca0c8fbf201e54948208707203a09d46ee81cf2bba56747cf8c41074a44547998e04a9774b0c7c794b72a7236a47c99507021e22b477a94cf1ae235b4aa195452bc6532ca5d85fd252a3774006843525c63d94a918e0529023b9c12794072a4e1e7cb0c8a9118f643ca6b7d1171f433e84a0c95449e673b9c1278dd90f3e42a46ef8eed1e6e3ccc8584f378f3e360c6bf8f36a587379c68d944898df093c1d590b2ab8752dc74d81cf21353ca669a8d191a2a35c46b68a911e520c643db8d48aa27379c64295211e8e4c8ca898f8e9e670bdc4e291a8a22f3ccc88b53e7a99e379c9f394e2a92b34d4a4a4c719caa4dbab05cbd52219543663b8f2f280d4dfe9bf947f096e54347c78de72c16406c807870704ea47a463890172b8631bca92941902e64b0c7df8d6f1ae21cc48e38aef1f3a564caa74c6faa1a3e3c94a94b728fe12dca868f8f1bce582c80d900f0e0e09d48f48c71202e4b0c7df95dd2af200347b2954e98e34b0c7fa95c3299654347c78de72c16406c807870704ea3efca5b947f096e3e9ca678c7106fe0fe47cf94191b5254e4ac99327265a1c4c80e4c71a5864dfc7fa95c32996379ca868f8f2c16406c7df8f932a0e24d46398c71296e533c6d48c6f15961c4ca0c92952b263a6cace9057039e176490496bb0aca3ba48e58ee3226131be9618de72a1a3e3cb05901b1b5252dc9bf8ff52b86532c7df90411f26541c49a88ad18e631c463793271d4244dc661929520ae073c6ee95dd1dfa5aec4368f1f1dd257fc55191311dc6253cb7d9418abeb38acafa5539a96e3a84a9c52c39fea570ca65950d1f1e403c383827523d23e4ca8388ad18de51fc25b8fa726364b0c7979016a58754347c78de72c16403c383827528fe12dc7d3931b26fe3fd4ae194cb2586506489182f322523e7a891d50d1f1e3fd4ae194cb19723e4ca8388ad18e231bc89b52c3aa1a3e3c6f3960b2036403c383827528fe12dc7d3931b26fe3fd4ae194cb1f7e3e4ca83854d18e631bca67952507f24b0c89192951e0257740e787691b4e5aea79bce4f1e6d570ea5b950d1f1e379cb05901b201e1c1c13a8fbf20823e4ca83947f096e3e9cae191471f3e203c8718dd92c4e3bf46f58e612a5a54347c78de72c16406c7df90412c4e3bf46f5947f096e3e9c807870704ea451c7cf90e31bb252dc0169561252954b6a968edf2a1a3e3c6f3900f0e0e09d48f490bd1f26541c22194b728fe12dc4d184ad0c0e4c9c7e7931f1cb643c48ad8ee71226534474a90b0aa5b5064ae3952cac4f51fc25b950d1f1e379cb05901b201e1c1c13a91e91f7e570c7d391471f3e438c6ec94b7101e3b7c9bf90bd1f26541c2219627296e4b0c34a94d0ac4f50644d184ad0c0e4c9c7e7931f1cb6589c73287dd203a078c8ad52c39bce52dc74d8ea125864c9a8a3d1472be652dca868f8f1bce582c80d8fbf2b4244ec3b48d6715de3e7465d824f2ba237628a3d5f32a1a3e3c6f3960b20363efc7c995071b0635fc8a3960f1de254347c78de72c16406c807870704ea57cc83c947f096e47a480b825f2b8642f47df90411f26541c49a854d18e631c463794b71d4657c499396332586506444a89dd2265583ea868f8f1bce582c80d900f0e0e09d4af9907928fe12dc8f4901704be570c7df90411f26541c2a68bb918de52dcae88dd91d4653b4af893272c6640749618e531e9a506477e88951bd6584c7e751479bb255fcb488f7d1efd41e6a868f8f1bce582c80d95f3296e4dfc7df8d351b5257446ec824f29da38141d28f1b0f6e46f2af9d50d1f1e379cb05900f0e0e54b413a55c3a96e4dfca868f8f1bce582c807870704ea47a485e8f932a0e043ca3f84b71f4e35bc6b895c3264e3a844e695f31a6a41e46fd8f9f10ee005c7908e011e56460477b910d1cee0f4c6a78d4b1dce3f3c98f91c703ba405c15e91472a5957cea5b8de726fe570c99389cd1d4254347c7900f1f26541c5dc90c11fb23c7c9ab8ddd05ee40748588cb71c9211fc9b78ef12be1451e598825f228d570eb1994b726fe54347c78de72c16406c7df9041201e3e4ca838bb9203a4b0c72994192b26570c77e8ce91e9a3c040f18da71bb23a8c1278eb1290d58cea5b8de72a1a3e3cb05901b1f7e3e4caee9579001a449c7b2908f28fe12dc7d3900f0e0e09d4ab08f9f1d364dfca9691e92082541c221893518e631c43db913b237a405c6b3825f1c0a475c82b8ee7049e3ba477e8dd92262139467e8d011bbd4dfe6f38c8726463d1a83cd079296d5746a868f8f1f26541c6f3960b2afe360c6bf96911efa3dfab48ce63282942e6a5b8ea12a7144ce7e7931f2c260af46f59133169a3bf2871d4b71d46203c53494d0ac17321cb058e12a96f52dc77a90e32036447c7c7960b2172438c80d8f932d22447c7c79527296e360cab189db29d254947d050b9a1c6406c7c99691223e3e3ca9390b92bc657443f294b71dea))) (q (q (ReplayFast.packedGroup 6 0x430600695c3218236c477e8d1902e6370480e9075299a09d463b91e929763e7a6e0ce5503c63d3268ccf5f1dea43046d38ea70dd652dc7508e7b1a32465c8e58dc11b1e3bd4a5b8d711cf60e943668f9d1ed64d1c92a86270e7a1024b2b8df09b1f475c52e836912b647e44e28251082637c490093ab11014306375880d1ae243049034e379dda398481a8ce71cbe110c6f38d1b2cde35c476f8ddf22ba00b471b901d20ea533413a8c7725ba363aa75cd711ebe39d47b294b71cf63a9c6d38c5f108e4bc268acf1f154621b49278d712bfe43062d9919723960a349a64f5fa96e3d7c4e68ea11ae2430468a8f8f29d54306af890c116ae2b5c6db520fa4be483c6a787d522da3bdaa67d4b72af200347f68df114ba310496d886d1a324f2c9d5901f039e35ac7508e7b1b0639dcb3c8e911a9e0f4c75c9399241e57fa68acf931a323454a838bb9299e53bc77894b71ebe273465b8e1721620bdc8448fd9218153bea91929529de47daa67cf932a0e2ee47d094b71ebe27347508d71299e379c85c8cb7110a4f74b048e171b4e42c417b89c521123fb47b589e326ce42bab04cf5f296e533c6f38cb7110a4f7470b87b721620fec17b90892c1222042208d5b2bfe3e3481850b9a99e52dc7af8f932a0e42e484a89cd1d863afc81a8d191a2a4a54abc800d10da3fb4929910d1e523244773824f2a4e127cb48928d0501497e6c18dcd2b6e47f27afcf5f1f1e497c7d08fbb252a52dcab09095231255e40068fed224e44ecada94e920363efc74d8f932a0e043c9f381cf298654f4a568dd91dce1e7c6bf54c3a4be3d7c7c78fa11f764a54a5b9561212a4624abc800d1fda449c89d95b529d2406c7df901f1f26541c22190b12986406c7df9041215255fc79b54c39bb2093c9064d7fa06a360c6bf909729853ca680d8fbf208252dc74d8f932a0e110c9e593531e5242c2a74d513296e3eeca748e9b2a8a4f7c7c99507206a54dc08794b726fe587414f8ee7170e2ae46f6935121623b1490c5189a3123e847dd952327cd46267c78f5eaa474a54a9184352b853eeea678de7213306cc993525f9a3234547c9925f2b262d5c56b8fbf1b6e406c8fb90991f763e3a9efd3df1bcd497e7c9925f206a52dc6c191890dd6423c7b295951dce1a5412790991f1e42547c39035296e4624375908f1eca565434a8ee7049e42647c7909524be360c6bf8fbf2a8a3764b488f7d1efd3e1e80d95272d224c5c7c35189a1323e3c8c49553217a325c92f854d177240d4a5b937f1bce483494a8f6b1e3637b485895951f3a578c807870704ea3efc8208cb7241a3dac6f690b11c2e40d4a5b947f096e3e9c3668a931f3a4b6c7d490c1101e3e7c12f94e3201e1c1c13a91e91f7e35c465b920d1e363dac81a94b728fe12dc1958deb2a5e42c470b802d1bb23a8c8599351112a1a247e791bd18f6584aa71d5ff1dfa538c8208efd196e52dc8588e1703c637647518eb113ba446c8b854e383c637647518f8aabc7430480d880f2bc6538c75193511d8a544c9939537053e2e1c55c9218a9c7406caf18f931b06538c9129526a43310cc90c4deda96e548674a94aca41b0e9470291d31b4e0cac9044c97a96e3b9c34a824f29c642547c79098a17b56d47c79098ab6b51fc25b90172b69538e92f90351bce3c3468d825f29c642f40879035192e54dc90695211f2640d46f68fb909ca4fa46bd5521aa423bcc7c78d7b252a4b0cab586c105b2465a64bd3df1bcd42f685e91e904ea1c1c84c900f1f1d538ea719537192e3c2466f9294a9c7538c6f34c97a06a097c9bf94cf190a325c64a8c9b2b960a7a8c4d035296e51fc25b8fa71bce55845f59579001a3c7c80f8f65224e2a8c89d91890e0e09d48f48f9f202e097ca5f91890e0e09d48f490bd28fe12dc7d394b72ac23e7c81a8beb2af20034893913b202e097c7b2908f1d364dfc6f3832b20ae474c6b38ee7049e46f475e8fb91af633246458ccd278a4f7c80494c723da40b484894b9263247aa804c93520120a7aa5fd2091b4e56f47028fcf1dce52fc7c78f932a0e043c90693269f7340d46c18d7f20365b1c7df8dd92d223df47bf5189a97e403c7c754bf9bce346ca2455bd94a256f48c850359ae251fc25b8fa7263609d4383900f1f1e53aaa5dd0f3202d3ca6773824f1bb242a479b4d719ae236a47ea8f289adf4dfca148343166241ac641829f021e35bc2f591569adf0d0cb0f8b3120d6332c9a492c504294256a3f84b71f4e3e7c84a52c3a8fe12dc7e795b4ab4714bcad14fa19b063e826b8cef5296e35c46b692c31f1e36a46b794bb1d4240d477a94b725863e3c6d48d6f297652fc8c483d30d820fbc70780b70f4a3ee47b284bf20fe4cb456b95fea3133a848c48f932a523efc80d95e32a56549a81ad2951bba415c006886d2bfe4b8c2b28fd51ff552fea5b8ea1049e276c1d58e051f161b34ac595feaa57406c7c98fbb2a563e4ca83947f1ada403c383827523d242f498f94bf004e0d0c6c19035262e3e1aa5fd4bf0cfa0a349fb82a319da33ac8cb91910b661594a6d5225931648927ddd6052a5554a6a5b8ea1231254a4ac98c6f2ad60f4c36083ef1f764cb2637d593296e3a84637532d8d820fbc8cb54bb9ade4b0c7c78ef5297636a4a5b8e9b2b862fac82b886d18823c7c80f932d2bfe4b6455194f50aca) (ReplayFast.packedGroup 6 0x535c1b1921ea0fb06649e28c5918ae4c2c90f94b703323ff495e93c5287a12dc7d38fab0e0e403c7c790c9135a4444a1d4fe39b6240047c95283a122394465e90c9135a06649e28ffd0c462a946748dc1028e3d349418fe320fa3db425b8f931df241cc88293151e5a42440cc8623219226b46e08ffd19d23e4c8398aa5278a39447a68ef91f7e145c7b69105262a3ac47788ea5075645bc7b3927a9e5b52dc0cc8ffd257a3e9c0cb93211fee47a47cf85c51e5a29442b28fcf24624c6a83ecc5918ae43244d68199278a4c2c83e921ea4f7369c702528398b2315c0cc93c52616487c7288cbd261601ac864807b135a2a94941927b03324f1496581972ae644446508a6f2b524dbc1b18c952bd2548cae192330f92433c7d0967d195e4ec47358e671c3a3ec48da567da61601ac552928324f606649e281972cfa585c70e91b519c63ec64c68fb119f640baae1d2cb10e648ca7d0d2cb096643244db915522ae16942615523a78a00b40f1902ea127424c7a45571920217e44f995ab24233cf47ae4ceb99d6571c7fe943cad87331c66685fe99db3ef4a6dcceb19da536aa06c53b180e4b8292dcedf14be427c1a98fc4a62f32fc1c88e5926e55b8638796e0a76b369c0de8e04a3ab3ac443f8da71d4e24048b791710fca36744bc934323aa48041428d3b27694e0653d834d270151b6a5b8e891a6e3484928502da05a51b46ec93e9287952ce8488d7d1efe52cc77f9104a69742148b7858d1d125a8a709cc891c254eee29d95ff1b4e06f48e856e5a1ee3d6287dcc07071e4bd2aaccc892ab157c675095f0a7af232c9eb541799d6505ab65ccb51cae5b2a874c2c921d1436675f8eeb21b1414e6618c7720a5595663a9654a5df398c10792eeac5b32dcb1656219d425882b2fd0fb2cbd323664693e32dc945ee716917a990332049dd53b399024eca9d5cd3b275534ce699934a9dab34cc76a534999964d2270ecccb1c393efe8168fbf262d44167df8716a63f4c7c8825531a01e54c2ac4ccb72b114a4665a9290ab7b1764ade558b86da562a7c5c8d71f1545963179164a06f0fec81b4d439a86496a97ece2125f959fe74b967ead2f096cb4b561790e6585a849ccb921253d167698f44a3e3144c8f854ff8e2653fab44c3db2d113cbe63b8f2ea28331dc8a056539d2e594aa20ccbd2881508674c94209c2f32dc70b53ed98ea4fb2801d40d20053fa646b8fe8a8b332f4a2c5431a20250c2a9cc6a7210943b64af8ba50d4e47547b39084a82b1f24a0a56c7a122400cb6381991b0a360472c8f7d1efe0e449c84d51ab16474a8f3cd571aaa1c643db91e71aa2400cb638bb90332382c38392bd21da3bbca9c90f72c623e047a08f592d8641d47289459242255c2876d091257a376480196c7033236146c095391cb243b49b951e79c161c1c8078f051a2e343465a8cb91f6a53248f391e4aa73382c383900f1f6a58c288bc36d075616cc3759196a23f4a749538eb1272d5896b129192abef34e469d9118a4575a0491594b29deb5a0438b8f011f7d3f8e31193c51fc53d7eb18900f1f69343e80c90f4aa333baca8c502da05a424684894b7a96e343c7af8ef52bee447c88b95391f1e4a54a918fa11d36570c0e7886d188210d478f92d515465b3c7af8ef52bee447c7c79539252a570c006952329d55b3eaff832b0b664aa4b6782f70d12575c9b4850b232d5b3e7af8ef52bee447c7c79539252a570c00692e51fda52dc74d8d0f2d825b3aafbcf5f1dea57dc6f38f8f1f425494a918de71f1e3d7c77a95f71f42549494a95c3001a53aca5b920d049e3b9c6f38f8f1a3642547af8ef51ae257dc7d09525252a570c62092db222a21b49278f19086a073ca83810f269e57fc1958e11065652dc906824f1a363d7c77a8de71f1e57dc7d09525252a570c62092d925b6380480f8f1f039e3a846a890571aba3dec2a582f7299e483a708d2a91c2252dc75090351b0635cc6b68d4b0d1243ac9618e771f2e468c0df8e8319fd48367af8ef51bce3e3cafb8fa12a4a4a54ae1901f2419346e7af8ef51bce3e3cafb8fa12a4a4a54ae1800d1fda579ca5b4de79bce346ca2455e78d2a582aa83cf932a0e3e3caf355f79ebe57dc80d8ef52a2632449bf954316ae3464456882f278a4a2aaa1d0351ebe57dc80d954329963bd4a8695f720363d7c77a951319224dfc456882f278a4a2aa86d50d1a3205cc3b490b715ae449c9034d19a06a3d7cafb901b2a86532c77a950d02e61da485b91271a313846708807d188210d478f92db24be4aa2afbcfbf2b264104b638bb9115a52dcafb8de71a363d7c77a966f206a51fc25b8fa718de376486094b71f7e31bcac990411d423d7c77a8d8329d63c046748efd065616cc03e8d151cee0a348cb94250bb20a8c7cc92db218534567af94b71ae257dcb638fbf2b2631bc6ec94eb1e023bd468a95c3208233a477e832b224e55f47b291d31dce4d3477a807d0b662f4c9279125114a38dc8cb534da69a52dc6b88fbf2b263d9482094eb1e0233a477e832b23ae35748e98ee7224e3d7c77a957d00fa16cc68a95c325ce3fb46378dd92d8e043cafb947f23960a8c55192db1f96449471b8df10a96533481a8c77115a51fc25b8f2f202e38647f0852f0aea35baa66c719299a352c3838e0f228a09d26f8d4b71b0637c47c282f72b6d)) (q (ReplayFast.packedGroup 6 0x3efc7ac91ad21963a846f955d9860e3efab42ccb7194251429bcd4b70ad6585c25b8fa71f561c1c7c9862326f2537c9be83a51ed654c2959c6a720794df67c98ef12ca236a47d08e04aacb52dcb0b84b71f4e3eac383900f1f1e50d2982c36329bd346ea5b9617096e3e9c631931b1a6a3b4c7d587071ffa3e4c95e86231b52346c1d286cd1eca3dac78d920d2492492c793924f291254c4982956518c6346c1d28f1b0d9a492c7939617096e3e9c98d8da91a6a4df4b0b84b71f4e318c98d92b30cfa346c36692491da649ec755537d9522508c76a5565aaca3b5454886c90bce4df2959d4b721223ff47c995a518c63b4c68d8f65074a3c6c95e920d0d9a49249258f270c465224b0b84b71f4e3eac3838f6b2a624c1481e8ef90dd64c6c6d48d35220a221c3648ecf1daa2a2c8e68edf25665a1444a8f7f20e659447318ce3131657648d252b3a4f63aaaaecd3b111514c168489617096e3e9c98d8da91a6a3ff48828f931fc64c14a5b9617096e3e9c98d8da91a6a47a47fe8fab0e0e403c7c78f93257a3f446f48f4d259a0314ab290172a823b544a795d90d914c1698a95a50aca4e844438eb71d723aaaab2cd352845346ea5b90912c2e12dc7d38c63263636a469a8ed3196e47a47fe8fab0e0e403c7c791051f264af468d93151fa25594a5b8ffd257a585c25b8fa71f561c1c8078f8f289155969658de92aca3f8c98281471dc236f43cb93752a9e3f3c96695410d1603148a65305a96e3ff495e9617096e3e9c7d58707201e3e3c6f496311f263f4465b86231fc6051c9ba89ad259a4c1406292b31caa54c48398fe911014acea5b8ffd1fc6585c25b8fa7263636a476991e91f561c1c8078f8f1f264af431192b3212236a47fe91051f26188c9258f271fd2221c36490731daa1e7ca418ee71b1a513c8d252b38cc24acc76f8b550f3e1a2ca1d90731f9e3e8475a88d723854ace8f49617096e4acca4190172a825362ab2cf931fa2188c81e832b19763e848398e5526ee559498289acaacb3e4c311903d1df20cac65d8ee71f4241cc3cf9564a5673e4c3118ee71f4241cc7a8d1a51cc640ba631d4b71ffa4af46318f512b9e4aca68dcffd1f265694b0b84b71f4e4c6c6d491d70a763efa906d4b71a8234fc958520391ae480aa92cf93016a53da6f3cffd257a3f1aa75c67d20295b3e6508e0cacf317bcb3c522ba5aa48aaa52d4a521214b568488eff294940be8488ffd24f644147bf56179ffa4f14a1e4fb19f6a58c28dad32b1be5439e64290c8a24352dc9e94f059cea355c6a992f0a86b3d24a2494352993343468b94c91e093db67be8eff2d013e467c89448adbb21940e98d33239159bea5b8ff72cde5b72a81ccf3207a3e4a62fd4b71b522b5c2b293a11eca4bcc7028d9518bd43269e38def1f924b2e6a08d3f256551f69e394ab28f93286a5b909103323ff47c98ca119e640f495e93c5287a12dc7d38fab0e0e403c7c7932b2596441486489ad0c462a946e090731d62540c7788f6d262a369c7d09523222257a4890856b2cfa0eac7a38f5f22de3d247d489cd21cd448684894b703323ff495e92cb0c463e4c65090c9135a370483993c5287a12dc7d38fab0e0e403ca9191112bd2540c7d09105154a3db498a8ef119e640f47588cb7224246d4a5b81991ffa3e4c9e28623287a12dc7d38fab0e0e21fc7f695312c6146d68b783ab2cf938767c7932b1be5540ea9194b7212232dc6508147219226b49ba8f4d1ca639140cc8ffd1f2633cc81e86231b8241cc75893c5287a12dc7d38fab0e0e403c88292bd06c64c5416a8fa12cfa0eac8b7963110fe3fb4a984ca1a96e4244a9181991ffa4f14a1e84b71f4e3eac383900f257a3284a818f93200244144af8fa11c3a0d8c98a967d07560cac7df86a7210a21fc7b291d29c3b52dc0cc8ffd278a548c95e8ca1287a12dc7d38fab0e0e403c7c7932b1be642440cc8ffd220a2a949e290c9135a537c7b693152a063e847c9900112be0eac1958fbf0d4e421443f8f6523a559f67c7932b1be53e867fe85171f7d5556aaa9328a19f38ec67a936eab872734ae25503996e06649e28aa51f2643244d686232ca241cc72a950326de3264a91d4b703323ff49e2943d096e3e9c7d58707201e3e3c83e8aa51e5a4a2aaf4cea51d46325692e8fb526513286a5b819920fa3ff49e2943d096e3e9c95e90c9135a4c2c8888ca09e5b3ff495e8f2c9943487c9f78c5ca9af38a47109272a507145c87652cb833241f49e290c9135a2a949658c5d250656a49455283a12252dc965819920fa3ff495e93c5287a12dc7d38fab0e0e403c7c7910525064c5462e8fbf2656394465e8f93219226b4552928b1932295c9b78df31de2594475283ab0a2e3e2c81e8ba51aa14a0ea5b9283259652ac0cc8ffd278a50f425b8fa71f561c1c8078f8f1ca232f47c992bd1bd2535a965d4b703323ff49e2943d096e3e9c7d58707201e3e3c95e93c6ad0f0b547588ea50756419293dcffd1afa3efa83ed4b71ffa4f14a1e84b71f4e4af49f79100a957350469f94aa9e5b4f1c62e5283a1224a0c0cc8ffd0c463f8c7c99001220a3cb498a907d2b4a49ecb4383ab1f7e2e943538517210a21fc7b291d2a4f706649e28c5918ae394465e90c9135a4c2c9b78a6f243d529688294a51f7d3cb662c8c571ca232f40cc93c52616) (ReplayFast.packedGroup 6 0x3efa901d2031f2551d64c5902ea81b3ff495e940d28ea52547e35475a96e32dc7fe9617096e3e9c7d58707201e4af4ab28fb51f8d5256a5b9617096e3e9c7d58707201e3e047da8f4121d63e7c7fb53d7880a0fec2f78d3511964f5ca4a5565994255929ebd3d710ee3a04a3a55659ca24dcaa06d56528193d4616a95ccaaaf17bc95d540da96e32847fe9617096e3e9c7d58707201e4af47068fb51f8d547e7c5903caacb52dc7fe9617096e3e9c7d58707201e4af4ab294b71ffa585c25b8fa7257a547ca5b8ffd1dce3284a2d9617096e3e9c7d587071f264af431190f7205e3efc1c8838f23be41cc549940d12f23d647c08fc6aa3f4c6c7fb8f411f023f1aab2cfb51f8d4df6a5b945b1a1634247fe9617096e3e9ca08963123ea4c6c7c08f6527a64df48ef8fbea1d71f24817537da96e32dca2d8d091a163ff48fa8fed2c2e12dc7d392bd28223eac383900f1f1e2ff462c8f9320fa4f143118ee726fa26b497f90eb1ebe1ce49a795652cd241cc7cf943b1caa139471090832add4df6a5b8cb71942585c25b8fa728224c6ca2d8d091a1647d47b2937d1f561c1ca8f94b728b63ff4b0b84b71f4e3eac38396311f024af4a08931b1a12342c8fa8f6526fa385c7ac84051fda403c7c78e952cd23cd4a1d94350e26555aa8fcf5f1ca2547a875cca11ca24dcaa2dd4b72c2e12dc7d3945b21d652dc8488f511ffa44146a593150c463e4cb5e8ef929ee54c4ab99617096e3e9c7d58707201e533c7a88ffd2bb1533e7d88e57241e4c2c5538fa120e63984a6750eba7a63e04b184f51a96e3e4cb5e903d2c2e12dc7d38c6326363eac383900f1ea23ec474d90ea9ea342447fe91051a964c543118f932d7a3be481e94f72a6255ccb0b84b71f4e318c98d8e57241e4c2c553927b1efe399c8758e9f20e6533e60980b32349352e7c996bd207a1854b0b84b71f4e318c98d84e726c200347b2907ead7b52dc84894f72a6255ccb0b84b71f4e318c98d8ffd1f561c1c80791051fc636bcb5e8fb11cae352c69a920f26162a9ca6794b721223ff4b0b84b71f4e3eac383900f2a6255cca7b96bd1f62483c9858aa71cae3f8c8828f930c463a7c8398f51296e3a2c7439617096e3e9c631931b2a623eac383900f2d7a3ec46a58d351b5e35ac30285652742423c978840923793d4698a80b316023d42a67d4cf2a0e4c543028565202643bc006886d25d2346c9d68d8d15ba470aa67d617096e3e9c631931b299e55747c955079f26188c81790351f4241ca81ac0b31602398c8d2520f9cae32d49b94f559cfa3d526a5d4b728b6585c25b8fa718c64c6c7fe92bd1f561c1c8078f8f278a423464890c8ad7b318c7fe8fbf2c2e12dc7d3931b060e5af2a7bd4b72c2e12dc7d38c6326363eac383900f1f2653dca5b8ee72c2e12dc7d38fab0e0e403c6a58fb11d3643aaa7bd03d29ee483c81a8fb0a9ef4244a5b8ee72a62516cb0b84b71f4e318c98d8ffd1f561c1c80791051f264af49e286231b6236bc93d8fbf1efe40d47d887c9072253dc7cf907318be541c29d93a11d3e106c43f91d10f2e521cb5d91d522e21b341428823039e15cc6af8da324963c9c790912d211a43648e28d72a1d736a4a928d709a973b9c7c986231b5254946b88e9f20e635b61c8902e9ae7070c6c1ced5152140d67739617096e3e9c631931b2d7b3a6c6d79525299e5af49b1520fa1223ff48828f930c463adc7588f7f072241caa67d50700195af64ad84692d7a4742708cf930f421c6c81e53bd9b5a3acc9de534f9ffa2c1c7df5507aa4a36a47fe8f6523a214ec7df4d718656358482a91d09eab21b47aa90959a6e34ec92b54d9a35a3cf48e855319f2654c46fe94f71bfd470e1598eaa9a374b8c443553198c6585c25b8fa7001a3d9498d8ffd1f7e36a4a92853b23ad3776a5b94a710da3772a2dd4b72c2e12dc7d38c6326363ff47d58707201e516c7d895311ed60e9468d8f9f2aca477c7df544f9b5a3aec9995573a96e3ff495e9617096e3e9c7d58707201e3e3ca1d545ba96e39446319617096e3e9c68d8f9f196e328498d8ffd257a3eac383900f1f1e439c99591e51f2641f43118e0d21ee4dc4b42902f1f7e3b9c76280d32cbe0e448398da90a76477c1d286cd152648349258f2729125124a2d8f811e923d6469a8e9912f24b8453f8ed5152204fc7c590ed207954c6a989617096e3e9c631931b2ae60e9468d8f9f2aca477aa98cffd1f7d55cea5b8c632c2e12dc7d38d1b1f3e5594a908cb726363ff495e8fab0e0e403c7c78f931e3655cc9bc94d52a6246b47228ea31d4259449bb8191135a49e497f96311f023d64a1d90cb219154c67fe8fbea9ab52dc7fe9617096e3e9c7d58707201e3e3c95e856b219155ce4078d351f461a247ae5379a96e585c25b8fa71f561c1c8078f8f286955967fe81eb1f7d346ea5b9091196e585c25b8fa718c64c6c8f48ffd257a3eac383900f1f1e439c99591e5220a3e4c83e86231a36559486496310ad64de41de90a72ae65354b2f89ef06fe4c5480b95a52a9e0e947b595312d0a3ec4aec9091296e346c7fe91052aca4af4b0b84b71f4e3eac383900f1f1e43242b58cb721ce318c98d963126f20ef485394d513de4c548f4837f202e3e4cad2954f074a3dac83e932b23ca55ccb2f86232a625a147d889ad25fe064493c8f812a42)))) (q (q (ReplayFast.packedGroup 6 0x4e8c9d281c91d2234ec8bd8051232940e6b0b903923d23fdc85295652d6140e674b84b71f9e42b47e08e7700a207248ca531fac2e12dc7d38fab0e0e403c7c08fb527a63d646508ff0a92b3b4c7fe9617096e3e9c7d592bd24ba4c84994949520e94ba67fe8f93220a1e7c98a95a5004e15d42728edf1b4e4ba48de8ffd2c2e12dc95e90ef10da31047008fc11f9e4c7c8f48ff72cde318cb58932118f219645e5919526e6389c81c4fc19d7229449d652e99ffa585c25b8fa71f561c1c8078f8f257a3a748da5557ac2e12dc7d38fab0e0e3ff495e8e9d1d2655526f3ce63041e4ec2a2dce6308a64ec2743d07d278a04b494550919ffa4af46ff800d10da3fb46909488ac3752dcb0d53efa96e4fba865d4b721955046a5b94109ee73dcc84853d3a96e4f4a846d4b721194d06a5b9340a1f352dc87c5647a96e591ab4fd4b72d3d413ea5b904eacdb52dcb36550ba96e542aa53d4b7294d525ea5b9496a56352dc9584f75a96e3dd298ad3152121506ea0d90909f5752dc7d55259a96e4962979d4b725e54b7ea5b92dea3df52dc8f74f7f9efe4242736d4b71cd9443ea5b910ea4a352dc92853cda96e333466393cd1ee93fdea5b8ff6a14b52dc852532f9f0258c2ae7d20f2ae54df66d793aca37b4244a5b91bd26fa3ff488295cf262a4cbc7438ecd28b6342c6849617096e4af49e28de72aae424474392e926fa3ff488295cf262a4cbc0e79361001a3d947e0920f1922548aaabd08d1bfe494c43652e9a96e3ff495e9617096e3e9c7d58707201e3e3c9958df321224df47fe91052b9e4c5499781cf26c23104700800d25da4ba4971901f10da379ca2d8f932022555c2d98173207a3b542b28daf1ff656f49d68d931d55379ea5b9617096e3e9c98d94109f8342447fe8ee726fa4414ae79315265e3e4c8e993b5065640f28ded4b72c2e12dc7d391bd263650428ded0911ffa4414ae7931526fa516c4b8932f1a16342469a91bd10ee08cc78f9361039e4a82ae7d4b72c2e12dc7d395cf1f82516c68e8de728b6342c68492a110ed478e4b8931b1f3e1c3c86c4de7a96e573c9be9617096e3e9c7c98de71fee478c98d4de79ffa4af47a08f811f8d573ea5b8ffd2c2e12dc7d38fab0e0e403c7c792bd2892573c7438cb528b62ff462c907d278a3d2463a8de71f02424c848945b17fa31d47438ffd220a486c71c92b8a127424ca3494b726fa3a1ca2d9617096e3e9c7d587071f26188c72c8e4b20e63d6c7ac88071c2151a6938952328d24dc41fc95b2a57349ec95c8f7eab9f52dc7438cb526fa3b34a2d8bfd2c2e12dc7d38ffd257a4f14ae794b71ffa4af4b0b84b71f4e3eac383900f1f1e4cac6f994b719223a1ca2d8bfd18b23ff4b0b84b71f4e3eac383900f1f1e4af483e93c5289248847a48acb25f9573e846931b1fee573cb368f411e92395c7c08c752cb6424c6fa4e11a8b610149be8e931ffa38449b18c41222a46a44bc8fbe9d0f52dc9be8ffd2c2e12dc7d38fab0e0e403c95e8e871d363ed47e3532fa65e3e4a743d4b721223a1c9be945b1ffa585c25b8fa71f561c1c8078f8f220a4af48e1931520be541c565963128924b3aa83d4b71ffa541c95e9617096e3e9c7d58707201e3e3c9958df2a59f4b3c7a4505fa12252dc82f800d1fda3ff488291c3262a541c743945b257a585c25b8fa71f561c1c8078f8f26563e4c31196691a424d3c8398df31922516c5fe8c5920fa4f1471080b31cb645a4945850eacd352dc7fe9617096e3e9c7d58707201e4af47da8fc6a0bf4df474381cf2135470ea5b8ffd257a470c9be8e87039e417c00692e91fda407ca2d84f92c2e12dc7d38ffd1f264c6cb3487391a424d5c76c8d1f2bae16cc81e8daf0aca18149d18eb71d723efc7558d951a36356c7bd51c39fee3d047c08fc6acd352dcb0b8ffd096e3e9c7d58707201e4af47da8fc6aa0f52dc9be8e8728b63ff4b0b84b71f4e3eac383900f257a413c7da8fc69d0f52dcb0b84b71f4e3eac3838f5f296e585c25b8fa71d0e3fdc98d937d28b63ff495e8fab0e0e403c7c78e9b0e72541c7f68f352cd250eca5b8ffd26fa3b34b0b84b71f4e3eac383900f1f1e4af49e294492c35541e9be9525001a55e49be538799f24e1a743cf411f0258c2a67d3ab24ad43ae8759564aa63232c7a451859ffa24047df4e3594be456aa4ad4b72c2e12dc7d38fab0e0e403c7da94952ac94ae6a2d8bfd18ea32d44508bfb2cb64ae49378e3523094df6a5b8ffd257a585c25b8fa726fa4f4c7c08fc6a8bb2b1ca2e53d79d2e4f5ab15cd352c5553de2fc8f5cac831c3cb2056bd968a4cdaaaad55524b95bc66d787872de1352e6d4832b19755036778832b23a54df69be8c91281a352cb5e8f9329ee4df464886231f26352c839945b17fa316483e93c51b824a2c0c854f7a00201f4a7b56bd9d2a5af4a5b8f932ca2585c25b8fa71f561c1c70b8f591f025212b5ed45b17fa316483e93c525160642a7bd40d29ee11048228ffd281a516c39c8c9117fa316483e93c51f7e5af49458190ad7b52dc3118f9320e65944a2d9617096e3e9c7d587071c2e370480094851f023d6424996bca9ef516c7fe8d21060e3efab5ecb732351352e9be940d28b64d3c7518d2108823e3439c84f91f26352c6ae8da72a0a40f26a5d20328b64d3c7518d211ed60e947fe91d10a76) (q (ReplayFast.packedGroup 6 0x37cc52b82071c460dac8b34eeb9dd649ec8bd950314de0ef498890a7032249e472a8ffd220a4c54b7c926724ca32dc72e91bd20fa3efc7bf8e2b1cc64de45fe8c7908a643349d88ee72422295cb6d94d727662e543298de3008a44f44618fcd011217fa908cda72c2e12dc7d38fab0e0e3d7c7c995a52c2e12dc7d389f324223e7cb3690391e854de67fe91051efe398c7df8da71f265694b0b84b71f4e3eac383900f1f1e4af48de8c631f6247a47cf83071c0a0e943668f6b1f823f3c62193791c46582c8da54059fc64004a0292eb1dc250047558ee12822585c25b8fa723d23e7c7e784ad28d150067fe92bd2c2e12dc7d3966f23d23f3ca0096f9237a51d46f3902ea8033e7c7c995a5230a12b491b8f650dd64642857d6f920fa4f1493850d1a66e4342803d2371f4a401aa34d1851f26569491b8f650dd6464291bc32b23a5503672a8cb7194240bc1c89372a5831da4a9752118bf248447025379a4d249ac81086292692476a959cda71ffa3e4cad28fbf060e14ec8e8565dadf232dc83e93c52cba29bc93854d58aca4df29a7d34f29aa4acc43f8fed2c424de27fccff91eaf585c25b8f93237a188c7238eb51d623f3c77c852f1ead3fe675194d50b8a45bc43f8fed26f2203c9a954d59f260db416a903ca5673ff49598fbeadf35be49018fa11ffa585c25b8fa71f561c1c8078f8f1e5a32dc6508e5d1f264af48de907d278a188ca6a8ca31ca23fe40a38a6f1fc651f490e8ef918f2339c9608bc126e13fe6a6a8e511ff2175c65b965d26de3ff4b0b84b71f4e3eac38392bd1f8e43ac7c08f411eb23fdc74c940d1f3d5be67fe9617096e3e9c7d58707201e3e3c79685d7196e4af48de907d278a5974537947d191e48747148c792df15556b0b84b71f4e3eac3838ffd257a3a9474c955499033e4c7c58e052b1640f2a06cffd220a3e4c7e893150b8a3e2c81e958b281953567fc8ffd2c2e12dc7d38fab0e0e403c7c78f2d0bae32dc72e9105257a46f483e93c529aa394c888947d1f8e43246479221243a487c9458e2918f238847c08fb519024aac7a08f591d2a34849178ff71fda391c7cf887f2df24bdcb2e81b3246d53567fe9617096e3e9c7d58707201e3e3c7968cb71cba3e4c95e91bd20fa4f1431194d518ee51a40a38a6f1fc651f490e8ef91c52339c0ab92c0a8d351a47fe9105215e500498a85d7196e4db4b2e8e451c2148de8b785c526295be665b8e5d237a4f140a381572df248da708c3ab1f2638441d5832b1aa138467c5903ca8d33ff495e9617096e3e9c7d58707201e3e3c9958df2a9ab3ff488290af28024c54b0b84b71f4e3eac383900f0bae32dc95e94d514de4db4b2e8e452cfa547e1d58f9328d2547aa6acffd2c2e12dc7d38fab0e0e403c7c792bd278e3f1c86494711e923ed446595c52be15006b0b84b71f4e3eac383900f1f1e3cb42eb8cb71f2646f483e93c51fa24c149bb9375191e38ec0a39400a15f3fe42eb8ffd2c2e12dc7d38fab0e0e403c7c791051f264af48578ff929aa3ff436385d7196e3b9402e8a6f2cba3efc7c98e111b42369c81e50afa62a3f449828fc7219251c47c08fb51a12342c7ac8ea11a423fb4a3b91f4acbb3e4c31190732ca231c2a6acffd2c2e12dc7d38fab0e0e403c7c78f2d220a4af48de907d278a31dca6a856b0bfa2ff47e3922128e24c547c08fb51eb23a846908ac7100e3fb44f1965d215e4aec6fb8e27260d3fe62eb8ca11f26385cb1696511ff2369c81e90f71ffe38427fccca121ee3ff488285d72c5a4c547c98e172ca2387cb0b84b71f4e3eac383900f1f1e4af47ff95e91f7e3684a6a8fc728e23ed47fc92b29c233ff495e9617096e3e9c7d58707201e441498a94692cf93fe67fc8d209b433ff495e9617096e3e9c7d58707201e441498a8f8f2cfa4acc43f8fed1eca47446d08f5f211250d27ffc5d71c3e3ff47c98e172ca2585c25b8fa71f561c1c8078f8f257a44443899485278e43247da8f491d4634841648ffea5670eac7c9968725664212a4acffd2c2e12dc7d38fab0e0e403c7c78f93257a46d47d88fbf292a3ff495e9617096e3e9c7d58707201e3e3c8da83ab1f623e8435390851c2221faa4ad03d1b4e5a1c43f8f65292938467f6921aa8d30eac7d08ffd2b16474c5d28fbea77349049dc92d0a5733e64003521b9d4646b2849ce9f1ac15a8e9268f192d453aae8de86590c463e4c8bd8fe31df239846739475228640baadec4111c0945eea818da722f640ba748d075264145ee8de820f1cc651d467293b10bae37044548ffd1f7e540cb0b84b71f4e3eac383900f1f1e441495e932f2a4633ec8bd8edf0f3e13942ba8027196a4c548da8e911f61548ea928ffd2c2e12dc7d38fab0e0e403c7c792bd1c8a396472d8e4f1f6246d418390911f023d64310931fa6a240e67b583a5292b0c1c29d91d09bcf33946f352e99d36369c2088d211fda3dac00683a526c6256c8e8532fac2e12dc7d393d3265d33ee8d28cfb22b945ee8bd8ffd1f2644143cf93152b4a009c2ba84e51dbe369c974949520724c7cb18517b9ffa3e4c882879f262a5694013857509ca3b7c6d392bd2c2e12dc74893211fee47a47e78a511f8222947fe8f93220a1e7c98a95a51dbe4642748ce7b1f2656946d38ea11d2247a4a084e919d4e585c25b8fcf215a3ae45288fc11cee) (ReplayFast.packedGroup 6 0x407c7e85277a30a44d49978e451ffa3e4cad28da71fc6585c25b8fa71f561c1c80792bd276a3a6c74e86cd1f6a3f049948fcf24ba0dac7328cfa9fa355747c950afa26a4cbaaacd55d1f254b367fb8c632d6234847f6800d2af15be600690ee99373e7c7838ff71e8145368a68c9b22c546868b78dc3234144d689a96f91e5a41f49e29271259a55647c990af1fa25be48de93c524ee42bc1b18a6f19220314aac965d24063e847c98fd12a06518c3c88da71dbe452c923907d2df2499485791bd0d4a3f34b2e95031d6233ccaac92031f423b949338ca11ffa585c25b8ee923a640bc7df86cd15260a146728fe91fa63ea4790929b22de4214a02858d1b4631e4229912d11a215b41ef8ed7282245fcaa05247a48e3bb4842887f1eca381293bd2772482399c81751359f2642bc7e896f91e5a41f49e2930524e15566b2e92031f423e4c8578fd12df23cb48de907d278a188c77087e113a63be493b92711b4e3fa40a38791260a0d8caac86cd0cc2064476f90851dda44d477491d0acbb3e4c8578fd12df232dc72e8f2d237a41f49e2862320e6597472a819124f249f49388a6f06c6403462a8e2918f24bfc64e87e113a649dcaac87911092433264ed0af1f263f4431190731e5a597472a836325fe46f463c8e2918aa29bc96680c5032249f493c96f9196e397464e94630f222124866500da15e41f479696f9278a49c41b18ffd1f263f44b2e81910c4641cc95e9617096e3e9c7d58707201e3e3c99591e5237a597c1cd900d1ffa4af4b3791e92c2e12dc8578f931fa23cb4b2e92cd20fa5be49e2927125d63f3c7d38fab0e0e403c7c7932b23ca597c1cd83630322188c83991bd1cee3b043f089d324ee55648bd940c9d833e4c796965d2df246f49e28ec11ffa4af4b3791e92c2e12dc8578f931fa23cb4b2e92cd20fa5be49e2927125d63f3c73b8fa71f561c1c8078f8f26564794b2f839b06c603140c8862320e645eca069462a01b46d410380b3201a55647f1927713a65782866d02f19ca398c22993b1219a49bc3dc8e31226a12242cb90e126f6403264ecf93237a4f1476052ffa59a03144d692ff237a388405991672ab232744e991609d833f8caf09276a81b50348068f9f1dbe3ec4760918517aa3a84ab69192a5d70d8c06286231f2641cc7e891bd0b7e4bac52f94631fc542be7fe9105262a5be47969617096e3e9c7d58707201e3e4c95e91bd20fa4f1493890af1de25944a8f907d1e5a5be49e2927114de3ff495e9617096e3e9c7d58707201e3e3c99591e5237a31dc0b5949520fa3cb4b7c93c524e205ac8de8c771f4229bc7fe9617096e3e9c7d58707201e4af486f93c12bd238447fe92bd20fa3cb4b7c93c524e2585c25b8fa71f561c1c8078a6f237a31dc0b593c11f1e4cac6f95495acbe4f04a4a8e512d09547ea8f913d269e3f84b3e911125560ef29a7d13d1f265944a8f8fa11de2585c25b8fa71f561c1c311934f1f2659447d08ef119e240f4ac5832b23a54d3e77c8eb1269e3ff495e9617096e3e9c7d58707201e3e3c67e943aa69f4d3c95991111d323a8cb4b52b3a2de21fc7b292b31ebd42be83e8f2d2df24f149388a6f1ffa441498a8cb72c2e12dc7d38fab0e0e403c95e90af24063e8477590eb21be15ac9ba83bd214e5b6caf48e111c3943ae83e8f2d2df24f149388ffd2a3e43ac7758fa12406397495e9617096e3e9c7d58707201e3e3c99594111be647a47cf91112d9617147af8ea31ff133f672e96cb222144f67fe8f932ca2547c7788a6f2df249a49358ca11e5a4af4b0b84b71f4e3eac383900f1f1e4cac8f29105237a41f49e2966f2cbe50148da91e90736444452b8207032244f467e900124ee49b4b7c926b2c2e568c7f0526da4da459475a8f7f1f9e310c7119416acdb004c7129416ad2f32dc72e9617096e3e9c7d587072d96388478396971eb13f8625b8fa71dbe171444a89dd1f3e3f847e790ad2cda388c5118e532222295caf24ff99ff232cc640551f9f42480c752951ea1d73bac83e8f2d2df24f149388cb7237a43ac82d9555077a4aac9a75555a0fa3cb4b7c93c524e23ff47d092032c2e12dc7d38fab0e0e403c95e8e1722225554a8f967ca69f585c25b8fa71f561c1c8078fb1269e55ca775cffd1f4241f479696f9278a49c465092bd2c2e12dc7d38fab0e0e403c7c7932b23ca59bcb2f94051dd63284a028ffd257a59bc8f48fa124065be47c991bd0c4617147ab85c5194250147d08f8a9eaf40f477c8ce71eae45bc43f8f65246d3bae7cf8eeb1f163b7c1d591b5222252bc8144eeb994250147fe92bd2cde47a4b7c926b1f2646f4311903d1df2339c7ab95a324d9416e5378cb718ee0bcc2b596cd20b64dd2ad1cffd257a59bc8f49617096e3e9c7d58707201e3e3c8de8edf075622548da8fcf1c46568a936cfa124063ff48b7887f1eca474c5d28fbea80b41f47968ffd257a585c25b8fa71f561c1c8078f8f26564794b2f8ea51d4646d4b628fb09e5b585c25b8fa71f561c1c8078f8f1e5942be8de90af19ca40ba857d65d077a4b343118ffd1f2641cc8829315237a42bca0289ad25fe39547fe8f93220a4c54ad296f924da4af4b0b84b71f4e3eac383900f1f1e4cac8f2907d19d2540c8bd8da7281a3bac9c493112df248c48de5311acde597c7d88f9f230a38141d28f6b2c16))) (q (q (ReplayFast.packedGroup 6 0x5494b5892311d364b328c2cffd18c6188c7c9907322f62ff4aaf925d230a38847b88bfb237a31e481e8f2d2c2e12dc7d38fab0e0e403c95e907d278a43441b584e52b4a3e7c2fc870f242a3ed49948f0d1e925b6c94550d19f26188c8398c632abe497472d88fb17fa38848de8c791e5a41f49e2921521064a2a8c2d1e917fa585c25b8fa71ffa44148de8ecf0cb2004c2298f9f1f9e3dfc8c284ad1b4a3aec86855a5ac2e12dc7d38f9f230a3ff47c995a523d23f3c2568fbf174a0e3c8e98fa5230549767fe910524ba3dc4b0b84b71f4e3eac3838d6d1ebd497698a8f7118c63ff47c9862320e645ec81e91352c2e12dc7d38fab0e0e403c95e925d26523e047da93d324623a44a928d211fda3dac00683a526c637448e9525da4ba549493b525da4ba188c7c9907318c646f48bd8ef90fc2339c7308c13247a40f48578e9d17fa3ff48828dff001a3d948a18f7f1b4a415a8a1d1bd1ffa114c7df9143174a3b9c8e94f71aabe065c3118f931ee241ca6b6cffd1f26188c839917b207a44d47488d6d174a3efa6b6d2311f2656946318d211ed60e948e94e91ac2e12dc7d38fab1ffa4af47508e9b1d2148c67fe95d8aabf46f43118ffd1f2641cc8bd8ef9207a44d4b0b84b71f4e3eac383900f220a4af4aaf93152b4a48c46b693211ada46f43118ffd1f2641cc8bd8ef918c62ff493491052abe4c54b0b84b71f4e38848178f07237a188c7fe8f9320e645ec77c8c6317fa49a4882955f262a569481e9617096e3e9c93791e91f9e3e7c8c284ad200e3efa937cd6d1ffa3e4c88291bd0c4641cc8bd8ef92abe4c54ad29135214a3a6caec92cc9e0f3c1c7a08ff723d23e7c7e7926f1d765b22937d1bd17fa31e47fe91051efe114c9375321a4ba4c8499490751f6a3ff47df83071fc540be7108c790cb249baa27c099289d5b266d28f932b4a4614b5e96c89adb188c7c99073237a45ec77c8ce718c62ff46b6945b205d49a6934926b2cd948c66318bfd237a188c7c9907322f63be467392311ada516c8175231ac2e12dc7d38fab0e0e3d7c7fe9105237a188c7c9907318c62ff49188e2520fa3cb49e292711922342c6848ac728ca51d46f38f7f082244349298880a46346f46318bfd18f2585c25b8fa7246249bc32c9465035e2b1c64d54659ffa3e4c88291bd0c4641cc8bd8ef92abe4c54ad28c6317fa339c81e91352c2e12dc7d3946524f6585c25b94651d863e4cad291351e8a3fdc8528e9d2d621044848527b9f7e3dfca2d8ee724f63e4cad29617096e3e9c74e9559259a31048f48f9f1c02583293dd3d3214a3c1c8038f9e9e8b3e9c8f48f9f1e8a3f3aaafcce72abd318e3118ffd1f2641cc8bd8ef91cc246f4673903d226a3cb495e9617096e3e9c7d58707201e3e3c99591e5220a41f4631932f24f63e4c81e95251ffa3efc1838fe2a4f73ec465a8e591ada49ec7df8f7f263e3e7c8c28f71154a065c985945b2762597c62181f724e646dc7189279174a44d499795251e5a585c25b8fa71f561c1c83e93c524e20e6c10391792c624a247c08ed11eb22ba47498b7326c6003442192f4a4e7188c7fe8f9322f63be4730910524f63dfc6b691bd19ce3dc40cb93b11d9e41f479692bd2c2e12dc7d38fab0e0e403c7c7932b23ca516cb2f930b0e82318c65a931f1f3e461481e8fbf174a39646519135265e54948f48e5f24e64e9cab98ffd220a49ec7bf8f9322f632d498f903d1f7e2e946319617096e3e9c7cf9185226a4cbca928f9322f640f46fe800d1eca474aab9d5730866469c76f8247215a167cacb91d29ee335b472c8cb526e54c7e6b68e59237a379c0cb93909fc73a6c6b08f11235940e66d39038a2f744d49978ffd1f7e54948bd8fe31dce369c7c9853b23a20e9480f955ca9b314eca6c517b9fc635b4b0b84b71f4e3eac383900f22f63a6c7d8517ba26a4cba7f1d1bd1fc633948174eaf94a23aba7f1cffd1fc645ec6d39617096e3e9c88292bd263e54947b8966f23d23e7c8c28fd11f9e3efc29d8c951ffa3f8c98f8f71266e3ff4b0b84b71f4e3eac383900f1f1e4af474d8e9d1f6246d4ae7964b20694cde580910522f6585c25b8fa7257a59bc7cf91e91fa23f3c99b8f7f1cc6369c5fe8fbf2a464614a92853b23a20e943668f6b203e52247c095252c2e12dc7d38fab0e0e403c9b191ad1eb63ec45ca8ff12c9645f264ad1d1262a3f043664fd19fa23ff488291bd1cca49ec7bf8c4327613dc67e891bd28b640baaabcf6527414cde75b95251b4e46145a293370d9a381298fd135265d3f467fe8fe3226a585c25b8fa71f56441495e819711523f4498a9035263e555c9e9907526423a5c7508f711fe23c1a98fcfe3032e45ec98f8cb51cb24dcaaabcffd2c2e12dc7d38fab0e0e403c95e95571d363a747f88c94a63f585c25b8fa7263e3e7c90790aea4ef44d4997520fa30a3e4caae800d1eca4ed2848cffd257a3d04b5893211f02424281ace5b206a40ba98fcffd1b4e44d47fb8c63214a549498f4fd1832e3ff46d38f932b4a3f447fb8c63241e4c7c0cb8cb51cb24dca98fd6b11f7e27cc183931ea41f3ff47fb8f41226a429495e8e9b1d3a3c1c90793209fa322a40cb8ffd1fc645ec89a9617096e3e9c7d592bd23d23e7c7e89277241e3fc4aab90752dc64c827e8cfe322f6585c25b8fa71f3e461485793b5074a) (ReplayFast.packedGroup 6 0x382c383900f2bba554483092bd27723d047fb9023096e3e9c98d95dd1f6200347b29080aaa35544abc93611eb658c492e8fb4abf34f4c72a8e171a0a32dc7ac96311fea4c9c9bb8e970bfa5324b638d352bf1554695e90411dfa57749dc8f411fee47a48018dd91ffa408c25b8e0b0e0e00346208f652a9e405c4a78187247655447ac523ba5b64454749923aa0c34ee481184b71f4e4af483093d31bb2382c383900f1b023a6c7498f5924ba3ed4b184d81a57a3ff46ec95c71e02369c9dc9023096e3e9c83093d32bba3604a4590411b623bf47a08ff723d2400c70587071a2e344c6aa8d5721de00344368c4125ce494c88a92db0f6e073c91d87191eb23ba43b48b9506f2559c921548b9d4e345c6898f05001a566ca454d81a57a4ee481184b71f4e41849e995dd20823ff46ec95c71e0236c477e8da71e823fdc8f490030886382c3838d8121de3a249d18e451d263f3c7ac8b951c694e8e7538d531aae3ae43cb93a3274a4ad496b8ff317b63e2271ace651c6936066ab92bd1ffa3764ae38f011b4e354c753800d25e23d9443695dd27723d047fb91e9204612dc6c28d8109424eb49da8eb91dce3f3cb0f8e86a0c34af47fe8dd92b8e3c0495e8dd91caa400c7fe8bb9208236c47a68efca2d739546619376a8c71e44a3189d322d54ee67c096309d0f3df47bf54f99cc253e2801d6312006408c25b8fa7257a3a1c9e98dd920824ee46d88efd1602506c6d38ef11c161c1c8078ffd088641842b291671de2400c81184b71f4e3a1c9e98d171a26404c929886d2af1459e7da8e59247e00344368f1f1eca4eb45518e051c8e46447738edf19f54186b1892bd1d0e3d047fb9003204612dc7d393d31bb24ee46d38ef11c161c1c8078ffd1b0a35546c0931b20c23d6492e8fb522ce3e7c9778f7d1efd48fe91f90eea0274ee495e8dd9208236c477e8b01283615948019023096e3e9c74393d31b4e3bc47fe84431c161c1c6aa8e9b2af2404ca9f800d10da3b7c69a8fed2da24eb49a8902b1c8e3b9c7218f58a4bb4af47fe819924ba3fc2830d3b91b4e36c47788e9320c2445496d923aa2cf3a6cb5f8f2b20c13a1e7c096309c87393c67d53b9a57a3c046ec8c1328363bc49cc9003204612dc7d393d31f0258c29ccd2bd1bb25b1c95e90411e0233a477e8e0b0e0e403c9cc8fb52c614e6630a832b1a2e354c6c28d131aaa355c74d8d612d7600344368c41086a3c7c6b3925325b640dc5518dbb0b665b44954932d27315b1e65a96c6a47735646c28d5505d23edc88c80df272d48fe74d8e93257a382c383900f1ffa0664b188f811f6a43dc7ac5557aaae474292ecd851b020e4492e51859dce3b7c8d251a1a1263a7c6208fa9234149767be8f7e9e5b4a547c793c71c1641d47a0561797fa585c81192131c4254c47ca82c9158e4c9c7a45531a78e54c4a384cef805a078c67751bda26a31e47b7942920ce3f3c91584b6a8a332e4a284ef9acd63fb4aae4c9999324dda839cea5030645ba64ccc9926dd467e46b895f2bfd3f5e78c924d2d463f5c2f3919e9cbf1e5c9be553b85d254ea6cccd9b1b324a7a7b8cd891ea941de63b82f320ed4a9e353836d2109444689a8bb9222141fe6d68877188e08cc7ce907f254e2b5c7b850f1a26a066465a9370aaef3e0489a81992aed40f67d593290e0e3e04abbd00f2aed3d2e89a8199196a39649b84d3f9d3205448b84d419a8234fc7364f239a6234b492a555f9dde3224703932306d637ca7d8c61526c1527e74d96bf08d24d8a9f8ceef1f26408c703857506d6443c9f89470aabb342468591f49dbb3e9c25b8edf07de277416c8fc51f26381cb409617205a3b744c5917b2aba338ca4f4edd9f4e12dc76f83ef13ba0b647e28f931c0e5a047be943d2082181c811910f0e0e403c7c78edd1f623e9c25b8edf07de277416c8fc51f26381cb408f7d287a181c76e9593221e1c1c807857919e233b45d2955f1e463d2a7d8d49f1dfa46d478095930e0e40b473596170886396c7118cfb2c7e3b9c1c88ee11b4e403c29d91d1074a1b347b593ad1d1646b47d84edda21e1c1c8078f8f1f26381cb40902d1cd638ac76e961708860d0c155902319ae08bc81e955d21e22ff472d8e23293e33e4873915d1cbe457c839922ca2f728ac4c5942aa0e74d2410a93b70f2a469a631d5c51e913d2eb0b902d201e3e3c6718bb9204650ac77383911f6251f47f1911120ea3d2cb184f239f4e12dcb0b8e2319c650f4117942b2c7e3b9c77091d31e46472aaafd0231f1e46d2aaecf931c0e5a047be943d2b26410477e902d1cd6585c221902319f6393c72d8e59236a14ec7c78f9521620c1ca97503da04628ac88793f123693e867b68fbe9c0f381c7128e232945480e73b8df2a39b2d5c83f8f2323993dc675b856527593abeb0b922b25de40b2999cdab04da4e8c99985651d5d42963a38f6d1f7d4cbe807913503323e047da8ff11eb1387e89a8bb91c3d4afe724825b257d5ae689a907527a65ae47ba5135a26a4cbc8528f651ee2480c7d08f9323a64ed4195903ca14b3dc47c9800d214a3a7caae50a5a26a4cba7b8d1351ee24294aaf88fb1152318c5fe8e290c463e4c839917b1df239848de8ce71cbe3cb492e8e5b1c4246143f08c13016648fc91d915b2772390c743879522cd46167fe9105230a4c52852cff7214a)) (q (ReplayFast.packedGroup 6 0x3d241648f5d08823dac8228cef1de253b4aee939920ea37146e48dc31c2e48147ac8d291d2a46a2677ce0d13e60c1c383900f1f1e4f1c7a482c91eba3dac1d28fed001a33bc74d90ee99df33bc751853b2c0e43a2677ce0d1b7640b44f983070e0e403c7c793c71e920b247ae8f6b074a2ff462b8c59243a50f47e38f811e824e6483a8ba519de385c8e88f591ace3a548744d2b9eba34ac78153999c1a3f1c7c08f4121b641d288bd13525de48aa6eacd551c4237528b5cdbb0bfa45aaa25d13528964c6a8e0d23f20814cce6c88d931b1a57349998097238148fe9f18efca33f36a48cf91d09aa700346a981cf247e481a8f3c53b1b52479c8e84f919c1a3e42b61cd592d85479e46b895f240d3ede4bc8fb6a23f3ac416a916e9e0b58c48078fb4a23331e422988d0ada338346ab93c329463bccb628f94a65b3ac48b84d0f9d4646b47b583a5163614ec8e953679f4e3f149b384b71c46528cb4053679b0a3e9c7e284b71cd65a046639020a5e3110c89a5257967644d26c2c343226935662a69134a143043c89a4dbb977244d2686c7fb2269355e0cc91349aab0aac89a55bf915a44d2a10cd371a72464a8cac3ab23294d7680f8dfea5b734d4b7054f78e7253da6a9c7a11ac1594e7f6800d11023ac491f82e9299d3c967068d41001a3c9279fce0d1d4629a479f93531a5e494444053c9a7924b2ab5fcfed2d7d344e80f90eea57f330c95f56659c4a31d4b324d179d3a43baa0dce0d1caa330c64c90c89f2738349069435273e45aa811ce6d1a6e4602736ce0d211e39b48dccd2d1a5e46e2b6ec7692db95726abb9630a57b3eac3839576a6fb0f7c9be4e0b9c16138a86dd135177241046ec8dc11df9382e36d88d09ea343948168f511de941867d58706a7c736c47804e0d9c1a4f8c7f690611c161c1c80790db1f6a58c27fecda91c0938367068ffd1dce4af483094ed27c63d947024e0d9ffa3b9c95e906129da4f8c7b290411b4e3c046748efd0656474a7fed2bd1ffa066470695c9204612dc7d393d31f0258c2aafd55f1f25381e7038f92a9b7536c7c94ced99da3e4ab02d6051f25539ea738f92a7d34fa47c955c9a0c24af4ae48e9f283643bc78f9023096e3e9c68b8d1323ee594c6a992db1fee4c6c9ae94212c61594e83092bd2b923a7c8778c41222a21b4b298d532b7e58c26a9d06127c63fb486d52db9e823e04b18541ba0c24af4ae48e9f1a2e344c877886d24a6506c96d906127c63fb486d92bd2b924b947b2908f1aa635546ab8d0d0f6e36ec8dd8d67214239ba96dd061257a572474f941b21de3c7c5518c411f524b6c88a901f10da35ac9f192e71ab2354c6c28d551aae495ca0d8d6b27c6354c6ab8d351b524bc292bc1cf0f6e594c38c832b2bfe3ac46d3925726ce0eac9968d0ea837418495e95c91d3e43bc9f1941b2da235ac9738fd52232073c782911f0656479a88fc86d1b4e57fa88cd061257a572474f90ef10da345c6899252a843382c3839576a6bb418495e95c91d3e35ac6ac8d531b0a3554396935d10da310421a9115284244647db95ff0d6e447c92b937d0f2e39e2a0dd63120c24af4ae48e9f21de21b462091152ca64f8c7f690db2b7f382c3839576aca7345c689965324a54f8e83092bd001a4f8c75295bf2b9243baadfd5bf1f0258c2adfd5bf2836382c38392bd1ffa2ee481184b71f4e4f4cb168f5927c60c3468b8d132ca647d29f1d5bf28360c3481184b71f4e4f8c88b939927a6426480151179f0258c29ccd2bd001a418474f95c921dd56fe0069061257a56fc9cc8e9f21dd4e6683092bd2b7e21fc42086eb061a36149cc91171b623ac4a428ea52ca60eac87a932d2031521695e911720c23ac475395bf1c161c1c6ac8d53290a369c9d08a512686480474c8ea32aed445e9cc9061061a1d249f18e0b1a1a481c2d991172a0227746e5807d26d247e43db945320ea4c9c70587072c623fd47c094c9276a3d62a80d061257a56fc9cc92070b661bac8cb53b58e26387aa29cf411f02521291dceb11b5e15949d053999a2e344c8fa5003a0c24af47fe8bb92082382c3838e1f196e4f947ac93751d96051ca108efca47f1c6c9b14dcba0c220c4a1053b99d265bba830d2bd20c2506cac993b9204612dc7d38dcb27a648fc0068f65188221b47a08ff723d2400c6ec8ffd088641047058707273236c46d38fc11dfa48ec7e78f591cca393c5ca94532769372e95e8dd91ffa2ee48208dcb1b823bf26e5d2bd2772400c70587071ffa2ee46e592bd1b623c046ec8e5527723d047fb90031c161c1c8078ffd1772408c25b8fa727c6540498d8cb72d8e53e464c8ee12c623ed49ac8e95257a37646d88f011cc24184a0d959320063ff42218d550b6640dc22084bf26a246148cc5359a6463d1a6e5ce171eb1540695e8dd92006382c383900f1ffa2ee465b96c718e23b2ca808e951f6a5212a80d061283636a495e8db11e02564c9dc8f411fee47a48018dd91ffa408c25b8d591aaa3434a8094f929fa3b847e78dcb26b2472c8c891d70b660a349475501a7723d047fb9023096e3e9c68b8d132a020e9414290371a91372e6ac8d550dd617647b292ad23ae372c7db5061a57a4ee47a08ff7200637647058707201e3ff45dc9023096e3e9c9f18d5520c24c6cafc92bd27723d047fb9023096e3e9c830931b1bb2) (ReplayFast.packedGroup 6 0x403c7c782c9278e3d22b39ce5d20ea59ca8dec5f92c75495e48091dea85736a48528e04acff44448bc535b9cae1f24b7650118f923e52893d02d21b600b49f14d919f4248ec3538ceca6a30c1c9a853eda78e3d249f69470a6674fb47a452d9a52a385c8584d8d87223964b764ff79cc621ccb59898b27fa4ea46718ef4a897512c7fb4d939b26363473e8d6b1d3e43bc4368c41203e4b647d4917122de258c9998e9f1b1a364c8778c411f5245bc8b889631ad636447aa8d0b086a4a6c73e886d1e4600348938d7d0756060c734925309f240446e6935b2bfe59fcae68d23003e27448e4884724a959fe75290ef039e59e49ae8c411d02022c88a967f2032001c8b85333a66657fc69f94cf0df639e2af5d1351c4a57aca1552bf9b764afa705d6652269506e6dd941a9f2736ec7c94d599ab2382aa31d25728c5453692b914ca3d346f48f44c999b763262a28cd5728a14bc69788e34ab7f56fcb664c719b7631c26a0ce0d1a8141deadf9076a6e7355c9b9563dac7a44d2a98ce0d2a6153e6a7c9134addb355cb764cfba5e233ea70bcdbb1c2d317e7068c5ea8db3834a364ddd9c1a3772b72cd572dc942b685691e8a41b38349065415a82a44d2834d0692269439e70690e6a19f36ec86750c99c1a43227e3ce0d1f8d45e6706947cabd33834af44cc19aae33026e0cdbb1b8136166dd9304a62f355c98b51e3a3c63fda8dace0d236953f6a7e91349edf3dbc89a531d9b0a4c72a0ecd852839567eacf9134aaf755ec89a504ba09644d2b0fd61f22694bbe9779134a27f355c89f4d059b763412b0dce0d2c3534366869178a0cf419c89a4e4da26a194c72682ab0ff65a7471891789aab34346aa8e0d2195531670694c4a3e3355c8f854ffa9fe44d27f8cd571fe14d067069340ac5b36ecb164de99c1a37a29dfcd57277d58466ab9610a1ef355c87b55bb9aae56eab23ce0d2c8d52d6a5a9134a0a756fc829539f9c1a4e7ab6dd5bf2db53a36adf8e8ca1e756fc8794f2fab7e3cba717ce2f226950ee706943aa7db4fb489a53c79c1a4f1a7f7cd551fdd4506adf9140ab5336ecad45589ab1244d2b62cd572d894bde6dd92f6a9333434a4c5599ab3244d2948d291226954d6a9a9134aa6f54dc89a54a19aaa5282a48cdbb2921529e70694a6a92f3834a4b5575ab7e55d2a79cdbb29e5537e6dd94deabdb57b489a54bdab7e52f2ae3d5c72269523e706948eaa673554a9954599aae51629a1cd5721ed484e9099134a85350a489a53a9a75244d27e7cfcf23d15106a2091349e9b36ec7a653c39c1a4f0a98dd31b1fed444e8898ff6a7eb31749fa52599c1a4962979ce0d25e54b7e70692dea3df38348f75017a02e47a2afacf9f1fed494670692509f9338347e4532b9c1a4caab4fce0d289151c67069470a107355484153cd9ab24f32916d22d226948e691c9134a45348a489a54439fee510c89a4f53ab7e3d4a636cd5718d942ee6ab90ba9bc734346f153939aae4e4a9c8cd5727214dde6dd9376a6eb36ec9ba51afab7e46ba88ccd5726e54dc66ab9370a34f35548d351a5a5e246929b7cdbb26dd4db66dd936ca2b335642ff4ddfa5e2377a8bed2f122f940866c29020a16b355485a51699aaa45a28b1d25722c5458692b9160a2bf36148af506b9b0a41aa8aed2f122b9456e978915aa14342848ac5157a142455a8aad0a122a9454e8509152a29356fc8a44ef99ab2138a89cd5bf227144deadf9136a07f3834a5b89e89c1336147d5910f1f8a382471284391dea33e481f5479a8f23be2646ccef191933366ac8ccd198e4462958ce0d10fe001c97392ad21ba57dc95856159b76383472a8cb718e2055c64c8eef1cba3eac383900f1f1e5854b4f9135196e397463c95f524555a7eb4f9342ac2b383489a8ce728fa38a4b0a53439dea50f46d890daa1eb44d45fe81af2426388483154859c1a369492c53039f4e375c25b86a521c947ce2f78ac723e538fe6d3948c9a573cac7e98d2aa1af477c86b92daad6744d47318e2110e6262cb594d2b8bf234aa66cce3b1c7e33627e6c53b2d75476e6c28d591c4a31e462b8e6b188633942df931d11a2476c7058af91f9a4c0c9a44f2d9b0a38ec71c9020ac2f268c98a53bd909e4ef2b58d0752d6147a68f48ff6998b36a4702935d0749511e89a8e5d198a511a84cce951e6947068e09104a72b4a34426917299b344d46ab8cd919aa4e52b17cdbb2c5d48165b993baa73357747025329abb238127fbce0d1fee3d047c093291bdd400e6ec910499df38349e34f03a87a0c1c781913519de0c1c4f994b3287a3b1c5fe8eef1cc6400c67793991e920c1ca1e92051c1a36ec9e38f8f19de0c1ca1e8fc71f0242647068eef060e27cca59943d1d8e3f1c7c08bfd18f233ac22996171dea4f8c7ae90392bba436c79650999eea477c1d28f6b2d1e548479690b127ca385a902d02d29da50e47f68f6b2409400e872959320060c1c4f994b31d8e2ff463c84532c2e3d747b583a50a76581a801cf752cce55c41d2910f1ed621cc4c58f5d275232bcb0b4f03a05a53b4a1c8fed1ed64812b03d59323a548161d29039240e2e948e950f9a3ce3dd29cccd851c1a40b47d5830713e62ff41648f5d1ed60e949cc941d1d5e3f14887838f21f14e668ef8f7499df38346dd830713e650f47e38f811e821c1c8078f8f278e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f248164d29ac623f1c7da900f0e0e3e546948e8b1d3e3a7481690151eea3fdc3cf90e5245633448d54ff7ac623f1c7da900f0e0e40547ba8d291d3e40b474e8f9524563fdc731898b2d663e84678853b26b546ae62f8ff6a02b34a474f902d25de48aa694d22b1a523abc7868da9233e3b7c7e44d29a4563e8443996311f8e3ed480787071f564ba47ba853b1b5234a4b188fc71f6a403c3838f7524563e8429d88731f563e54731898b2d664ea4671935b1dbe1e7c2ba90e51f8a19f480a943a9a5340b498b8d7123a233b43668a931d6257347d48ee10f2e45bc7e28edf1cd638948104fc9a62e3e84974853b1ae247446768a931d623ea48324f0d9d5e4c5c6728fa125d2333429d904923a20e9480f90eea33f3abcb188fc71f6a403c3838fab1b524c5c7d092e90a7635c48e88ced0d9a3d94ae6923b0f2e4c76872931d1f894d6e6d48fc71f2a4ba467d91c12d024ff49ae83a523ad40664f8866122de45c44b19018ad770ba43b496ba9f8f3f1c807870725d24d6c71d8e451cb2392c81690b1262e5bbc006886d1eca48ac7d094150a76467c7ba535ba4561f24b764fc79f1e3f1c8da935b24553f1e7c78fc724562ff4873932b23ca1f246ee8cb5272607dca18965f1e1a321c7e44fc7ab3e48aa79ad3c327223e5289cc6bb227146869a0968ea68b3acc73e9345001a3fb44368e9f1ad630544e695212342533c44a8e78a793342c6848e9b27923cd47ec91f6a9b71e8438d94da9aa7587c7e24f559d663d52abad10f0e0d59de8078f8ead0b3944b4250ed9b52276c98b90ed210a33b433085651fd14c5e28b8fa0a23f3fb443f8f6b223e48249538fa0acb3596498b96772aea354c74c8e9f203a3f1a6a9d3171b5259647d0853b0a2e5b748e88a93074a4ab4b2c8fa10a2e14ec60393172cee55d46d48d531d063ac46768d710d4e40749708d2923563f1a6a9ca931f523d9436696591f42145c98b96772aea342c684917112f258c49298d53203a55dab6ec8d712be33b27e3d5771f8d59dea808ea31a423fb47b583a523ce3e82abad0e50bfa2ff4b2a962d29fe596463a8cb91f2a55d480790b10e0e1014a38880722923eac4f78b71221e375c852815f0fca06bcb3b96dcaaeb3ed47e356dd934e460a644cc89287a4f946c25317a0a659648728bfd26363dd4383900f262e27bc1fc8b712226375c852815f05da5b747b594392aea59547da8fc6aaeb596482990e5262e27bc88990a526362dc46eb82ed02be5b747b5943907f23dd4383900f1f1e2ff463a95751f8e3e047da8f411c5e41d46959470a62f414c7ba8707201e3e3c98d965921ca2ff463a8cb922aa3f1ca388f81262e3d046b08bfd18ea32e42fe91489ac341d49748d6126ba3ed40038dd524563f148338e252425414e872905319722ff48728af122aa31d47ea965926d25ae49748d6121ee4ba45fe935d074a48ac7d08ce508a6333429d85171df247443f08da71de943dea388f8f1f2a403c87b8707226e3cbc8588fab11f226046eb96ef21e24e4c3b4800d2b323b9c7b28cb323a15ae65fe90e519722bc48aa936918ea3f1c7c08f411faa596483a9295203a4f4c7c794712d722ff4a808d2111023fb49268f1910fe48ac672845323b633347d08ef91f8a50f47708eb5030653b49a556b99f6a44dc79796b92aee23e46eb8e77080a201c878918d1c7254d48874dd59d6a060c8328fa0a3431e848d0515598ea2b2c8a45659a05a4394b2c89ef07f22bc45b8915515e227bc5fe8dd11baa3bc42bd89d9061e2c0460991c12d02332c77f915f21963eac8878f7526523f128aad16b22aa43948b593cd21ca372c6d4916b17fa37446ea90cb1f56375c0af876905da520c1d28a93050a3dac7e98f2129ee496c8e28ee322c2331ca1e8fc7198a3ed4aee9294a79b443c86551559eea432ab2ccbfd205a37448728dd52cb23bc42bd89d91602304c86591c11f565a046658cc71dfe4554887915f1f8a4ca47ba93cd08a648aab2ccbfd21ca40b48b590cb1f4252ccb2c8bfd18ea43947e3902d1ba245aca0e92951f6a432c6ea93691f1e51c47d089f32a0244347b583a51fda278c2208881158e0e3c92b8ebaacb3443c4c5879f2cb134ae974935ca653372c6d48353198a4ca46958a92998b3f1c7ca8fb528e2331494a515f9c4a39948af5155a2aa2ff4439922aa2ab45544c5922aacb321cc8aa4ebba9663c647d58f7523b614ecae38ce508a633347e292a51df23bd473b8a991dc23ae4b5191930c56466ab5ecebb2d7950765fe8dd522d64da463a94bd21963eac6e88d611f2a51c4974935d074a5074b2c8dcb221e43ccaa75659a6ba0e94b2c541d97fa3754a388fab1eea507488b8fc5221e39dc0d796791f9237baaa7d54f1bad372e4808fa0a5d357740de80b529b650f2abdc4532af5374672c96ed072248aa6b0cfa113e60c1c9a888811fda3dacb4e800d074a35849dd4da588223694b4788811fda3dacb4e800d074a4d8c8e88dd125d257fa9b4d3691d363a4c74e8dcb28e242c487b8f94a6d33f1c94a901d1f1e51c498bcea11d2e55da865c707201e3e3c5fe8dd51f8e51c47c08f4120ea432c88693171f69372e7c78e9d28e14c5e98b922aa21b2b1c8869501860e3e82865c8811fda00346ff969d837a02d4aff54bd92aa52f2b66c1eb1f4138d62fc910f0e0e) (q (ReplayFast.packedGroup 6 0x33b477a86a7210a3b7c8d590b125b258b467c901121c938268078707252a3e8467686a72356421485892d91dbe58b4704889521c9404644a83ab1f56443c7e28a2b20424ea47119011287546ae4218d3f1d3220c47418fb6a1f358c491591e7205a5b7498b8fa10a763e3c87c8bfd235636ecb188f6b24365bc47da4dbb874a001c8e88da719da1a9cb7890851f6a36ec57a8da719da3234a1e8ef527ca00b4872902d279e3fb443f8d0f254d36ee68790e51b763834982947ca357467c91591e7205a5b7498b8e9d1f4214ec7a09075203a3dd46d491d1074a3daca4b921b1ebe1f2465a8d8983ee4e4a8f3d19f24563e847a08e631316479c6598da91b4e4ea47ba8ced10e61c1c6c4900f2a023e3c7fb907525d23f8a8f3d22b13163bbc7d091e7060e3f1c8d59295196e39546cd8f952b3e42ec79a8e3a9b3748ac7d091e7060e3f1c8d592951b8236247ba8fab1b36365c4c58e630a763fdcb5988732752338c8e096811996331c64693fd1b9e3f1473b94911de215ec872828d0cfa475c7b29584a9234a5472a8cb7234a31c496c94911dbe3b2c403904723513fde72a8cb71dde4f0ca1e9127193245e28d5d6312b763ed28f3d63123ce46acb1891e71b123dd47d58fc72456262c7778fa10a763bc48e88f650dd63fdc7da9295196e39542bd912721ca50f46658cc71e6a5acc6e78fc51f2a19f49fe828d232146ae8d58d891eea3f1c915898b1cc63e8429d8e2b252a4b6472e8cb71caa370470b884320d232648be91a51dda4e0c65e9390a70713940138f952706120494391df275e48bc1d28a931c4e3e6497090c928e2348cad351abab763ed27fbc98b196a39649c84d89a33e58c47e3922b13163bbc7a0870720ea5ac48078cb71f1e3ed4acf90bb278638ee069943d224e31c28f3d22b1316398c7d091e71e5654848d68e3b20b23a846c48ff724563e848f38f2b235a3a847779127287a46ac9158cd11f4214ec77891d10d9a3c9c76991e71e5646b47508ff71dde449ca1e93f10af643947458e892a4238ec82c8af51eba262c7318fab1eea3f1462f867d19da4b4c76f91cd1fad4b4e9698ed322ba3bb49708ed11a46455c7388ecf1a6a221a8d5c707201e3e3c9e196b327f9362696c91a51f1e36228e6c27b23993fde8cf922b1f422bd48f38f2b1eba46b475095211c764164969898b1cc614ec7698f4127a641d494a901d1f4e3dd47c78f591b1246948ae8ef11dda244c8e892e11f5e1b347688d230f8e492c79391571ce23b547678d351521362627291b4a3cf3e8429d8a93197541668cf8e551c9e40747ac4dcf8aea457a88fd0211c4646d268ecd351a39356e4fd8f4ca5c758bc0a391c0a1f358c49158fa12b3e3ed4583921b1fda3dac1d290f925c63b847d08b0724363a8c9158d5b223e373c76f90589ab73b8491590e51ef6467c8728fa1160e486c7f6887f1d463a747a08eb51ab63e84583921b1ed60e947f691e69ab73dd438390752c5a3d644bc96dd22e14b8e8f3931aa1f358c47d0922b2b3e3ed4583921b1ed60e947f68ea321f21c1c80792e29ef73f143458d929b9f225488f52e3ac6248acacf8fa10a2e3ed48d696dd1f4222047b58fe9074a33b45d291d2a5db333482456f18f925b3a82ccfc51b2738941178e6b20414ce638d8e9f039e4d8c6208fa910da57349278eb122de4ce404b8d930b8a5bc482c4d938e36364a6a0cd410e7213e497692e30c2a2e346e78ed51ef6356c6ae8a90a3ef34248fb4e7d9cfa3c7c4368d891ee23c8c8fbcd0b23ed362e30a8e931f993dc66c58f709f9b310488a800d25ce3c7c101884321ba57dc8fb4e85a0c24caa95ad5dd1bfd34c674d8af52d8141868308f8e9a5b34b46988e7b1ed64ad474296c09a5f34bc6968fa2aca72c048e0520b9ad6594c905519f9f0258c2830d061201d3c367e295f4a8c704b4a3150158c0a139caff5255a4aa211c8e855358a76474a82bd0591fd153ae6728e670fc248e2a31cceb016647045809462a63b3e9c25b8edf0b8a1b5498e4fc98e8e53b429d91d2a2f759647a44edd81a658bab58ce591caa5ac274ecfc72a024ba47d08f6d9eda486a71dcfc71d3654049748fa1235a3db67f188811a533dac1d293ba9f8f48ac7e38f951a524f0ca1e8f6d1c76412475793171d3e4ba429d91d1074a407c8774e3b9f8e3e5469493c3287a4104b4096311f6a403c3838fab1f4e3dd471d8e451d3e3a4c74e902d216246d44c58e6309ca46948ae8cfb1226470477e8faf19c6304c76e917b22693b768728fc51dba09ec33e91cc9c7758c47e38fb5201e1c1c7ba8da91f563e5471d8edf1f9240b4272879f0aea46d487294eb1f8938eeb188fc71f6a403c3838f751b523e5469493c3287a3db429d92e91c7658c47e38fb5201e1c1c7ba8da91f2a34a49e1943d1eda14ec82092e91316398c82b8bfd1c9e396c85891b510865bbc1748ddd001a21b462092e7222a4374afb9252a0af33ec82b8efc9c7740b498b91d1074a407c8774d29ac623f1c7da900f0e0e3eac6948e3b1c7254d49158873202a48acb188fc71f6a34a4a9a8e45233e3c3280acf75202a36a47d0853b1c8a4ba498b8d7123a233b436695cd1dc21e5c7968fc4a02b40b44c593a9195e484aa9acedf1c72391480787072a6a3dd46d490151b523e8472292e91c9e42c41748fcca02b) (ReplayFast.packedGroup 6 0x40b46e28dc327c6352c73086cd050a492c793922b1f42338c6c692391f6a3b8457a8ffb254a29fc76a4fbd9f7a36e46de922b1f42477c1d28f651ed64e0474491ad1f6a39641c896ec9b0b58c4816943d23ce39548b590db196e36146828db12c5e4ddc9e394712192034c7a494791e963ed48078707221e37a470694b7237d32ee675943d29da40b49748ef123ce3e3c807929525b21c1c86d910f1eea37146e58da919760e947b59521245636347ca56b1a87a53b4b0290e525d23bc4b588f8f201e4a5438390db1f5636c49f18fc5134253ec671922aad6358c477892e92c0a4394a1e94ed19d65ac4816968123ce31747d5910f1f8a372c732902d14be436c6c28f209ccb4a547328e5920b23ed4a908f6b074a495c7d04e65ac62297c7328dcb234a48ac7be839123be3ed41d28af51ed6582c7ae9157101e50d45658e2322d131768cf8f410e0e41d48b58d851a0a58b49e394711eb2432462e91011e92342468593d72add5ac68cf902d1e824c6c7ba8fc50e0e41d452f900f21b636147c78f21a7c645e491589a11b2533ae8cf943d29da40b4b40960521ca4ba477891e71e8233ac77a91c11b4e36e479096b11faa370494a93d320ea3e3c88792f123ce443ca808e7b205a43946758ef51b4e3a9cb40920123ce443ca80902d21ca2ff4a7b85f90e7231e444084411fda278c7d08f0322ae0e3c7508ebaa403518c8ab960b1d4239dc4408fed24023c8c69d9250a5e33f142df8a5f25e2458c72d894f22ae54646eb5463a8c64322978c5bf14be4bc46809162ad6350f4a76902d2c0a4394675968123824ba4829548392aa4322829d6311b824a6c94a8fb49e075a0487294632192414c781529b9cb232d4915839127213c866d394ed205a581487292e91de21a94790902d21ca33ac9f18fd525353c867909483233e58c48f38f411dce54046e5910f0e0e41d4b58900f29e63ed431a8cbd1bbe340cb174f21a33e40b46eb961527a54a6e8cf828525363c84366924b074a439457891e71e8234cc6e0929527a641d47c79303221e1da48e4815f0d6a48348968cdd286947261428f2123920324a1a5605ac0a564ca1e51e7a3ce5b0c28090e52be25814af455f1abe24c5c73355f1abe2403c3838fab23ce5b0c12f8dd71dae3d9487c8da91b4e316c90350f99eca1bac36690f92be2403c3838fab23ce5b0c12f8dd70a0243947e092071516316ca5488951d5d3b5e8e980fd1f41316eaf8900f0e0e3eac8f396c304be375c28090e51516248c1428f210d9a492c1798d3318b63b5c06487310ae63d249548e131b463df4b4050f9a3ce5b0c28090e50ab243e4af8900f0e0e3eac7e296f12092399c77794fd19e633a47de8e090d9a2a4c7a88fa91dc248ac7d08e6b2c3e5054b43857d1f2a447a704d5f1201e1c1c7d58fc52de2399c98b95e923ce4124b61825f1bae474407e8fa0a9fb57c480787071f563f14b7894fd2d0238248e054fdabe2403c3838fab1f8a53f4b78d1e72d8615646658cc72de241ac63c8e252c7953f673395f1201e1c1c7d58fc523ce53f477a8eb1262e57a4b61825f1bae140487290f91f8e3ce496c8a931d323ea48b889791f415b0eaf890f91f8e4a5480787071f56479cb619681202253ac8e092ed229a5b0c73394eb1dea3ac497696812382404498b95e923ce4124af890f91f8e4a547a6887f1eca38127a6d0731e9945367e28b310d1616fc796906b22c645346418d07024a4dbc9a48ca9194e197c8ac8c73191d3d366828f4d1ca23e54a3854eba022479ca7595f1201e1c1c7d5901123ce53f47e296c319e23ef473393172bd2412444a8fa1174a4a9c7b391d0a9d74394a75922aa0235b0c8f3943d2be243e47e3929527ca4bb46788ce719f233d48084e0999e2479c6738cf919ea40467de943d2be243e47e3929527ca439473393172bd2479c8249681201e1c1c769922b1efa2e948e88a931f524a9c76f9010a5db4394b618e67262e3bbcaf491e720925a0487c95f1201e1c1c7d58fa71dea48ac7be820f0a7647443668a931ea23f047d48ee11f8a5a1c8558e6b1f5e50540ee8f952042388c8ab4e67a3ce40b4977922aabd350f48f394ed205a4bbc91556c3a3ce5bc463c86592d86339491556f1abe243e47e3929527863e54b78922aa1f3479c7578fa1160e5b7487c91e71d5e3e845838f6b243543e61d290f9207233b45d291d2a1f32c1c90d50e7a24e50f2af8d6312be2439c7da8ea31f1e43e48f393c320925362873d0f91f1e4cac8f28bfd21ce321cb2f8cb503ee4e4c3e4922aaa674cac8f28bfd21ce321cb2f9179025a54ca87cd6312be2479ca9b90f92bd23ed47338fa123ce52cca6c8ce525d9399eb188da92be243e47da91e72a6e57a4a6cd5011f425b74a6c50f9ab3e48aaaf8d1e7205a4bbc91555c3a86a570caf85157a65637ca643cc8722f14286850855922ad57c6af894349d3b58b485851e7a4563e84769853b23ce40b474e93172dba43e480787071f563dd46d491d1074a1b345498f65255a3ea47338e09247657348728ee10f2e3dea733d1e7205a4c5c9158fa12dba14ec87c900f0e0e3dd46d491d1074a3dac90d8a931f523d9474e92951da62ff490696f11f2a4f0ca1e90411cce32dc6d8923b1dfa43940a3840d1bd24dd2733cef519c6399c7d08f6b24364ab48078707252a))) (q (q (ReplayFast.packedGroup 6 0x3ec494a4d1399da436c6d392951f823f146218e2306d658fc6898ee11d164e82a31d0e52b8e518c8ed8c7908a633347e28ef51d72369c8e886cd24964eb46998ee11ab23be46eb8af114fe4722a31cbfd236a5b44a319680a45340b472e8cb7224e48a40ab8c709bff493c6e8902c9aa758c47828fa10a7648ac927902d25d2354c8728dff1eea1c1c9f78c59201e3e3c99591e52dde4a6c7828fa10a764ba4af38f6b074a474ab77cfb52492597c8cf87071cc63d0465a8e59217644fc1c8906701a63d649d4962f1d2e32cc83a96ef23a137fe7828d5321ca3e8429d922b249e40b497495c719ca37fc782929b1f4214ec97495e71ed60e948e94dff9bfe3334b408ef52382369c82991d126ba0e926ffd631205a571c9748dff287a3bd49f18da721b647441d2901f292e49247da92b5252937fe77993c31f2a492665a8e5903ee42ea94dd6311e0a354c872922b1f42493c81692e923ce443c88987072b8e33948078f8f25363ed47b390391dea33349e14f059f42493c81691e7060e2404887870725363c126a9d6311aa63e8429d924f205a4ba48e983a51eca3dac3758f672492407c915902d1bfe3e5465a8e592176412c0fb94969bff58c4816929b1f6a0a348168dff2322465c94a8ee114a233b42d9948f287a3bd489394f8a4933dd4383900f1ba23ed26a9d63124563e84927902d23ce354c92489a32bea443c8898fc50e0e587c80783911f6a3d9c7b583a51ba949268f38fa12456354c9158fa1249e40b48f392491ba9354e77389012bea354c8895249874a1b345498f6b24923f4c7548f67254e403c3838fab221e3dd47e2961f230e45fc1c883db14fe3e54a1a8f2f1bad4a9eb18924f205a37447da4f679d4246b26eacfa10a764ba48e9524fa5d24c5c9278ea51f4214ec6ea83ab1ece4a9c43f8f6523a537566ea92e91f4214ec98b887f1eca474a6eacfa10a764c5c97491d3233e493c9748ea51baa43947d093171e82479c1d286cd255a407c82b8ced0d4e424c8d590850fca443c38390752c5a3d62927d1e7249e443c383900f1f1e4cacafa8fa722264dc4872931725d23e849158fc3074a1b3454992ad1ed63ea490d90ab1f5e3fa4b1891ab2aed3fa66768da71fd23f047708fc51886447c4fb8df29f873e8429d931725d2474a88fce6b223d493e98b92e9249e4dc487285c51f864c5c97495389f8758c49b890e50b8a4ba45498fa91f8633449154fc39f423f0ca2b87072aed493e8e9853b1f414dc69b88fa0a0af493c82b5371a33e4dc498b92e91e82479ca59853b263a403c7c790fb233e4c748078f8f0a7652cc6be93711e82479c810907527a6443caab8fc2a1f7444c98d8f7520ea58b46448f591d3225e442190fb1dbe1b547e2951b22f143ee7b39457106221fc87d92b0a04333946449179199a5b74a1e55578daa3b7c7e291b51cd6555c6218e2320414c7629d94b31afa4dc48f38707203a3eac8878f751f8632dc76f86d5263a3f147359557188657b479692e326cd4dc698b92e923ce3a7c9b88fa1245614ec7b68e9d0e0e3eac8878f751f863e9c76f88230daa4c747d78fc52da239acaab8c43287a3cb48108e311c4637cc99391b5295650c47c78f95264607dc2278d0d1f925bbc8584e9dac62467c97493171f423db474f900f1d3a3ed2b77c3a5203e5bba9b8ccd124553a769a195771eb6210cb778f0f18823a0c88a8fb69e1f3a7c4bc96ef1e1e45c2b6ed3e51a0a51c2a8dcd932aaf4c5c9748ee1198e268477a8da71d62555a7e1d1e7221e3f0c7ba4f67a5d23e84676853b1b4e3ac48e88f6722dd3f0e85292e91f4214ec7e18fa12a3614ecb6e90a525d2369c75891d10d9a2a4c9248fe91fa63ea48b7908528ae391474f8da32c6245fc7548a512aee439480e8e9d196e3ed476e93709f8733b4353908510fe3d948e9551b9f4242949748da9250633b4758951b10fe19847b28fc326fa474c6cf917eaa3742146d18d9d23a61b34549937d2a355b7685292e92a733e8475194d9235a369c7f68ced10fe54e274ece9d252953b67a0919eaaeb58147d384b723ce55d462c560598b23eac3834c59990a403c7c74c85990a31648bc4c87a7de1c1c8808fa7096e479c88753ef98ae403c7c75101a20238349f74c5798ae321a974cef125d25814a7696dd205a569c9749659252a39547788cb72c0a4394b178d0525b2479c8078707221e372ca7680d328aa4ba4b2c92952c0a439472a8cb72c5e034c7788d0525b2479c8078707221e45aca768dcb24563e8492b83a51f323daca9090bb240551567ba922b19ca42ec66693c329463e547508e7717aa2a64a2a9520ab4f48ac8cf90e52b4e372c6638ccb1f42457c731900f252a1c1c72a8fab1f8a297c8358cd72349457e7c793c3191a33bc8af8fc527a645ac7a490d72c2a4c6a8afca5f22bd569e6638ccb23ce57d48878fc50e0e297c8af900f1f1e4f0a901cf95265632349fe95312406569a85dc39121755966b1894ed1f1e33bc646960523ce59647a48ceb1f6a38d4a769501191a25c49878f6b1e560e9400b8d651f4133ae72c922b07225bb2a76d19f2c62581487292e91de2479c7a0943d29da40b467596b11976361494a9075221e3dd46e583531f7a467cb1891e725d23d04778960521ca50f4a768ceb2d6232ec6c29075221e3dd41a98dcb252a) (ReplayFast.packedGroup 6 0x36a497496cd1f6a3e5480787071f563e9c7e28faf293a4a5465b90db224e32645d291a523a2335c1d28ff721923c6c68e93eca93b441462c949d191240b49158e63249e4ba488f92e91d2643ba88fd0b1122645748ad8cd7223e33e477a8c5f1d1643ba62cd631249e36a464492e9205a5b347228e551cb23ed494a9399074a407c877501da52a4c5e9dc90b0aca732248168c132ca544fe644902d1cc64ba4b668f8f1f2a39641c8913f234a42c42bd93b925293226974919f2c625b346449317252a3ed49158fa1203a31649f78f8f23ce3d0483a910f27a65134872924f214a1b547e291e51dc2331c4d08ef51b4e57343669256a14b467c7d091e719123d0498b9075221e429480e924f24ae2a4c7d48e991c55479699591e51dbe1f946c991b52d8a597a98bd631249e36a49748e9f262e35c4b6691e721da443c3838fa119da3ac47879576a1db493c7d092e91d3e495c1d2901f21dd360e53f8d82a03321b474f93b921264062a26d19f289a32249278f4123ce43b488790751d3e3e846d4931725063e2c67650eda14a51349278fa125d236a48764e99ac625b3474c9576a89b58c48cf8b1b0b8a32247a091e7221e41d474f96cd0e0e403c7da924f26863d6c98b944ca44734d49118dfaa89b36a4a264c89ac625b348f38c891dca364476f85c51e1a321caba910f0e0e403c7c78fb51b3a3b249158e6b265647947288ca3196e3974b4294592cbe38946c99429245a034c9db936f04724e1a6ced6312d9a55da6c8cc89262e493c6d492e91f4243b68768d911b3a3d948e84f0d912a17147864c8999124394b668f951ca232f4b1780d328b132268729317249e4ba48f38c8917fa4ddc9f28885287a3924a988ffd27fa232cae253fd95264ff47d48e2112e2436438791691fde57d476f8fa7210a3ebc2c68fa0aa6343949bb93e519de50f29bbcc8921ca4c5c974924f1c924ddc2fe81b3278e54c46315377996e4dda724d631262e4ba4b66924f23ce39447248fb52162403c383910f080a50ac7d08a930a760e3c4bc92e09913439464490c89c6b44448644f058ad6432270fcfa9002d5406a3b90399fb247dab66d19f23ce5b348878707201e3e3c81c8f4120ea493c97495012cce0e947b595211eb2387c782919f249e54049749667074a3dac8f396cd221e1c1c8078f8f20723d0483a8bfd0e7259ac7ae8e3529fe51c2782d20d1e0a4e7cae191569aa71a0486456cdad9a354c92795ab29ee582caad902d25d236a4b3383a50d9a483478c8fa115ea34b49288d3d2abe467cad5955b2d9a3e8457a8f5d101e53dca909039287a4b647c78dff286a43248888681203a35547ac52d9a52a449c96c555bad9a486c7d055ab9ed60e94ad5555fa7e6557c7e283532ab5354e8f395011aa6443c68291551ed60e94ad54d05a3ce354c88795011a0a53dc7b583a52b5534168cf90391a0a4a547c7901d18b24fbc8f38d53221e5404872943529b2479c6a9910f2a0254847b583a52b5553667ac8d2f1bfe479c6a9910f1ed60e94ad54d2fa65647945658e4d2cbe5b6c8644e4d984639348644d05a3ce354c887950121ca58b46828f8f216254847b583a52b55580674a82f72c0234bc2b995f724a134168f38d53221e34147b583a52b5534168f38d53221e54048728dff29ee341464693e5287956ae92792e92b55354e8cf90e52072493c7a0870720ea58b47ac8e951aa640b46d494d89aa7467c383900f1f1e439481c8f4120ea3224927857b1aa6317486493fd2c5633ba8aac80f1eba2bd47d054bda86a455c65c8c7715e252f48aa917899df3234677917a9de7529c43690eea12b3c8c84a9252a0733e84a809038a78750d40ea8c771ea64322715cfa1210a45bc3538eb119d9527e80f8f6b293d493e9278cd1245537feb0591569aa715ec6825497a92e0e92782d19f1e821c1c83a900f22223e3c864524fa49e40b47d08f051aa637fc71593c31f1e40e494a8ef31e0a3e8429d92e91ed60e948e94ef3aa424b64893943d1de6528c94a8e552a4242c496c8c23086611fca4c8de31c6225dc8d353c3a33e38ac7d08dff15ea354c782853b249e40b47a091e718ae321499591b527864794a1e965f1eea3c0c81c967f20ea443cb0383a51ed63d74407943518ee32e435d91af0d0245e27bad19f1c564f0ca1e8dff1e0a3e84927902d25d23d047ba8ff71b6241d47f18ceca0734ba47f18e9b19da40e48d64e2ba33e3e846ff8af51e0a14ec927902d25d23d048f38e2b1f1e444c7158f8f1aa648ac63c84531999444e8898f7523a60e947b58f5d29ee34c44078c8d20ea439c7c94ccda42638848ab4e2b9bfe3c149158e2b1f4214ec92792e923ce403c383910f1eea339463c91d3199a0e94a1e8f6b245234c494a4db1a33e3dd48f391131bfe3c147d0853b249e4ba47a08db11b4e436c8e89075074a3dac6984dffac6237fc6a98f051f4214ec915924f205a4ba48f38fb51f2a403c3838fab221e3dd467294632c6237fc7da900f0e0e3dd47d58f951aa63c147d0853b2456493c81692e923a60e943668f65203e5b44b188fa10a763c149748dff1f6a403c38391d3074a407c9158f7519ca38ac9278c79199a50f491492951f6258c46ff8fb5201e1c1c7ba8fa10a763c1497491d30d9a3eac6768da71f8250a47e256d1a36a5b44a1e8d132cfe)) (q (ReplayFast.packedGroup 6 0x1c1ca678e0b293e59dc7d395f5212653947d38e7b1d3e3bcc6b58eb1203242546d58daf24b239e490d8d171fda455c43f907328955396a52904129ca3c02705cee72af6382aa25d44b2a654066440921b2031424e7d38e9f1ad6424c7f1800d10da31049798fed1f523d54b1090852636455c76f95372a65527e74f8d6b293e3cfc9e79092a99f533c7b98e7b1d3e3bcc7738d6b21de0034436901f1fda486c9a992f3268a4822a67cee72af6382a850d5632c623e9c6e88fab0e0e42847d38fab0e0e3d7ca67920b160e45c4abc520ba99e334473c9578a14337648078fb52bb2428283bd1052629428674d8dd91f7e46b47f6800d2af1452663a9148a2e33344b474e79801a3fb490d92f2a99f533cabd8b07182a3df47bf54cfa99e2c1c60a8e78a99f3fd474f8e0b293e55e47d39605220257d498d800d10da31047f68fa9243658848ab944b2cbe533c8f38eb3210a45c476f8963214217ac85654cf9efa3dfa73ccf7d1efd527e7058e9f101e4d4c7f6800d2af141ce9278edf026a41ca904ceb3241236ac84a4e0b9f4e58148808e9f2a764c6c73d8ff51f561c1ca628f911ad63d247058e9f2a7635aca4f80072af239ec006886d1fda486cb0592f3210a3acc36a8e79299d382eafa8e0b20ee597ab47d2f30019455e7d38fab0e0e5a3c8ab4f3f9cf63a7c40793531e7e34dc90553cf801a3d547f6921b25e541ce8b78eb51f9d382e9278e0b2a6e3f3c8398df2aaf755ec74f8d6b1fda4f3c90d846926c63d54979557b801a55e27aacdad1ea941ce75a8e7720e6533c330568fa01e3e3a6e8cdd1221e5a3a90ec7e51be54b168809605258a4872887d10f23ee3c7c7d3919f1f561c1cab1957a9ceb3ad4839510f9f4e2ff48878c791d8e3eac3839563201e3e3c73a8fa71f561c1c5fe8c79201e3e3c0e78ec71d3e4d8c006843526723344acf90672bea43d4b1d95c8a6733e9cb1881cf1d3e4d8c62091151d8e4ce273ad6cd19a2567c83395f521ea39d4b188ec7001a10d4b1d95769ceb4ee4ae45339a6724af2842d16f210a3ac475995ff0d4e4bca92ac00d10da3d9473a9254a21f3e9c8cf8fab0e0e558c8878fa71d8e3eac38396371d265722b1bc1cf26c600347d38f6526363b9cb1b510fa3ee3c7cabdd3b92dc94ce62028493267246a2b47cdd11dce5a3cb188fa71ba23b9c7d58707039e403c7da8e9b1a423fb4006909aad1f3e9c7d587072aba3d7c7f6968ea6e752d471c937299b325e404691a89ba339146e84e29996a31e47148cd92af53916ab18fa71f561c1c722900f1f1d3916722910f23ee3c7c877510f996a3b1c5fe81cf26c6443c8168caf18ce44d2722ce452dd9443e7d39631039e3b1c5fe8fab0e0e4d8c0068435205a3344acf90672bea43d4997963b89f2124cb1d92f2a05b3e9cb188c41222a073c7d58707265e101424991a92d9a4ce680f8435001a25e40a8903f241238fc3179338ad9b3764a524dd19ba258c47d38fab0e0e5b349e4900f1f695b36ab18fa71d9a3eac38396cd205a3a6c0e79363001a443c7f68dd92bb25a3a816d55d1fda59acb0d900f1f1d37467d3931b1ba2558c81654ab801a55e26e8cfa72c623eac383900f1f6940b681691f71e3e55e2b66cfa72c623eac383900f1f6940b67d387391d362ff47d58707039e413c9b1800d1fda403cb608f8f2bea4caca9b8df2a7933e9c7d587071f224f226d2ce9b1b493226aae8f5f1fda59aab0dcfa7249e3eac3838f912c3650ea887c00d10da3fb48d056059f4e5812880d1011f4f3e9c927c4b723cf58c48f3924f221e1c1c8078c89205a5b346e88fb49c07073c701524fa49e3f54a558fa1249e495c7b296cd24563e54aae948f1f42493c92b83a51e365b349158f95287a5a0489396312d9a48ac7da900f0e0e3eac9278da91b96381c7d092570d9a492c7938a931fa634d46c183531f8a3b3c1d28f1b191240b41b58e232c7e3b8436494231da9449e8ab83db2d155a06b18943d2d023e849279257074a407cb66922b1f6a3e548939295256a58c4b66922b1f6a3ae47d0924f24ae0e9480f8c8925d23e548939295277242c4642943515263f4c957900f0e0e3eac62b8e071b9640b48ab8e731a5e460c8c390e50b3e0d4c62c54ab9f42493c92b8a931fa60e9478d86cd2d9a48ac7ca8e071b964f1ca5394ab2c820e3c84f8f4923063b3c63a90f49b07360c8bf4c5998b20dac7e2522b991240b491583911cb25bb275cccd12455449e644902d191a50d4a1e91272835381e7038cd12455397e75c8e5e9c0f58c476f8dcb191240b4b668e072c6248ac7d08edf1b963224974902d2d9a493c77292570a760e94142901f227e594c644902d2456398c7d08e59072232d485d91a522ba33ec7628c131dda47049529681071e3232b29cfb52ca6372c9278c8d21ae33bab29d43d2d02594c72a8e4f2039594eb29900f0e0e3eac7d38edf227e32248168e6325d246948ad8cd324723224974902d1b822e5480e5239a38248e44d08fc515321c7cb6e8faf252a244c98b4e07a1ca181c4d184ad18b25a047038fc51f561c1c8078dd11f6931669278da925d2441462c949d220a4104644902d2456398c7d0924f1b524ba41c8924919f646948e08efd19ee2e949d491d120ce525aa4ed49d001a3d94702549dac62441462c8c89205a48ac7318fa1249e) (ReplayFast.packedGroup 6 0x124c66c9259277a513aa80d4ff2a0259aaa7fd4ff278f4f1c7a44f8daac63d7c7c694ed235a41d47599521049e3d7c383900f1f1e3a8cab194ed20ea4afc8ab89cd2c423fb47958fd913c6005c9f555219bb257647af8707201e3e3c8d695211fda3cac7ec89e3002e4afc8ab8ea1139a4faaa90d1ad2c424afc8ab52f7a3de4bdc12d90c8a3df295c86453eba3724fac8f752bfa2224322759d1ad1d663764aec8f5f0e0e403cab18f8d235a4e7c7af8707201e3e3cab1931b257e54847b583a52ccd3ace7c68eb3235931de7af87071f223d22759cf5f2ac653b483a87071d6631dc53495f52356403c7c74c779ebe53b483a8707201e3e3ca1a92bf18ee053c96090169d67558c1278f5f0e0e403c7598f8f257d4e7e7af94ed20ea3e3ca1a92bf2a4222047b594a7074a4e7c8a090170ed2474a63bcc772b7e43228d5d43505e631dcadf90c89d674c6c7518e7b2a4222042208fed208a21fc759925912f246ac9964eb3a94e3acc6d68d3f212a3a9caff52bf9ebe53b483a8707286a3d6495f90c89cef39d40c18e772d6a001a996d32d2bfd5a7e742956327a65a7c7298f48a6573a14ab193d32d3e53fc7a44f8d9f1a3d7c383932b1ebe1c1ca628c891ebe1c1ca8754c597fa558c7af870729894cae807932b1f693e364b88f5f0e0e3e348f994371e56005c16496f29f1b37648078fb505923efcaec853b2bf947ce7af8707201e3ed2995c7391a12342c995966b1102494c7ec84f923e617bc7b583a508823e345638dd91f7e36646cf91d0a657558c7af8707201e3e3cb4f932b1e913576a9b8df2a6574f4c99594ff17f95a7e7af8707201e3e3cb4f51d1a3a23574a828e3eaa1f17bc752900f1f6a2b1cb358fed13c621fca87933b1c1a2ff299dcfcf03064ceaa87cea50fca29a4a8755499b5a3acc75287e5109e5522a62cf91298a4484a7f8f489ca731e46f98e530e265622a7fd4ff1be5513ea278e0d1f9d558e7af87072ac6403c9f993e929b6418496591a11f6a443c72251a1a95655e47f691a110d9558eab18e9f1bb242846e893931f7e4cbc7738cd519ae3d7c3838e571bba362c8cf4e579d8e3d7c3838e571d2655da997ce9f1bb23efc6e88f5f0e0e42847638ff1265e3d6c9dc8e93108600344368c4125ce4454afb92510a7643726c5d3b91b1600344368f6527754e4e74f96cc9c031f24afa53c39c024f0aaa4c7872a913a7eab18e9f214237449c98f5521e2335466b87c92bea408c72b50f19eaa374485093931dce3fd474f8ec721e23d546e890a127263b9c7fa902322e6455a878d5f521e23ea474f92232106345a911d0ef244600349728e6e9f5332d4b1893b9001a21b46208fa9210a3b7c92791570756060c7b98fcf2886140459885bf2cbe454c7968c6ca1e34c6cb1890832771380663c8e009caf3fd47af87071de6455c72b8ca31d8e4d0cb6290f12cbe3b147108f6f195648b46f78e2d1aae5adc21a93b8a49f54dc9e1d6c52cbd420e0068f651ff945ce72b8f5f0e0e5b148b9965f1dbe388480790831f1e43227aacdd121423d7c3838f911e9232fc7aa90a11fea3d7c3838dd11f223d24a6293c3249e584490e8d88a49f3a7c7798ecd2636493c3f28d88a7873b4c8508f5f0e0e37447c88f4927264f0c8508f5f0e0e374474f8ef327263b9c766931b249e4d0c3f28fa69eab57d48078f8f1eaa31dc1798f5321913d567af87071d3e3bcc9c98ee71ad64c6c9a1919f1eb64ee4006886d1eaa3d949798fcd277558467af8707197e31dc8078f8f2c223804b2f8c6b1aa646ba6c4cf5f0e0e4d0c9c98ee71f4d45ce9a18fa6a78732fc7af8707201e3e3c9e19173251a21329c9cff52726362471c902321e6455a6c4d5f52b3e597c65a8d889c03114c7b753939c723fd49c98e012bea4dce65a93731b12597a700ce39204643cc8ab50239d3e345c1ed87e5001a31047009022a7273d7c3838e9f1ad64c6c65a8ff121e6455c68b800d18823d5488a8fa91efe3d6c7ac93931efa3b144bc8fb72bee46a47418e6d04a24192879ce572dd938e67fa8f5f0e0e3e447a48cbf2726446471c90f3257a07dcb2f50f39fea3d7c3838f911e9243cc7af87071d3e3bcc7c88f49197e446472b91571c9635ac3f28f5b1f4e4d8c73e87471efa3dfa879d5f5197e446472593931d3e3d7c38381f704ce597c7ad8c7526c643ccacc800d202e32cc7b29480a57b31d483392129f4f3a7c7ad9363001a21b46208fa921093c46b108f111a2d54cea9b8b552a653a167d38e84a0c33e9c830969eac6358c47d392bc9c1b3e9c70691351f561c1c8078f8f2c6251247c08f492a1659947cf532fa65e58c2abbd5772c61355e7d38d571c1a40f28cfd6e5233d42b68f390aca243467c7d39120a3c73e9c8f153d39f4e4f4c8cf524fa49e38348465087a10e467ab5bd6b7233d3f3e9278fcea6373e9c98d5605ac0a44049104f5f9f4e3eaa7dacfb52c614fce7d393f2a02f493c80b55f59f4e57d2b2fd1012c0a597a7accf59233d4e9eb0293a6a887493ca21521fa202581490f4f5b9eb6467a746ce8d219146b67d396311f561c1c8078fb4a14358c47d38fab0e0e42848d690a11ba2558c7d38ee71f561c1c7af94cf1d3e45c490d8fed2df146b68078fb52ac63a6c6ec8ee71f7e46b47f6800d2af145c674f917121dd533e7d38ee71f56)))) (q (q (ReplayFast.packedGroup 6 0x39326d5cdab1d6e42526ffc0311bfe3fb400695789e473c8c84a92511b72508454c9150991b323498d8c912c3544e64f794832271324664890c8adb75b6c8644d7d9afa3df26d6cf5f29da41d46d68fe31efa3dfa7f1ce9b060e3f8c9a88d2928154d4657a93509c4338848b44dad88224c6c6d68e9b1de635ac73d940b212a3adc6b88d42a8173a6c440886d281554ee6b58e9b27723dc4a9d56bfa7720bdcb5f800cad833a6cb6054aba9563d7c383900f27a63ed46d28f7f2bba44128b4ce5b22d13b666858d091db2220492981cf2c8d52ae5fe8d0b1a123d7c383900f27a63a147c78fb52af252ac9e4873910da10d478f8fed24a63b64b3593d1039e13e4afa8d1f23fa418c98d8ecf087235047e78e5f2919418e7a3933320c53c4e98d92db1e26380a8b4c4e522d1558eab18ce51de23a847288cbd26de034ca2c5563aac64f4a672cf5f0e0e403c7c78ea12ac63394a769075197a394478290031bb250d495f91572d9a3efc9c88ee71c023d7c38383db2a6a0e947b28f9d1f323c6c90693eb23723a5c8fa8f591a7258b4b0b8ef6ad9b3c14b6654359d423d7cab194ed286a41d2782cf051fea3d7c383900f1f1e558c67294ed20ea3a84968911128694b467fa8f5f1d42558ca76907525a23c147fa8f5f0e0e403c7c78ea12ac63394a7690751ca23b1cb398c791c5e455c7529631197a328c63c8e511da64dcc9ca94471ab6055c91a824b26dd4dce72896ecac6357d4b189373296a4b14a528ee71c4e3894ad483631f9e3dcc0c18eb51cea001c3308f99232a0144b518a512522339c78052d1ad0a597a888d11125a24f0c8ab83db2d9d4b46b42965ea22357d43e49372a86b39447fa8c77286a5144b2f5435a86a4322717d1ef222238ba782cff51ebe1c1c8078f8f1d42558c67294ed20ea3c1463b92d12a923d7c383900f1f1e4efc8ab959f2bea4c6c9d38e512dd95526b42965ea5a33fd47508f5f2ac653b483a92d12d9a33947508f5f2ac653b483a8707201e3e3c9df9157263632f47288ca31d8e59ccaa48ea52bea58c4ab291f11d923b9ca2c80d32c5e3dcc1d5928d18ca48ca968d6852cbd4e9e77383db2b8948ceb178f73294a333c91993a725a2391c867916f1e025354330528d997a3944a2c80d3251a4dbaaa4cce51fea3a847af956329da41d4383900f1f1e3c1463b931b1a6a3d7c383900f1f1e3b1c9df915707b61f94aa48f7f2aee3df4a2b8e1f1bf54efe65e8e51277e47bc069936c9e0b3944a288f052caa597a672cce51d422ff467b90432b3e57d438795fd19ca3a845fe90432b3e57d43878cf728763a943f28e291dce4bec86a918123ee3a3caa54e299c522ff2a1dcea120863fd467b93c31ebe1c1c8078f8f287557f66ec8fbf1c523b9c4b8853b2bf9410eb668ce52086232c67b8ea11f1a32f45fe8ec71d4a5594b188ee72852201c73b8fcea0873a147508cf720863fd49278df2a0873a847c68cf7208639449ca96eca0872ff463c8cbd1ca2328ca238d5b246a092c0ab936ead9f3a94b6794291dce3f3c73a92b9208533967c68bfd19ee31e46728bfd1d4233dc63c94411d4a4214acf90672bea1f940d792fb233e464c7139212a10b3d7c383900f1f1e3a845fe8f8d286a4b12672d6cd19ca3a847288f5f2ac659cc948519f9ebe1c1c403919ea5f7567cafa87e51d4a278c0e483f525f638a47739084a86b437ca1a5441a8823fd45fe8e851d423e3465e8cf71ca235746609309278637ca660ce511ab6092c6609235999e4b5491a54419f1a51047505309a72a4462962d2d5258933de67b897126363a847c68cbd2612232cab28ee721b14c267428df319ee3a847c6911121e64c247738ed323c54c26afa87c925aa4c24b024cf79ebe1c1c5fe8f8d1d42558cb398cf71f223d2267bcea1197a39449b780d328b14a36946929119ee4cf27a4ce511e9231d4b67929119ee334c433928d26793e36ab193d29d433d7cab18ea129da41d48d68f8d1de21c1c70b900f1f1e3d6474a934118ee3c14a6f90c89fb342244e68fed1e563f644f1801727d54d067788e171ebe1c1c8078f591f1e0bdc71a9157211227347f68f2b1fb2278c00b93ea9d433e3475093412d3e25c439c82c92ac63a8c9e98dd91a1634247788f5f0e0e3f5470b8f591d2a426444084411e32494c822929d07f6124c6e491a92c9a4a7ca738e3f1b464e5c7418e812bb236f492c898916fe2bfc8cd8e689d433e3477895631ebe1c1c98d8ea1287234d49e98e171eb23a548745439a8723764aec8f5f0e0e3bc4ab193d31c2e3d6474a8bfd1a163424690888124a651dc9954ea19ebe1c1c8078fb4ad3f1ce4ab18ea327a62ff46858d091de23d7c3838e172d3e3d647508ac72cd6201c44084411fda494c822929d13c613e41fd945d2c4a46a46e18da328f537266e18dc923513a8e751943729fe2202751d3d31a12342c7518e852d8222049298fed13c6110482287391de23d7c38393c7158e17bc7298e171eb14f1e9e38bfc9ca70fec8d48aa92c494f1e7af8707201e3e3c7428e53278d53fe46b895f2bfd5b0639c8bfd2cd65b046ae95f4a6833d7c383900f1f6950e65fe8f5f2ac61c1c9e99439201e3a149a08f8f110259aca7f54399de2558c7af93d31c2e4c6c6858d090e0e50e44409253287211048228f6b11023a8c5fe8f5907f6) (q (ReplayFast.packedGroup 5 0x398c66896672b7a55c4366828526a23d74a3695f51d16348c4c5887318be57ac95295ff1f9e3bb43dd915d1dbe3f5a977d31b25de57d4a7b8f3d23a547be97795f4aa0336b4a80941b18ed54068d695011b5932de65b8dac9d7f3d7c383900f1eb23e3c75f95631fea47bc71084e52cbe10cc85a523f805a078c91f4ebfa2ae3afcaec95c29c2f3d7c3838e171eb2403c74a82f71f1e38d47ec9156a1170b247af87071c2e3d6474a81d921164d5c2c29038996f558c65b8e5523ae558c6e0802d247e52928ebcc9925a956f66d488811ed60e94ade966723ae365492c550197fa3d7c3838e17201e3d647428f8f2a01506eab18f5f0e0e506c8078f8ea5ab4b54667921e9ddf1ce42fc8d0b1a1232dcab18eef1ebe1c1c6388e171d963d6474a92f9110211047959253208a4a7427c8493235246f494f91fb1b9a26249cb4dad9b5a46b49e990ef2af2558c97795f52d1e34c4b4e8880a1df4c6c8778ed919723bc4ab18e631ebe1c1cb598e4f1a6a3a6c4079689101e3d7c3838e9b1f2234d4ab18e6319a2396c05991a522b63b9c7769353110211047959045002e4fd47d1960115ea0da47ac92a51226167c8565689a2ae5a24234907a9c9f57d44c5879f234a393c72d8f5922ae27349e54cb9a1de3b6463b8ff51ebe1c1c8078f8f19723d7c383900f1f1e43bc76c931b1d3635ac73d8cd12ac63bbc6468ddd17aa36a4af388811fda3dac7914cb9abea32e4b59568fabba3efa8ddc00d211e46eaabcd56325de57d46689579001a3fb4698968ead672facaee90769db3558c5fe8ed92bea5acc6f9966b209e40e26f9ce851be543be6688e9b21de3f8cb47523fa47e410265cccb9227227bcb2f9483229152aeaee94a49b5b3d7c6d693d329563d7c383900f1d0a3ed474d8d0b1a125b044408fed24a600340e7909a9b5b53b48d690751b5a529c7bf8f7d2bba44126d6cf5f29da41d46d695dd29493c8e4f18f22a94f3d7c383900f1f1e3df474d8e7b294e22044368beb1afa4c5480a938d2bea54cc8ab908908d2426a80acf5f0e0e403c7c78c77202a3d7c383900f1f1e3df40188beb1afa4c54a5e960b2d3a220280ace8d2be94e36018938ca94f35acab194a7202a36acaff8cf31ee6571c91a4f7d9efa39347af8707201e3e3cafa8e8d18ee35ac74d953b1eb23c447b890ee9e23558c727953b1ad63a6c73d8ff51e22502c8ab93ab2a6e1394b2f84332942469cb7a8fce9efb3dfc7f18f7c9d1b32e47464e4d9d363934407869526a63fb47b5800d074a4d8c4ad91d29c9b31dc7268ff51ebe1c1c8078f8f2d7e3d646ff96db1aa6597a726c69528163f8c92c4d539aa6) (ReplayFast.packedGroup 4 0x40fca5589710e1e55748dd8e02aabb55748478f652dc2359c7024d0b9a1634246d69563263656ecafa92db10ee4a849e9931b25b6311cb4e8f129b533fd47af870718ee36a46d6900f1f1e558c72c8ec728a23a34b2f95f5209640fc7979577202e3a4ca5295dd1de63a4c9dc96bb10da362ca424da99b5a558c72c8ec71ebe1c1c98d8da92dda3b9c1c894a52aee4e6482a95da9ad74f4c7af87071b5a558c65a8d6b17fa56ecafa904b1a1634247638fd5294a57747a593431e3a55dc7628f5b1d264ee4006886d18823d949299115092646a4b2692051cfe521492a503f9202280c81f4e17a63636b46d48ec71ebe1c1c9e994a52bba385c7739399074a407e80f93b92aed385e6d695631cb25bb26d6d5631b5a385c91f8fbf235a5764a808ef1196e2bd429d91d32a5e0e947b58f5d101e3afcafa4e17996e46b4a808e171b5932de8d68cb72ac636b472a8eef1de215ec91f90771f7e57649774eefa35a32dc6d695631dde54048d68dad1a6a422a777d31b1dde47baa80d1ad196e558c6d68e552a023bc42bd923f20ee3efcaec92ef18ee3b3429d8cc31ebe1c1cade952f1ece455c8078f591f1e4bda766cdad2ac6395465b91ad2a023bc491f857b20ee3efcaec92ef1d9a3d7c383931b201e4e7a977c53b25de14ec4f98bfd1a12))) (q (q (ReplayFast.packedGroup 3 0x36b4add8ff51b52597c9e98f5f29da492483a55bbab7657d26d4cdad2ac636a47af93d31a1653b484390749b5356ecafa4d0b9a164f4e9e98da91ad6385a65fcdad197e558c72c91189c2f558c6d68e591c2e32d41c89118a49336b4ab192492d8a52ac81f8f3122ad421e8438dad2ac6412ca55903f1e6236b4ab19087209640fca558ec71ebe1c1c8ab91e92aee3a4c9dc8f25001a21b46c592f3290a5af2798cf311a2e359cad650879b5a558c8438f5f0e0e4c6c6d695631d8e3fc4773839129563ff480f83a4a10f56ecafa4ff1a63636b47af870721e63fc484391569a172ff46d695631a16412cadd95f527a6) (ReplayFast.packedGroup 2 0x41dcb45915721e60e44a524c719b5a56ec65e956318e2034c7a5568b87b65a2cae2801720fe240496f4c779b5a56ecab18c7717fa36b4add8cbd2ac6396472e904b25a939765fe8dad2b7632f472e95631cb25164069936f1d0a3d1c7a44c7798ee506c65f923f0722529296ad4a525aa48fc64c55bbaac6)) (q (ReplayFast.packedGroup 1 0x56ec65e8ff52bea23f49c84ff59b5a56ec7fa8c772d0a597a63bcdad2b7632f4ab18e5918ee412c96a4c77aac656ec63b8dad263631c4778857b247e) (ReplayFast.packedGroup 0 0xab18dad1cb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000010000040180011000000000040440000000040400800410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000010000040180011000000000040440000000040400800410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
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
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ _s 39 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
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
  exact peel_all [8,28,34,47,58,66,102,106,114,156,160,175,176,186,208,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
