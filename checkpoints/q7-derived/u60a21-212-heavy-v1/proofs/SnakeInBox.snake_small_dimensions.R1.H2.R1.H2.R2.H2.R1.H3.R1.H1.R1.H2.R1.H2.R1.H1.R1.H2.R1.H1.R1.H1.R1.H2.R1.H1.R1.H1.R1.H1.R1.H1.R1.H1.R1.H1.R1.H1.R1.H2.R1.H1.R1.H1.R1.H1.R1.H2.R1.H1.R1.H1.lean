import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 435857973953)) (.fork (leaf 4489725) (leaf 70926621089889))) (.fork (.fork (leaf 4407727) (leaf 4440469)) (.fork (leaf 46732801122309) (leaf 7129)))) (.fork (.fork (.fork (leaf 4588007) (leaf 4276579)) (.fork (leaf 105015105871919) (leaf 1049843277800703140339202981928))) (.fork (.fork (leaf 51407077454) (leaf 455858856691)) (leaf 55958169)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 172)) (.fork (leaf 105015642808479) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 138003407790235) (leaf 54893079)) (leaf 136904298930377))) (.fork (.fork (.fork (leaf 460020114175) (leaf 134702322573365)) (.fork (leaf 4309317) (leaf 140203907735783))) (.fork (.fork (leaf 4530727) (leaf 140204578824415)) (leaf 455590388467)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55827081)) (.fork (leaf 29138736029701) (leaf 140202833862863))) (.fork (.fork (leaf 139104664330421) (leaf 54319569)) (.fork (leaf 45501833335) (leaf 4407779)))) (.fork (.fork (.fork (leaf 54860307) (leaf 4227345)) (.fork (leaf 437603017411) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 113811198697607) (leaf 127008962797667)) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 123709890961617)) (.fork (leaf 99517816021045) (leaf 70927023808609))) (.fork (.fork (leaf 67626206978075) (leaf 131404458745903)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 64328208916533)) (.fork (leaf 4301323) (leaf 110512261243017))) (.fork (.fork (leaf 50601672770) (leaf 4473337)) (leaf 792339655980340863884071403552)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 113811198828687)) (.fork (leaf 57613155) (leaf 4489645))) (.fork (.fork (leaf 96214717030447) (leaf 4334095)) (.fork (leaf 965653078595662189055595044870) (leaf 33538661785629)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 42414448713)) (.fork (leaf 473846227747) (leaf 35736342732825))) (.fork (.fork (leaf 141304224751841) (leaf 123709622395033)) (leaf 56892171)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 467805692693)) (.fork (leaf 85214097530891) (leaf 16084304263614980227))) (.fork (.fork (leaf 4489613) (leaf 452637237995)) (leaf 58384685))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55530236715013)) (.fork (leaf 122606352326811) (leaf 132506252353737))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 762606125262424593148619816980)) (leaf 67626341195803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 472369652513)) (.fork (leaf 631) (leaf 123709622460617))) (.fork (.fork (leaf 122) (leaf 827006209981051255601953849358)) (leaf 4407783))) (.fork (.fork (.fork (leaf 452503003883) (leaf 37933755179011)) (.fork (leaf 80814775779332) (leaf 135804250415303))) (.fork (.fork (leaf 70925010313297) (leaf 4440541)) (leaf 871577492225609516479488393296)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 140202699579551)) (.fork (leaf 58384761) (leaf 139104664461493))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1143923699357457876775989264462)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 51809779796) (leaf 139104127590573)) (.fork (leaf 57645927) (leaf 132507057823917))) (.fork (.fork (leaf 141304358969569) (leaf 4588003)) (leaf 4407803)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 1064700371882249584611865968782)) (.fork (leaf 127007083520135) (leaf 35738356146207))) (.fork (.fork (leaf 4587983) (leaf 1178595087880760525202285363292)) (.fork (leaf 98) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 1158778375661147563935220793428)) (.fork (leaf 458812007165) (leaf 4440501))) (.fork (.fork (leaf 53205321) (leaf 66524816023605)) (leaf 53942691)))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 5021748)) (.fork (leaf 58399683) (leaf 141303419347177))) (.fork (.fork (leaf 18143082831881) (leaf 226)) (leaf 46843117578))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4587979)) (.fork (leaf 434515632827) (leaf 47380054034))) (.fork (.fork (leaf 99515801968661) (leaf 55974555)) (leaf 53582199)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 85221614641283)) (.fork (leaf 4588027) (leaf 67626072694811))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 132506789404873)) (.fork (leaf 53331750412361) (leaf 4473257)))) (.fork (.fork (.fork (leaf 154) (leaf 931005867666333557036501631032)) (.fork (leaf 1129071441495703231432567619656) (leaf 53331750412305))) (.fork (.fork (leaf 4334095) (leaf 1158785629216065251710269030484)) (leaf 132506789159081)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4522493)) (.fork (leaf 141303419248849) (leaf 4571575))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62129722662957)) (leaf 4473241))) (.fork (.fork (.fork (leaf 54696447) (leaf 136904298930389)) (.fork (leaf 457066963705) (leaf 99517815234611))) (.fork (.fork (leaf 53330676293663) (leaf 139105067032699)) (leaf 4301323)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 476799378221)) (.fork (leaf 4432411) (leaf 66528037642341))) (.fork (.fork (leaf 43756789853) (leaf 901291679798411096616602468428)) (.fork (leaf 4588031) (leaf 585)))) (.fork (.fork (.fork (leaf 4538825) (leaf 757673105447744466510940487698)) (.fork (leaf 100615985488007) (leaf 141304358904033))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 56695539)) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 698225385127853240133640929290)) (.fork (leaf 136901614297269) (leaf 127005338443943))) (.fork (.fork (leaf 118208171532423) (leaf 4407687)) (leaf 663578176264681548157429039108))) (.fork (.fork (.fork (leaf 53598585) (leaf 4522489)) (.fork (leaf 54303183) (leaf 141304224768237))) (.fork (.fork (leaf 58384725) (leaf 55531042054213)) (leaf 87421577486363)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 57731139264581)) (.fork (leaf 4407711) (leaf 4538849))) (.fork (.fork (leaf 49796268086) (leaf 38521659407)) (leaf 140202833862815))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 55990941)) (.fork (leaf 72019286728707) (leaf 57629541))) (.fork (.fork (leaf 40133852274697) (leaf 4522393)) (leaf 473980461859)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4440451)) (.fork (leaf 4506001) (leaf 64328745918563))) (.fork (.fork (leaf 58384665) (leaf 96210421899279)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 95119232573485)) (.fork (leaf 4497955) (leaf 54499815))) (.fork (.fork (leaf 45636067449) (leaf 911196409186092210183895384112)) (leaf 4522389)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 122606218076311)) (.fork (leaf 4211071) (leaf 44531361898505))) (.fork (.fork (leaf 56367819) (leaf 24740957921293)) (.fork (leaf 132505178546321) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4358465)) (.fork (leaf 70926889525345) (leaf 72018481422339))) (.fork (.fork (leaf 623) (leaf 1084492905179650891422031331382)) (leaf 653)))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 117110136316053)) (.fork (leaf 62127843385361) (leaf 53221707))) (.fork (.fork (leaf 70926889525313) (leaf 1247918824308831417896466317432)) (leaf 4325661))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 134702322065461)) (.fork (leaf 24740152582149) (leaf 464584073995))) (.fork (.fork (leaf 140203907735727) (leaf 85214097530899)) (leaf 53332690051153)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 43488321625)) (.fork (leaf 58384693) (leaf 4489713))) (.fork (.fork (leaf 140203773452463) (leaf 125906229502117)) (.fork (leaf 443509318355) (leaf 140204577906811)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 133)) (.fork (leaf 123709622493385) (leaf 46173003905))) (.fork (.fork (leaf 100617059377319) (leaf 137997233135739)) (leaf 53332287332425)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 62128917192783)) (.fork (leaf 56908557) (leaf 136904835915945))) (.fork (.fork (leaf 107211712913411) (leaf 70926084087873)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 4227393) (leaf 13745036271623)) (.fork (leaf 54494462076) (leaf 66528305913909))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 58384753)) (leaf 54680061)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1242968575382764907674482425974)) (.fork (leaf 53332555767837) (leaf 4522453))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 57252663)) (.fork (leaf 911196408632676376074215096368) (leaf 53975463)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 66528306044981)) (.fork (leaf 139105067245805) (leaf 88521357615247))) (.fork (.fork (leaf 4227437) (leaf 4342045)) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66526963769417)) (.fork (leaf 119307280507029) (leaf 461630923525))) (.fork (.fork (leaf 53017886822) (leaf 69825498701903)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4424081)) (.fork (leaf 5014110) (leaf 58384705))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 466060649233)) (leaf 136903762026697)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1168690358751333830316596461656)) (.fork (leaf 68727597867061) (leaf 87421577420827))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 472235418401)) (leaf 639))) (.fork (.fork (.fork (leaf 601) (leaf 70926889590897)) (.fork (leaf 4424161) (leaf 53762445))) (.fork (.fork (leaf 136905641205941) (leaf 53385567)) (leaf 1143928535577245169356555534414)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 40133315338245)) (.fork (leaf 4555177) (leaf 4563499))) (.fork (.fork (leaf 123709085573265) (leaf 475188568873)) (leaf 58383297))) (.fork (.fork (.fork (leaf 55450203) (leaf 4260217)) (.fork (leaf 569) (leaf 4260113))) (.fork (.fork (leaf 68727060930605) (leaf 40266702889)) (leaf 4268551)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 119311441764553)) (.fork (leaf 641) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 100616656707719) (leaf 53188935)) (.fork (leaf 124808194449539) (leaf 871577492225609516479219892256)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 128108608643239)) (.fork (leaf 665) (leaf 4505991))) (.fork (.fork (leaf 105014032031895) (leaf 13745036271621)) (leaf 4596271)))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 18143888220177)) (.fork (leaf 53332287348809) (leaf 141304224686305))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 124808731320451)) (leaf 4588001))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 47830433718279)) (.fork (leaf 4309361) (leaf 125909316690019))) (.fork (.fork (leaf 48051224604) (leaf 43891023967)) (leaf 470758843163)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 136905641074869)) (.fork (leaf 118208171548823) (leaf 107212249784323))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 440556167885)) (leaf 4440573))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 127005875364007)) (.fork (leaf 56531679) (leaf 4268551))) (.fork (.fork (leaf 457201197817) (leaf 100615985504407)) (leaf 26939175854089)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4506087)) (.fork (leaf 4497955) (leaf 85221748859011))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 679)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 4489723) (leaf 1129071441200555326253214793800)) (.fork (leaf 70926620696633) (leaf 51129505521691))) (.fork (.fork (leaf 57105189) (leaf 50064736314)) (leaf 58384669)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 15976151900248694787)) (.fork (leaf 120406926319643) (leaf 55630449))) (.fork (.fork (leaf 94018647187587) (leaf 56335047)) (.fork (leaf 56171187) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 80823165411331)) (.fork (leaf 635) (leaf 68726792429613))) (.fork (.fork (leaf 42686259806) (leaf 4211043)) (leaf 4571537)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 460288582399)) (.fork (leaf 53959077) (leaf 140204578889967))) (.fork (.fork (leaf 53565813) (leaf 911196409186092210184164016176)) (leaf 110512261111943))) (.fork (.fork (.fork (leaf 470893077275) (leaf 58384765)) (.fork (leaf 99517413531813) (leaf 118207768879239))) (.fork (.fork (leaf 140204578660475) (leaf 451026428647)) (leaf 125909315919971)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 55024167)) (.fork (leaf 123709622509721) (leaf 4440571))) (.fork (.fork (leaf 4538769) (leaf 59930430972003)) (leaf 4530727))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 44025258081)) (.fork (leaf 940910596906454227163330347068) (leaf 4465183))) (.fork (.fork (leaf 68725718556701) (leaf 53331750363153)) (leaf 4440493)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4588013)) (.fork (leaf 4325725) (leaf 55040553))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 66527500738633)) (leaf 114912858284231))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 51272843340)) (.fork (leaf 132507192058031) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 58022805) (leaf 131403384938543)) (leaf 24740957888517)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4391281)) (.fork (leaf 96214716899371) (leaf 56154801))) (.fork (.fork (leaf 16079800114231795843) (leaf 55417431)) (.fork (leaf 54876693) (leaf 1262776220732490710621275799678)))) (.fork (.fork (.fork (leaf 55794309) (leaf 47245819920)) (.fork (leaf 4432411) (leaf 58384737))) (.fork (.fork (leaf 453979579121) (leaf 43433863553039)) (leaf 101717107974313)))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 742796666782183246296282071052)) (.fork (leaf 1188499817268455153417153937504) (leaf 92919001325703))) (.fork (.fork (leaf 57056031) (leaf 132506252353681)) (leaf 955748349207967563039883952259))) (.fork (.fork (.fork (leaf 673) (leaf 39192829977)) (.fork (leaf 55401045) (leaf 120406926254107))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 70927023743041)) (leaf 1084509830362490931463398277174)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53332555735073)) (.fork (leaf 4325697) (leaf 438945358537))) (.fork (.fork (leaf 4571523) (leaf 1242968575345848894931856703606)) (.fork (leaf 87420906365063) (leaf 4456849)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 140200551833775)) (.fork (leaf 1228113899115955198964373258352) (leaf 4366867))) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 54712833)) (leaf 96218475782191)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 96217938927759)) (.fork (leaf 101716972740661) (leaf 15971647750865510403))) (.fork (.fork (leaf 123709622493337) (leaf 141304358969585)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 470624609051)) (.fork (leaf 141304358985975) (leaf 437468783299))) (.fork (.fork (leaf 14844279480323) (leaf 1049828770395719859609753681960)) (leaf 4522465)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 54335955)) (.fork (leaf 22541129293829) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 70927023808577) (leaf 87421577519247)) (.fork (leaf 52822711) (leaf 980510172086854270676569718796)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 53401953)) (.fork (leaf 1059748007188411278803332268172) (leaf 4260209))) (.fork (.fork (leaf 4210971) (leaf 4407683)) (leaf 55056939)))) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 8246941245443)) (.fork (leaf 16079734143533146123) (leaf 4424089))) (.fork (.fork (leaf 4440533) (leaf 134702322327605)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1193447346517305449837751713954)) (.fork (leaf 139100905971885) (leaf 137997098901595))) (.fork (.fork (leaf 137997233119323) (leaf 4473305)) (leaf 4358451)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 38655893521)) (.fork (leaf 437334549187) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 4571561) (leaf 139104933028021)) (leaf 1084509830362490931464203714614))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 131403384971311)) (.fork (leaf 792339658304644129070137081888) (leaf 119311441272983))) (.fork (.fork (leaf 55528894341157) (leaf 92919001391241)) (leaf 671)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53746059)) (.fork (leaf 130) (leaf 577))) (.fork (.fork (leaf 54663675) (leaf 136905775440055)) (leaf 4407799))) (.fork (.fork (.fork (leaf 4588005) (leaf 463107498759)) (.fork (leaf 4407731) (leaf 56515293))) (.fork (.fork (leaf 35737416622125) (leaf 85222151577731)) (leaf 4309293)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 35737416605713)) (.fork (leaf 53823291506) (leaf 443375084243))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 84122371432583)) (.fork (leaf 70926889607285) (leaf 458677773053)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 4440517)) (.fork (leaf 101716973658265) (leaf 5021876))) (.fork (.fork (leaf 53330676293661) (leaf 4555249)) (leaf 134705544077493)))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53002939)) (.fork (leaf 11545476112387) (leaf 469148033815))) (.fork (.fork (leaf 136901614280873) (leaf 70926889607277)) (leaf 4260161))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 466194883345)) (.fork (leaf 35736342732817) (leaf 4374849))) (.fork (.fork (leaf 64328477483107) (leaf 101717107974297)) (leaf 4456945)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 440690401997)) (.fork (leaf 52212482138) (leaf 119311307448473))) (.fork (.fork (leaf 450892194535) (leaf 55810695)) (.fork (leaf 58006419) (leaf 58384767)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 62128917192721)) (.fork (leaf 69826572574767) (leaf 58039191))) (.fork (.fork (leaf 132506789404841) (leaf 135805324288227)) (leaf 56138415)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4235779)) (.fork (leaf 935920755438411884356153589818) (leaf 649))) (.fork (.fork (leaf 56548065) (leaf 460154348287)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4227409) (leaf 51129237069837)) (.fork (leaf 645) (leaf 119311441666201))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 124807791796355)) (leaf 831958574674898568059919368264)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(monoC true 29 9 (by decide)),(endC h 62 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70927023808625)) (.fork (leaf 4456905) (leaf 53286355050))) (.fork (.fork (leaf 4407775) (leaf 1010224359954776731096469012504)) (.fork (leaf 70926620958785) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56728311) (leaf 136903762043081)) (.fork (leaf 455456154355) (leaf 62125695688749))) (.fork (.fork (leaf 461496689413) (leaf 29139004497941)) (leaf 4596271)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1010224360840251973481186525208)) (.fork (leaf 655) (leaf 58219437))) (.fork (.fork (leaf 55614063) (leaf 432904823479)) (leaf 629))) (.fork (.fork (.fork (leaf 4506097) (leaf 4456873)) (.fork (leaf 4407759) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 44) (leaf 990405230067978467210733617168)) (leaf 463241732871)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 990414902064898750246649135120)) (.fork (leaf 4506031) (leaf 72019286745091))) (.fork (.fork (leaf 55531042021381) (leaf 99513654517813)) (leaf 439079592649))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 871577492225609515379708264480)) (.fork (leaf 4227373) (leaf 99509896421429))) (.fork (.fork (leaf 4473267) (leaf 1188499817268455151218130681952)) (leaf 74225826193411)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4473289)) (.fork (leaf 101716973494325) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 130303739125805) (leaf 945862961526514563876414799934)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4243757)) (.fork (leaf 4587977) (leaf 123709085573321))) (.fork (.fork (leaf 443643552467) (leaf 57072417)) (leaf 55433817)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57269049)) (.fork (leaf 693292364427837485998026178580) (leaf 45099130993))) (.fork (.fork (leaf 54352341) (leaf 41743278143)) (.fork (leaf 1247920940039705215139034103928) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 141304224768245)) (.fork (leaf 48933703852101) (leaf 125908377215173))) (.fork (.fork (leaf 92918464454791) (leaf 42951385169)) (leaf 111610833232003)))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 452771472107)) (.fork (leaf 100617059360903) (leaf 53328528744465))) (.fork (.fork (leaf 136905372803241) (leaf 58384719)) (leaf 120407194820635))) (.fork (.fork (.fork (leaf 54139323) (leaf 91818415939715)) (.fork (leaf 615) (leaf 29139004465157))) (.fork (.fork (leaf 464852542219) (leaf 16084238292916330507)) (leaf 5218380)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1183547452611514839356069757022)) (.fork (leaf 130303739076653) (leaf 123705863954585))) (.fork (.fork (leaf 48453926946) (leaf 54628696190)) (.fork (leaf 1143928535060736335292688089166) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 54483429)) (.fork (leaf 80823433846787) (leaf 443777786579))) (.fork (.fork (leaf 58203051) (leaf 72019286777859)) (leaf 70926889394241)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 475322802985)) (.fork (leaf 55073325) (leaf 457335431929))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 85218258280459)) (leaf 4342043))) (.fork (.fork (.fork (leaf 4563499) (leaf 4276531)) (.fork (leaf 136905372803303) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 53008689) (leaf 26)) (leaf 132505178595473)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 96218610196615)) (.fork (leaf 136904298930329) (leaf 127007486189767))) (.fork (.fork (leaf 128108608430249) (leaf 141304224751857)) (.fork (leaf 57088803) (leaf 473711993635)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 1228113899115955196763739390064)) (.fork (leaf 52883652708) (leaf 12644987756547))) (.fork (.fork (leaf 4473321) (leaf 4424137)) (leaf 250)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 26941189365777)) (.fork (leaf 458543538941) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 135805190037703) (leaf 4972590)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 139105066262651)) (.fork (leaf 96217938911367) (leaf 130304812884013))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 881482221023039860632889884708)) (leaf 4227357)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 132507191861423)) (.fork (leaf 1228113899115946189564484649072) (leaf 46574649350))) (.fork (.fork (leaf 4292987) (leaf 4440499)) (leaf 35737953542169))) (.fork (.fork (.fork (leaf 52828443) (leaf 4407751)) (.fork (leaf 54532587) (leaf 69827109511223))) (.fork (.fork (leaf 57662313) (leaf 1025081454921766890906921844766)) (leaf 140204444672231)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 136903761928345)) (.fork (leaf 140204713140347) (leaf 56875785))) (.fork (.fork (leaf 4276601) (leaf 4465183)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384657)) (.fork (leaf 99509627953173) (leaf 1105924))) (.fork (.fork (leaf 56187573) (leaf 52642485)) (leaf 1119161876109595754168954421316)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 56351433)) (.fork (leaf 4588017) (leaf 76424849481731))) (.fork (.fork (leaf 476933612333) (leaf 53328528777233)) (.fork (leaf 98416693764227) (leaf 657)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 100615582834823)) (.fork (leaf 35738356211759) (leaf 53025075))) (.fork (.fork (leaf 469013799703) (leaf 68725987057749)) (leaf 131407143362735)))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4227441)) (.fork (leaf 70927023611969) (leaf 62126769446957))) (.fork (.fork (leaf 44964896879) (leaf 50467438656)) (leaf 4260177))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4243813)) (.fork (leaf 132507192074449) (leaf 54843921))) (.fork (.fork (leaf 127008828317795) (leaf 861672761804897222335639683100)) (leaf 40133315338247)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 123705863905425)) (.fork (leaf 95117218521101) (leaf 4243741))) (.fork (.fork (leaf 58384741) (leaf 29140078338053)) (leaf 4587989))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 478410187567)) (.fork (leaf 4309265) (leaf 4555261))) (.fork (.fork (leaf 4522423) (leaf 42280214599)) (leaf 136901614280857)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 55777923)) (.fork (leaf 4424105) (leaf 69826975031351))) (.fork (.fork (leaf 7194383321030331514884) (leaf 96216999387271)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 62129856700463)) (.fork (leaf 53778831) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 131403384741935) (leaf 802244385921482852506127581188)) (leaf 72018749874179)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 136904835915977)) (.fork (leaf 464449839883) (leaf 5218508))) (.fork (.fork (leaf 53926305) (leaf 5014111)) (.fork (leaf 4260193) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4399639) (leaf 56498907)) (.fork (leaf 35737953558581) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 70927023349823) (leaf 4292929)) (leaf 452368769771)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 681)) (.fork (leaf 473577759523) (leaf 96211495673871))) (.fork (.fork (leaf 88521357598865) (leaf 467671458581)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 70925010083873)) (.fork (leaf 58186665) (leaf 633))) (.fork (.fork (leaf 70926889607261) (leaf 51133264076869)) (leaf 46440415236)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1247920940039705221737177612408)) (.fork (leaf 76425118900227) (leaf 454113813233))) (.fork (.fork (leaf 134702591025205) (leaf 47782756376)) (leaf 123705863954577))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 35738221977645)) (.fork (leaf 1119166712108040132263515553860) (leaf 4506057))) (.fork (.fork (leaf 575) (leaf 478275953455)) (leaf 139105067180253)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56711925)) (.fork (leaf 593) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4243837) (leaf 53689057392)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 57285435) (leaf 4440549)) (.fork (leaf 464718308107) (leaf 127005338427527))) (.fork (.fork (leaf 4235779) (leaf 66526963769429)) (leaf 110510650499207)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217418b826505fe0ab4207831d097214ac06981e092131c0425748299052043a415c82b00f1212e045884a909f188c4274835833a20d2483c0730d49241622f81f8920715b419049018186181a47fc3b3029d23f6146802291f71c3c25e48f984b6173247bc385023123d6335842491e70bac04448f1841a161a477c33501a923b614e803491d71b7c24848e9846216ba473c35b01ed23960c2850691c70b1c03148e1816a17d246fc27f0019237638c84c291b719cc21948d9837e14e246bc2f5012920e61c5883891ab048441c48d38ce220e2468c42d1071233e0da8838919b14cc41c48cb894a0fda464c4a5057d231e41c82d3088123161d788389187052c41c48c1851620e245fc259107122f62e5883891770e0c41c48b983ca20e241bc8390aa620da45bc839027e20da45ac83904f620da459c839098220da458c83904c220da457c8390a4a1102456c83905ba1102455c4a500bd22a62228838914f129438948a5894a0d0c13948a389c220da450c03b106d227e3728836913b125441b489b846a20da44cc837004a076a3bcc779106d225e41b84bf03b522562c4883691270cdc41b4891853e20da447c839098a20da446c83904c620da445c5d1106d222641b853b1071221e41c82f7106d221641b80971071220e41b86bb1071220641b86e9107121fe41b81b303b521f641b852f03b521ee41b81c9107121e6180883690ef027441b48758d8e20da439c221106d21c62cd883690df11bc1c083ab0a3a066c30180f10b9218ac436c2e900b521ae2c081e090d320e42d9828b0bb6116c433c00b10cb09b41b4482d905a0ee410548618aca20dc3bc8777107520ce42583890d6a022c1e486e31065218e30d847f072221741e682f110c620b43fe885b04560bfc105826507720c5c0db80dd10c1218e0fe8291041521861b2815490bb17ec3fe885c90bf17ec42ec64b02a9216e41487010f321e5c0d3810f095e20ba42cc8270bee1bdc3ae875b009a0ac431b83490d92156c15086450591215e20383cd05e20a4410548558ce610cc0e8483d8d1e20f4396872f0c6e0d240328312907b209c2fb80b70ab6019431b87330691214e425885307121ad41e4808b1079214e425838901161d5c0e6485188e6212e0ae884f8b6a0624347884d109e1cbc399884a909f213c0f3850d0b6a08cc0c486c900ca1ebc1a4484f816e0c4c2fb88270e5a18dc3d487ab06921b2422582330a192136398873510971bdc41386371093156c2fb484783fa0a441784845905a056c04185c90c06147437986c507222114156840f063a12e429580d303c21ff40aa820b077206dc3fd80dd052e0d942af4845905a0bfc132884101ba06dc1dc820a907f17ec203864b0abe20fa421c2c90691210607f831708a20d9441fc2970ff2055241ec8330f921b8c1a4818900c920ee0c5804e90731a2c41a4837889220d628f82d490671f1c0e687550d9120c617287950a4d20be17288110a4d20b6355882b8cb620a63808248904f12941ef48258b820e5a411c65d072d20861718396903f0efc1cb481d852a0e5a40dc6d9072d20662438396902f05f41cb4815872e07740984813872e17a40984811872e09dc098480f89e21102406c0490881202e37884409013055c2a44807805e1522402c48d0a91200e2d58548900302b42a447ff89a615223fec549039e0c223fdc5490d9a0c223fcc5490b420c223fbc397028202a23fac397002202a23f9c3970e3602a23f8c5490a9a09ca3f7c549061a09ca3f6c549015609ca3f5c5490bd609ca3f4c29308811f9e220802903b51f9622086d703b51f8e220822703b51f86220817b03b51f7e22084f903b51f761b180a88fb7101405447d9831a02a23ebc51301511f5616880a88fa701a405447d18d2a02a23e7c0a90d86179a3e6c0a9043a179a3e5c0a9068e179a3e4c0a90c6a179a3e3c0a907b2179a3e2c0a9061e09ca3e1c0a9015e09ca3e0c0a90be609ca3dfc273070e02a23dec273023a02a23ddc2730cda02a23dcc273085202a23dbc71d04e51ed626382728f6709cc31680008f6309cc0b280008f5f09cc15380008f5b09cc02280008f5709cc24e80008f5309cc11f80008f4f016409847a583be04c23d1c54b02611e8618581308f3f04c439283968f3b04c426b83968f3709ac09847998262074c1cb479782621b4c1cb4795826216941cb47938d3a076a3c8c1f503b51e3e2b481da8f1b19e4184478b88720c223c4c1cb06111e1e29e83088f0b0c241ee85488f0705b418447818262037c2f3477f826218a42f3477d82620f442f3477b826205842f347798e22076a3bbc64f03b51dd620581da8ee71a6c0ed477188ae076a3b7c1f303b51db60ed805708811dae22181da8ed3076c1cc84408ecf076c05184408ecb13ac2f347638dda179a3b0c5e700da02a23afc4590bcd1d762f3856701511d6e2f380bd01511d662f3870701511d5e2f3825101511d562f385c501511d4e2f3837b01511d462f380e300011d3e0ed822f08811d361fe81da8e9714140ed4749858a076a3a3c00103c6179a3a2c69700011d0e22980008e83005c000473f8962000239ec24b00011cee000860f04e51ce600083bb04e51cde00085a704e51cd6000863b04e51cce00083ef04e51cc600082b904e51cbe000805504e51cb6000868504e5) (ReplayFast.packedGroup 6 0x26d428a4a018e2e02324ffc08313fe07dc14484fc93ff06b402d805309fa060422e870a93bb10344ee870c93fb1e0c3cd848107d204da4fdc40f055a0bfc420826493f30d5c2a749f78e1613f24fac45d0ad612e44f9c40f0a560ab4069886303c127760598352925f1d644b4822b063a103c15682ff04ca0c5c4e689eb02d6041422e818106d6257c47b87790afe10dc497821501e2055430d820b10ae250c4ee81fc925f1d644f5816b020a11740c0896904560c7420782ad05fe099418b898d0ef200b430d820b10ae250c0fe882905ca269c49788cd0c4a01fc17c8729133618fc4e049bb915a185c32c8117137613b2498c8ad086e0ea4498803c93af20a40fe82910a3a1bcc2cc8677028601ac01f88fb11ea023429a871709c60cac2338515083217ec48483910a4e11fc15684f30caa275c07849df90ba0e424f8c407062e1db404185c90c06147437987790eb21f2c11586c512160e44265802d0b2214fc427893b0c7e26944f888ad086e0ea449889de93e327c43bc89a5115a0d042fd864b0a2a05541c786170cb2045c105861b0d02138c137853504320a4416d81fd105618340d3807f0c4224244e0852693e315fc3c7883e934b22344d249ef880e0c5c13287590ad6103c15682ff0f9608aa4f6c407062e09943ac81ad09720c7420782ad05fe1f2c11549eb8136263c132822b062e25a420349e99206148a4f3c40f0ad606024dec82b137a082a4cac9950c3525ee1c7897a93cb17b42a8839293c701fc172882908cd278641481fc93bf24041d4803c92f7185c294897b008d26961f0854e93bb20a417288c711aa27741e586250d7a0be419687290c26145c03f89a5138127760d5803c934f231c32689a7125d276e483895093b3082402349d7881a0f541a9807f0166198438649d586ea069c0fe80830eb227543ca84fd0e160c7420782ad08fe0e442fd8515136e08ac17f89bf04c927561ba80830eb2273c156840f063a1c2c27e49b7902a149c105861b0b7e138c16f89b693a70cac29385bf05bd27461ba81a703fa0a4410549bf862e26fc20349cf9346101c18b826508fe0bfc1c8822b0bf626e428a49618b2200b24acc39f12b121460958850931b263400a482d905a10c2420c9611081263e4c781c69317262c22849cd92c20d92498c93103ad21b631386a09367132c4d9802d0c0616442e4886c9303056c1fd89810e62213c19d893b0a060f040f087b3127a24a2417c375105d272e35c8717041527260f089c78782140a4e2c5b913870cf4001497789720d044bb49c18a9e044c15949bf841626f630d8291132926ee17d89550d0126e640982e50416186c20c84e3136f0cac38b86b8936b138c30d49b384ca132c17f802d055a058c32a80f0935f26444d8486f912a12a2487c85d121e082a4d8c15b07f6260439889b107820a6c281886f135d26c60f087ad0f6624a449f86c90312140c3718031067621bc29f49af9276213c29f49858132039c13a497188de0e041d58071093e087c1c885d50d8a00b4379851d0336180c06080f10b9206044b882e9130926b617f82ac935709b423d498582a6016c35e86fb130926a6195882f85be10642df882e934f036c30981c108d1269631f899b92ce266a453c7b9114d268e487820a934314d42bf496992d2082a4cfc36b0639267625c8976933724ec42788430a7d26660e086be932f138c28a499585e20f32499c9330cf9264e4638612908722b4421495f905a10c44af49918d8a1bca4c7c71f131b07b44c5c0ff12c3258441681b693131de4472854f130f22441f04985843605a24c1c4b90a552606177825d03f625be4b7841292ff12e4156897d881e0c724bdc03d12f3253c23d4977835a016a4bac291105601fa4b9c6750b1525c636d8837091125be02885ed01d215441c9830292db0c0c074805092d70a0c080496990260b94423c61b1052211c1e64967882e24fa4b2c52101420f9437c49638abe0e424b0c0dd0c35254e4a984fe92bf0f3430d495d92b20e7c2f6495b92020c524acc43d10a31b3c0b984a705b221424abc6f70c6d25561c6813292a715dc10d49518566153a4a7c26d0c49253619e80da929700f43f38128929322b409649478bda04e42a885dc927f24fc39686370626214c19285210df20f94050867d016217b24a2c79d0579250e23f83910bf6145427186b90e2e0cac4a185271212243c20c840705ca0c5c409826505fe08aa3b4c5f90ed207aa4a1c811102a0b94115882905fe07f41328291062e0bc41e68406928300f42bf47b5872a1ed40eb493f904e17dc05b8853064a148437c83e5014219f405885ec927b245c364493b8d6a0e2419289398a4217b437c80b107ca19f405049378f520d2249ac3c90a5a0732499c0b10bd9247648e87289263249c312492f9202193421b86e6908723042f1484d8e6e210c426492d882e178a495c61f106924a63d687b11079249e1368728924b184c466807e92470a0c16d4921871a0e7248fc55710692476136800a923700c4281829b03c21eb43d8883d024e062441983250a421be41f280a10cfa02c42f649198d6a0f2248bc6e303112146093860b023e214248ac2e5041620a4489c1fd052124464848526921f069c0fe829105e20f3430d490d86561064172490b82b6020c2e486030a3a1bcc3628391080e)) (q (ReplayFast.packedGroup 6 0x7fc003879a92f717ec1c849eb924a049c49f88f711e21d343bc887d0e5a17b4058835511a621442a7895107c206c444883eb0272004c1e1876b10461d9c20448d38f5a1de41aa85ed0622153c05883e110a2224409c83c31012205c3ff880f11a5261e1478986936b161409c491f878e247a4eac0cb0ed528561e388350aae197c2bc83770b06052430283ad11b2163410984750e7e235c3a688750ef21d6443e8a15078e20d42ab865f06ee160c0a48605075a23642c6821308ea235c3a688750ef227544da87930f4e059c1eb81ff0b3a1e0a4dac12701061d644da875913d605ac08280830e9a21d43bc83ed0daa1a0c0b3897b13da27bc4af8969045627fc2bf878f13f60c7438584fc93df23d43ac89eb02d6020c203831704ca27bc3c789dd09720c7420782ad08fe20fc1c849dd835a016c31884fd0e160c74207836b055a0f6c23f89cf05fe132c484822b005a205410a852701e20de44ee49ef880e0c5c13287590106172430189ef13d605ac08281f7051213f24f7c1ad00b627bc318818100a613f42bf870b063a103c156847f05fe132c115861b005a204c40a821505ca275c10549ed81061724301875913da25a411589bd13e21d644b4822b137a27ac0b5810503ee007c3b681ad0cce12e418e840f055a0bfc431826503c2034c497878f108127c602d89f10f1e27f4422861a93fb147437986c511ea1d64420826509960bfc15684f30caa27f43bc87590b220d0429f807f109e24ec31f878309020b8409b89c10f3527f6016821501e210341ea835300fe180438680b313f927c62e4875912d208ac4af88f713d605ac082876d0afe27c430d89f5030210dc4fb831d081e0dac15682ff04ca0c5c4e689a7042a03c407781550c2e14a427689791281269e18e840f055a0bfc1328317131a15fc3b6802d10ae07f441482e5134e22dc49849f1937a1db4497870b09f927b63ac80830b92180c28e86f30ef2101c18b826513da016c4f7818113e208543e5822b0d8a0bfc4858391055a195407880ef0c5614fc427893b0c7e26944dd885e92f721d43a6877907da059c2f2876d01061d643e5822b131e05ac08281f709fa1c2c144831d08ba06b4207836b0302016c15682ff04ca263418b898b080e257c4bd805306fa1bec2bf802d0f1e085414b80f1115e20e4343861b0416250c1bc876911fa01744a982a892f70c5c203895f139a21043b6878f02aa25ec2bf49b586ea273c156840f063a1c2c27e49d58e9a21f43bc83ad078e20d42ab85790ed60d444ea4a158f9608ac50a89b50e9a21d43bc87930f4e059c1eb81ff0b3a1e0a4dac76b09f60fcc1a886ad0352280c1a5834502ce23dc04981bd0f4a049c4ae82c3123626d41e081e10fd61fb43f8885d12e20e444d749b592ba1de40c18950942b28544da878f14161d643e5822b136a1e3c41583c103c21fec14b8a130a3a1bcc36283910ffa157c4e68154905721d43a6877907da059c47b86d5024e2574161891b08de0e044c0853f0eda1d643e5822b0e5a140c0c18967127e266c13784db04321af42ac832d105626fc13282ff055a103c50b850312ce266c13782190f9624fc4ae81830daa186c3b689810a7e136c35e832d10ea1d343bc83ed02ce23dc41585590586246c3968a0d00b60ba42e486030a3a1bcc50c807d13b528663ac822b0d8a0e4442f83cd05e20a441054a17830203042b5851d0b921bcc174805b142e08244ed4a178eb21f2c11586c50722186c42f83cd05e20a441054a0b86ea282c1ba87590f9608ac48783910d8a1bcc28e8a12941707841e08503141528563a6877910fa1dac15d84fb06a207fc356859d000e1a4c3ac879b024e0dd44d187590f9608ac4ae82c3123611bc50489010172170c50a839110ba07841e081830a9d285636286f30a3a180c12b84fc9417049c4cd826f0432156449f896713462574161891b08de0e043ac87cb045620fc1c886c50de6147430180c10b9206041748a0d00b5284e3018a1192ba0b0c48d846f04ae13f24edc3550621234e3ff8779118e234c4ed8612941b260429f872d019a0d541884925931217b4058824110a204e2415c77903fa20ac0d38829124926d6093876d0f961cb44ae8981058614fc48d88ad118226d4156840f141a0ba402d8a11140a284c3fe8617022e19640f081d7078209bc2818219127e15645054a1392be2574161891b08de1d643e5822b09fa095c301851d0de61b1442f839094232574161891b08de06042b5825709f9249648482e51022149c46389511382241c4924a0f8fd61fb42764a0d8f9626d4156840f063a1c2c27e4a0b86aa0c424dac95d0eb208ac3bc89cf05fe218c1ba826503c21b5418b83c1080e2734281818312be266c2bf872905f218940aa82fd03560a8c4838950940b28142bf4a098eb21f2c115895d0586246c23789810a7e23041ba89a30f061e145048375139e0ab4207856b04ae13f2504c181140e0ba402d8a090afe26d4379851d0c06095c27e4a09915a014c1d484fd03ae095c26d82750c061af433a851d0916026437986c50722217442f86171376011c07788c8940f0dd44e782ad081e0c7438584fc940b014c4984a0393a20bc41e6861a940323cc39349b586ea27442cc8677028601ac29a89b510260b94105861b083200fc1958a00936b08ac36283910bf6) (ReplayFast.packedGroup 6 0x164c4528003038216e426d86bd09fe0dcc39084b7010a04042ac89eb11de257441f82c3123611bc1c083ab0eb21f2c115847511b61d3443a87790e5a17b4058835510a20c44492834b04461b5435681a90c5e0abc0b386570d52261c0de8a03080e0c5c4d98a10930f0dd41aa8003038216e4115846f07020eac038849f043e261c301851d0de61b144d18407062e132c016892f00b6281c174498786ea0d5400181c10b721724174805b041224bc01685d51346217a492c8e9118222b43bc8925130e26d409c88b111660f0c037890310121ac43ff81150f0a007423b80bf00ba042c3f0882294231b14379819b136203c4454806e925f189c2c886a09047208c20449eb93d6280c497865910be2842497c9eb14061d643e5822b024e2574161891b08de0e04109858d130214fc46088ad11ae178c13782190b2624bc16b88a510ba0e4436286f30a3a03042088180925f084c2c688d7125e275c4f58a0308ea1f4442e8a108fa3049c4c0853f118222b42f18003038216e4137821907e202142ac85931406101c18b8375034e257441f82c312361f2c3a688750e5a078445283c10a061d6411587790bda02c41aa885106221f4428e86f30d8a0e4426585fb0a2a26cc0b3862f0d5a0d2c27a89250f3a186c2a784e30d72261c4da813911620f0c0cc806f0416205c481862711ea1c5c064802d08ce01fc1d3889b10dd26ce2658093037a00b44d9886c925f27ac093892f12ce140c1e081e113e22842497c9d713d61d643e5822b024e2574161891b08de0e04109858d130214fc46088ad11ae178c13782190b2624bc1ba82d7082222940c080c10a3a1bcc362890f072124be10981270b1a260429f88c111ae22b42f1826f04320b6c4f583750eb21f2c115895d0586246c2378381125e15843ee89fb0fda1fbc1da81810182243c3ea49fb8b1a049c4c0853f11ae1f2c3ec8213118222b42f18003038216e43e9819911521a844ae883f04de08642ac859313d60dd4161891b0eb208ac23a874d10ea1de439681e1114a0f0418885030fa2249428e834b0de61ab4362862f0722273c4d181670bf60ab4203864b081e195418b80f109960854016859100b60ba42e4856b030201f40aa492f8426049c2c689810a7e230446b88ad0bc609bc10c8003038216e404282390b2627ac1ba895d107e1d643e5822b142a236c3a685ed0a9e24bc072822303fe06a42ce8007040a0abc3cd865713f6049c0f088a50782140c05888510b1a260429f8355018a1e7c1ba89a3080e0c5c3ac89cf042623043e5822b08ea1cfc46b8753141212ac15585c31426147437984f30d8a132c01686270d4206642db823d116223e41a989b50cde15ea497c7790426049c2c688d712ba20fc2a789eb0eb211d43a68875125e23c44208127130214fc46088ad0bc609bc10c84db0d7a0cb41f88721010a15642c983750eb21f2c11589fb11ee1de43e5812712ba20fc4c385ed0eb208ac161891b08de0e041d58071093e087c33b814300d6186c01f821103c222941e083550a0602c442881390786082c12f89ff024e257441f854f0ef225441f088d305da1e7c064882f0aea01fa420c16707ae18bc0ff86ad000e0d3c3cd80c512a2093c2e183ea925f049c4ae883f0426163446b854f13d61d6450a84750e7e236c3a687790cae12840ff859d000e1e6c06289510b8628224f8c375121d28463ac87cb04560e4436286f30a3a180c50849d78aae187c41a47d58a3a0e444c847d789c6063a3e8c46f0702180c06085c903020ba4066805a93f7243c1c886c50de6147450948d3824e257441f87cb0e5a078445283c10a06234a4f5c12712ba20fc3a688750ef221f41f683510daa187c0b388350aae27ac3d387a50ed6032c4a849eb942a236c3a684f70cae1b541f68213024e16344c0853f118222b40ad83fb08ea235c4f5850307820784494818910660c9429086f907ca02844c489fb0746178c13780030432070404285b913ba1f443eb88e30b0a22c40cc49fb82b60fec494818910660c9429086f907ca02844c489fb034a27724fdc9810a7e230445685e3000607042dc826f04320b6c0428929031220cc19285210df20f9405088750e9a1de40b387590f9608ac4ae82c3123611bc1c083ab00e2127c10f815b07f6218c156840f0fde1fb4478846f0bda15442ee854f13f60a3c09c85ad0b0a22c427e819904ae1f542b58571030127ee2a787ef0fda23c44a883e103620bb444881390b5a1614458819900de189c3ea802d0ae217540c0885d0ad626f42e489fb00fd20fe0ad863f030624fc1e087ad03c127763bc85ed0aa2177409c8987930e153a4c4c9890bda154412085dd027127ee174847700b527ae093893f05ae235c109858d024e266c13782190e4202142ac86d5124a259c4c0853f118227fc46b82130b1a1b5443a874d0ef20fb40b38a1511b613dc32b83510eb211d44f588d704261634093899b04de08644b387cb0daa249426d86bd065a0fc439080850ab224fc43a874d0ef20fb40b388f7130214fc460872d0f3e234a4f5c79b000e07fc07581271336136c35e832d04de08641f88721010a04042ac87cb12ce260429f88c113d527fe093893f0f5a1d6439685ed01620d5442883110a9e0314147879b027204dc1e182e1101212043ff87850f0527be0e2840893db))) (q (q (ReplayFast.packedGroup 6 0x14fc45685e3135a000c0e085b91335275e10c87210ffd266e1aa86a0935b23d4315847712ba26b241ac0830b92180c28e86f30eb208ac3628407062e099426582ff055a103c18e84b9035a016c287802d106a18fc49d884f133614fa41ac2cb0a9d281650287710aae187c41a4a058f9628144eb81270b1a26c429f884f127627c4041874d10ea1de43ac887d0456263c0b5810503ee246c50183ed02ce13f44f9863f13a9246e4f88083080e0c5c13282ff055a103c18e870b09f928163e58a0492bf041c3534a0593e211d43ac822b131e05ac08281f7140a257c3bc875913e2020c115891b14061b544eb81270b1a26c429f884f12762784016896112fe18fc1a0854f137a211c4d1807f1212225429380c507c1281602d81ad051213f24afc74d142a246c50188db09ee195c25586a912bd246e4f880830eb208ac203831704ca0bfc156840f063a1c2c27e495f92be15fc3ac89f1010608ac4c7816b020a07dc109847511ae246c20782ad05fe099418b84fd0e160a2422e81ad0302281402d49b1936227c423a898100b606b43ac89690456263c0b5810503ee0a2427e49b193e211d44c0805b035a12e418e840f055a1d64203831704ca0bfc3e5822a930327c40418981136225a42fd85150c3e20d42ab877110ae285446d89b709ee1d3432b88f110ba1f3c3e6821308ea235c4dc8a0f04de09d410c86750b26026445289d910bd215e4c085fb0a2a215c4db49618eb208ac4c7816b020a07dc4f984fc931309b42f049b18eb227c404189b114061d3430f88350aae1dc443a877907da059c4c4822b131e05ac08281f7024e163410988d710fa27840168591133625fc4ea84fd13e618fa4bfc61f106a285446d875913e2020c50184f70e9a155c3b886570daa08ac4c7816b020a07dc10984750e7e235c4bf863f13e613f24bfc61f106a23c42ab877112fe153c30f8835115a155c4af87790eb2218c4e789bd108e24242938961018a15fc4a889c10752241c03f81d709b61ca400182750d7a0be40e086750916189426c8099046e029c377880b11a223224bfc2ad081e0c7438584fc93e71c2c14489f3063927864c682ff055a103c18e89e090d708ac4c7816b020a07dc00f84210c3a21ac295886312fd266e49f899b000607042dc892e908f20441728847041525864b0854e936327c404187590456101c18b826505fe0ab4207831d0e1613f2497c355125d261e2888222929f253c2f04961818a170c4a849d58daa0d443d287a713aa25424c4c759045626244b08a02931327c40418407062e099417f82ad081e0c7438584fc935b18ac2c880f1005a19544c689ac937325a420383170b2200b4265847f055a103c18e870b09f926de1ba89b70f2a26e242bc969080e0c5c132809b02d604140fb89810bf6145430d84e30c96204c4f88083142a084c23a88d711b61d3443a877909ee0fb40b38093042a0f1c17288351052155c0fe87710cae23c425586a910ae03c410582910a6a15fc4c4805b035a0a2427e485786d6246a4f0c70b09f92816502880d0c360b944f08856941f210c32c885e92c3263c0b5810503ee27c40418a15042611d446b88db0e9a21d43bc84f707da059c10a83c7106a155c3b8865711e212ac354896112be246c2bf840f06d60ab407882ff04ca0c5c4e6898900b606b414484fc931322b431583a903ae09d433a8099008e13f4385815508ba185c0c049618106101c18b826505fe0ab4207831d0e1613f24c0c9f101061724301851d0de61d641c886c50f9608aa4ecc11713b125a630d83cd12d20bc2492c52b01a52776141808492d320544b4491b93e20c74041870b09f925a64b487950a4e082c48488338522069c0fe483f862e27340aa495d8e4e26f444f807e93e327c4165812712ba20fc2a749f193e21dc42ab861f106927c609389f110661ea43d8891a93e31eac3d9891b939224fa419c1270e5a20cc20b86370626214c19285210df20f9405089670a060f040f081a50eb21f2c115895d0586246c4eb883f02b60fec4f886d513b927c623789f107221b14379851d0c06095c27e48339066249410981270b1a260429f88c111ae22b42f1826f0432164c16b88a4924b20cc49249eb86560b7c20c85bf106120ce50a89d7024e24a40c48833064a148437c83e50142084c2c689810a7e230446b88ad0bc609d433a8099000607042dc826f043202144f5895d107e0b0c48d815b07f61f2c23a874d12c2218c156840f063a1d64115846f07020eac038849f043e230446d84f70daa195c4c488f100ee1aa44ee88e30b5a13f42c2870b11620ba40cc805b0c4e283c01683a90baa261c2bf496193e2049c494818910660c9429086f907ca02843f687eb042616344c0853f1182235c45685e304ea19d404c8003038216e41378219010a27ac3ac87cb04562574161891b08de0e041d58071093e087c50a847511b61d341c885d50d8a1bcc28e86030b920ba402d896112ba0b0c48d87590f9608ac1c886c50de6147430185c905d2016c2378381075601c424f821f0baa20fc4c0853f02b60fec3a688750ef21bd415786ad035218bc11181671312277447185ad0b0a24bc458802d00de08544d849618cae23c4354896102d1261e4af885c924b28544eb81e10782140c10981270b1a260429f88c111ae22b42f1826f0432) (ReplayFast.packedGroup 6 0x21744db495f92be049a53dc12703f60972418c127064a0e22492c1cd0a7e10ac19d484f839a14fc296884e922f073421580d8906720cc105498b852e08ac4c5891692c7258c14b498d845600b44c682fe933f08ac18b891693232644115486b90d6087c11549bf81e226fc4cf4829905211740c0484983c213f4424828912491cee0f0805b0e76199c069495983c2153c4188958930707844c180d293e727cc03f498f931e0f6c1a94a7989e60d4a399c4fd00b6212439947a989fa016c3d4870b05d129de27e870b010520fe41f825709f91f5e30d87d702a920b630d857f105a0f324cbc9970c3529d63258154939b27340aa49f9805a0c5c26549c7938e27e23b5c51107e61daa539c511058129c628882cc8f070fa4240878294df0fa40bb4a6d867a11b40684739867a1a3439c4a6b867a08ea45cc26d00c222e2534c26d032d299e13685d294cb027c3654a638d461212452c39b02462292530c39b0cd11f4614180190fa1205e14183f1102d297e141833101a120ae14182391055297614185590e71296e141837294b30a0c08d4a57850612da4fdc46b040a27ea3afc46b03261d7a445c3f5001e222a4a2c3f502fe25124dac3f50c5e26d252ac53f05de0cea529c53f0d6a213a4f0c6c909060a8407d49378d92120c4f0893694a315dc31e8816949f15dc34488b88fd315dc1de87e8949b15dc23c88a4949715dc2d84a498aee122a523c72b13f5291626e89448f3704dc3cd4a43844a222a520c3510ed528fe2ca89b4947b0f5c4da4a3b87da26d251cc3670ebd28de18c87d0946b03b440b4a338452205a518c08101a11ffe2f887fe945f18443f44a2d828619da515c5c9010528a617780d8904f0d7c4134a278c8a209e16488268f9f24043e7494b87ce236c480843700ea252a4b0c90112c1289648086e69447240424b4a2192020a8a50fc8fb048523be4778326943b23bc2b84a1b91b619ea4edc8db0875286646d85da941b1db43194a178e9e0d62415c7610b6d282e482836e935f24142a2497191e616a24a9c8fb0b75250e46e806e907323ec1b649bb91d60aa24d2c8eb02d1242e47580469263237422d47398e720c424bcc9050df92506482843e934f241405349f791ea10d24fac8dd040d211647d814c93fb23ec1d8482f91e604d2469c901017127fe48083a0908323ec25d4a1391f60082504c9010ab91d4e3c285d68fab236c32b49fb8f3e15ea3eec8ef0a6122be457805c921f23ac276486d920200f2437c8db02511f463cf87029193225c46448238fe623dc32049b58ef2059a421c8e11085259e4828966940f237445a48ab8f8222aa4a2c89912891da6480876892a325441584a11920208da4d9c0f10caa180a497c8dd0876002c13c826d067a0da41f186a10fb616ea464c04f033e0f824dcc8a91371244e42683c9122607ec09348e391c61612396c8e30665255e46d82cf03de10ea496c8ad11c2061c4964733851206b249bc44b03ce0c4c49b87330e5e255a49bc9370e59257e2a085a3056e257a39dc01f109307dc414c105137f05ac4c7c98f013609944df81fd10520c5c424840692b325642f6491784ca0bfa435c49f00e20eac1c0883f88de1ea63d482c3107d217607a89c7938e217442b886a9093215c11549c792d221723d4c0310a060a6c3d4493f927e140c1e087b303c124fe09387ab127d1ea648481e08f631ec44e387a88f631ec40f047a9824e1ea449f48279092209a4cdc80b13360f22405c80b122e1cec39789c090171cdc4a886c893831bdc41e495192a22704054865104e527064e085e70b8e02a24e0c0010cc609ca4a8c9511382000420e82729383179c12980a892a302a4081827290bf24140ea484d925206243d987b109261b8c322884d0d91214e3d6872d10a60c940934a0f91fa1a7a4dcc8f30fe21fac07088d10b511f362b784171277238445688db1276176a3e7c8db0016189421d81ef007926de223826690af1e643cb89a29097212c0e647bb8f761ef4204498191ba06624dec897018a1dbc0b849878ede225c2e182ab0aba05c44c382cc90a302c4428497f92e604f245ac51b116a1a824b0c791096a18641d049e18dc610024eac6ad09f61daa48dc5990de526c628e860292eb25d4105499b8eae244c06385210df20f94050867d016217b242ec407062e099404d816b020a07dc00f84210c3a160429581e10972217418e8391081e11fc156472d816e0c4c2fb86370e5a209a4d1c9a3135b211c48848318782060a4b6c96d0825244e12e852d0399216e42d8913041524263d6893f024d20a640a8813034e20a44848830907f25642f6495d867a09e249dc91d0bc520ee3bc876f112a0c6c41d4967860e22dc33f4a03915a178c48e88548e8b23743a282069257155c49548358c7e153a4f9c1a708cd28163e5875913e2020c1158a05131e05ac08281f713e613f2502c9f10eb208ac4c7816b140a143c3b182cb11be049c2c6821308ea1cfc46b8875106a280c0ec896700b606b425c831d081e0dac15682ff04ca2634016854f0c7e24fc49d884f0a7e25741aa86a10b72070400188ad1276213c29f81d71086201441f495d91ea085c0b1895d01e1259e3ac89f101061724301822b11ae1cfc23a82130b1a049c50288351406076428787630596237c43a854f0c7e24fc49d8967109e)) (q (ReplayFast.packedGroup 6 0x249625a8a448fcb1f944ef896910c60ab44be89e507f629dc0ad4977842e25d24adc78f019e256a409c77710251f96426896d126923761d4859111b926b604987911489204e4498812959b2b344d687590f9626444d8883e935b277c4ca89d1135a247c4b48863055a25f436a89090fca277c4bb896910c60ab44be8909134620d453b815a8fcb278441a8a7702b526b64ef896910c60ab44be89ad0fca25b44f283fb14ee056a4bbc9ad067e2ac2566c84d159a24d44b6847f055a25f44f283fb14ee056a566cacd0e2a21344bb8935124a277c4b6899513a21b543eb8aa91346224c544876f12551f5e4d6833f156127863b78893151125de0af89ad935a1d644bb87cb132227824d6c84d126a25b44bb89ad02b60fec4f248458efa1dec422497792ee277c4b48863055a25f4484883514ee056a3d9c7b30f5a1f5a4bbc9df12d2218c156897d132a274436a883312ee2ac44d187e3108e29644138a1f07f629dc0ad47e393be25a443182ad12fa213449a896d13ca0fec53b815a908f024c423891f0fc624424bbc9df12d2218c156897d0c4e25dc4948a7b12da27941fd8a7702b525de3138acd0e2a213449a8917124a209c4ef89951066274436a87750f4a25d44b689e507f6056c4b48863055a25f40dc897715591e9644a88c91512244400d8846935b11fc156897d14ed27864d8883e943f28a44f28a1e934b1fb43f588d71349296636a87750e9629645444929932a274436a88330eaa21343d98929145229544f0887111261dd43a58a3b151223243d289ac90272b245444aad92d2218c156897d132a20cc46b8775155a28b44e5896d10261b5444981b911922a244ce89111592211c416801b075225d446188dc959b26dc4af4817932226c240ac3cf08ea05ba3ebc58d0fad278e1bc82850c02278a46ec7ed0fd623744dd4813955a28b44e8892f132a27944ef83fb02b628ac4d88991102620544f54a0f8e961d5c3aa87b30f5a1f5450a8a0e8fc71dbc0628a868fcb213453d815f14a929664438a3a8fb720cc3cac9150f2a244251bc76f0c122a1a498c911121923764c28a808e870dd41d3824f1351268e4ef83a7049e268a42cc7d50b1a1d0c42c4a1f92da29ea507c743144d209e3d989290f5a278439887350e6e209a558c7fd15611f5e2728a26955b242448d886b13622ab2551c88115451d163a2808f02dd28b651687fd0fad207e0d287f6941b1f243e38a4c94cf1fe44b149f7908e101a42bc857080d238646187f694d319643fb4801851e2a12554c9c713c921563f388c10b6621540058865155223042d987e710aa002c4938a81100224841a68a690e46292c47081a509aa24ac2fe82810cb20e8c4fb8a67141a200440f881b101a20e410b8591141d28365068649143e236c3f988a90056237250fca1f06722b3a533c8c1124e2a044008a6710ca296c4988811141a19240a383a9146e281c11687da92631fbc49187ed11de1fac46089271502262453489ab10ca24c44008a6914b21f943f187cb102e20744068acd1172095441588f900861bac50749319002296c4608a071262269441b87cb045a205c4f4881b101a217c50749f79182249c540880113ad2b3e3e58816946f296c51b88a904aa2b3c4fb4a3793021acc3edc7db151e28da567c47110552b36440826d03760242565c83114a61a444254ac98b8605144d64ac79062212a562c48f021a190c4608ac304822b1255ec7b11392266c55e8ab7127e24f44e08ac712662592563c83113e2212a562c843116209bc4ee88e29587105c4608643150627144c0484f94f6213a55fcabf10852b064e58996957f29741374abd923224cc4b28830926b29ec49a4abb91861ed255cc8c312592ade39887350dee29fa435c7cb10d52ad630c8a988fa31f4415a895295670a1452249eb86ea27aa558c9cd13f12abe4998964955b28ac489492f925e272a555ca7b0eb2213a4b7c7591062212a489c15b13920fec4b789128f5f1ebc48a4a0392da260c5014aa98f821f0c4c04a178f321e5c4f1c9f313c61ebe4088910926f24dc3d78483092603ea3d7c7ab0f5e20f2501c3fb13c9244e3ac891290d329ec49a492f8f321e5c1ba89a88eb71d6c3ac8a7b0f921f1c4e08935127923ee47d8627125d237646e886891c323845014a27809a0d2431b86c90542289a413c04d069218dc2418039104d23ae44b828f07c127661ae88eb13b11d4e43f851100121d4a3a3c7470a2200cc50b4aa791020fa4273849893271e7407386af13252a9644086a307a61262551c28305e60242550c88108d6010424c4a9f90fe0fd42678752953b1e742bb832d13252a6e2bb853701212a6643f812f0ea52a5e3ce820113252a563ce807b13252a4e3ce84691325283623e8a0c916b057c46e850b06aa22d2548c90308292a3e48181a291d323a43f68114951b239c2f74a8b8ef623dc2e74a89912e013a543c89705652a1644b81708feb225c1f048f991f21fd42134a83915a23842f1494991c225223dac8e1115a1ed2540c8e1115a075a3fbc8e1115a0e523f9c7f311ee1422476c7ef11da1fdc0e14a7f809a0d2431b8493144d22ae43d85770a0222aa53ec87b07f222aa453c74f02a2229a465c8e70fd6232a457c76d032a14623c2c7850aee13fc457485d8f0a03cc45748518bda214409c49b78bda) (ReplayFast.packedGroup 6 0x2172492c7911249219e2b9841f12cd23ae43787e711d51cde277882894ff228c3c785d90f4b033c54c486b89a22ad24d8c8c11501200e20d82ab1411217e42f8803134d257e1bf88c5134d278607e89e0932f061c20b8948956b1e3c44e8ab4945b13644d34937901624da50fca1f104d2ade4cf8995080d20f63d8893f107a2adc4e48aae9237246c5168991132e25ea4dbc715136e257a48dc91b136228ac435891392261e9239ac7350e621bdc39b8a7e94e729cc13e4a038eae280c43447f18ff227324c9c76f12de259445d88c3128e285c147899293df012c4f748f386ea23cc4f988110fe1200644888009303158c4f5493b912224ea49cc93914a520de41b8980947f28fc3fa47d1814a1f4443388da947b057c4434939927220c23fec76f0ff9243e4a3896494230bec1ff830507522844077890e93832adc4e049b58eb226d451e834b159a2a22420c9b510811ffe55b883c9243002c49089271292045c3ff48138ade21ba46dc56f13b51f4607c8591140d27b612783a713d9284617d890b13b21ffe00e87fe904b2724557492d82be0d5402582d71182221c20b892d0fbe09bc4b5882b104a10223f9c8bd091e26023b4c4ef0ed125fe3cc879712fd23ae17e886c92770a3c49d88ea907326cc454898094f323d44d882ad049a0e9453c89b30dba22a44a1493d882e2a0a55bcab70e6e24f24b9c7c90f8e2adc41e47dd80ee1f7252ec6ff14b9286e4e8899490bb1c243da895510b9264e05d8a8491e7243400d89f2910325ac2044745891e1d1254dc88115352abe48c8aaf1061210e32184171085289e37b8a268fe3044c4e947fd912223aa3a2c24711c525a63218355082e25a45034a5d84122972425c83110951d3e3fa893b89be2a12443c50b11821f3255bcab71279266e4e4899b126e24644998965106124de55b89368f4b24e44b7499188fe0ab44be883f14ee26c43e5899112de25944e489328faf00dc41b88a910462a52423c44d104d296610a8a3a934722c447148178b662a02512c8991481220e1bc82ab11a52216442888314811fb63f689098f9624223eec58309de1f72420c31f10811f3e47188b1130128fe5318a3e90ab16cc42a87cf144a2a0a4abc5b9140d25fe34c864d1261237646088dc944b17f41d18a2512fe276a3e7c955124e083c00587cf12ae28924d4c375028a170c4d4490988fe0ab44be890914ee20fc4898816959b05142e189ec92d3271442148dd8dc223723d7c833049e0e9c3d747ed9256277c3f6896910c60ab44be8a7702b62b323f6c9df12d2218c156897d0fda29dc0ad47ed8fda277c4ca89d10daa20cc484884d07f620d44f289a312da2964423893494b3277c4ca89d1121221341fd883513ca287c4b6882714b224d2566c9df07f627944b68a7b0fda26544e886d510662b3442989651212213441a876f13461f5c4f087a5051e22344438935128e29544238463034a16cc51d874f12752a7640688cd15391e963f689df132a274436a876f13462a223ebc7ed13be26544e886d513462a1a3f2c7e51065249644d89248fdb2ac44ef896910c60ab44be890912561fb43eb883514ee056a3f6c9df12d2218c156897d121229dc0ad87ed10691f960f881910f292aa655488328fdb1fb447a89df12d2218c156897d14ee056c1fd89e512da29ec41f892b0fca1d5c3aa8ab1132a274436a8179106621343b787a512ea0d0427482170f5226cc52a887711261d123f6c7ed13be25a443182ad12fa29dc0ad83fb13ca118c4958ab112121ff43f689df12d2218c156897d14ee056c1fd89e512da118c53d883f15622b34484884d0a861fc44ef896910c60ab44be8a7702b6242441a88f315621fb42a187e513be118c495899513a21b544198acd0ede1e944ba89930e9e286c391813d1242292c4b9834d10721fcc406814714211fc64d987f114aa20d449589df132a274436a8833159a214c4b2876f0f4a224c4ba88c90fea23ac48888e50fa2251a3fec82d0ee61ff441a896d14f6236c4ef899513a21b54419884d0f4a204c4ba8a55118a16cc47d47fd92561dcc41f89df12d2218c156897d132a27442f287fd0ff623c40ba80a513ce1ea4277895b139a258a3f8c9df12d21fc43f588a90fde0cbc1a6897112a6235419c8a328fdf248446b89da8fdb24ac3f28ab113be25a443182ad12fa26544e884f7159a24243f687ef0f5a29dc41f815b07f6287c4f28827141e25b43b88a7b143a277c4b48863055a25f453b815b07f627944b68a7b0fca287c41387570eaa2ac4426874b102a1ea42c887b28e97277c4b48863055a25f453b815b121220d44ef896910c60ab44be8a7702b60fec4f2896d14f624ac3f28a1f104e1dc43a5899513a220fc3d687570eaa2ac436a8833159a1e944948975132626cc4dc86151332269440a87a8943b20b403b89e701ae104450e8923056a254c4bb88348f671ecc52a49778fca2ac44ef899513a21b5441987a512ee24a24c9c9d110ee28ec47b81bd1072245431c880d119a264a3d6c7e511e21eb44ef899513a213dc4958a0f138e287a507c8270ee2283a3d6c92b0fca277c4b48863055a25f44ca89d109ee1dbc5078a1f07f629dc0ad4a0f941e209a554c64d0d321e523ebc90713be26544e886d510661dbc3d28a8712ea03140f889108fa3071419c80c90fa1)))) (q (q (q (ReplayFast.packedGroup 6 0x24c44ef80e50696167c537888b113a1fe23a9c375139627cc44a88f3123e1dbc53389eb0e7e24b45658a8891770dd44e589f3112a23cc44b8a670dee21f4398891f140624bc45d88c10ea603941a5859f0e7e1d7c537893110ea222c44e87f88ea724241ba89cb13e62254479876f132a0ab44be898307f62004544894712ca2b2a39fc375139627cc486889b14ce1bdc11187f90f261cfc3a9488b911625e435b8aa0947b299c20b88d715051f1e3e387f88f53242453386f7132a0ab44be8a770f52272455e899b147a023c49c47c793a21f1c4d0891f112e1dbc53384170e8a1f1446187b504de249c00589cb135229943b389310556031437b8995055a25f43c78987141222243498a9f09a21ea23b3c90912d6299c16b87610dee247c4e88995055a272c1ba89eb121a012c3c884090fbe1d9c4ea885b141223c42778a75076e297c3db807d10de279c51589ee93ab21f43988a03125e113c349875f0e9a2752532c9d1139629944848991123e12cc3a288c314ce1f143da826f12d627443e389a10fc2272c4d489270016270c2dc89dd115a1dbc16b8995055a25f44af88c7126228bc0628a770f52229c4e481870fa6088c538885b11e20dc44ed833f13f129964f5812514e91f4e4998965123e1dbc5338801150e214446f87f315951f8648489cb1352299c20b891f0ede225c16b87610dee21f43988995055a25f4501892f0eda1f843f387d3081223fc504844f0d26100c3af8a650e9a27540658a8711be0b2c3e68a7713351f4e48487e714ce2654156897d0fa61f3453b89ef957a266a3e3ca670f8a230c3da826f12d6105c16b89cb0f8e1f8440689ef13d51f1e4c08a670f8a230c3da8955041e274451082fd14e91d164848995055a25f43a28965126629dc4e44745932a0ab44be8a771212264453386f713a22b1c43a874d106223f44ca82ad12be272c3a287c7134222c453386f70e621daa458c99b132e061c4e18955124e16e4107800b129620fc4f388b113f21d0c0c58329011e294c1aa88c114f2210410a815f10711d164ca82ad12fa1ea24c0c981139522c62a1833f11b51fce12087f311621d124d1c9910596062c565893713f20d543e84a67932a0ab44be8a7714cd21de1bc8a088f8b27443328a748f831f043e28a4e917b18643fc494593a2045c53a476b92122654156897d13060fec4f2896d14f628a450183cf08ea2542450c22314e20d2c4e589a9123e1dbc44b87911412080c3fc887f11421dac3b28944946f07a451b4a6792121ec449f88250ffd216e4ff878f0ff11f1e06787f88f9324243e487c71149260628b89808fe31fc44c8885b14cd1fe64c889d10ff2257c4b1499593a224bc48d49c194f629544e048ed939a216c3f548ef934220b442d87ea8f7f132408487bf11dd2a9e3cf89eb13951e66398872f0f3207a40c58a3892e721a4513c7c90f8e1ffa50bc8691381243e48788308f4322243d08a849583064446688c5042e217a3fcc9d10ff229d2501c90913a224bc48d82ad12fa280c40549c18f921f1c4e04a6792be299c53a49319022274c4e547978f961e5c3cc893090270ffc409497b92f62b044ba8a171235262e4c887f912c6262c42d895e94db1bfc1048a6c930f24044c347d1885e142c3e847cd830e1f3249dc76f127525464a88a268ebb1d744b947518ea22a9a550c75115412a6e3e28a9a8f7f1efc4764a7592f6265453a482d905a101a4afc995080d26d63bb89b4919f233c4af4745917a1d12441c7731105296643b8a58935b0a144d64ab38f222aca400c76f10012a7628b8a9c9287268c4a147c38f861f1447147f18fd61fc44c548638fd6101c48a899492f725ec4c8c9091321211e1d4884693bf225408989bc903f22ec40f49099212277c43182ad12fa29dc0ad83fb13ca25b44ad8a25105a1fec50f890913be218c156897d14ee056c1fd89e512da21345578a25105a1fb42a18ab111f620d23f6c863055a25f453b815b07f627944b6884d155e1fb45668834943f287c3ed89351562237440a87a88fdb24244ef8863055a25f453b815b07f627944b6884d155e2894416899512561fb446f88c110aa2aa441a88fb1561209e0e28a50944b28944ef8908944b24ac4268aaf10c60ab44be8a2514ee056c1fd89e512da209c41a4a25909a2abc43182ad12fa29dc0ad83fb13ca25b4512890910c60ab44be8a7702b62adc55883fb107e118c3b98995106621345578a1b0bca1b543f688df10a6259446085b3106a2b243e785b31182218c15687ed11be25744e189db102e23c40ba88fd0ed2279a3e7c5b9035e20044a38241034a16b43e74a25959a20d255bc3fb13ca25b44268aaf11f620d2423c6e113611fee3fd896d13ca0fec0ad8863055a25f453b49358fda213453d89351452211c52a48278fda213453d893514520b2c41347db8fda213453d89351452143c4134acd909a29ec5668a548f2b20cc2b185170f2923ee3f688fb10991f2e3e587db156d267e3e5899f156e27dc51289d092371f2c55b498d8f9611fc4c6885713f1262e3e5898a9343268448d492f925e246a51ac7cb146928ce3e58a3294a31f2c52849b7936e245a3f5c7cb133d272e4e5891a90c71f2c431495b909a1d5443447fb909a1d5c43448fb831621a2566c7ed109a1a444344a2d938628b242ec8c3119e) (ReplayFast.packedGroup 6 0x29d440e881b0cb228b433288e109b6270c26c8ac111562942516c6651212230c2748a2c8f771d143b982ab0b862822535c4d9000a29ac53087bb0f862292567c80d159d1ebe3d7856513411e8e49587f30f46239441289590f622724448876f0fea2a14483885104821e8a428c85100961f643fe87e70fbe270c4aa89270b7228d40c388df0ade002c4ed8acb12d22b0c41b87d708c22a5a565cacb126625923efc843159624cc4b247a3904a25643d889c911221e8c3ef883d12561ff63fe88df110e2b2c4998964907b24ac41e89c910a220944ac87b111221e8c3ef891310ea237c2b78a4f0d2224e428589dd143121d63f9876f11222a2443a87f4912322444f888508f4725643d1892b0ffa237c4e4892b12b21e8c41387b106aa22dc41287b10ade1d3c4218abf04de201c440474f8e9e1eac4fc88250f621f4445b856f108625a455f826f047a25ac52b882b11d2009c20448278ffa2b2c4998964916f105c3d84837916e20da3d5c92b0f621eac37f89cc8f571fcc3d1895910021ff43d5882d120e20943d8856f12b2209c3f987b1104a237c2b789c912b2277c499897512ca2ae446184db04de270c3e68a4912d613643f3840905fa275c56588cf10b9209e4af879d003625d455c84db04de25ac41384088f571fcc4958801028a170c4afc7ab12bd1e8e495883d13921ec44ac89130f461fcc3b788511266259443a8a8911be2b1456547a38fe62724499896512b21dbc3fa88df10a21ec45628aca90eb250c065876f10fa225c527874d148221d406287a30f361d44521878d0f051d3e3f98943107a27243d8887d12b2225c412891312561dbc49d885113e21d3c06280cb149e21d43a6818b10c2290451d8a890f4e27b43cd88af0ea21e3452149f1912624e40af8ac48e9f1fcc3a74825907a209449b89f11392293a41ec6f710792196432897d10520ab43f5877d0f021f724bac97512bd24be3ac8868940f190c4608a0712791dd63f983610ee9280e30c87f08f5720cc48a89108e5b15cc39647a592861e3c26887a4953723340c889a694ab023c52a4a51918622b44a083b70ae629444638a9a8ec3230c5348a0d09b5268e4df8879132225f44df82ad11461fac3bd8a00928b09c44a147458bca250a4e8c683128526460ec894290cb151c4a147f38daa250a4e2c1791285247627b894293d7105c4f54813923a204a3ffc4370f7d24fe4c689070e0a1f5c4314a7392fa29da3cbc9430daa20cc4ba89df12212456408891493971e5c4e54993939622344c9497f92fe272a4f1c9e313951dd644a877515112a362ef8287010e2a345398a8a95272a4c51048ed8dee20c448c88ed14a51ec63d8893f104a1ffa503c9c5140d23b62c68936944f20c448c8a268f730edc0f889668fd321cc04980670e9a28ea465c8bf01922502467c8cf08ee038446547bd8f7a1ee43f44a7591da29d24a6c41f11da29d23fec9430daa1ff2503c355140d2a4e4a68a9293bb135400589dd10ca1fca484c8c314d1200e3b9880292432424490483d921220f2508c909142120964848824941b242450648a592122292424c909109127e64fc899093af24244eb473b92121cea526c9091499299e4848848939324244e4495992122562527c93312ca2b1a54dca9b149d250e484894314ce0b5c4e884170e8a25141ae894904de268c4a28a67082e0d744a4826f05ae274414c8a5d14e9268e4d1835514ba29d24d1c99113461d144a28a67082e0d744a489c309b2255413784db115a247c3b787610dee1cc43d589d112be272c501892f06ea2a8c4c189a912121d144a28a67082e0d744a48927001609bc4b582d7132a0ab44be89cb13a6299c4a2841706ba25241378955041e27443cf8aa714ea203452d82d70412297417e815914be288428b8a9093a7274c02581c514ee102455e87df13360c1440949a9934226a445e89f3118624c455380c5055626f446388cd01ca088c5318a4f0ebe29c443d8a7d0e9a0f544d389af0322206c48189f913f61e644da83c511a61e1c3c289629263299c4e889cb13a629d41048125076e28c24a1c94312b12afe3218abe92872654156897d14ed247648e899693d70d744a447858d0e1e124d1c9090e8a2514533841706ba25244aa820f123e1dbc4e88995055a25f44af89cb06ea29dc4e488251266259456389a313d62514533841706ba25244e185b904de27744e58375111a224c44a8891127227cc428835508ee09044a149eb93d6242448f89d11262031453386f7132a0ab44be8a77139224cc4b28ac710ea1d344af88251346251420b835d1292136c3b789cb147e23dc46488f313522a744d048c9921227444af8a670dee2654156897d14ee20944e4893312ca2b1c4d18931123e1dbc464859f14de21d4062874d147e23dc1a580e5107e251420b835d1292136c44b887d13960dd444589f3153a26844c3878f0ff127ae4f5890d0e862af4544899b114226840e283051446260439f498392122654156897d13060fec4498891121e294a3a1c99113a2257c4e589070e8626a44fc89a10da20714511488b932227444988995055a257c445888f113e22744d989630d0e203c3c247459212225c3b08a670dee21f448f8995055a25f44e583750e8a1f1c4f988f3112a22ec51e87a9124e29dc45389c91266259456388750ea6)) (q (ReplayFast.packedGroup 6 0x297447a8a828f7323dc3f8898d0f7225944c68a750cca24244e184d91186247c49988d110920fec41a893b128e15cc4a089af120e1dc407089e11556253253dc8c3141621244b2893307f620d44f28a7a8f7326fc1d288a294bb13a454d4a7b8fe229d44b6866514f629743dc878911de2a043b887f109a229d426d89c312aa2a7426c820f13960edc360894112ce288c46888f5137e268c43c899113ee163c4c6821714aa206a540c8d7150129763f88a750cca134452e8a750cca29a43f887a5111e270c4aa84d911121f9c3bb8a9494bb23bc3b88a5d09b62a744e583b70d82201252ec8d7150122263f887a5111e1e3c53a89cb076e25044838888900b270c4aa84d9041e2504510888f0eda2a623bbc7f1120e1dc40c888ef131a1ddc3c787b906e227fa541c9bf114721e409d88a313212a065408805150528a65148a7b12da279442483fa92cb259452e87331232289c37b8831011e294a48cca0b14ba1ccc48f897d055a20c448c8a2712de210c26d89c3149616e44768937125a0d540af88b50f962b0c4548943042e208c4a64943944e20c448c86431086270c2dc88ed126e22d447a815f06aa2b0c493800b128623c44be82ad12de246c419892d1222212c4aa820f04de1fac4ba89e3105a2b3c2a187f31296263441485550f45208e4118a9c91db289c23a86f694bb282c4be82ad106224645138a750412297449b891f0dfe227c47680f90b220d5431382d70e72255a476c8ed144d297651386f710960c8c4188a0b12fa0ab43f88a7514ba294c1ff896f0fd6247c37f87d11242289c37b8a0b12fa0ab44b787eb0fe220c453a8a5d14a6212c48f87d10dfe1d343bc887307fe082403387e914b228ec4af8863137e1f9c49c891f10fa1e3c3b9888306f20aac5208465078a1d0450480cb105225d447e8a47071e0f54481890b14be165a49cc82d12720bf4436820f12aa2582490c98d067e24844ed47d191e20294182898d105a1fa43c7888312bd2976513896f12fa0ab43f5884b0ef20d54191815f07fe1bdc52e87d109aa194c4c688db116a0c1423b882d12ea18043a049619006265a4a6c7eb11de25344c647478f1e1fac3dc897b123e1dcc4a687450e8e257c1228960929b1ee41b88a8b0f1e1fc2545c773110627fc142895e93c7247c3b987b912f61fc43c7874706e2278c4ff4747923620cc3f5891f0ee61ee443f886b0f1e29fc3a2895f122212d44928a090406267c3b2874704fa2a2a3dcc0cf0fe128ce1738a749537270c26c8955153628cc3dc8a748ee3145c2b189ca913f2404477889f131a282c3b888f10b7a1aa43998829129a03340d087ff12aa2aea3b8c84907f627944b6898d0dee1dc450a858d158e213c4b28933106a259450586f70e921dc449d8361128e1f54123848f08ea23642c18abf0e660334414485f91a2038442f8a7492031bdc4c68901140a1ebc3b884ab142a2b1c4b28933109220d2502c7f10dee1d244c684ab0ee228543c788d3158e259449983770faa0d844248834913f25ec4c6889f0636299c502489f931a25ec3ba8849140920be43c889f105d24e62948a74942b1d2450a850f0fa9281637b858d140a20d44608938940b1bdc5028ac712ca20d449949b191ae26c43f9c1ab14e9200e08b8a74945b2344516493f92f61e5c00d891493fb05142e1895e94ef21a449b47418f1e247c3b9887d156a18643a08a0904062902539c89d0c3212d44a2494382be236a3d1c7a3128622a44b7868314e60ab44c68a77137e085449f89fc8fd31fa44a147458e8a200a400c7f310011e863f987a0924b24944a149df8fe6277a51bc7f3146d21ae4358942956b2ad44a14a7f94fe250a4f0c7f313c124ee3f9893a94b329644a148838e8a220a4d6c9ad12852a6654c894295672acc4a14a3b9476250a505ca770f451cce39987a2948f291c4a14a439486250a522ca4512852906520894290771fcc41d49618e8a2582543c7f3150d25164a28a0a950b1fcc5424991932228024e2c9c513e920be4c8882e91a71d1446949ff8e8a27fa504c74514111f5648e87d48ec71fcc4a1891f0eca1d8c5438a8901962212444c7450fe6250c48f876f112e21fc504811104062a1452088890e822a6240dc7a30da2150c3998475126d1e763f987af13c11f9e3d187e710221e74406881b103a24ac477877314ea2b044c688e10dee1bfc4e787450f462384560898d14ea24ac40687f111de1dcc3b682ab11060de4478837108ca282453b8733105223f430c8209071e06844bd87bf12aa24224e7c91112be273c4b78965109229dc49983fb13ca25b449788650f4623c41b884ab10261cca432c8650fe60fec2b78187127a27443bd877d0fce270c49384d90016286446f8845142623d44f188c310bd24f649e89931069219649b88650e9201f40d0875915560d5455f4759923a1d644db864710b1204e49b8117102523864a18ac1131a29d440687f111de1e743b688e10e8a24ac3b9878b10920fec4f2896d0eba21da470cab512f6196433288e1141a136a3aec92f0eb921de3f5895f055621da560c745101a1fc4477892b0f3a20443b68ac112f618644018911139e1d6452889430f461fc440688ef158225ec55a88e714ea1bdc435813b14ee1ccc4df82a5022e08241ae89eb130a26ea528c97312da279442483fa9583) (ReplayFast.packedGroup 5 0xc1441a831b10761dd453b4a69913a1cca514c1ab14e9230644e8a75118229d45348a28918314a43994a69841e25544608a68945329d417e8795113a288c3688732946728cc51488c51442085c54d89b09443288453a8a3309b2270c4844a2194ea0bf45148a330f2a2274510896514521e54462885f131a29d4519892b1266227410783cb14c2208c4e583b71196259c23b873b07f620d449d89469443288440689cb076e259c23b8732945322743998a29131a28cc3ca86d1149628cc514898d06821e54312898912ce26ac3688a751012235c4854a4b94460bf453a4a29945229d2411ca4b104528a64b28a2914661e544958933113a262c17e88f70e5e1cc44f2896d0e66282c42488351276251c45f8573095a253c4be88f509360f544c789bf114625444e08a17099a1a4443888931389253e4a78867094613645368a6a91ef21241fd48a3914628cc3ca88f70ef6163c43187e7119a2a4a4a7c79514ea272c17e87e7119a28844a789a692ff25fc46188ad118e1f9c40c87bd0f822932398c73113ca25b2398c7310eaa285a397c72f13ca25b2397c72f0ead25fe505892b12ca25ec4bf891b0f2a23bc501889d12661e4441a873b0f2a23bc48a87eb0f2a23bc3b9891b1066280c48389ff14121d143f889cd11fe13bc101895f122221fc55a882911322494410899f0c2e1d043b28a8d100619645398a31111a1fda48ac78f0fe11fde4aa87f68f231e5c5428791122925fe4b2879511de25ec483893312fe25b43ad8849106a225c3a087f092ff279442483fa8f2b1e544f2884907f520be2ff882e8f2b24ac3ca896d125e1d744bf889f126e235c3ca87f30eba15bc4cb8955124e083c005889d14ea23ac18287328f2b25944bf898d120e24cc48d8795123e2aa444a8849106922564bd891b112e22543cb8a37127620ec48a8869142e226c39a880b10fa28e4552873d14852aa64b689e510920fea4bfc97f1552246a3abc757142d22763f8889d11de1cb44b687470e5a25b43f88a7b0eb6246c48f889d129a1f944778a7f14ea28b44df8a0a8e8f25ec3a3886b0eb51cb64f2884907f52a163b9889501762a140888a08913b22744f2884907f5232e25688cb117e128c459872c913b22744bd8a3314ea29ec37b8760913b25943f88933113a15f4436876d1532212426883fb13ca25b44ef883490db29d40d5886c93bf247c4ef876f113a24143ad891b0fd624fc4af8793148a1d8c50b486d94ea1964436892711ae2522436c9650fe229d42be889d05fa24cc3128a2110da241c134898d08aa251444a8849106929ee4b68a7b141623dc53a86651212230c3f887b91536))) (q (q (ReplayFast.packedGroup 3 0x2aac0af8477140d1eee4fe87730f762824545895f02221e845598423150d297e1c7861714bd2a6e1a08a9a950b29d4477892b14062a1253aca75145219644a487950dee283426d494991ae25223caca7514520bf43ca889d14d2263439986d11446083c4aa89eb0f9129a6534896d13ca21241fd4a6994d228a453a8a3312f622743998a0b12361dfc3bd8aab0eba24bc417858d041227ac4df893712aa284248dc965109228cc4bd892b1266246c40888630e0a225441a481192ca2124519892b126620443cb883494d3259442483fb13ca25b45348a291182263453a82fd146625ec3ca892b1266211c4aa820f1446) (ReplayFast.packedGroup 2 0x11dc1ea884f138226fc0c5874d14b11eee4958a7511de2a144bd88031186207c54d898d0f7609bc0d289fd0ee625544e688f10ae6234c52f873692ab29d447788031186207c54d898d12aa0bec4e184d909b6215c3f889cd0f12219c4ec897312fe26b443147eb8fd61d7449789eb15362634480879d126e)) (q (ReplayFast.packedGroup 1 0x24cc44e8733141621241fd883513ca2a144b6897b1006230c3f58965150a25ec4f288c3100625b453a88ef125627f44008947103e2a6c4c689e10f76) (ReplayFast.packedGroup 0 0x141625f41568a7511de25943c787f092cb259453a88ef1256)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001001040182049000000000040440000010040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001001040182049000000000040440000010040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have b38 : plus l z d 38 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
    exact eq.mpr (j16.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,76,102,106,114,156,159,162,169,175,176,186,192,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b96,b102,b117,b121]) rfl
