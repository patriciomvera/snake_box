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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 135805324288227)) (leaf 4571527)) (.fork (.fork (leaf 53565813) (leaf 657)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4538831)) (leaf 653)) (.fork (leaf 99509359501333) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 66526963769429)) (leaf 87420906365063)) (.fork (leaf 4473267) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 66524279119897)) (leaf 136903762026697)) (.fork (leaf 4424105) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 51132727140421)) (leaf 68725718556749)) (.fork (leaf 53330676293661) (leaf 475322802985))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 72018481422339)) (leaf 53332287332425)) (.fork (leaf 18143888236565) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4243741)) (leaf 4522491)) (.fork (leaf 131403384741935) (leaf 44025258081))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4538845)) (leaf 51533949)) (.fork (leaf 52883652708) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 478275953455)) (leaf 53331750395977)) (.fork (.fork (leaf 123709085573265) (leaf 140204577906811)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 85221748859011)) (leaf 4456953)) (.fork (leaf 70927023825015) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 127007486189767)) (leaf 439079592649)) (.fork (leaf 58384725) (leaf 133))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4374849)) (leaf 4407803)) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 124807791796355)) (leaf 124808194449539)) (.fork (leaf 44535388905489) (leaf 4588013))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1208304440598833875863278780520)) (leaf 473980461859)) (.fork (leaf 119307280507029) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 767577834835439091427274276902)) (leaf 4473241)) (.fork (leaf 4235779) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 57056031) (leaf 56515293)) (leaf 55827081)) (.fork (leaf 4309265) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1025081454921766890906921844766)) (leaf 66526426767385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 109410601984131)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 460020114175) (leaf 135804116164807)) (leaf 4596271)) (.fork (leaf 29138736029701) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 35738356146207)) (leaf 127008023060679)) (.fork (leaf 64328477483107) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4465183)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973494325) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4473337)) (leaf 54876693)) (.fork (leaf 4210971) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 54696447) (leaf 35736342732825)) (leaf 136901614280857)) (.fork (leaf 58399683) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 72019286745091)) (leaf 436126442177)) (.fork (leaf 56187573) (leaf 4587979))) (.fork (.fork (.fork (leaf 49796268086) (leaf 57432909)) (leaf 62128917192781)) (.fork (leaf 397601252055) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55974555)) (leaf 136905372803303)) (.fork (leaf 47834058006599) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 42817151055) (leaf 64328745918563)) (leaf 4555235)) (.fork (leaf 437334549187) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 438945358537)) (leaf 4292939)) (.fork (leaf 50601672770) (leaf 478410187567))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 130304812884013)) (leaf 35736342700049)) (.fork (leaf 35738356211759) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4374837)) (leaf 66526426865737)) (.fork (leaf 457201197817) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 58039191)) (leaf 1084509830362490931463398277174)) (.fork (leaf 101716972740661) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 141304224686305)) (leaf 58383297)) (.fork (leaf 641) (leaf 4571551))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 127005338427527)) (leaf 472369652513)) (.fork (leaf 940910596906454227163330347068) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4440541)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 67626206978075) (leaf 473711993635)) (leaf 172))) (.fork (.fork (.fork (leaf 4555263) (leaf 4366867)) (leaf 134705544077493)) (.fork (leaf 4456905) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 136904835670185)) (leaf 58006419)) (.fork (leaf 1134023806189555049689116655690) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4587983) (leaf 57629541)) (leaf 87421577486363)) (.fork (leaf 140204713140347) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 48722395174)) (leaf 4587977)) (.fork (leaf 469013799703) (leaf 55777923))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4440501)) (leaf 85218258313243)) (.fork (leaf 105015642808479) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 14844950634499)) (leaf 87421443301511)) (.fork (leaf 4407767) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 66528305913909)) (leaf 141302345441489)) (.fork (leaf 635) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 70927023743041)) (leaf 141304358985975)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4473257)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 99509359386645)) (leaf 95115071070253)) (.fork (leaf 95117218521101) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1084509830141125496230477217846)) (leaf 136904298930377)) (.fork (leaf 95115071037453) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 400822870753) (leaf 132506252353737)) (leaf 55433817)) (.fork (leaf 136905372803273) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 55237185)) (leaf 52822711)) (.fork (leaf 4334095) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 69823216607263)) (leaf 34637770743823)) (.fork (leaf 4211023) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 48338679)) (leaf 931005867666333555936184696888)) (.fork (leaf 4211071) (leaf 437737251523))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1188490447982663666200514658400)) (leaf 440690401997)) (.fork (leaf 54532587) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4522393)) (leaf 5014110)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4276581)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 136904835915945)) (leaf 64328209031237)) (.fork (leaf 130303739076653) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 76424849481731)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 4571545))) (.fork (.fork (.fork (leaf 50976825) (leaf 464584073995)) (leaf 4301323)) (.fork (leaf 6425) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 841863304062557166928214507588)) (leaf 58384717)) (.fork (leaf 42686259806) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53332287234073)) (leaf 4505997)) (.fork (leaf 85214097530891) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 51675545682)) (leaf 469282267927)) (.fork (leaf 113809185431687) (leaf 48990863402))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 51129505521691)) (leaf 141304358985919)) (.fork (leaf 80823433846787) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (missingC h 20 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 39058595863)) (leaf 53778831)) (.fork (leaf 866625127531762202371785605150) (leaf 681))) (.fork (.fork (.fork (leaf 4276597) (leaf 55040553)) (leaf 599)) (.fork (leaf 4407711) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 67626072694811)) (leaf 4260161)) (.fork (leaf 53008689) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 450892194535) (leaf 18143619751945)) (leaf 57269049)) (.fork (leaf 139105067245805) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 35736342749209)) (leaf 57730333810761)) (.fork (leaf 55528894341157) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 66528037642313)) (leaf 4456945)) (.fork (leaf 46734143692805) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332287299657)) (leaf 85214231765019)) (.fork (leaf 4588017) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 53017886822) (leaf 70926889590881)) (leaf 4538755)) (.fork (leaf 24740152582149) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 100617327796375)) (leaf 35736342732817)) (.fork (.fork (leaf 4424177) (leaf 980510172086854270676569718796)) (leaf 4276563))) (.fork (.fork (.fork (leaf 467537224469) (leaf 127005338443943)) (leaf 53942691)) (.fork (leaf 4432411) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1163730740281207899548793618518)) (leaf 1143928535060736335292688089166)) (.fork (leaf 575) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 56367819) (leaf 53762445)) (leaf 1129071441495734758279361364040)) (.fork (leaf 130) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 466060649233)) (leaf 99509627953173)) (.fork (leaf 822053845287203943693542834188) (leaf 4235779))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4587987)) (leaf 70926889394241)) (.fork (leaf 4538777) (leaf 403910255337)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1218209169838954549289179250796)) (leaf 4358525)) (.fork (leaf 141304358969569) (leaf 4260175))) (.fork (.fork (.fork (leaf 122) (leaf 437468783299)) (leaf 812149115899509319876720771140)) (.fork (leaf 455456154355) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 48934106603545)) (leaf 58186665)) (.fork (.fork (leaf 58384665) (leaf 841863304062557166928214392852)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4571571)) (leaf 250)) (.fork (leaf 128108608643271) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53286355050)) (leaf 123705863954577)) (.fork (leaf 4276565) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 54843921)) (leaf 4268551)) (.fork (leaf 70926889525345) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4588003)) (leaf 134702322458677)) (.fork (leaf 100617059377319) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55450203) (leaf 4366867)) (leaf 4440493)) (.fork (leaf 655) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 92919001325703)) (leaf 4358463)) (.fork (leaf 4489725) (leaf 4456873))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 140200551833759)) (leaf 1183547452611514839356069757022)) (.fork (leaf 792339658304644129070137081888) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 136904298930391)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4374801) (leaf 56924943)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1124114240803434059977488121926)) (leaf 131407143362735)) (.fork (leaf 4325697) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 62127843434573)) (leaf 4407783)) (.fork (leaf 127008828317795) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 140203907735783)) (leaf 54680061)) (.fork (leaf 4276533) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 58384753)) (leaf 48934106603603)) (.fork (leaf 1010214688548219814063071363096) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4489723) (leaf 88521357615247)) (leaf 671)) (.fork (leaf 53332287348809) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4358445)) (leaf 822024830477183337389646970892)) (.fork (leaf 45636067449) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4538769) (leaf 99517815234611)) (leaf 476799378221)) (.fork (leaf 1228113899115955198964373258352) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 43891023967)) (leaf 645)) (.fork (leaf 42334217707533) (leaf 460288582399))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 46734412161093)) (leaf 452368769771)) (.fork (leaf 4227405) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4489713)) (leaf 45631544647683)) (.fork (leaf 14844279480323) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1158785629363652716749034913876)) (leaf 822053845287149898848545570828)) (.fork (leaf 473846227747) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 109411541508227)) (leaf 70926620958785)) (.fork (leaf 647) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 57285435) (leaf 4555261)) (leaf 53582199)) (.fork (leaf 56908557) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4292891)) (leaf 135804116164759)) (.fork (leaf 128106594902153) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 53332287348761)) (leaf 38655893521)) (.fork (leaf 51138609226) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 53385567)) (leaf 122606352326811)) (.fork (.fork (leaf 107211712913411) (leaf 4227381)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 140204578889967)) (leaf 653673446877058986333161201670)) (.fork (leaf 120406926319643) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 394513867473) (leaf 44531361898505)) (leaf 4587989)) (.fork (leaf 464852542219) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53332555702301)) (leaf 125909315919971)) (.fork (leaf 55530505150469) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 990405230067978467210733617168)) (leaf 464718308107)) (.fork (leaf 141304224751841) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4227393) (leaf 5021876)) (leaf 56138415)) (.fork (leaf 931005867408065628105368862776) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 4538849)) (leaf 629)) (.fork (leaf 68727060930605) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4292987) (leaf 1228113899115955198962762645616)) (leaf 54335955)) (.fork (leaf 437603017411) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 7 15 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 16084238292916330507)) (leaf 127008023044231)) (.fork (leaf 1119166711812874212685653246020) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 52271319)) (leaf 4596271)) (.fork (leaf 4489693) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 66524279136309)) (leaf 425253479199)) (.fork (leaf 70926889607261) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4571523) (leaf 836910939368709853920291733522)) (leaf 110510650499207)) (.fork (leaf 871577492225609516479488393248) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 134702859460661)) (leaf 911196408632676376074215096368)) (.fork (leaf 4391295) (leaf 58384695))) (.fork (.fork (.fork (leaf 435992208065) (leaf 443777786579)) (leaf 455590388467)) (.fork (leaf 99517816021045) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 141303419347177)) (leaf 4407799)) (.fork (leaf 127007083520135) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 44964896879) (leaf 123709085573321)) (leaf 136905641074869)) (.fork (leaf 72019286728707) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 931005867666333557035696324664)) (leaf 54303183)) (.fork (.fork (leaf 4489697) (leaf 4407779)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4571575)) (leaf 990414901474535384244131266576)) (.fork (leaf 96210556149775) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 61027123585067)) (leaf 140202833862815)) (.fork (leaf 1247920940039705221736103870584) (leaf 4227345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4309347)) (leaf 58384669)) (.fork (leaf 1223161534459014884902752075886) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 119311441764563)) (leaf 4440531)) (.fork (leaf 113811198697607) (leaf 4440451))) (.fork (.fork (.fork (leaf 50419701) (leaf 62125695688749)) (leaf 53331750412365)) (.fork (leaf 16079734143533146123) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 454113813233)) (leaf 4342043)) (.fork (leaf 1143928535577249675705230868558) (leaf 4424081))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4309321)) (leaf 15976151900248694787)) (.fork (leaf 69826572574767) (leaf 13745036271621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4473305)) (leaf 57645927)) (.fork (leaf 92918464454791) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1049843277800703140339202981928)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709622509721) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 119311307448473)) (leaf 4260177)) (.fork (leaf 911196409186092210184164016208) (leaf 55990941))) (.fork (.fork (.fork (leaf 4342099) (leaf 118207768879239)) (leaf 35737416605713)) (.fork (leaf 69827243729007) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 57072417)) (leaf 4260193)) (.fork (leaf 57662313) (leaf 42414448713))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 43433863536647)) (leaf 40133315338247)) (.fork (leaf 935920755438411884356153589818) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 461630923525)) (leaf 55958169)) (.fork (leaf 22541129293829) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 55614063) (leaf 136904835899561)) (leaf 132507191861423)) (.fork (leaf 615) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 100615985504407)) (leaf 434515632827)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 33538661785629)) (leaf 55024167))) (.fork (.fork (.fork (leaf 47961801) (leaf 53331750395921)) (leaf 111610833232003)) (.fork (leaf 136904298930329) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4522495)) (leaf 443509318355)) (.fork (leaf 68725718556701) (leaf 53401953))) (.fork (.fork (.fork (leaf 4456857) (leaf 140202699514015)) (leaf 4227357)) (.fork (leaf 58384761) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 140203773255855)) (leaf 569)) (.fork (leaf 4358513) (leaf 4522493))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4342101)) (leaf 4489727)) (.fork (leaf 128107132035209) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4211019)) (leaf 1158785629363639204299945443412)) (.fork (leaf 66526426865689) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 58384741) (leaf 110512261243017)) (leaf 4243739)) (.fork (leaf 100615985488007) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 7147429601283)) (leaf 99517413531813)) (.fork (.fork (leaf 4276601) (leaf 50042823)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4538837) (leaf 139104664461493)) (leaf 1049843277800734667185996464168)) (.fork (leaf 52212482138) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 66528037642341)) (leaf 4530727)) (.fork (leaf 44) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4407775) (leaf 125909316690019)) (leaf 4309293)) (.fork (leaf 4432411) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 50064736314)) (leaf 98416693764227)) (.fork (leaf 1242966761957119472988094644342) (leaf 56711925))) (.fork (.fork (.fork (leaf 4588005) (leaf 1010224360840251973481320742936)) (leaf 74225826193411)) (.fork (leaf 136901614297269) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1178586625400023222798062420060)) (leaf 461765157637)) (.fork (leaf 53332690018391) (leaf 4522489))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4260113)) (leaf 43488321625)) (.fork (leaf 80814775779332) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141303956250849)) (leaf 68726792233005)) (.fork (.fork (leaf 56548065) (leaf 52631811)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 673) (leaf 70927023808609)) (leaf 47601309)) (.fork (leaf 47111585806) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 443375084243)) (leaf 53554823278)) (.fork (leaf 48051224604) (leaf 51714195))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4506057)) (leaf 4522465)) (.fork (leaf 593) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1049828770395719859609753681960)) (leaf 132505178546321)) (.fork (leaf 4473321) (leaf 399212061403))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4260209)) (leaf 871577492225609516479488393296)) (.fork (leaf 11545476112387) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4440571)) (leaf 53330676293649)) (.fork (leaf 4325729) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 4506083) (leaf 4276569)) (leaf 96218610196615)) (.fork (leaf 4342093) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (missingC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC false 10 20 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 101717107974297)) (leaf 457066963705)) (.fork (leaf 453979579121) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 48319692832)) (leaf 4571537)) (.fork (leaf 68727597867061) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4292897)) (leaf 120407194820635)) (.fork (leaf 134706081079523) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 48453926946) (leaf 141304224768237)) (leaf 4391281)) (.fork (leaf 4440461) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 139103322218709)) (leaf 4588031)) (.fork (leaf 70925010313297) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4268551)) (leaf 123710025162911)) (.fork (leaf 83022322917507) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 62126769446957)) (leaf 96214716899343)) (.fork (leaf 122609976598687) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4440533) (leaf 7129)) (leaf 68725718491165)) (.fork (leaf 1119166712108040132263515553860) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 92919001391241)) (leaf 132507192074449)) (.fork (.fork (leaf 123709622493337) (leaf 585)) (leaf 4325717))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 53332287348821)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4342091) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 56154801)) (leaf 4440573)) (.fork (leaf 140203907735727) (leaf 4555183))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 22541666164741)) (leaf 14844816416771)) (.fork (leaf 4243835) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 55531042054213)) (leaf 132507192058031)) (.fork (leaf 1064685864255900868649226977326) (leaf 43085619283))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 69825364418639)) (leaf 132506789159081)) (.fork (leaf 1188499817268455153417153937504) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 46574649350)) (leaf 454248047345)) (.fork (leaf 51353703) (leaf 39192829977))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4292941)) (leaf 113811198828687)) (.fork (leaf 35737953558581) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 85214097530899)) (leaf 50796579)) (.fork (leaf 4243837) (leaf 4456919))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4563499)) (leaf 4325755)) (.fork (leaf 631) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 5218508)) (leaf 955748349207967563039883952259)) (.fork (leaf 4522451) (leaf 405521064685))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 137997098901595)) (leaf 24740957888517)) (.fork (leaf 101716973658265) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276489)) (leaf 35736342749201)) (.fork (leaf 141304358985951) (leaf 4358465))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 113810124972175)) (leaf 4473301)) (.fork (leaf 473577759523) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 822053844696854088489839919116)) (leaf 62128917192777)) (.fork (leaf 693292364427837485998026178580) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 54499815)) (leaf 827006209390692394298373619726)) (.fork (leaf 114912858284177) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 1188499817268455151218130681952)) (leaf 96217938911367)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55531042086981)) (leaf 53002939))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 457335431929)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1257824460501553204927940493436)) (leaf 35737953542169)) (.fork (leaf 4243795) (leaf 56498907))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 29139004465157)) (leaf 49682331)) (.fork (leaf 51132727140365) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 139105067032699)) (leaf 98)) (.fork (leaf 70927023349823) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4325757) (leaf 141304358904033)) (leaf 1143928535577245169356555534414)) (.fork (leaf 70926621089897) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 43435608825863)) (leaf 123709622509769)) (.fork (leaf 443643552467) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 40132468775) (leaf 1129071441495734758279226654792)) (leaf 70927023808625)) (.fork (leaf 1129071441495703231432567619656) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC false 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 762606125262424593148619816980)) (leaf 827006209981051255601953816590)) (.fork (leaf 623) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4506097) (leaf 1247920940039705221737177874552)) (leaf 4358453)) (.fork (leaf 4506031) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4374835)) (leaf 4588001)) (.fork (leaf 53330676293663) (leaf 4407751))) (.fork (.fork (.fork (leaf 4374827) (leaf 52480950366)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4424149) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 911196409186092210183895384112)) (leaf 56171187)) (.fork (leaf 136905641205941) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 119311441272983)) (leaf 470758843163)) (.fork (leaf 55073325) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4424089)) (leaf 136905372803301)) (.fork (leaf 57613155) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 85218258296859)) (leaf 47415999)) (.fork (leaf 4522421) (leaf 4555259))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC false 3 6 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 42280214599)) (leaf 4309361)) (.fork (.fork (leaf 88521357598865) (leaf 53975463)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 58219437)) (leaf 53332689952847)) (.fork (leaf 4374813) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 70926621089889)) (leaf 136905775440087)) (.fork (leaf 4530727) (leaf 4243789))) (.fork (.fork (.fork (leaf 54352341) (leaf 69827109511223)) (leaf 44535523156043)) (.fork (leaf 4555177) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 881482221023039860632889884708)) (leaf 4497955)) (.fork (leaf 105014032031895) (leaf 4506087))) (.fork (.fork (.fork (leaf 4292893) (leaf 125908377215173)) (leaf 419212944143)) (.fork (leaf 53331750035473) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 87421577420827)) (leaf 51944013910)) (.fork (leaf 35737416622125) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 4571561) (leaf 713101823203226734181224775704)) (leaf 56351433)) (.fork (leaf 4391263) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 140204578824415)) (leaf 4301323)) (.fork (.fork (leaf 130303739125805) (leaf 4555257)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 414648984323) (leaf 577)) (leaf 841863303177095435342177665044)) (.fork (leaf 118208171548823) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 55630449)) (leaf 53332555767885)) (.fork (leaf 140204578660475) (leaf 54483429))) (.fork (.fork (.fork (leaf 53926305) (leaf 737863646672391243276268879882)) (leaf 1119161876109595754168954421316)) (.fork (leaf 85214231748619) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 85222151577731)) (leaf 965653078595662189055595044870)) (.fork (leaf 58203051) (leaf 4276579))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 46173003905)) (leaf 139105067180253)) (.fork (leaf 53959077) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53221707)) (leaf 1188499817268446144018875940960)) (.fork (leaf 96214716899371) (leaf 58384765))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 1105924)) (leaf 85221614641283)) (.fork (leaf 4424161) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4374811)) (leaf 139100905971885)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 47832447000599)) (leaf 5021748))) (.fork (.fork (.fork (leaf 54139323) (leaf 15971647750865510403)) (leaf 56892171)) (.fork (leaf 58384693) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4489633)) (leaf 1084509830362490931464203714614)) (.fork (leaf 990414902064898750246514917392) (leaf 4276553))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 120406926254107)) (leaf 132505178595473)) (.fork (leaf 138003407855771) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 26)) (leaf 1247920940039705215139034103928)) (.fork (leaf 461496689413) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4374829) (leaf 12644987756547)) (leaf 69823350956087)) (.fork (leaf 70927023611969) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4292989)) (leaf 122608365592731)) (.fork (leaf 69823216672815) (leaf 4243813))) (.fork (.fork (.fork (leaf 4227337) (leaf 119311441666201)) (leaf 96218744414255)) (.fork (leaf 123709622493385) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 653673446877058986332691415044)) (leaf 70926620696633)) (.fork (leaf 4571573) (leaf 4342113))) (.fork (.fork (.fork (leaf 53598585) (leaf 990414902064898750246649167888)) (leaf 4260105)) (.fork (leaf 1228113899115946189564484649072) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 123705863954585)) (leaf 46843117578)) (.fork (leaf 1079557465668652625655670014100) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70927023824991)) (leaf 122606218076311)) (.fork (leaf 1059748007188411278803332268172) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 52642485)) (leaf 128106595147973)) (.fork (leaf 53795217) (leaf 4440517))) (.fork (.fork (.fork (leaf 4407727) (leaf 135804250415303)) (leaf 4260129)) (.fork (leaf 4227429) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 16084304263614980227)) (leaf 70927023743073)) (.fork (leaf 439213826761) (leaf 4276531))) (.fork (.fork (.fork (leaf 4587973) (leaf 1262776220732490710621275799678)) (leaf 1168690358751333830316596461656)) (.fork (leaf 55401045) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53332555735117)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 138003542139035)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 96211495673871)) (leaf 99513654485013)) (.fork (leaf 464449839883) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 45099130993)) (leaf 69827243532351)) (.fork (leaf 99515801968661) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 99509896421429)) (leaf 46440415236)) (.fork (leaf 4506001) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 451026428647)) (leaf 46732801122309)) (.fork (leaf 4227457) (leaf 53746059))) (.fork (.fork (.fork (leaf 4563499) (leaf 53025075)) (leaf 26939175854089)) (.fork (leaf 100617059360903) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 141303956299993)) (leaf 110512261111943)) (.fork (leaf 57729796874249) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4391269) (leaf 4489631)) (leaf 4506063)) (.fork (leaf 68727329169461) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 132506789388489)) (leaf 54494462076)) (.fork (leaf 51407077454) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 455724622579) (leaf 56875785)) (leaf 49930502200)) (.fork (leaf 110511187435657) (leaf 141303419363537)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 140202833862863)) (leaf 4325661)) (.fork (leaf 411561599739) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4440523) (leaf 58384705)) (leaf 435857973953)) (.fork (leaf 665) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 40266702889)) (leaf 57088803)) (.fork (leaf 132506789404841) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53331750412305)) (leaf 25839664226311)) (.fork (leaf 583) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 469148033815)) (leaf 127005875314855)) (.fork (leaf 53823291506) (leaf 4391245))) (.fork (.fork (.fork (leaf 49108821) (leaf 931005867666333557036501762104)) (leaf 123705863905425)) (.fork (leaf 4227373) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127004935774343)) (leaf 4407759)) (.fork (.fork (leaf 54663675) (leaf 4456849)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4522401) (leaf 649)) (leaf 55056939)) (.fork (leaf 1158785629363652716749034520660) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4522453)) (leaf 114912455172233)) (.fork (leaf 1049843277800734667185862017064) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 47380054034)) (leaf 72018749874179)) (.fork (leaf 105015105871919) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4358523)) (leaf 70926889607285)) (.fork (leaf 4489679) (leaf 4473289))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4473303)) (leaf 140204444672231)) (.fork (leaf 132506789388457) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 42334217674757)) (leaf 66527500640329)) (.fork (leaf 58022805) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4407791) (leaf 132507057823917)) (leaf 136904835915977)) (.fork (leaf 56531679) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 52451565)) (leaf 40134925950981)) (.fork (leaf 53205321) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 58384737)) (leaf 96218475782191)) (.fork (leaf 76425118900227) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 107212249784323)) (leaf 58384685)) (.fork (leaf 57105189) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4424185) (leaf 633)) (leaf 4260225)) (.fork (leaf 4538821) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 131403384938543)) (leaf 45501833335)) (.fork (leaf 40133852274697) (leaf 4522461))) (.fork (.fork (.fork (leaf 4325659) (leaf 643)) (leaf 67626341195803)) (.fork (leaf 4497955) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 673482905652448238364382052364)) (leaf 101717107974313)) (.fork (leaf 53332555767837) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 871577492225609516479219892256)) (leaf 57731139264581)) (.fork (leaf 767577834835439090877182820374) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x306e5c481d9170d30665c48391170d305e5c486c9170d30565c4836d170d304e5c4874b0c1130465c484230c11303e350807c981b183c5c44c0b8d422812604c6a109560e12603c6ed170d30161e78b86980701245c34c0193922e1a5ffc685170d2ff61998b8697f72e1c01882a295272a4c5c34bf9970e1b0c1514bf793022e1a5fac7d7170d2fce24d8b8697e304cc5c34bef915a2e1a5f6c3cb170d2fae5c486cd170d2fa65c48371170d2f9e41d8b8697cb2e1c2878b8897c72e1c4948b8897c32e1c3b68b8897bf2e242228b8697bb2e1c0658b8897b72e1c4c78b8897b32e1c32c8b8897af2e1c1808b8897ab2e1c4ea8b8897a72e1c13c82a297a32e1c3ae82a2979f2e1c1478b88979b113c5c34bcb81aa2e1a5e4c99b170d2f1e3328b86978b0c445c34bc38fda2e1a5e0c64909fa153439d82571116058441888bd177f10cc03c4b95972a04da5dec7cf05612eee5c4880b075621343198bb980262ede1bf84e096fb2df42b082ee97671e9c5c38a93151e2e2a5c1cb9b0a0a261405f8575138a2e0a5dac8a50cc6145c5d6857b087a2ed45be8b3b17520c8c22682ef06ea1584237827d027a2eca5dac2df076a0bba5d9c4d903f12eb643e8b3b17592ec613a875916522cb44424baf90fa2eb647781f897532de44f98ab9156e099c0c886b116fd2eae5368bab14ce2ea41494bab95fa267a5d4c3670eb615d44e28aff047e2e325d3c5b90af610f41da82ee974b249c2fa8296971b253c5c68a2b145a232c25b808708d12e365ba887701fa1e5c04388cb146212da5d1cb9b174614144c28575017e2e325d1cb9b0a0a02fc53282929743193c5cdc201173f203411f894f173a2e7c5168a3117352e7e5cf82b90e4e2034198823f133e021c56e84b6973f03f4234887716ea28ac4658ad715b212dc4cf861b06621c9a5ceca2f14662e6e4f38b7511962e663cb8876972f0b7c1da843c972b10e41b381170e8227ac2ca80db127203d44314b93914a198c28b8b8f0af610f41da82ee971f21f42dc88ef0f3a2e3a5c8c403096d2e3e1e08b3703f12e365c18aff138a12dc11f8086971709040314b89929a2e125c3c617170b1cf420c4b8395fa0a4c531899e970310bc55a875296ff10bc5aa875296fb25c45bdc90716f327cc1a84b77819a24b441f839914252dd6350858e96e7209c2924b71832614925b7c90d0a492db62ec852496d709ac2924b698e9a14925b3c4290a492d962b3852496c70ee42924b61806e14925afc9b30a492d76338852496b708a42924b598a4a0a9c0e24b578a4a216c0e24b558a4a0e240e24b538e0218225a8c05b0c112d3e4ef8608969b07ec3bf4b4b807a1dfa5a4c6790efd2d1e192877e968b20043bf4b4385661dfa5a0c7890efd2cfe078877e967b1b6c3bf4b3b8efe0a5422d4b398efe268c22d4b378efe1fcc22d4b358a4a07740734b338a4a0e5c0734b318a4a00640734b2f8a4a283c0734b2d8efe1e141c24b2b8efe11841c24b298efe03b41c24b278efe21841c24b25876e1822591c609006a0a8a590c60913620a8a58fc6090cde0a8a58ec60906320a8a58dc609044e0a8a58cc6090e220a8a58bc4d701cd2c560b980e6962716dc0734b11848e039a587c73101cd2c3620680e69617023c0734b0992aa039a583c62101cd2c16073899710ad2c0e073830d10ad2c0607384b310ad2bfe07388c710ad2bf6073858910ad2bee073878b07092be6073846307092bde07380f307092bd6073886707092bce1c2850301cd2bc61c281a501cd2bbe1c2892101cd2bb61c285e701cd2bae07d838495d321d41c24ae794220e12572c6cf07092b8e1b9838495c30e1445f800095bf0e14106800095bb0e141ec800095b70e1402b800095b30e14348800095af0e1419f800095ab123c0e24ad3824a0712568c1f503892b3e1de81c4959b26dc0e24acb8cea0712564c32103892b1e03b81c4958b0ab40e24ac38f060712560c45f03892afe0e28a210a492af60e286e10a492aee1be81c49573071414c8524956f07144d58524956b07143fb85249567104c1514ab181320a8a557c62f05452ab616682a295571eb41514aa98a32116a553c93108b52a962ff845a95470a4422d4aa18ee2116a54fc45b0b1a1dfa54ec21708b52a6e0e2814110ad2a660e288b910ad2a5e0e2857f10ad2a560e2820910ad2a4e50182a2952305ec1514a8f91e60a8a546c5bd05452a2e4ae82a2951318a41514a87858e0a8a542c2a300e61822541c60d05452a0615182a90c1129fe15185290c1129f615180dd0c1129ee067885694f3276442b4a778d2a215a53ac34110ad29ce42b809701cd29c6316885694df215c3d480e694db215c08680e694d7215c2a480e694d3215c1d380e694cf215c4fd80e694cb215c1ac80e694c7215c41580e694c3215c27c80e694bf215c25a800094bb215c0a5800094b7215c464800094b3215c2c5800094af0a8c194860894ab059c1514a5391be0a8a528c5ab0545293e11a82a2949b1c741514a4b87f20a8a524c00100fe215a523c0010c26215a522c001056a215a521c957000129063128000947f1acc0004a3d86a6000251dc823000128e60008899070928de0008563070928d600087f9070928ce00088d1070928c6000859f070928be00083ed070928b60008071070928ae00089410709) (q (ReplayFast.packedGroup 6 0x1af41178cf104e234460f98079132227b46884d578a9e22344558d571a7935365498ab30be62a0c10785a30e5612ba6adcd331526079c2a78a3b17a2356c65c8583095e0b8413487ef0b462a0c5588a9c9ab734cc53381e7111a153c32a8c47188a356c3e88d3d150a2ac45578d4b18d6353405b883111161cec4f087eb125e2ccc5ab8ce9085e0bbc4528b7905be0ed46a380b710621ec42e38b9307bd351e1178d47016e20c4445873b13c21fac5c788449a8f00ec6a387650de61ccc43e81050a2e0f0433183df0b8e23f423d81610d7a09c403c894713da33c468f81f29a8f1f342fe87cd166a2ccc59880b71062222c3858119083e1d0c1828991077608140088cbb17260f7c2e388fd08f6058435e8cf104e22d0403c8755167935361918d4d19ba1f3469f822f1a8e00ec6ae8d170f9a1c2c05b8831111635441e0862306ea11341ef88fd02c2353c5bc82df076a0bba6a7c42f1862329c4788c411a9d357621e857b1149356e3c988ab170935664558d4b1aaf2e143e887929aab12245bfc4250baa20845bf4d5399360eea6a8c70b05de0ed416f8b79085e30c465388f1187e353e09d889b050e190a6a6c0b71062222c39d89e113322e3c28b4d1f804e347a6a5ca9314ce28f451f8a3b145a083c2c184af05c209a4461804b11d6352662f86fe9a8f346468b80b71062222c39d89e11332007c36a844d0c460f7c1e085c711fa11ec0b086bd04e201e40348ccd928e33326a2cc1f1a59350e1bf895e983b1c2c6188ca711e215e44c883b30aca122c44d8c1d1a832bb46054d3f9a36346468b828d042602dc41887b10b8e0f7c2268375003e188c01d8d3f078134f65498a3f14762f445418d3d11aa317c48483d30b6934fe0c280b710621ec431a84e30d7a05841388079128e26a46664d3d9526299c51f8a3b17a228b454183ef11aa0b8448488c307a61bfc2da4d3b99060bba69cc7650f9934de08087cc99d333a41774d3589c611ea699c7c50f2622ac5c24ccd9826310c4178ccc9a631f0c3844d2f8d7a33e2696ccb3173e2e443b94d2b850e264a694c6f30e65349e21e857a995732ac49c4d259862226a691c7c30af12e466088b909a4332543724cdd96fa17c466e4d1f93220c244ed4d1d87460b225c3cc55170d2e264cc89e0970f0ffc3908b8702862e2268dca151a330afc68bc17519c333845be827c9a2b2a4c62b87871a272fb42c84d1186120842687c5c7025e11ec686c6bd0ead342e21c836705b633be67785cc9a13007c01d4d07816e20c4445873b13c226641ba86d5089a00ec1ef85c711fa11ec0b08cfd8d7a33f2682c6bd07be340e2e3847a9a03332432f4cff9062145c44586630e760f7c4f085c711fa1fac23d8161108a1af401d8cfd84e20f5c03c4cfb975e211401d4cf984e201e267bc3b516f602ca67ac92b0fb533ce288869899e326d4610867299df019c43181510f1a147c2284ced88a205440334ceb874605da674cb57085e2e5e4528b79172e15ea60fc5d3196d2bee57d8b2d1666072a60ecc1d183e2c92673c105125d33963a080db0b2a27aa671c79d0a2d338609e88a499bf0fd41578a22999b01ec4ed8ccd0e2d33762bd88a499b7335c29a886299b331d42364cd78c062e864d2821f0d4e10745d04cd593ce232a669c43319a3222c4184ccf8a22071a666c7c30611332e1f2878699930dfc45a4cc7894604ea662cc110381330e59d81f89983218c0e8878d109d32de65b8a2b119611a45d184830e8227ac2ca80db127203d44314cbf957a0fc265ec87b14fe0af265dc04d0f992b962918ae5053d32e65498bc9131a083a65bcb7510ee03f45d184830e8227ac2ca80db127203d44314cb59916267a659c9850a0a120c658c74110c627ac07a85951272036a657cad7096d32b62ba875b052532ae07a8862992332445144ca9993e22d2653cc7511e217f44e64b919856214a5ceca3517222e72652c5d310a5328e4558b8499432b6c56f8b8c993f0dfc5144c9d8276128c2c94c9b8746107a64cc5110a65325e1848c958f8607ca649c65f19230dfc0094c8f807e1c6c1e282b115b62b7c5c681b3047e2e0c241874113d6165406d893901ea218a646c9850ae9322e4e2823e974306cc44981a71741322621782ef16f2321e16f83b4990b31f43a94c8384ce0b7c1da843d0af62292640c4890baa10ba63fc1fd016e20c4445873b13c2266428b85b9175a11bc1ba844d07be171c23d86bd0eae04bc1584c7d93e61ac25bccb7903212dee5bd80aa973702fc5cd4b9f91622e7a5c2c259170931ee052896698f318e416a4c778f6611fa63ac113111d31ce2aa81ec98e30ebc0174c6f94021b02636c365106931ae28081a098d3247c2f14c67886a02f2632c97f0c95318e17887d498c312640984c5f8792010262ec9bf0cf9316e195880698b313340b44c5784761c7a62ac3fd0105314e07c886e98a314e40ed4c4f87260052626ca0b0d95312e1b788389893249c2fa4c47850a1daa622c4430191310e2848b88988306ac5c44c3f92462e2261ec5ed171130ee13d8b8898731d8c5c44c378d42169a61ac6a1045930ce35083f298632e2420b8608985f15445c44c2d83d22e22615c3ab171130a61b18b88984f20cc5c44c2589fe2e22611c2b7171130865c4878f170d307e5c48465170d30765c4886d170d) (ReplayFast.packedGroup 6 0x62c5418a7d0b762a4c61f878719962da46d185909b5306cc65b8adb14ce28ac43180f509922e842338787022a0ec455d81d1039a15c42138b4d0cce2cf454f8a9c9b4f0a2c2dd4da585c2002455d4da3886e1cda6d0c87d0a2d30fe56d8a930992218c233878701ea16445d08bed03a215c45a68b5b167a2d4c61f4d138762344a6cfc7d303a135fe0908a82987f2cf45498c31187e35fc44d4d9d9a2a218c07a8349174207426cdcb2716521bea6ccc7cd1adf01a46b74d979af210f42bd88a49b2b319c5124d9389e235e43f5892f03c202443b28d9316ae10bc17788a50baa01442448d909b270c8c4cc85171a6721f469987329b2328240604d8f89961e1a6c6c6350f621af42e3875707be04bc5da82b09adf30442fe854b1ade01326c5cbad0a2d343e68782b09b1331dc3a44d878b8e1ec41174d3d96f634f41774d279a4e22926c2c8630f1a147a6c1c0b3085e2de43204d8196f20b7a6bfcc7b199535f617680589aaf2d643a982ef114a208437984251aad35ee2448753104210926bcc4f104ce0b7c1da82ee9a3f11bc68f85b89aef34ec2dc846f06ea198c2268517064621f468487329aeb1f8401d4cd78a6a335a5d0c1b91741346668c801e96fb2df42f84d1b9a360a3268bcd170c45338667084d89ae7144417c4d71866e35be654829e9adb22dc4b14bbf8cbe0dfc10e4d238daa348c01d888b0fc220c45df4d0b83fa16a46858a2f173e1284659871b0ada0ac45708cb519412dfe2788b7e9ad7262450482ee9ad3000c25186e29acf0ac46b2c56d0e3534de63d88f11a6d358e1bf856a9ac320646afc4a30005357645b863299f31af42548cf89a9731bc35f8acd03d5320e3c3819707c9351e450805899a7107c1d183e69a3f0bbc69ec8a5076a349a6acc3dd020134265ab842f05de22942ea86f31aaf12246a6ca091311343e1ef8d0e9a671bcc4524a3b83ce22342a787dd05fa19546238a3d14762f446998d4d1aae34244558b851ab21e4c635898d0ed21f444878d3d150a2ac46a885171a3e345c0fe85a914ce28bc674832319a63114515856d0366345c38d8a6719d20c8c5498cdb196e307c6598d471a5a08cc56d8b9f07021b943b98305132228742458d230c460f0445282ef0af6320c21e84f1135e2cdc6a54cd385622b6c5708b391942267c0d983c1047e342c65b8623138a1c6c36a84a1007e00ec3b987e11a46334c03c4d1f8b7211bc1ba8a670fba0bf432a8c4514562eb40d982b119b62c042b683f706461c6c5c7844d1a8e32cc4f083df11fa2e7c4cc81610ee61b54105803a9aa720c42194d2386ea1b54226803b07be082c47e81609a970bbc1da82df16f210bc6188b3d187e226c63d8cca9aa3299c3ee86550366336c58083f706462e245c74cbb97ea1aa267fcbad19060bba5c7c1fd0b52342c5178b8f0ada0f1438d8bc119fd2e3e1588adb15c2328465b899f047e1c6c4e2803f09422f043b94cff99662e7c3b94d099ab21da468d8d171a3222ac5c287930fa202dc418888b1aae2f4451d8a3d0a9e079c6998d4d14ce223432a8d591a7a31ac4c68a8515622abc6848cff19d22e3a684c3231a0e0a342378623042616e41e08cdd18261f3445282ef0af610f41da82df16f210bc61f8d090d7a09c403c882f197635441eb822f1a96058265dc03b003e11341ef85c711fa1ec40b0822f128e17f4034807b1976348c38b4d4b89c61ec2684cd1b1a320a34109818508f618d42e3822f07be3544684844c99ff33fc05b4d5797a228ec51e854f03ce34cc5498d570ed2083c2c184af05c209a43f785a315062ac454e4d4f81a2356e0a783869ab3079c4468d589aaf28ec0f38d571562356c65c858305c21fbc54e4d5b9a2e355c5578ab1150a356c5e88a3b147a153c0f38d331a9a299c4468655188e31146a787d11a9631ac6a982b115b62c9c5948b2b165a2ce40d983c1114a0bbc5808cb70c460c8c5da871b07be00fc32484fd1a222eb466e857b0f9a10f41da82df16f210bc68f888b022220c411784330bfa01e42a580691aba0f6a6a7c79311562e126aec48519361f9a68fcc310e7623f44f08161133233c462086d50ad600ec22388f105ca226a688c64909fa153404f869b061e145c42289990076278439d8257111604440b08831045e33c42198d109aa7346453387dd05fa19546228a2b0ada1c6c5808323036632dc60f8cb31a8e2e7c3b98c2b1722000c1438819099202744b18c0d116e058401d88fd003e34fe22683de9a8f222c4188cdb196e307c65983f7173e0f143b98b910c9210cc1c084fd00f20c140888795045e04a426484669667319457d4d579aae1f443c988ab1709355e2a78d33111a34f26adc0b71062222c39d89e10fd624bc5e88a3b147a153c0f38d331a9a299c6ad8b3905de355c55888a50782041439986f3131228242448b33197216742788c830baa2eb4217851716ae351a599cd1717a228ec51e854f03ce34cc6a68d5b1aae02dc418888b0e76278459c8ab10782188c5578a85165a2cac5948b2714ce223432a8c47188a22ac5c287930fa2352c6358b33175a337467487cd06462ed469f899907be08bc36a88fd0bfa00ec0b0870b19e2354c2424b9386fe197a6a3c99906452cce5968b29164e02dc418888b0e7627843f58517108a198c01d83df0b8e23f423d87b102c2))) (q (q (ReplayFast.packedGroup 6 0xfdc647864909fa0bf43ee8d0b0ee630ac6088c4510a60e0418287e31aa2106c6048bad0a2e26644f0873b0222172c1174d5185fa06cc3ee8d0b0ee630ac6228c1110a60e0418285a1083e28ec6a88dbb1b46365c55e8cdb07ee323c32484fd14ce2c041918655189229445e48a931b6a2c9c5948b2b165a2eb46d68517041e266446089e112e61cec4f1811111fe08bc63187b7090a2dcc5ad4db58366342c3b98c2b1822214c001828710320e0418285a101721e543f18d970b7211bc278826719b636c41fb8c8f160229445e48a2b056230242b6871b14ce0c8c549886301ea13245d084671b6a1cec4f089990a2e1b5443e87331a46083c460897309721c346ce8abd114a1e1c37989891a26367c0e88c150ae2095404e82ef16b631dc45b8c691412047401d8641016615145fe8cba9a471b5406382830076348c6b64d519b4606cc5158dbb1aa2307c2e982650e36232c2b6846905622e8c5938b29165a120c3a089eb0b2a036c6df8dbc9aa336ec6d18a6716020c8c0d98cdb07ee323c32484fd05fa1f74685877318563044622885307020c143f18d5109e2106c2e58c09045e044439d89e1133233fc28b4d5185fa06cc3ee8d0b0ee630ac6228c1110a60e04182841f1b4613c45338b010646336c1fb8c8f0c9213f46a8879f162e36ac5948b2b0ab608bc0888cff1b7136ae3ee81b31a161dcc6228b0116220bf46158c1110a6000c143881916160954606896319b636c41c083050f2a1f8c6d184f107ee323c53383230caa29445e48a9314560ac4604856d08ce1c6c6da8d9d0e7612e44f089731332230428b8d771a76083c43e83df0b7223bc2e388fd08de058436a82ff00761f8403c843310621ec411780b103f1354617e81b30fba342c3b98c2b188a30444298381060a000c14388190f2a1f8c6d184f119b6299c580832307ee323c32a8a5117922a4c6a884b912e623041078c6b1b5613c469d85b908de299c6bb83df03661f7468587731856336c1fb8c8f16020c8c32a8c45145630242648467131a1da46da873b11fa27840b08999181a348c04e4d5195260bf40d987dd1a161dcc6158c451822214c5808cdb1b62344c3c38381060a000c14388190dca264424588090aca0ecc2d084ed143a107c05c87950fc6368c27883f7191e192427e8a670646195451f8c4914a22f245168d5118c6302c0d98d0b0ee630ac608885307020c1437289910916168450e80b90f2a1f8c2788cdb07ee323c5338b01064631ac6d58c6b15262c040d98cdb1b62344c4318a6706460fdc647864909fa153404f869b061e24bc0f08091114a014417d82b1181215b4264871b01ea2e840e8857105de0dac6d481b319b636c43c38a931996164461f8437157e04745bf87bf0165302e1078583095e0b8413488c30012012c55d8abf022a332c5648c0b1a222ca45958cff0dfe2d6c28b872d1862266454289e1164a1cec35a8111161d344658088630366342c3b98a2b0562302461f856d09921c6c23380f51742367c0e88c150ae2095404e8b4d116e25dc4718145031935460d98cdb1b620bf43ee8d0b0ee630ac6228c1110a61e1c1c083050dca264424585a1143a02e43ca87e31b4613c41fb8c8f14ce2c041918a3b0caa31245288bc9152623fc34e89e305c225cc00488c11576083c55f811518d6332c1ab8769187e2c9c5948b2d19fe145c6a88d109b7f13c467f4dbd99b636c43ee81fd0b5219546228a5117922a4c6d6820f118225cc25c8dae9b5b336c1fb8c8f14ce2c041918517133227846358dac9b771e4c4558b849b731cec28b8b889b6f1bcc1244db58c9213f44458111106208bc219812900f12c3e242822e9b572c9c5948b2d19fe145c4cc89e11b5b26346d64c3f8366336c6d88b0114560ac4604856d0e3630fa6d1c1b319b636c45288bc915262f442ce84bf135e22ac1078b850f26368c5638ac5150604846654da394763124528870f11fe26bc25f859d05fa06cc3ee8d0b0ee630ac60881fd0b5219546228da30e3615b41588ca1047e2e0c241874113d6165406d8d151b5614fc429838100060c1414380b9103236bc5848b0f18aa1f4c60a82549b5707f42d48ca1047e2e0c241874113d6165406d8d151b5609946d74dab9a161dcc6158c1110a6000c143881907020c1420f80b9194208fc5c184830e8227ac2ca80db17922944549820f14ce2c041918cdb07ee323c32484fd0a9a027c34d830f03fa16a45e88bb507be171c431878d109e36ac090801d150536ae3c38b2b1652318c665859104e610dc5f681d110061f4c60a8255013a22dc586803b0f6e21141178bad0f6234f44188dab016536ce39d81109b6307f446e8233196e15b456d82b09b5f2a4c431878d109e0744689cd130f0d345668a88630f1a0d2442781d09b5b1da45c78d109b5710cc32d80789b4706cc65b841b188a0bf43ee81b31a8a0e041828a1d01721e544d78d9d183e342c3b98c2b1b52311417e87dd036635141c0830502ee307c58089af1b3a1b944c8848b0b42287405c8795196e2f245288a930b3a083c6358a3b18921c3c47f84bf14ce342c3b98c2b17a228ac6d18c4505fa1f740d98d4507020c1460f8b01135e367437289910916168450e80b90f2a32dc5e48a51152616741078c6b1a161dcc6158a2b157e30fa6d1cabb00120b84127801d1972) (ReplayFast.packedGroup 6 0xc8c68d8213030a0b44015891b025e138c2268d19179229445498d970b3a083c0d987dd05fa31145468d230f0e000c46e8287196e206465c87690076058445b84c9181a095269ecdbb1a7a031c141803b02c22b1c1058c0d11ba351269ecd331b7a19545c7807904e21af423d85c707be299c6748323089a2e5c69d8c7d0ea634f45da82b11a36084c0c282d10056246c097863509c62f245288a931b2e16741078d19135e12fc3878cdd036628ec3ee82fd188a31245e88dbb11fe318c65c8769003a062c08d803b02c22a0c3e6822f0416303409085fd1a8a23746088ccb190631ec05981e51ae60a7a6a2cd4500060a1c40c8d5c9a6736f432a8b8f00f209c435e847b0b8e0f7c53385b908de0dd42268b0106452e3e6de80b7171e34cc674887d0e6622ac5c2879315122e9c51d8c491aae1c3c52888ff18c62f24549859d041e2eb45828b0305fa19546228d0916de0e041c3830512561f8c0688c091afa2eba5d3cb8f10fa1ccc5d38d569b1b22ac5c28793151231ac53388311b2e12fc66e83231a36084c0c28c4914a22a4c5e888a51b1a15ec21e801d0316046c6618a830f9a08bc5a88a7d183936b61bf88509a6728ec6248a671b7a02dc6998d970e1e29444558b850f262a2447f8bc9152616741078cdd1b5a0c8c17e8c451b0200ec2f98dab91562e1451d8c491b2e1c3c5288793151223fc6318cdd05fa3114452857b087a330c0c58d058f9a2d446b84d73838e35cc3444d819062222c39d89e11332346436a844d08de0f7c2e387b11b012ef61918d1b04260614168802b0bc2229c5de8757176a34126b8cc110f9a152c4788d7099ff32dc6a28003050e206467f4b9796aa10bc5cb82ee9aff35fc3c34d339b7a02dc4188a6706462e3c51d82fd147e31146248a5117922a4c2dc8d3308de0dd422683df0b8e1ec46d58b8f1a9a12246de80b714ce0c8c2dc846f06ea11341ef85c710621ec444588fd1b5a1cec4f089990daa00ec3f08a3b05fa19546228c4914a231ac4558b850be61da43c98161151236e45448b8f0fc228ec17e8655188a3124528870f11fe318c08d822f16de0e1c49580d1197536e62788d9316fe099c2ea8641085e31046dc8c63135223fc3e68705155e0f74484824319b2356469b8c7106b602cc0718007199e2dba6dccc410fc230346da8b6f07021b941c38305132224ac07481f301a22ebc18f805909222cca6d5c20f0b062304257859d05c225cc1348d791186278c025876511562e143c98a8911fe062c08d87cd045e2c5c3968a851add2c5e5168d4899ff13246a84d6d8e560c52664ccc910a132ee6a38bae9a472a343c388dd1a8935fe08a882919952b1e4d784bf158a2b1c6bf8cca9b5b28ec51f8a5117922a4c4c6820f095e09a40258cdb120629fc2044d3f917a1f840b0803b11fa346469f4cc3885e2de416f83b505dd343e68c86d5089a343c2378ce119853426418888b19d216e423788bd0fc200ec36a866307be23f43b481609aaf13c46ab8ab51a112e9e528859d197136062f9818b02361f341178d9916a222942178d81174d351e0ce8d469b6b06745d74b6f972224145d74d9f8b320a925c7cdbd016e20c4445873b13c2299c28b899916020c8a6d7c9730d0e102268ac787151a312463189a911fe1f341f0882904d20c546654d7d833a35f2674c8a50af633a421e4d75874602e2674cb5919d1323e60688bd0c6533a66748ab50ea60bbc63e8d0b876a099c16f4d4d90fa1ccc45282ef1a9a1bca6cec46f19c207e26acc7cd155e35626d1ca251a7a36fe60080b29b6330145124cdb989229444818cb911fe23042d289e29b7b36f420281b319b636c43c34dbd9b7a2a243c988ab170936f60d98dbd1b7e2b5c56f8da29b7b2b645708da39ace32da6dfc1b3145636fc2e988cb08d22e8c241874113d6165406d82651b46336c6d881fd0b52218c3c6884f03a2046c51d8dbc9b7f36fc6ce82fd03661f74685877318563114608885307020c143f1841b181136766df8d9c9707122421285d510422e026dfca3b1b76368c5288dbf18921c3c08d88fe9b7f36fc0d98ca1047e2e0c241874113d6165406d8b29164e0bf43ee8d0b0ee630ac6228c1110a60e1c49580d100060a1c40c8381060a02e46d18a6716020c8c66d83f7191e192427e854d013e1a6c1878a3b0caa31245288517108a26644f0873b111620c421980791aea336c1fb8c8f14ce2c0419185171332278439d888b106210cc03c864909fa153404f869b061e21146d88d0b0ee607f42d48a5117922a4c4f183e112e609a44608315041e34546d78c5510061f4c6a88c150076027417f8b8e9aeb23fc631896f1aea08426ceca3b1b760ac42b6871b05fa06cc3ee8d0b0ee630ac6228c1110a60e0418287e31812000c14388190dca264438b84ed143a1aec05c81770f2a368c6308cdb1b6231245288a2b10c603d42648ba108ce367418a826907c2046c47f4d9d98b630ac6088a931b3a344c6cf81d1182a305c2b8809d18ee2d344bb8b3d03362a7c013865b021e01ec0c68b1b16dd36f66dd8c4914a22a4c47f83e104d20c546894d51916e1f844b14b6f96de16ea6d1c1b31456368c6cb8dbb1aa2307c48285d304ca1c6c465856d08d22ebc1588ba3164e2ca459684830e8227ac2ca8dbd01b535466d18d9714ce2c0419181b319b6)) (q (ReplayFast.packedGroup 6 0x39c47b83849b83370442b882d01cd3706000891707092c3e5878dc1000217741c24dc190ae0d740734b0f81ce06041c24d1198aa0b5c4704c3f98f20a725cecca1047e2b8456f8683138a239c5ce899e9b532b6c5bf8ba3090606ca605cc01058613a269bcc7112c135666338b2d164e051461e87fc99771ed42e98cb398a630446248cb3109936e663a8c490bfa02a40268ac70c0130766248013116a1804160804c96df18441bd4d0995722adc6834d5798f61cda5cdcb9b05252e9e5778af10b75357662682549ae72fe408a8a87043534b656d82b10ada1c6c62681b311ca34b2641c3dd08d9332e5438bf910520f743cd821b1adb35b42034ba181ea2e826a2cc7917ca2f7c4f74afb98ca217457d4ac799ea075265cc7391832258a691cc4f008d34f654d8a95155e146c26a4d47938a16ba573c30915cd2ebe4b987131505366645b8803082934163f589e09a2b1cec4454cf799ee0bba668c0b70e7633426c0c66307be171c23d86bd0eae2d6451b82b1025e06cc2d48cb70e3615b405b883111161cec4f0899906462eac6c08862970b314c5c24d7f94ca344c08b874113d6165406d893901ea218a5d6c5b908de0dd40698213030a0b4401585e1114e1f3c3ab82b10d7a2eb423d85170b8e198c1ef4b7f81fa11a443b88cb14562dd26c9cc791026121c6cb4d079a7635365cb8c849b5715b41194d818f1a36d616d851f19db33b42e64ae798ba276c57385849a270d9c3ad829299b72ab41d28100990f16a40fe80b71062222c39d89e113320c8c5d4cba9190e0bba6b8c7eb13c21cec445886310621e3405b8cdd83fa16a25c0cadb196e06ca63ec06b17c220725bccb5916ae099c5bc8c7d1701330e66b886299ff128c1c74cb39922214a5c2c80b1721307e02f88430b752e2e5498a8717ea11d45c54d9788ae306c49d4c7f97f221e45f985909a1f30444298c91174936fe6d18c931749290e6268a4305d536ee6338b2d164e33c44f48d319a6207ca651c793194534ce5808d331b76028453c8dbd0caa28fc5288a67064636fc6dd8a3f14f202846998a67064629446878c7f1b2e116460f4d0f9b761ca46228a3f0caa0bf43ee8dbd0366313c2028a791a1e1ca401d8b8511ba32cc5cf8cff0ee536fe03c82710d7a11ec2e383df089a0dd423785b91b2e116460f4b7b91ba1e1a6cec2670c81343e05b883111161cec4f08a67064626645e48d190daa343c226846f07be16e42e38d9708f60a8435e827100f22dec6ce4d3f833a207c49e4d9d8f0e237465b8cb31b3a2e7c0018773050e132440c896296f722942bd843d05de0ed45bd878711ba32cc5cf87731a7e22f46df4c1f95661022699cb0114ce36f405b883111161cec4f08323133234cc4528dbb147e195453c87291a36084c0c282d10056307c03c8c7f0af610f46618d9708b2343c01d8cdd01420bf46228a5108122a1455787cd135235c26dfcc690cb636fc5124da3964e2ca41084c1f84e2246c35e812f08f60ac42e38bb507bd34ce6de8a670646346c1098dbb0e5229e42028c4f03661f7417e8655147e31145e48d331b2e0a8460f807904e21af423d85c709c60f7c22683751a3200ec3c388dd196e32cc5cf87731b4613244b18819050e000c6cecc1119662e7c3b9829f17222d246ce4da398d20c0c1058da302c1307e5338dbd016e20c44458323188a28fc32a82fd0fba06cc6dd8d331b2e0a843948a79080a313c5e4878711ba32dc6598c1f173e1dcc608885319b6000c14388191a2536361828a1d1679344e264896299b731a445e865b1b4634fa699c0b71062222c39d89e114ce0c8c4cc85b908de0dd436a844d07be171c23d86bd04e201e4394803b170a23746598b9f19fe1dca5c2c4050f0d36ee6dd8a890f2622ac5c24dbb9b7628ec51f8c4914a22f245498a67145a17cc559820f0b06230425782e112e609a446189e3009623fc396811b1a9136ee5808dba971f061c4b64dbb947636ec0d987dd171e1dcc5cf89850a0a120c3a089eb0b2a036c6598dbd016e0bf432a8c45189229445e48a9314ce2f441918d1b042606146998cdd1b2e218c387859d097e26bc47f820f19b6344c418888b0e76278453383231332343c6c6803a9a2716a446e878d1a26213c0e88c111b6a336c5e48a511526299c6de80b7064634cc6cb859d041e28ec624870f11fe337417e8c451b0236ac01d4db584ca01e4429827107021af4182863502ee062c08d801d0f9a08bc54185fd0b9629f41a485ba99b728ec66d4d339b7a02dc418888b0e7627845338323133216e423786d51a6600ec28b82fd0fba2e3c3b98b9f036631fc32a8375089a0f7c2e3847b0d7a09c403c8db50f62304465988dd1a9a122451d8dbb188a31245288bc915260a7c1c3892b01a2341c3c383e10e1e09a42788d9316fe0c542ea81151afe10bc68a8d049a0f23fc631818b023608bc6838769041e16742788d930baa1f346cc8b51085d341e05b883111161cec4f089990a2e16e42378375089a0f7c2e3847b0d7a09c403c8d071a8e2eba699ca3b19b52e3e0d98dbd0fba0bf432a8c4514a22f245498a6717a22e3c03c82710d7a11ec2e383df1a6633a46cb8323176a167468d844d0562083c1098d19030a138c168802b123604bc69e8dbd0caa2e3c03c82710d7a11ec2e383df1a6633a45da82b114ce) (ReplayFast.packedGroup 6 0x2e241914d1b9b8a0c3c1914cc382c208bc66188fd02212ef65de825702c134d60b08d1b1a69347e68f8635045d36ce1178db319852de6158807916f2246c0974cd785621e1c6d58cd69a1b0ac4686812e9b3b36740594f458e06131a6a9c0791aa62dd26dbc8a51b6e07e25bec8a50f9a2df42bd4d299a5222927a1c8a500a202427a0c8ef03f1338667081f89e7f00ec23786d49e7b00ec43e88449b1f17ec1894d659aca363a54ec72b133a2a72541c72b0b462a0a79dc72b080d3ce6395804a9e6f1cac4ee4f358b32199c54e4be78b320e545f34f338b32088a798c59913a53cbe2cc86049e5b166434b4f2b8b3221aa6f2c14f021237925adc14f0ff62d6a59ec14f0a622cf2794c14f144d3c9e0a7868a9e4b128c323812c9e47128c0e98b3c9813128c3b78c089e43128c19d4c2386fe02046114f1f86fe094a78ec37f10793c6e06b887117cd3c6606b8157150529c606b881714e1378606b83071bc13c5e06b89a09e2b035c10a4abb92ca217c55d4f1392ca14ec5f34f1192ca23545414cbf92ca131465f4f0f92ca090a786c9650cd53c2e296823718452c9629687c11649392629686f11c9128de2968401146d3c2629681ad18113c1e29687bc9e0b14b448e4f038746008c6f24f01874616845ad4eff874612540964efd87460ce47244efb87461e5451b4ef9874613b277bc3a303bd3bd61d181a29de70e8c0744ef187461aea6fac64505d237d2777c6450fde2a72776c64504a229c2775c64506d13ba632288c29dcf19143bc4ee58b4a0e2c55d4ee38b4a005c5f34ee18b4a170c5384edf8b4a08ac65f4edd8b4a23046f04edb8b4a1e0276cc5a505353b5e2d286869dab1dcc13b82f69da71dcc21c84a09da31dcc4c28b9e9a8f267c33483cd02d932be4cf86691a8e32ba767c7c311a62d6a766c7c300222cf2765c7c31292308a764c7c30aca2c92763c7c30cba3022762c7c310113b0e3e1845c9d831f0c0d74ebf8f8619da75ec26d1be93aee3ff8cbe9d73235c65f4eb782b632fa75ac715197d3ace3738cbe9d6303ac55d4eaf839a2aea756c52b15753aae5068be69d530c5c5f34ea7897e2a0a752c1471bc13a8e2578de09d431f946f04e9f8b06378274ec59d1bc13a6e47a8a709d3305fc5384e9789ba29c274ac5431bc93a4e2398de49d23220c6f24e8f82aa2d6a746c31b16b53a2e2608b5a9d1302d40964e8790ca2cf2742c3fb18453a0e4e78e489d03013c7244e7f810a28da73ec5f9181139ee4e887329cf307844974e77906202da73ac8690a3d39ce21c81369ce306642154e6f81c2166a5ccc4d1173139b64738b9988062e62735cc851a7539a6624865f088e004c252851c983b31d460e4dbf98ba36fa6b7cc531add36ee6378dba9aa331346a84dcf9802373a605cc791815336e63a8cda991f31346474db198ce36c2733cc670009399663a89cc9cc731d43444e6198ea0f5272fcc6f00c93976637834a98c3318416e4e5b98c2121272ccc610f6d395e62489369cab31243004e5398922132728ca851189393e631806c9c9b313c4e34e4b98d205e2724ca731021391e627850a98ab31544544e4598aa07fa721cc550ae1390663c84e89c7f319c2614e3d98f21dea71dcc670ff938e663381589c6f319c18f4e3598de1a92719cc6f103538c662684149c5f313404e4e2d98de139a715cc6f13d138a662e83da9c4f31741084e2598ba0162711cc4d0c65388662e8584946f28dc2334e1f98f227ba70ecc790c0d386e63c80e29c3331a42fb4e1798de27fa70acc4d05d5384e63781ea9c2331bc2a94e0f98de0eb2706cc670391382e63c834c9c1331e43544e0798c210ea702cc750201380e63a853c9c0331bc35f4dff98de00b26fecc5d0b8937ee63a879a9bf32a7c4234df7989223fa6facabf0f8d37ce63085ea9be331843b04c13982601ea6f7cc5d0df537b663a804c9bd7311441b4de9988a14326f3cc49036d379655f89f69b9b2fe46e64de3965e31ac4714de19526083a6cdcc5d1b35368e62e8da29723314c5c84cf198ce33c26cbcc791b2d377e6268cb8981f2bd46074cbf97f632fa63ecc7918f93776633885917ca149a65ecc7519792c3e58783e29bb7319c54a8a9906f22f342934dd998ea0cda6ebcc6112fa236c0f885ea9757058447e888a9b6b36d45d54dd58946173a6e9caaf126a1d1c2044dd1989a1804009838f06fe128c270859312c62c4c40d4dcf98ce24d42388a249b9b018c12d85909ab330346ac4d13973a15d468982db0365372e62a87d29b93315424b4c8b9892102c1608600994b3044629823d194931fe4488a8718fd2dfe263888b0e061cea66acc0907461f8a657c61b057211a46578a31145a3352657ccaf16fd2e3e3ba87f507d22e3a5bcc02b05a2347e0c28d1b8426346c06983751a3e0b7c5bc846f191616e266bccd710c5371e1ba844c9b8b1a6c51cc09f177b1534661c4fd0c922dd65ba83f719852eb60b28d659aca2eb46848bbc991734241914d6599d22eb25bac03f0e360f145ba4cb7996e1c6c2b68ae105612e8e0d98ad9174532de0d98ad9196d2dd65c082b095bf2b7c6b28b7495bf2b7c1584ad783662b5c5d1cb7f09062e8a5bac1b315ae32da5cccb9916e935fe6e18d7f0ae9370e6e18c8b147228b46e04dc3946a2c3c4cf4dc193ce2e32587cb0f1b82)))) (q (q (q (ReplayFast.packedGroup 6 0x349c68589351ca2322455a8c85150a11046bc8c051d6634dc7be8ce10abe345c7f1812b16fa265463d8b3f05422ed45eb8c691b622f344f38c2d1c3a1b8c00381bf1e422c825ebcdab0b72349c49a8e5119122a142208d79180a3acc69b8c2d1b5616e45428d271af224d47be8d171fc604ac5be8e51191211046028eb31a6e31ec6858ab5190a2cfc1508459176a386c3718007037e331c7908d8d132a398c631840914a6279c59086311b612c764828f5e96432c8458e8bcf17ae3c2c57c8f9319aa1a7c3578ba69efb2cdc6704d379b5616e46938e51191234dc67b8b4f1ef934de5428dab1a2e16e46038d271af233dc3e58f849efb1ae45be4b3f9b5616e46938d79150a31c459f8fe31a2d39466d585b91a4e35e45428b5316a2345c5be812b1fc52d0e45a8dab0b72349c6bc8a8517d62d8c5a18e8f1ca2345c0da8f8518e21f2c73187a319ed3c765f48c271e3e2eb45438e1987623daa78fcd651b092e965918c2b10162e940098bb715ea30ac4058b23174a004c64f8f61167e326425d8f1f143e3b1468782650dba328c43f839f120a14fc70c8f1d1efa2cfc5b28b5f16a238b418187e11a6d3df67be88ed1b12312459a8c0d00722eea6c4ce5d093a405278ecc2b193e3d8459f8f1d176e3be46c48b551efa23b40f2854b202e377c1938f7a9b132cac64d8b291cb62c9c6158c9f1ec236b478f8b93176e362459f8f1f1dea2c8458e8b011e022d8c5a88ba318460d8477e8b3100aa275c69b4d89967e3be46158ddf1c46389c6108b01064e3c046c48b5f16a230fc69b4e199856327c7b08b3f1b1940565808f00a02f3be480b8c0d06c2405470c50179aba25ec7bdcb131ef63a4a80ac64d1df92e8e5ea837f0502031256bcda915ae2e8c7634cc99c3633246ec50139e9a3b444a88b9aa02317f46f6500f98f640345be85fd1cc9403641481e31a99402e6a98d1516022e22804cc911ec12f067a68b9a96eb2f045ba500792ee3de2802c67b031e2394615900306922e4460a83811aea372a801c5d3185623947b28d611ab940067a78b9e9feb3fd45c84fff9ad634a27e9cc051fa53ff63f0820b1ff72eac6a94ff98c2a383a7fbcd2d09923fd677d83809fe735847114e759cea33b4656cf4f19593fc65578ea69fdf39dc0078baa9fdb30b45724feb985a32927f4ca2f1466279c7ae4d1b9602346a7f3c8a31f093f962f98cbe9fc7301c7c24fe18ed229542044fdf9a2a36cc0f88d529fbb3c0c1f38e329fb702a472b4fd9874a3aca5c1c4f117053f5e7a08ce69fab338479f4fd39cce36c422a8c649fa332ac6724fcf9cee3ee27e6c9af09e23c5c6408d9d004a2ff475d4fcb9a1a2e747d78a0714ce3d2a7e4cf0f07a53f1e6948fc59f4635aa7e1cf4f14ce2e7a7e0ca9b152a2a027dfca95152e384c3758e109f7b2a6c54a8aaf09a93eee5338f4d17353ee60fe8d670b5233be6778fa69f6f34e46858ad995b232227dac5a919dd3eb66768d0d1f593ece64f80130c7a395257acaf515ee35727d8cab9156e2b766ce8d8315b32d546424caf995e2b64334868302d92b6656c8add17193ebe5b78b8e9f5b16a46c24fab99de3d3a540c171150223aa7d4c87f1cb53e9e5338d129f4b3d3c6564fa395722adc2788d549f4329b45338f4f15fe2bf46e08cad1969374663788b71ba12e6603084b71196267c33482770fb21ba45cc4bbb989a2eea687cc531a1d333654f8b4f199939b603084b71196267c1e68e6c9f3f018425b88cb0cd201145cc4d99989a309c6cc4f9d97f20ec42c84d7d899e31746be4ca796a2329a6fccbd30e56002c6fc4f9b97a6166450c8df89f332f542cc86f70d19349655e814f12ea34927cbcbd501ae22ec3464f9594fa035c0dd89a69f2714b449280c49f232f5432280530d193e3e5e985a50dae37e27c6cabd0f86122c6924f8b8f861d9c0624f8997a6073c6fc4f8797a60ddc6fc4f8597a6070c6fc4f83957a0b946924f81957a02b46924f7f957a190c6924e518fd239427bec6611ca132e61038c4d0e4a132465c4c0b97ee302a6c9c431102a364a69ec74714a634f269fcc1118a6133c69f4f7b98ee098a7bccc7703193dde62d8b2903353dd65948c5b1229352654d8d489ee7315c0534f7197f21c1a7b7cbf900c53db65fc83e49ed72fe410d4f6997f216427b3cc7307392cc66368b310bc93d966088c5310a533166298cc49ec73044629893c95cb314c6088ae49ec3314c608829e9ebf314c6088522966b2cbc635872298bf2cac62f8b35051131966328a5f1359350652b84a30ab235027aec061096e232c3418e6c981f2f3c3e18719181d3d6e52b87c30766350261bcc59164e30da619cc59164e30ca61acc59164e30d258bca9b162d3d665f585990272080a609ca9f0f861c5c6094f57953e058c6094f5581de14bc35587449ea700340f781a89ea31b64424865307a12dde249869316ee12b25d6c86303a22eb430886de9743218c5d081d096df218c5d68b6e971f2e3c0d94f4f83660b6c1b34f4d8366120c2824f4b85261dcc2f484a0973f0a4c3b9875b173d3d2614985e9026d36461778d910f99342e68582ee9b8f0f0401d879d1089345e1e083231a2e371a7a3c3c10076345c36a4ce399c60f02673cce7078128e619184c71472266402e4d19864600ec68c844c9b570c8c2378dc69713) (ReplayFast.packedGroup 6 0x34bc45b8b311bfe31ec23a87a71f6234e461783a91c5211240688cf31e5241da83cc1fd0b52361283bce2f1842386a83aca6f14da1f7437a8218a0e734246748b88a0e334ac04a506f99d22ed41ef8d031a4e342c6228a8d17463dec6b58ced206e26bc5f9827f1b9a3dbc697906d990a40345cb8b7d004a152c67b8c2d165d41ae5b78b8ea0d315f432a82189e4f3c9c4805061a0c23c7c67650678a962cba80cc7dd203141962fe8e5aa0c713dc1d2888715b92cbe5948b271a9e38a2820c6fd1c0940de5d18f7b1af23f146938d851b1616a40fe8e771a2a2e245ab8b59170541865c08fa71602418482d8f4f1ce640945ce8cad0e1e29045448ca2a0c335e46938d8b1712345473b81fd16f5347673b8d1518560f7c6818c69091a0eec6798d1d1c5e2ec44e19060948329345328a6315c22b6c6fb8a3b1481416e82d8d271a1640dc5cb8c85208233b478f905b1a1233a469390371a162e5c642904119da36142d481fd1cee34545c48b2f20b634246748d27206e342c5cb8c85208233b46c285a903fa39dc68a8b891af226bc8158ca3150e04547b650619a5e0d547a2505f9a4e342c5cb8c851af226bc5f98dcd150e328a820cd271af226bc5ce8cad207e12948208bf31b9a2a1c651504197862e046b28b7b03fa39dc68a8cef2092408281bd05b1a4e40f46bc8b9d1e3e33b46568fab207d41765d88f44a07b40f45438ca2a07b349c81e905d16de2e3c5038d79135e2e742a28f6f17be2fcc10390491e9541762529020a07b349c6bc89af19d234245ce8b891a2a39dc0fe85a91b0a33b47a78cad040e3b4c5f98bc31ede2b1452a8e9c9f5717cc82a4b2f894a408281fcb9d1e9e081c769505ba0b640fc6358b2f17022e745838207161a3eac6c5866307be340c5d18f7b1ad631a45c08cef171216a46b28a9717523ee47e58fc512b227d4049893f1a5e3d147d88dff17621e9c04a903d1a713eae68a8e7703fa16a45bd8fab1cee2e047dc8ba31ef635ac6c58c6912b227d4049900b14722ec404a8d2b20ba215481a8cf70d022e8c7bd8b29164e40dc7138c7108a6328c69c8a870f4e410282ec4f1206a367282dc4a5166141662208c051d65415e5438ca2a0ab2f0c52a8e9ca0a72acc759505197be3a7281ecd2b075240da81fcd8b0cc60f7c6818c69165a2c9c81f81fd1cee34545808b07040e2c345c48fcb020e27d480d903d1e89413e5ac8b57209b412c685503f9b1616a46778d151cee16a46c58b9d160e081c586903f1f55412e8258c8899df2c046778b889b07360c6ce904b956a3212824ca55131a3a72823ca8711223db2822c54506ae410e6428c80a0832abc7014fab9f563b4a81fcb811f722c046348b2d164e041c4fa901b147240f6678903b976234741dd50399662349c6bc89af151e37347b781e31a0d40de5948b271c52127c710503596522c9c34088891c5140ce55786fd19b140c632a857d1cd9353e6a78f60a05f13c42a283571aa940b66448cf70e6a30e40f28f8d0a42386a815cd8b0a8a0d5c68350298b522e24668ccd103f9409e6768f4e94832904736502595c2328456d8f9f9a8e28bc5198a351f3d408e6708ce2a0432cec7ea501f9a5631146d1501d99da39dc66e8d84a0372ed41ef8b81177a2eac7e7cfcf1711406637a8e6c96632e8c59d8f411e792e8e5c08d051a3634547e74f0194863bd606182189ef739e459d8db6a02f09947af4bbb95fe2bf47634b43966e338a6c4cfaf140e29b45338aff15fa37047a58cb4967f2e5c2dc4d379a1216e2590c6570a8a3aca5ebce1d187a2dec69a8d0c9eeb279c62e8f7505f2333c5eb4f759cc61c2c6168905163a0e046678ef11dfe001c7ba4f21985a3d7a6c9cdab0b723df468b8a851a4e35e40da8a5f18063e1422c8a531b2617cc7904d939b5616e47be8d17150a349c6bc81b514be300c7c2812b16fa342c55a8c8519c226543e58cf70abe31c46c986571a320b145178b6f171e281c622865501862c826c9ca531b563df468b81b50b72349c6bc8459150a364c5298dab1efa345c0da85b91a4e35e422c8a8518063e1416784089b2732245a884090e8e2df27bacd931ee92f5e6168b1c964330b47b08ccf05f2001c7318d970eee0c0c7a58cae94bf349c6bc8855150a32246838b5119462df454587470256320a728cdab1efa345c2dc8d271af20a8422c8a85126a39446448441180a3f8c52f8441126a2f2c7f084791b61297e52f8b2114a63c82590cdab0b72349c49a8e51191211046bc82a116422f5c60d8dab0b72349c68589351ca2322455a8c85150a11046bc8c051d6634dc670855f18f62cfc6348d970dc6357c58e4b219b622f1c4f38bd7183636ac2dc8d271a1624d47288c89156a321454284411af230147598d371efa33842af8d171fc604ac5be8995167e317459086e31b1235942a28d191b26241458e8381193e3bc477f8b430e163dd26c4c9351b5616e46938e511912342c55a8c85164236146768f4f173e017c6d585b91a4e342c49a8e5119122ad46428a85088235e46028eb31a6e3df4670855f1a2e3f8c0958b7d132a31ec7488c6d19da2cfc3718d9710322f5c6108c1b127e11641818d190842384c2048c4f149e32b4657880b16263572790c2cf0811297e52f8a591ccd2c865eb8c1b1b5624d46708b3f1abe2c725ebcdab0b72)) (q (ReplayFast.packedGroup 6 0x2e045ce8b7b1e3e07f46768e771a5e3d3c82e88b707ae3b4c5d5876920a9421e6b29026a0c32f0c824501da0fe417c80e8d8b1a4e35e43878d65204e29045448ca2a03b417c8128d65204d41fe82f8b9d195a3c7c6764e478a96353e6a78d9aa0f737dc523901995c22b6c80c4f07844a2f1c3ee8a430431350e5ce8cad1e3e33b282fcd8b19d22ed41ef8d271af224fc8368b2916562c34584905f204240ac6a1898d1c02383c5268c630a0e409473990271e9e16a40fe8e771b0e39640c48f0720f6391a6a1d05f204241ac5038f49204a240c6c58b9d195a33b46c285a903fa39dc8358a071a4e35e44d7902b151a3dbc5f98f4b17da2eb45f48d0b20ae33dc7b6893f19d22ed41ef906d1c02385c6228ad5190a2e5c3ef8bab04ca350c6ac507b9cee362c6748bb507be340c6938d79209210845e58d2f175622f483d4d439a423d9282fcd8b1a4e35e44d78d0b20d6281c45b905f20763d3c6768d850b5207f46a18ed520fa4094546905719ee362c6748bb507be340c83f505f916e41ac5038b9d195a3d247a5906f2049350e5f98d8b1a4e35e44d78d0b1f562e5c6428dcd150e328a83fd05d04c233e2837cd8b1a4e342c6bc89af151a415c67b8ced1b0a16a40fe8ce9176a0f7c681827f19f241ba82dce631952405a82bcbf51b9a3dbc6428025172d41b65c0906d14ce415c82d8cd19602334282dd05720b63c7c676505ba0b641b483f8d8b094a408405d8d271af2415481f507fa0fe415c8368a6717022c045c48d151cee07f45bd5081960240f65c48d85210b345483a85a899a32e246688b7aa0eb39dc0fe507fa0ae41fc78f8ceca0ff415c8368a6317022b846508f4f1ce6351c5bd907f03f9415e82b81fd0b5241b4533907516022e2482d9085207a2cc48408c630aba36cc6a18d8519d9350e6348b29165640fc5838b0d161227d472c8a3904be350c5d85057a0da299c83a905b210a40f4598819f17463dec6b58e771a2a2e245ab8b59170626bc8248bdf20ae3dba81ed075210240f4839905f1a2a407481f5085894a420283ad08120da416c6c58d27207a35e46858b97135e32142529021033e41245ef8d73194542068368a672102416c83a8b01171207f42d49027210a402c5318ca115c2351c6318c69023636cc5948b2b164e2c345849060a10b1ebc82d50279ce63614813508399ea399283aca671cee34545808b88a03f2ca45938c451c4d4206836905b1b1633a46938bb51af20f7c6819081204223e40cf80bb149a40947398f4f19da36142d4905120da362c6938d7920b64204810819f017629348128e731e9e318c634907b1c8e407c08f50519a5e07f2526c9af151a29348288f6ea103362c83690811b1633a45da83df1a06349c6bc906d20b6318c634906b140e2cb45938e771a2a22dc5838b0d20ea2c245868b071cee34546c58ce9176a0f7c82d8c6318d241ac5038b291656420c8368a6514c641a2841d0251daa0e847a28bb1012a375472c81f11b0d41d6697901f113e02545d88f4520fe409476a882520ea2eaa840c1fd0b5236146768f4f116e40ea83fcd8b19d22ed41ef905b18d2417281dcd271af226bc6858a63173a2b846508e731da6351c5e18bf3151a293474e8f6f1b9a2b146a6506da0da2e746568f1f19d941b68358a0720da2e746568ced20b62e8c7bd8d6b206e26bc81d8207094a3d2c5988bf3033e3dbc5438ca2a07741ac503906d173a40f482f82071e9541b68358a071e922e74656906d207631a482d9079204941b60fe85a91b0a33b26b7c9c31add41e65848b0d1cee362c33183df1a06318c5948b2b164e098408d90791a5d40ee8128ce9173a32b46768d850b5207f45da83df20b631a482ecb09161a39dc6818c6316522cac5938261023634bc83ccd8720c3396412f8b93188a389a82dd05b20c241e483e907914ce41ac503906117463dec6b58c691ce63d3c6768b01206e36145da89af0b520f7c0fe8d031cee34545c48d8b20ba41ac83c8b0114ce39dc68a8b891b16349c5da83df161a2c1c5038c69207639dc68a906b20f239cc5808bb507be2e8c7bd8d6b1e9e33b481b8b0d160e281c6348b2d164e22dc76a87a107422eac7a28bb10c56325483a503ba04225642a083550c4e3b545d58f4519ee40ec6ac505d9a5e417445b8ed5188a2fcc8368a871945417682d906b20f239cc5808a671712362c5da8b0d160e3d3c503906118d2408483d8e471daa225c4fa8d4320b941f65d18f7b1ad62e748128a8d149a2904387870513c635e481b8f0d1a4e33b47a790671da622dc598902f1ede2f7c4c68edca0cf3c345338bc317e63b747b78dcd158a2aea836cd271a163dbc6e6906ca0f7349c5d18f7b1ad633b481b89af20f62ecc5be8c2b1386419a83dcbe917ea33dc7e5c8891a3b270c5975071a01a3dba83accf118d6415283ccb9d195a33b483c906120b641ac5d18f7b1ad62e746568ced206e281c7a490251cee3454622893f18d22ca4593907520c2416c8358ba31ef635ac5ce8cad19da40dc4d78a071e92409473b8d15188a2a346348b29164e362c6748d27176a0f7c681906f1e9622dc810902b1ede2fd467b8b07161a41c46068d1d1ab141c65d58541121634bc7a28889176241c471450758cc633bc1ef85a91a0641cc5808b0717122a5c5368a6f152a2ea483a90691f96) (ReplayFast.packedGroup 6 0x3c7c6518d8b173a32b46768d850b5207f46938d79135e342c8358a07150e415c67b90991b16349c6518a871af226bc685905719ee1ddc5ce8cad19da3efc8358a072142362c6938ca3150e35e44d78d0b20ae33dc6178c45213d42867a58bf31b9a3da47ce8c8518ae42845d65099a1320c0c7a550a18516127408e8fdca13f1ddc624863d1ba1341e5578d8b1a4e35e442a8b3b16722a2c6708ce311462ffc7c28e031bf621041ee8eb31a0d42765578d8b19d22ed41ef8d031a4e35e44d78d0b201a2a3c82b8cf7095234bc668c74719a1426e35c8eb2a13331a473b8d8b19d22ed41ef8d031a4e35e415089af1a162a1c7838bf320ae373467b8c850df212a45cb8bab1a5e2b145e389351b61425e1608e56a12b2dc471950939b162df46518a8b155e349c6bc885516762ce43a38cd119c2338c09581b519063e145608d069ee7328c6c58ce9176a0f7c6818d271af2215459d8b391cee34bc6c386fd19c2366c6714fcb8fc20cbc6df4ad58f96408a530d0651c1f02a40c48c991cad41b6810906d20d6281c5ce8e0f195a3d2483790249c1f362c810906d1b0a16a40fe8ce9176a0f7c6818d271af221548358a07173a2ca459d8b2716723d247a590251c1e31ec5308b7d155e2a440c58e0319a231c46228d2f19c21f847148ce30612228c67b82c5049a3b3a707ca4f1b16383c5be8aaf03162b5278ecd8b1a4e35e44d78d0b201a415c78e8fcb19ed366e555812b19b141be8378f1ea0e32a3c8384a619b16349c6bc89af1a16204c78f8cf7151a415a81cc5db0d723532668cd8b1a4e35e442a8b3b1672380c53fc12b20452b566c58d271af21c3c5488df710aa342c65184f31c0a403478f4e0f949e362c6c285a903fa39dc6748bb507be340c6938d790e1e2ca45958ca31512383c56a8df7023609846228d871a5e1f846d187e71936172c09a8e5895ab2a246c58d850b5207f473b8d271af226bc6748bb507be2ca45958c47121e1f143e88d870bfa396c4808cf51cca3c7c5428bf917673da45ee8ea69c1f2a24631870b1bee1f446c3506d973a33b4656503f8a961f845974fbf9f7e40fc677508f9e8a41f63288c7c96af36142d481fd1cee34545c48b5716b2410a6a1c7911b0d40fe7df903f19da41cc6a184a520fa2cc2584cc2d161141f683e8fbf207e33b45d18f7b1ad6411481b893f135e423c8369049131a2f945ef8e0f17663dc47b78d3915aa29fc6858b2115b140fe7df908f20fa299c6a1906d17463dec5c0903f094a33445f99039178641245308d790f4e34e281ccb3120722df2848c4f7074a3532838cbf320e13efe7df8ced1b16349c6bc89af211e2df483e8d43094a408478f904917be2eca7dfcd8b1a4e35e483e8d43207e12945e190492041423e83e908f1f7e350c533906d17463dec5c084a519a2424483e8a671f7e2c048478b811a8633445f98bc314ca298c8368b2d164e08945218c45043229440618e9d201631ac229854b1a9e366c60c8c1b0612325471f8769203542466bc8d27166235ac8178a6197e62f0c530898d14aa3a846f08edd1e1a42444b284e4a123028c1e387511e0e3dc47008e0f1c2a2b542ae9091142e3dca848cc6d152e08e2847d07d1f7e350c81f8ced19de2e8c7bd8d6b094a41cc5989045206e26bc8248bdf1ede2a1c6514c8796023f3a822ca671b0a16a40fe8e771a2a2e245ab90449f7f3efc6c58d271af241f46438bc32091321e7df8d8b1a4e35e449f8d0b20fa350c836903f19da3c7c815898d1c1e26bc8248be517be3dbc7b88a7f15aa2c846a64fbf9a86129481050898be62e5a83ed07d211233ba846cbfd1c81422683e8b9d195a33b4839908916622e8c7bd8d6b206e26bc6a1906b140e42347df8ca2a11b2c041038f4b17e642347b78a8f1a72321c6c2508d97463dec1ab87a70a8a3eda7dfcb9d20d6281c6a182071e962fcc580907d195a33b4839908916622e8c7bd8d6b206e24fc4d7866307be340c8368a871f3a37347b784750a8a36145d68add0b5230a40fe8e771a2a2e247df8c63084234bc845c6811c8d41165ac9044a11312946a1504fa09e40f282ecf4f1da53f3e33183df170236cc6c38fcea10f053478686371c2e380430a86571b4941f68358a07173a41f46568f4b1b1633b46938d79135e421c78f902b17e63dbc5438ca2a10f350c2529020a0cb2ca459580a920c93c1e5438bf31edd41f61038d42961322246a7501da01a2df2841d0831201350e6a18a67203a2c045c48d151cee07f42d48d8519da3d3c813902516122c345328a63173a2ca45958cef20fa318c481811b04c236cc8058e5904be2e4c7838a55116e2cc46938d79203e41e45ba4f07a0323b4a83ccbcb0ed23a7252dcc3d02463ca470d4d439a862e746568ced17463dec6b59037203a41cc580905f204a198c1ef8d0320da41ac5038a5b1206098459888b71e962fcc6c285a903fa39dc69790791a2a0f5c5c48bab14da29bc7834a5b973a32b46768ba31ef635ac81b893f044a1c3c8398b01149e417c836906b140e296c7a588b716623efc5c48d151cee07f42d48d8494b3129c6ca4a5b951a2fcc83d8a5b14b2385283fcc2b1c8d33be5c08d6516f607f473b8cef1a2941ce83990851b09417e8358a071e91407680e905f20fe421c8128903204209846c58ce9176a0f7c6818d271af2))) (q (q (ReplayFast.packedGroup 6 0x202c6ac8ddf215f33cc2465029a0d6281c7a4902714ce40a2850cb9d1e9e32b473990a0a13340945469098a07f30ac81f50ad90fe14fc7328ac71ca9322e6678c9f05f2004c60e8c8b1cc9355627881e310523552590cab3164142ae2788a8f1ede37340f18d549b7f1a046df50a983c620a46d24e278fc2389a661cca3151e26bc42a8f6d032a38126a5d0171922395a807cba316762ce411080df1f9e40ac37e8d9b1fad35866b08b909767328c5fc870f135e37dc48787c5176540ae33183df1a062e046978fb92015375e68a8b89152e29b45378a9b1f82375c28d8218a07f270c81f4c4799462a1c5fc906d16522cac38789af1bee311c48787c50fa23da47e78bdd0e1617f47538e5b150a420a56ccd0b06ae151456c506da0da328a83ac5a91b0e41d2520cb9d1e9e32b47398a409a27326c4218e5aa12f37647318b23212d35364fc89131a9941b68368d8b1a4e35e47df909116fa344c815900f209241e45e78bc31a9610842ae8cc319ee41bc6448b511b1633a45da83df1a062e045bd90a903fa152c6974d4ba01e41b46c58d271af241245e18bdf17ca2634815909116fa344c1c1893f1a163efc6a5900f20da362c6938d7920922f0c5e790792056344c7df8cc29a9733dc8378b97191232145a889131a9637fc313879115a2387c63890a99b1633a45da83df1a062e045ce8b7b1e3e07f46768e771a5e3d3c6c384531da60cbc6dc50a796a2429661c8f8c9987362c6748bb507be2e045ce8b7b1e3e07f46768e771e9e2eac7698d59185e05142468cf31016388a807d02b173a32b478f8cec973335646f14f2f9e5e12c2815d06d1b16349c6858d79150e40ac5cc900f022a2f846428b970cae414a689cd8b20da349c6bc8d1320922f7c8078cc31aca409a661d06d1b16349c6bc870f19864282689cd8b1a2633b48368d271af21c3c8358a071e9240945278a89120637dc4878b991e3d330e4819024a01f41b46c58d271af226bc543902b1edd42466c58d271af221546858b3b167217448488a8b155e381470183dd19c232146718b971546195c759501d8fa237da5ccd06d1b16349c6bc89af20563db2837c657156627e48374d259a4a342a837cbfd1d6534c655785f321372ff484d4f7399da4172683cd8b1a4e342c81c8d069e3b33fc7454cfd8c7a127472b8e33193212ea844ca55151626bc8068f6f1eda2f7c08a8e9d21123212520d0251522062c5204f01a04a09848504fb5950e415a836d0211b16349c6858ca320da31ec84e8b7d1a0e33dc692c2c5049a412a84ed09d1a1541b68368d8b1a4e35e468590791a4a2df47da8f011b16349c6bc8d0b20da34945be8fb519fa362c6938d791a1641b46928b7d1f6a328c5458f1d20422e04631822101be3dcc0fe8b7a9f6b328c54589af20e240345cb8f6d022a3212692cd8b1a4e35e483690791a4a3c046c58d271af241b483c8ca3204226bc6748bb507be342c5ce8a8720e2415c5cb8cf7190a1be41818dcd17562fcc73b8fb51da534968108f1d0eee33f48108f1d0eee41b452a8ca31b16349c6bc89af1a163efc543907120ae2e5c6448cf7190a2d4461c8dcd17be3a746358d249e0331a48368a6514c640846c58ce9176a0f7c6818d271af208945c08b9d1e3e2dec67681fd1e9e39dc5d586f904160f5c67b8ed31a5e2fdc5e18f009f6b07f47da8f4e9c5b39dc66eccdd1b0933f66c58d271af241b483c8f1d204233a45da83df1f7e2e045ce8b2d164e3c7c5bd8ced03fa3d3c73b863d175633f482aced320aa31ac7168d3119e133f66c58ce9165a2c9c60690a399a6123425d8e3b1c66310424e8e8c99a732646228e549a4b38b469288cc9e3b328c8368d8b1a4e35e43878f1d19a63c74651906d2042362c8518cfd214631a46c58d271af241b483c8a6514c640846748bb507be340c112906b140e2b8456d8e73204e3d3c2d48ced03fa39dc5d586f904160f5c67b8ed51a5e2f0c5fb906f173133f68128a891a4e35e483c8ce9176a0f7c681870f170235945bd902703fa409484c8e7704c233f45d54cd396fa334c6b2902699a740940c590a0a1473c7465190a3151240946b29026a1473c74851906d2042362c6938d790e1e33a45da83df1f7e2e045948b2b1aca2dec81381fd204a426473b811b1b0e17f409a85cb1cb6334c7194f1d9b16349c6bc906d20f229548518ca3204226bc6748bb507be342c7df8a871e3a41c480e9057172e32248128cf7190a046c0c58c39022a37345be8f6d17be2d4474e8c6b1f1a1c242bc8e2d201e1be466150a3a0da318c78e8d8b1a4e35e43878ca3214235948134b999486030c5cc507994aa41e2850d0251512426278ecca320da362c6938d790e1e2a1c84c901d9b16349c6bc89af1a16328c543905719ee41b4810906b140e29548388b97190a04546e68f6d17d22f7c5f98e9d1daa31ac181901d205b32245a8902ca0e329546518a87152626bc2f98ab31d3a2f8c5ef8ea702423da284cca41204941b68108b9d20da32b467690991e3e41c4651509d91e2256c825507198f6362c6938d79135e342c54390571eda33dc08a82c5190942666c5909916fa2e746568ced1b0a16a40fe8ce9176a0f7c6818ca3212634bc78f8a8b1b162e746568ced1b0a16a40fe8d271af226bc685906b140e41c484e8f1d1e9542665ce8cad19da) (ReplayFast.packedGroup 6 0x34845808f4f1ce642646318fbf204a3c0408d902b1f9e04d48508a6514c64062850ced30fc238cc2c98d2b203d422669c889503163f3c812896b026a39640c48c991f7e311472a4a419e1a3a8281ecca320da426481e818b112a33bc5478aaf135e318c5d18f7b1ad6290467690731662422453390a11ede3db47f2811516ad4226836906b140e2ca45958f49204a2c047e7896b026a39640c48c9920a929068369099207a1d1c815889519de1c3c6318b9d195a29045808fcf12d6422483c906d1602406c5948b2b026a0f5c72c825f1726407a844cb311a4e422468550559f7e311472a503d994642645d18f7b20da40f4676907319a62cc469c905514ce420281ed06d19de26bc387909918c62e747d38f4f195a39cc83c8b01207a406c5c49057204a3c0408d902b1f9e36ec5988d272076342c5ba8fb5203e33dc5df8308a0ab318c8358a071e9241548128b0119da41b46778a87135e2fe47df8b2d165618f46c7906b140e2e745f48bf31e96202c5d28e5512b623c478e4d8f9ed23e740578195121e04846c28bad1b1e16a464581fd215a39dc68a8b89152e2a6454d8c2504ca343c58c8b1f1ea23d4c7aa8e6f19be42c4738908b026a17f45bb89bb0b820b2c2a3508b9f9e07c4845902aa1632364093815c9a1f318c8368fbf14c2343c7e7868103e240aa856c93311d20232645c5130206006a5d2c80b174a322c8568f64a0ab41b46318fbf04c2046c8158b011f9e40a609a8b0116522cac2e58e590e86240464d8ec519ea0f9c6538ecf12b638cc72e83d716692efe64a8d589b772c04836907920363efc1eb81351b7631ac5268c7b1c662efc80f509997463dec6b5906d19de2e7484c902920aa328a814d03719da32b46518a5517463dec6b58d551f8a2a3c557902d2052053418a84b91e76381470183dd1dde369455185f31dbd40a652a8d5509e22a3c8558f6d17be04547508d7b0be62d546404fe58be629545f08bdf1fca3a82816cd55151e2fe47868f0f21563db47028bdd113a3c42838cbf31ed1415684c906d19de2e7482a8b0120da41c4816906d17463dec6b5907120e641b45808cef151e215481490b1204a403c22c89af155e3efc8358a07173a330c31e8c7b03c6042c4148add21463d2c5f98f691f3a06545d690a119b230a454a8a9b18e2091452b8d4aa0ab2cc469390731a1633b48448caca14718f41818c2f188a3742858d06d19de2a3c5578a4f176540f6580903ca0e31c3c8368cef173a33b46568a41160241b4676907920363d3c42a89af151e2abc5d18f7b1ad63efc5ce8b2d164e330c838863d18f6042c41490b115ba349c37c900f21464152850c1e310522d5a84ccba31ef635ac8368cef173a42648508ca2a13335e481b8d271a7233b45988cad19462e8c7bd8d6b206e33b47a78e7320ce42647eec7771a422c0452a903719da3d3c278906d1f7e2e7431e8fdd0c7a1ddc6908ba31ef63f148368b011712345473b81fd0b5229547df8da91d0212e48518f2720353a0631e8777150e13c46728e8117d22fd46ce83031016427a740cf6f1ed237347ce8c571af633045aa849d0516200c6408e811c92009466384bb1d26367473181531c653f767698bc31fba12e476e8c6b0be61da4640901b18822d447c68a1f188a39527eecbf317862a1c6908ba31ef63f148368b011712345473b81fd0b5229545328a6309e22fe47df8da919ca3c1c7b48dcd1f3a315c0908d7b19822d5424e828b190217cc55980251dba3a8c5418d9d0ea22f4408e82191fba31a45214f278ed22f2c76e4d2192b623c45c1506796022e8c7bd8d6b206e3f142788b9d19da3d3c52a8705150e278c8338ed31e1a1a748368b891a2a39dc0fe85a917463dec6b58bf91a423da46e681211b4a17cc5598edd17c63c42690ca5520da36a46728b2d164e2fa45ef8bf517da3b746ce8cc118d61da418181e5203633c46909016a07b3e9c81e50a196022e8c7bd906d2142415c8398b3119a634e48168b9d0eee41b46778a8716021df422c89af1f7e41ac503863d1e4e18f43bb8b0120da3efc6228e550dba004c64d8b9320ca3f3c713902b1bae07f42d48d849e4f3d2c5f98f691f3a315c0ca890f175a36142d481fd1cee34545c48a97153637c47e7826514c217f48328b191e4e16ea850d06d19de2c04814870f21424094676907316622a1c58089af0e1e41b45d18f7b1672293c5d98df71562243c7b68c7b188e34e48278ab9156e37146738fb71a5137165808dc503662b6c1878d711b6a0c8a816ca67207942ce4ad88f12085375e6eb8e769c4f2ca45938e2699a72ea48275057a0da33bc5438b01135e3efc5ce8ced1e9e32b452a90792036415c580906d19da3e9c5c48d151cee07f42d4907920363d3c54389af1f7e2e8c7bd8b9d20e218f48588d390eee334c54389af1f7e36a46728bf31f3a33046128265188a42cc72a4cd39da6428c669895b11e23a3282bcb311a4e2df4685905719ee40b42f98fab1d3a3b4c5e781451ab2311461790b4a05b349c4d78d0b20ae33dc6768f4f173a2e5c6428dcd17d22f7c5f98e9d1da631ac0a2902ca16b42bc71150b399223d92851cb01165a2c9c606820b214542c6580906d19da3e9c5c48d151cee07f42d48f4f1f7e36a46728b9d1a1632245aa8c851b9a2fd45f68bf319ee330476986f91006)) (q (ReplayFast.packedGroup 6 0x435654a8a9918d222f46ee8baaa1a733046725041955e2a2c82050b5889216b4229854b216a057c6f750d1992a174c3da85ad1df63ed47668c43004e251c6098cf116461eac6f350cf82d63d441c090aca03b2a2408d901ca19b3fa46e050cb981a400a864cc3718253f2655786fd08123f2470250c795663c42862cfe91719430e75890c18cae41aa743c0131932327c662819d1d0d38e663184531b222abc3d38b8b1c723c1a85fcc6913ea42d43e48f44a17b3ffc79e50bb993e004c68850b9955e174470250b79af23cf46948d6b1a7235ec5578d55112a1bf46b98d6d1c0934463da8e54959b063c61290b09a7705ac3f08dde9c733ce418a4d71985630446678cf31e163d8c71788051f2536961ab85451b4942d62248e251afa3a1e0138e869e47357c69f8ae5004e3c8a735cd671fa133a66848ce91712345473b8adf196e359c6bf8cab19ca3d345cd8c8d1fd22e3473590b5195e2dcc6848ce91712345473b8ed116ee359c6558ce51ae139ae6848ce91712345473b8adf196e32347f48b8d1b82359c6558ce5173635fc6518e6b1c7232bc66b8a870e4a081c2648b7705421df422c89af0cda106c6558ce517362f246bf8d09194633a45c48d151cee314c61590050ba635848018ca517423fdc6348c0d193e0ec45df8bed18b62ef40098f6b14f2003c6ca8e5517b2301c69d8c63190a2a045668ac9159634443a78e071e6a12c46a44e6b96ee26bc6848ce91712345473b8d67195633947688cd717e62a1c8098dcd1cd52dce10384c900be106c6158dbb0ba6329458c838119d63bf45b985baa16b345473b8adf196e32347f48e391b8136d62298e549c73345473b8dbc9c7f309c71f4afb96ee26bc642900d1ae538fe33d8d5c9de7287c64a86dd1de638fc57d8e389ae3335c8098fab172d307e2e58c1ea1672ae455b90b29f6f1e643948ee09b8b112c6f6503b876240ec7ce504f966638da65ac9bd160b30347174b038cc60f7c6818c4717122c0c5828dc11fd23a4c68685a89fd33fa451a8cb4988f3e846768d851a1a16a2749d09f14ce2c045c4509f9b0a3a066768fa49a972bfc57e8fe91719428e78a80a2a01f40645808b889f6b27c47da4b779af2349a845cda51ce31e447384f5793fa2b946678f569ce305246f850b19eca0bd47af4b3d833a009c59e4cdf990200946ce4e6f9db636546938c070b72371a7aacceb0b753d4e33d8e649f172f547c54f518252097477d4d0f99622e6a7e8cc8d1fa23d325c8c8e50ba62e42856c8e51721322e4f38e6c9e3b30341058e229b1f065c6bd4bbf97da3e72732c34f1b9535864728d60993b32747324d618992174c6b08dde9f6b0bb477d4b9b9e9a2e6a659cc2b19652dd67b4903b8dd63daa6ddc725185632ea7f4cfe91969415e6b38d7f195e32346558ce51e9932be7f48caea03332c47dd50a19ace32aa7d7cfaf140e299c7a54f01808630846068de31f01419e30e902497b721544d78ca3201a3814173819517b63daa7eec54b1386353a844cb81191140f65918e60a1071f2c6ebcab11f092e0649a907f956611042045055982a372a7e7c80b1ec13f8e5588fe2a0f70cbc3f08da3089232640548e549faf195c5fe89f91dbd2e8e5d18b3b167204ac7eb504597f63a9a5d8ca531d4d3bd609f8ef4992f2ca45958c730dfa321c0548e5aa03f39545638e62a0bf39cc82f8f4f14ce42046764bcf89ee0f747024cc38cae2acc1224e4780d2391a7dfca6f21012e2e54a8a9b04892f6e5ee8bdb1d4d32ce4058cb2a13332a46ec506da0da33bc5d18f7b173a35ac84c8b8b213241b46778fbf155e1e9c2e88cc29f7f3efc6514b8b89e23f1481b902f19da32b44c68b011716318c210902b194629546768f4f17463dec6b5906d173a2cb45938de109723c5c76e8be5179e2f2c5e1906b20363b4c6408c41117a407c64b8e3a971726345d18f7b1ad640dc6768f4f205e3f142788b8b1602263452a906d173a2cb459384b91e1a3c5c76e863717ca2f3c5e58bc31bfe380480d8ed318da0b8c6348a39064e41ac5d88c810c56310464a8e3a9717328c6f0ca55150e3dbc7b68be117be04546f08e9f1b4a41ae5598eba9f7f26bc84c8ba31ef635ac8368cef1f7e36a46728b9d150e41ac533904920f22e2c5e78bdf17863dbc6e68f9d208a151456e8ced1e9e3b4c5808c2f1712406c68a8d59028a39dc24681fd19e616a47188803198141ae836909917463dec8358a07173a32b47a48ced19a634e4580907b18c6240c2ae90251f9e25ac83281891932415283dd06d173a32b4676909914da2c048358a071e9233bc543870f20f6409483f906b140e3d24387906d19de2a1c5808b9d195a33b4536907b204a1df422c8b810b2e114c7e7902b1bae3ee4840507f96022e746568ced127e1df44d7906d1f7e41fc487819521022a5c54a8a9b1bfe37c463d8fcf14c217f48328b23210541fe5ce906d19de2a1c7df906b140e3db47b48c7b17d22fcc5d28f4aa0f741ac5038f49173a41b45278df720f6291c3e88c4520d23d2c7e7902b00d241fa536ca6d210142665d18f7b1ad641b45948b2b2132318c81e8d79206e349c6768b311e9e39cc580908919462e8c7bd8d6b207a35e46938b31206e33b45ce8cad20da33bc7ee906d19de40f46bc8d2716622e745d18f7b1ad640dc6768cad20ce) (ReplayFast.packedGroup 6 0x433e56f8cb72199403e60985209f5b29947d68fa4a1ab32ac6868b7aa13f3d1c79f8d81966e33826c7c05f1b4d4166559905899bf13c466f8d9d16aa363a855caaf151e1d1c8558d55062a3cec701505b984a416a70ccbed1c312d663d18b829adf30ac6b750e5994643945ac8d81171229bc33183df1a06311c5338d0d0b52427c6c28ced1a9643546578481201e359c73b8a53219e08f45b98fc3146e28fc0618d2f0ba63a1c72a80df07d630746c3816f152d28de8728b591b022e2433183df1a06311c68685a91b0a33b4533909f14de352c86a8caf16e63f0c11e90cf201e359c73b8a53189e129451f80c31a5e174c60e8a971b0e0fac51b4a97950e2a6c54b855d1f820cd41e98eeb1e1a41c448781951be128de0948a36a19f360433183df1a0634345bd900ea1ab328c8728b591b022e24537866307be340c6238a671a1a16a484f8d8519da352c8078d671cee294c51f86550fba34bc7e184c921aa132473b8c4f0ba6433c6c3811b203a439c7e050d58ba6358486790d51b0e182c08d8f391f8140ee5f6903a9b0343946c08d151cee2b7c65b8d7f1f66328a6bfcdc11fd2359c4f38d7f1cea298c5ca8e6c9f67439468a8e771ace2b7c65b8e6b1fd22e345168fb3195e42f468a8e7721ca39ac6b38adf196e3fa45c68a2d1f6632bc66b8a87147a311424090191a36294c5aa80c317e6402c2e98e871e6e25446d28bf114813cde68a8e771736428467250bd96e632c2520c4f11482320485e8a83894a037c72a4a41950e2fe45298bd1156617cc5208ea302422a0a7d9cd151cee36f45cd90a119c92c0e5db8e82996332c47684ce988823f4a872d0e519d239dc5818d1499d32bf457f90e51b823fa46b38fd09d2730846ae50e59946198c1ef8d031a1a439473b8d15201e3a4c5438b7a9d27198c1ef8d031a1a16a48728e771a2a3a4c5168ce9195e2c045c48d8519da2bfc57e8fe9171a299c8078a53188a28fc7d98a3f188a198c1ef8d031a1a16a48728e771a2a3a4c5168ce9195e2bfc57e8fe9171a2c045c4900f14a6030c69785d316f63cdc60e8e7918c615746c38129146e344400981d5193e2cf46624e798cc60f7c6818d0d21ca39dc68a900f15fe2bf42d48e931fd22e345168ce9195e2c045c48fbb16f6294c6228a3f018634bc2e98d0519ca2fcc79b8c1d02de2a5454b8e791f8211641e98ed71f463c3423e8f431f3a384c71c8cc1217e333c5664fb3a00213241038fb3040e132420d8a951cee34546828e7917723f147d18f431a7643a45bd8d911a221b747da8db69f6734bc2e98b85200635847d98c0d18d2318c5d58fc11bb6367c4e54d9198c6114c1f58d911b0e1e9c7e44bb9840e39dc22c82a11f8243546318bb9197128de20d8aff160e2c3451b4f378ba6129406f8d110026075464f8b3d1989307654d8a951cee345468290e91f8a2ea44d784591f821cb46318a85155e34e42a58cc5199e327c17c8c1d1bb2313c63d8f0699d3198c1ef8d031a1a16a48728e771a2a3a4c6518aff15fa3fa45c6841b0cc60f7c6818d0d0b522c0473b8d15171236146768a6715362a5c2e987dd2002132447290ad07023bec62d8655147e34bc8678d8702361f446f98fc11dae1b12873cf150ddd43968728ca2948329047b450e5a1ca2a1c66b50e5a1ca359c8738cab19ca3d345e48aff15fa39ac7f48b8d0902403c68a90191a36294c67485b91e6e26bc07284590542314c2e9823d19ae43ac6a9851b01863b4426482071966400c8028d611fee34b45918c21181a2e846348c5b0dca327c6af8bbd17da0ec481d8ebf00261da47b58c371a2236546e98dcf18f6318c6038dfd18e2304c6e38ce70eee18ec1818e7b1efe360c6c850eb847a174c62989af0902406468d8bf11da2081c8028d611fee2e843f082ed17da40ec67d4bf1847a174c4d7848117e6254474e90791f3a31ac5de8ba107862b343728381193e3bec00990d09a77037c69d8bb99772344279bd0e51ace439c6558ce51e9a2f2457f8afd1cd63fa45c68481201e345480c8d1b160233a46bc8f370902359c80c8d1b201e335c5f8898b1da2132410387251b4a10fc80590eb1a221b740098fb5176e34ec7a08f3c9e6f174c11e8cd71e6e2f2468a901914a62fcc4a88da51cde08f42e984812032346c8758ef3047a174c6bc8481094a2c1c87490bd1af6373425c8f271dba2ef46358e2b217a35ec08a85d318ea2abc85b8ccb1b6631c47a88381198938ae69c854b198a1b941c08c9f1df6004c8684ef39a221b740098c99193e12ec6528cc5159a306460d819d174233ec7ce84b91e4e3b745de8c6b1de60f5c23b8e2b16263bea737c0c31aa53cde76884c9040e32cc80190051ac23fdc6968b23184230345d08c6918b61b941c08ccf193e2ef45f683b11d7e004c00787691b4a344463190eb1aa630dc79b85c90c763e0480a4f379d8a378c7478f8d18f63dac18a84b91e6e39bc86e8dfca1d7037c22983eb216e36ca6d2cbc914a609044c68ea11d3e3c346d28f6ea1d334a479e50e79ace2e6c6558ce4a0af081c6dd50e5a1ca36f482b50e59ace2e6c6558ce4996332c47a650e38ba6433a51bca370da2062462f8e58a1c32acc5628408a1bf08c470350dd98e2304a868cec315d21f2459990d0a1b72ac47534bbf950e2efa86ccad11909435e4fe89191d99))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291c6d186c71462314c62e8deb1e5622cc0eb88550efa11645248a6914de39346518cc3211539368108e4d13522df485490409c8f361c4f68e4721793b566d28ced21263efa6d1cbf107be340c6d28ced1f7e36142d481fd1a5e318c6b5903708b229245228b3b16722cf267ecda519da3efc6c58d850b5207f473b8d271a1635ac81b877d08b229245238a4517e20f7c6818cfd18c6368c6978ed5204239442cb8e71194539466d28ced1f7e2fc41ef8d031b0a16a40fe8da3212634ba6d1ccfd1b4a33b47df8d8b08a6037c85ecb7d217a408267ecda519da3efc6c58d850b5207f46938d0b1ad640dc5f883df1a0633f46d18d2f0d02394467b907d190a2e5c5fe8a611b4a33b47df8d8b1a4e342c83e8c85172e33f45f883df1a0636142d481fd1b4634bc7288cf7004a3c7a530ca6118d236946768b9d1b0a16a40fe8e771a2a35ac81b838314ca2fc41ef87e107ae136c7a58bab1e8a2fdc6058e0918e21d7c6a78c25175929868379020a0fb2fc41ef8da519da2e747df8d8b1b0a16a40fe8e7720fa361c6938cfd1a06368c6978e5119ee1a046348d151ad640dc1c18a6514c236946768fbf1b16349c6858d6b206e0e0c42a8d4d1d02353c638854b18fa2df45678cbc94c340843f083d709b63d2c5d58f4517ee30043288d65032e382265ec63f19793a065ce8a6518563a047a5507d9b4a33b47df8d8b1a4e33f45f883df1a0636142d481fd1b4634bc7288cf70d0231a473b8d151a1635ac81b838320da313c5948b2b164e25ac72a86dd0026326c5c98e591bde04d44c182f318e240846428f451a9a41f26d1cda31b4a33b47df8d8b1a4e41b4627909314c241942fe8b23120233d46f681e517ae33da6d1cda519da3efc6c58d271ad640dc59d8b391b4639b463d8da519da2e747df8d8b1b0a16a40fe909319462fc41ef8e771b0e07c467e8d151a4e342c6b590370efa11645248a65148e29148368c4f185a2e947a58e8120421be440a8df29cdb36946768b9d1f7e362c6c285a903fa424c6518bf107be39dc6c381f119fa349c6858d6b206e11644d78a65148a41b46278bd719ee30b48258ba51e9635947408bf31ae6408464286f9172e2e045d54da399ee2b5468c8ce119c533f65328b9d19fa3d2c4058c2b1b4a33b47df8d850b5207f46b59037135e2fc41ef8d0320da313c651863d209a39546ad80131eca2e4c1328d651b462eb45438d2f17da0ec48498f6b18f62e9267ecda519da3efc6c58d850b5207f46938bf107be340c67e8b7d212639b46978cf70d022c2267ecda519da3efc6c58d271a1636146b59037135e41b46278d651d022fcc810909d194633f46428ab51ae632240cb8b5119ee30b40f28c39199139c66c38cc3172e39c46424b3d99c2338c55881b50b6936fe8368c4f1b7d3b566d28ced1f7e1ddc8494bd79b4a33b46b590371f7e2b5459d8b391a3233846714d1997fe30727bacc2b08a63f726f9cbab1e8a2e041188b971be62ed64a58c849ca330b46d28ced1f7e362c34088890952353c8108453217a2df2842cfb11b0a2e248424f858316380a52fd06d15c2328456d84d304823d247cf5067a0da2e747a78cad1ce6419c7694d17a0da2e747a78cad1ce610148124f7d9b16349c685900d19a141168368b9d1e9e32b47398729204939d65ce8f4f1cea3b4a59fd04d051633d4731504b9a161e8c39a904aa09b41b462781d50c7a39525c7d06d189e18f472a500ba0da402c5ce4ad596762ce456a4a5b985e296c6ac5095916a331c6d68593212a365a64ecc3916a2332267ec28b19fa12745918c9d1c652c06580904d171d36ae5808dab171e2cfc8228d7899f72c045c74d0599f634126c9cb011b26279c6d585b91a4e3df468b8a851af206d452f8c031f0a1f2c67b8d0b156a32140958b7d0f4633844ca855f18e239445da8f751a32195c7598545185a2c743728ccf15ae001c6728bd71955406e580901a9a6f2c043318d191a6e3cfa7bdcb011a2d371e6e38d049a7334e47bd4fc59f8a3dea5b7cb6f1da92d6e5808b5a9d172c047454e8f96023a3a746cb011d193b3e5808ece9e932dbc7a44a39960228e273ccb011b553d2e5b78f4a9ad735ac7bd4b8996022e225f8cb01176929065ce8a631f4936965ce8a651f493cde82885a8a01709047d24cd1955e334282ecf7b16ee362c6b58cef206e33b473a4b95972a417285ed091194539b66838ca2972b41b45ce80891f4939d68368b9d12a23e92740cb9d20da05bc0448f1f1d013f8e50d8fe2a033357c80c4f57985a30ec7ab4fb397e62e7a84dcaad2135323e6278c8ea01f403c70d4d7f98762d3c66450e78f76177c6cb4dc19f3e37026f8c7771bb137166f38b231b893c366038aab109604ac7c24eeb871a2f342538c071b29432675f90c89f8330ac7b04a59979a003c52c4a97818634ba52ccc011102296269fcc2d1a7d2d162ed83dd1bf530fe61f8b451c3530760da8dd6946f13ec6178e1a9f8705bc7834a35847a174c6624f5d8e4a17bc6884fe795562ffc7f35041912a410280cc6e31c3532be6e18cae9a37323486a8ce51e99409e8139024971f36ac69385b89a532b7c65b8b8d1fd2359c7e84ce79a0a36848728b3919cd3dee6828f7b21ca34a46d04b6f940e2dbc5c74d059a0a345473b8d1b1f733ee480c4a33946628bc4f38a351eb9) (ReplayFast.packedGroup 6 0x353c5988d8b20be41b46278b2915c22cac6508adb1746318c0c58747112a3e7c8158c8701521a0472a86dd193604d472c4ba39c8e362c5578ca31516353c598905f1ad641b46278b9d15c22cec6508adb17460b9c37e83dd190e3d046738bd316ae368c8368a9314ee29e4788830b07a6324a5abccad19da40dc5ab8a57149e3e7c1108e0f192d2d5e22c8b8b21b62fec5ab4ba39c8e362c5578ca31516353c598905f20da2e745708b3b19422b6c5d18ced195a29dc53c8f4119ce34c47238d8b174633b46248fda9a633e7c698902b1b3606d46d789529a631a046984ba39c8e362c5578ca31516353c5988d6b206e215466c8e0518e22e8c1ad902b210a30b42548c45165d3f765208a6d19d934c67138e699cea33ba649cd490489389e06f8e2719262e3a6a7ce471b16417c6b5906d1a9e41148128ced068e40dc22c8aaf149e2e2c8404d4f9946391c6c58d4f19da402c677509185a638426a7cd6b206e21545458e471b1641b45ce8aaf0ba233bc120816f0f4e3d2c70190411856202c6388ba3190e40ac1f58d4e9c8f391c6514b95972a2e72723cd271a162e74723909120e633b47348cf71a62349c7348cf71fba391c8488d0b20da313c5948b2b18c622543a38c87205633bc054868117ea395457d8d130db934c66988cac97b72fd47b54e699fba391c848907319da39a481587471c8e42448398ced155e2a2c6938d0b16ee41b45ce8cad14ee2f6c6774e69985a22243408b2f0cb639d46774fdd9c8e42447e54d31955e2a2c5bb88551a622e5c64283dd0bb63812723caaf1a4e342c5bb88551c8e3f747348dbf19fa357c6958d0715162ddc42a8bf107be2ca45938c2d111212a47b08e211386318c4f6906719b233b437e90751b09341e67b8d072072375267ecdbf1fba349c7e58d0719ee222467e4fcba0e633b47ed4dbf9fba391c693906d189e037c6df8fcb095233dc683907319da39d46774e699fba391c5bb88551a4e2ca45938c711cd231c47ee8d271a162ddc42a8bf107be2ca45938d5f1a563cdc6838cf7185a12a47b090351c42270c4f6906719da36142d481fd1cee361c820900d1e3d3cde7ee8e471a4e342c5bb88551baa40346774e6999fa33dc683835b20e641046768c8713da3f6c05486811cd237ba7edcd1719dd33f637185930cfe41b46278c2d1a4a12a470d8c39187a3a2c24e8b351c69375682f8dd519fe2a2c8368c4f2082321c4f68cfd1fb6062c8124fdd9516349c6858b9d1fa22ddc42a89af18ea2fc41ef8fdd201a410479b8aaf1516341c5fa902b1ed61d1c4bc8cd09e6f33dc6168d251e6e29fc7be8ced1aa6345c73a8dd11b0d3cde6938d25185a41cc6438ced1a2e39d46e8cc49044202a440583031ba133460ca8cd89c8f2abc5458d271a162ddc42a906d189e295c7238c7b1a4a410467b8cd11e6e341c8398cef190e33b45ed8e750e8e41ec8154e4794ae2abc5458d271a162ddc42a906d189e2ca45938e47155e2a2c5bb88551a4e357c6a08d0901be088463180d91b4a410437e8cd918e20d6c7b08c2d19ed34266a08cff173a3f446848fbf1a8233fc5458b9d1fa231d48368c4f0c7a3954340880b212629fc0fe90229f7f41cc5c48ced1a2a2e3c73b880b03fa39d45bd4e478b26334479b863d1c8e1a0472a86dd0026326c5c98def18e2222467b8d07192e3efc6774e4799a22abc5458d271a162e747e88b7718ea2fc41ef906d189e3f745ed88950e8e40ac6a98d0714fe361c67b8ced026a391c73a4fbfa01a37ea723c3031c653cde52b8aaf1516349c6858b9d1fa22ddc63a8f371eb61b9452b8aaf1516349c6858b7720da2b846508adb1c8e2f6c68b818b19da3e7c8398f491a0e254467b8fbf16dd3cde79b8bdb1fbb33bc5bd909303f93cde5f883df1a06062c3a38f37204d391e6938cef1e3e341c6768cf720ce3efe4448d1d93863f02668caaf1516349c6858b9d1fa22ddc5f883df1a06318c5ed8cef16f63c7c6838cd103fa33b467b8d2f185a037c44484a91a3a419a6d2ca8b17e20f7c6438d8719a2354a811cb7b19da39d2849cbf107be340c8498d2e94ff2fc41ef8d031b0a3c7c2d48f7d20a133466688aaf1a4e342c5bb885518ea29fc6419023190a2b045cb502396762ce460e902294ff2cec59c8a7e99fb2abc5948b2b208238146438c7307ba31844578c84a123424481050db97a6436a6d1cda314ca3d2467e90251b4a33b45ce8fbf1b1636142d481fd1cee35ac81b885517e20f7c681906d19462a247238d87023631143638f4b18563f746d28ced1f7e36142d481fd17e20f7c5328f4919fa409473b8e471b0e046c6b5903708b229245228b3b16722cf27eecd2f1fba353c5be8c712065391e6d28ced1f7e362c6c285a903fa2fc41ef8d031b4629947a48cfd204a41b46278e4720423b54130818b1a5e40a45be4ed59b46172c5958b29173a36946768fbf1c8e408409a8e59120233d412f8b93031233cc5328f4919fa40946c58d850b5207f45f883df1a0639dc6938d6b206e1164522906d189e31143638f4b1856389c78e8d2f17563b545c08ca71911391e6d28ced19fa297c78f4da394ca3d2467e90251b4a33b45ce8fbf1b1636142d481fd1cee2fc41ef906d1b4631143638f4b1856391c6d28ced1f7e362c6518a2d20da29947a48cfd204a318c6b59037148a)) (q (ReplayFast.packedGroup 6 0x35e422c89af1a16313c6d48ce504ca330470c8b811c8e425c5be8d8b19de328c69c8ba91712345473b81fd0b5236a4672826519820ec45438d79135e38641cf8c511cea3f6c405866d20da313c0cb8ac919ee2e1c1818c4b1dfa23ec6ef4b81990a2d546448b81004a2ef467b8d59215e3c72659d06d212e334c6768b9d195a29e453b8a751652391c69c8ba916fa362c5c48e751fb6202c7138fdf205630ac6bc82a108b2313c59d8b8519660e046af8b1919d63bdc40c8f1d20362e046e78c8919ee2d541818f671656377a598ce47212e2df46c58cd319da2cc48058cee96572c442dd4fdba12e334c6768e4716fa362c7ed4b299c8e425c5be8d8b19a633b47ed909719a633b47238b7d1b162ca41108b31201633ba594c0a91cea202c6518b29165641345c78d5b0dba2e1464d8fa89ceb391c84b8b7d1b16334c6768e7519dd425e84b904520ce328478f8ceca08b4114676909716ee341452f8f1ea08b2ddc84b904520423f2c598505f8a9634725bbd09716ee362c82f902515c23f7481f902b1b462b6c8184b77a07e425c5bb8d270706342c84e8ab5190a0a2c24e8b9714b633dc7348bfd212e017c24e828b07023c0c63b8bf11a2e2fd40128ced1c3e382426f8cdc9cd339a46388bf117fa2acc02f8383165a2c9c68b8bf5004a33b482c8eb31c3e39047168c6b18ee31a46788d631d2939a66938a5b19ee342c55a8c85172e425c5bb89af207e328c80b8bf11a2e2a1c0128ced1c322eb252dcd271a162ad46428b971566425c02f849d05162d5484e8b770cda40fc6158ca320da313c0f2830314b639a484b805f093a0a2c651906d189e164c25d88cd1abe379480b8f5f18ee314429f8bf11c92345c6258ced175a0ec45c34e699c6a31ac59a867f00860cb44e08d5f1b5a379480b8f5f1c3631dc628853f17e22fac7248d171d66312c67686a3170e2eb255acd27213a30ac84b8ca3156a32246188b511cd22ddc4d7903f194640dc5f84e6999ee07941818c391c361b8c2908d5f1cd2175c7af4bf1973a425c7e88da317e20f7c6818f1f1aca2dec676902703fa29048348d2ea06f2fd40cb8d729cd330447ad8ec8a12f425c4058c2b194641b46278e69206e33b47d39097194641b46278da919ca18f46d3900b150e40845988b8916ee349c68a89af1a1639dc0fe85a91eea31ec8258e1919ee33045fa834904ca200c6b98b85190a0e045b58efc9eeb40dc6768da7201640845988b7708b2349c84b8f75205641b45ce8cad14f229dc53a863d101630ac6518c4f174a318c844906d189e425c6158b3116ee0a847ba9021205618f44058c1115c2373c80d8c0d1aba40845988b77212e3dd48158b3b167231c468c8ce11b8d35767e786e51abe333c64f881905f2004c6ae8e5310062c8c58f8f8b1cc23a141458c411d9d422667b81e51f9e1b9464f8c951d8a004c6ac8e531bc6406c59190a5211139a63bb8ba5209a256c4788b5a9b4f369c836903719da2e746568a7914ee3f4484b8f751cd22e747e88bf107be340c63d8cef16f6362c0fe8b771a4e34bc49f83831a16412c67b84210c4e41bc56a8c7d1c222e5c86c4e69a0da313c84b8c2b19462e942cb8c631eea2fc41ef8d0319de2dec6c581fd16ee349c73b8d2f08b224fc6858d871cd22fc41ef8c690c4e150467b8bab03ca296a734ce6920da313c84b8c2b19462e946318ab50f223224708891319ee07947e786e5192a3b145cc90a69cd332145cb906f170233dc5d581e5028a296a6d3d02119dd40de6b59037135e369c78f8c7b212e202c651906d189e2a1c70c863d175a0d241328b8519660e046ad8b1919d6413439785ba9b4f35ac81b89af1a0a425c4058c2b194641b46278f1f150e1bac6d38e1916a22eb41328803170a357c66788191e0235726d3d097194641b46278a870dd6386431e8bad069209945c28cb30dca0e0458c8ecf19d6369a84bd0971cd233b468290811e3d39a684b8b951cd142068368b9d048205bc7a550979ad6425c84e8d271b1633bc73a908119d9425e3bb8c45209a33d484b8b9d14da3ebc6228d6b1ee60a845ce8fd10eee368c5f883df1a0641b44dc8b3f1b16349c3bb8bf107be41b46278f1f1b0a16a40fe8e770c7a395467f8c990b2641742a581e519ba33dc7a285731cba38cc63580391a9d2cfe6768a411cea2cfc77a8b7b0a96414259fcb8f209a2cfc64c8cf51d1a2d446ec4a6d9da63d3c6768faf1b16349c6b58f7316762ce4638854b03ca337467b8d1919c2338a84bd05d1932425a7d7c77719de39d46768faf188a368c8368c4f0c7a29b472a8ef5193240ac2a5905c9f5f2e747d78b891a2a39dc0fe85a91b09425e651906d189e425a80bcc25202d417617c8dd91cc62d441458e8c9ee72e7481b905d1ee533765f883df1a0634bc66e4e2d97e20f7c5d58e2c9cd334148108e689a0b2cec6824ca1a0da2b846508adb211d42068599080a11f423c202895116de3e7a847d06d173a3d247a585b120493d165f883df1a06362c6c285a903fa34bc6938cf715aa2fd473b8d151ad640dc1c18f450042423c8468b96a11f35ac81b838317e20f7c6818d8b1a4e36146858cf70b5232140fe81971cee34bc68a8ad5211d4236012908c9a0b3414810907299a7391c5be8d391b16334a5d1c28b1d9d353e6e78baa9cd333b47344e479c8e) (ReplayFast.packedGroup 6 0x36146768f4f1ce63e648728d4b155e332c5708c391a9630b45ec8e1b212239dc66b50e59e56279c8678db3205634bc09f8c8a9e5b38044c68bc0989b3e647e280ff18993cae61c8fa91e56386c70e87a518d2335c6a58a53155e2e741ef8d031f3239dc6978b7f0e8e146c641861f12a6022c7748ed71e5a37f41188d490b693cae7d486e31abe31147b04c4d81123bb25eccb9d07be340c2908d3f15ae43546724d3f8dc6357c6bc8d3f1a4d42465578b9d07be35e47a98c69095216043478f3f17562dfc27b85d1179e129c07b8f3b21212b866bc8ae098a73ea46298bd9185e313461c8d791a962abc6658b9d07be340c7a98f2b185e30e46bc865b1c361b8c6af8b1d1a4d3cae7958b9d07be340c86a4f2b99ca3d346468a3319ae34bc3a38c830c3e254c0458f3b1dd23b5c79582d31a2a32bc7e78d5f0dc6386c18181451e7e13dc58bcf4d191a43345ce83df1cee2c5c5d54ccb822a332a743cfdb1d0d3eb67ed8fac9a533f6c694509fa13e439268dcfdb1a3543567ed90d4a1af3f6c86b50b59fb642d2735cfdb1cd53c8e7ed8f22988f3f6c62350a19fb642825ddcfdb17753d1e7a390e499ab3f6c66a4f3f9e7e4392686cfdb1a1936367ed8d8c9d9b3f6c7664e7d9fb639f2671cce321c930267ed8c0896f33f6c5bc4ec79fb63b1a6f4ca9b152a2a026b3cfdb1acd335e7ed8cd697b33f6c6a583dd155e2e741ef8d0318f62d846fd808b0b663c5c6b98cd71a3639dc8668c391862311451f8bd8962f28fc5298a2b094e135458b87911bfe384465985411bd12f667d48c2f1af22e741ef8b3b1a4e3e6c5ec8c0716562eac6068f0b128a12340038e371c7a121c5994f0b98223c2c57c8d709d9732ac6728bc09f173e2c7654ae18bbe349a812cd790eaa349a6b6cd6b1aaa2fd46e78f6b1ada37ea7e5c8811c1140863f88f3317ea39045ff8b3a9feb23947fa4a5f899e331270fc947182542be08a90aea1a73f6c5ce83df1a0634342d48bf317da434c7684ee39dc6387c4c38f9096b32d646b54d058f962cea613c777094a3442703ce071c8138fe1a48e3f182a309a5bbc24d2149328664e8b82a0cf024c4898bff1c81411658e8d269f5335e448c8d26971f2c746548e60a09b333c744500b95562ffc6fd8e1f1e66022a595cb9d07be35ac2788bff180e36740a28baa9b9f228c59d4f899e323e2280dcfdb173a0f7c6818d0d0b5236146768f4f1da639d2857caab199535667ed8b9d07be340c68685a91b0a33b45dec40519a5312e6bc8b87833a349a628c26f1a4d2e066938da98abe2e0a68acfdb173a0f7c6818d0d0b5236146768f4f1ce63e642be865519153e7e57f8f9f1719339e15d90469c0f2ffc59d4a399fb62b7c65b8e6b218931b67018aab167533be0958b3a9e133f6c57f8afd1e112d6639a8b5899671ca45e04a77979209048244db59fb6120411e82071856329466b8c9f1a5e004c6da4d81975236025a1cb4321c92ea68728ba916852cee8728d7915e63d4c6714b9d9af23f1467d506d9e9a323476887dd195d36ce7a78ed3219940ae5318cd29fab3f548724fdf99c22ea473c4e279a722ab45d48e78a19f3f6c6b38fd1219d2afe55f8b831ad5334e7d28e7595fe2bf48624b899f4a43326c5c98d1d413fa66768f4f1da632bc7f48777171a426684c8ae4a12f425c6578b9b19ca33047e7811d1abe1b8c6cb50979b0a33b46564e47991a32ba61acd790862349a869d0d31e992d067ed82c5185a265473082f90af2333c5728bba9c7730b46768f4f1da638d46af8b1c95c72f845608f6a9e83093461c8c2f060630fa579cd79166e349a7cccfdb1af23f1467d83df1a063eb46e150cd95fe2bf48664f939f4a28ca5a1cf531686349a6a5cb551af635aa587cca919893ffe0449048956f2adc8378d7919f5410e54a8a9b09a92ae65808ab71572410a598cb311ffe33dc7d88cfa94d71da45e58d949ef7439459b8ce31ef62ea47a94c199b2e386c2438c19209d421e5359086974b328c6158ba4999731d46654ce9956e33a269dc5ef0e4a34ea7e9cab71fa532ee11e8cba99072a2c63a8c82a1072ffc0da9082a0772a1c81d4fcf98563f3a645cb0f191529be5378d4a97ab2f547c94a5d94ba3e627c8ca5d1f213e2e57c8f8a98bf2bcc62f4c65953231925becb3116fa3d02693cb311a4e3d02556cb7d0b713d4e69385b8a12b0b1484a4c9d8e6a32726bfc4fb1afd2ece5468bb29b73165c6dc4a37987628da613cc271ea52f3e5458bce999b3174666501d949e40727f2cab31fc929362028a4c9fb32ab47ec4e19950e3862793ca551e4d429e39a90a69c63157c6cb4e359fb60b141818c2f116e127457e8aff16aa2064155889f0cfe164c3718e331c6a2cd46068f1d187a38c45718e1b064e0d0c5998e3b168230d478481f69b971ca474e5055a0aa38ba57bcaf715f2372a6c0ce791b023dea594ce790b7232246934d6f98ea35ba598cda121cb43947edcfdb166218f45948e47212e34e45d48b7d1b162e2473a8fdb1016334c6768e271fbe40ac6d98d790efa342c651906d173a2cec6568a9314ee32cc6778c6d0ae6127451c8c8504620524703831d0f8a436c7a08ce699df328c723909716fa362c6778a8720da334c6768b9d195a29dc5948d3917522e2473a8fdb1016389c7ef902b1856345473b81fd0b52))) (q (q (ReplayFast.packedGroup 6 0x337c7718b9d07be340c68685a91b0a33b42d88fa519a632bc6168ae5047a1ddc85d4ee3897235e47718ea5177e349c2028951189e35e46b58cdf1aaa34e47a9902f1e7e31ec7484ea59af235ac7718cdf1aaa34e461a8f53205e3cfc63d8a87173a0f7c6818d0d0b5236147528c4f12a210146168fe9170612746938b41132a157c71d4ea59af235ac66f8d551a723d4c8178f3f18f63a946938c3517e62fa48698da90dc6357c6228fc0a1a7434c80d83c30f7601bc7af83811abe35d43718c55182e3872752cd791ad6337c6aa8d39186a3d4c8178f3f18f231ec52a85bf0ea212e45fc8b9d07be37346ab8ab30be62b0475289e7219e39dc6168e9f17862f2c80d8bab060630f470d86e31abe411274fcf9914c635e45ce83df1a0634342d48d8519da3d3c7398a551d4a322c61a8f531d3e3a8c7508f911e723c4c5e98ce318762d3c6bf8b9d07be340c68685a91b0a33b46348303148636ca6bfcd7f201e318c62c84089d2330d45ce83df1a0634342d48d851ad630b47f48b83168226542af849d1c772c8c71d805f1cea32bc748841b0eee33fc72b4da9860635ac7a08da91b2d37c66bc8b9d07be340c68685a91b0a33b46b58db31a4e37c45ce83df1a0634342d48d8519da36cc1818c350abe365c78d86e29be32e0c5a88f410dc6331c6f84f1b9abe308a752cbd117923a7c7528f9117cd29d61818c351af21ddc84a8e63132a349a771c95309722a1c6bc8f531ad613c470c8bd51e7e36647718f6b1ae6315c6a58d7b19023b8c53a8a7914c62fe46b584f1160636745fe906b1f2e3c6c5e98b3a9e6341ac7cb8f1a9c0f1ddc5d24b03893a29d453c840512a22e741ef8d031a1a16a45818ce5195633046b38c291f5239dc08e82c515662e741ef8d031a1a16a46c28ced1c0e38746cb8beb187a0c0c2548cbf175636cc69781bd12863cc2581cc4f1e9a404c6468303195e39d42648481160632e2771ca7514f210144a88d6b09e22f845f48bf51b3a3b8c2788d791ad62fd46ce8be9080a25446278a87173a0f7c6818d4b187209347f48d39155e410458b83dd1bf638146388c631bea33946558d671cee34bc6c39091026a386c6a28e329dc72e0c6408ab3197e06f44a18ee31e9a404c6468caf16e639d2771c2c5173a0f7c6818d0d0b5233946558cc11f52359c08e8e071cee2e741ef8d031a1a16a46c28ced1c3a365c61e830309522eac6d98f311a5d381e4f28afd15fe1b8c0038c091e0a063c7034f3186f233a2703c3c31c85351679488cc9beb13c46b58bf51b3a2fa47a69013191a0c0c6578e751c3632e467980069fd3093461c8b9d07be340c68685a91b0a30d45a88aff15fa3fa41818e1b0dc635846044d99950e35ac2788f6f1eda3f9408a8d4b19012f567e2898d048237825dbc6dd002635d45db8e3e962f2a1c6b5874719de35546364c23985a2c72827cec3192a413a564cd051af22b2469c8aaf168a254c7258b3a95932b2459d502196f632c2564cabf15622b248108d0518452b2659d81b517fe34145588f8f097240dc7054c7d999e0be46f84b4595162d12810cd4b1a0a40844f3843f18fa34143868e4b167531f663e8ac917fe2cea63ec9e70a362d446828d791a962e741ef8d031a1a3d4c6b58be117d22fdc5f78b3b15623e3c7cd8d2708fa14dc4e584b104de31145728d5f199e206417c8df118f6348463e8cd721aa2dec79f86511cee33946588ba108423cb45bf8b170cf6313c0be8dde9be309bc2258e609c972ac4725502198f235ac81b8cdf2041382e5ce83df1a06346c73a4ac99c822b247054c239af235ac7a986271e7e3484238841118d22d446a58b9d07be340c68685a91b0a33b47a78c231da236cc7698cb11e9a359c6728e7717563ccc2bc90d5206e12e4725865519c632bc1af8df0984730446b58d2116a230ac6118e77147222dc6b04c2398622e741ef8bab188221cc7998c0d1f023e0c0c18c2315f236645ea4f33988221cc7c64ccb9af2352c7a98d6b09e22abc1ee8ccb18a636742ed8dfb01163ccc6fa8f3f1a8a381c62e8d4b09e235ac6298d9d1bea2abc1ee85db1bf6022c7998f3112a6187c77190e520162cea771cd4b1f322abc1ee84f11ad6314c6ce85db1bf6187c5ce83df1a0634342d48d8519da3e4c7e28a731dd9381e7038b9d07be340c6868ee319ae43545bd8d1b1a5e33945d08a33082211c46128caf19622eac2f7880b1e3a20640c18d5f15ae063c5c24e4b97fe06d47c74e078bb6381a519ca331a293b8e73b8cd6a1cb2a4c872865116762ffc7c78e411dc6286c5e18e4a9e1f2ffc785c38d1f1d35161ee85db130e402c59d4df5955e35e46a583dd09e235ac6298d9d0bb637ec0458f3312a6187c6188b9d07be340c68685a91b0a33b47cc8fc51bea17446a584f11ad6314c6ce85db155e0f746fd808b1e66439479d82d312a6187c549898d1a8a3b8c5ff8b3a9beb3e4c77689690c2a37d44c386511f222cec6938bff1f1e419c7208c59071a06d450d8c69219e36cc6978e771856270c6258b7f175612446208c0d1c523c2c2244d459a8a29d45688dfea1cb2f4c59d4c539af2352c5578ccb07ba2e741ef8d031a1a3d4c62990e518f609346fd90d516f6346c79f861f1e1e33946588a33219a2f145298c4d1b162e6a872cd4b155e332c6168c53173a0f7c6818d0d0b52) (ReplayFast.packedGroup 6 0x39ac65888b7185e36a46508521195e3ccc2028edc99bf337c7e64f339ad613c463585f3214e3202679ccf31e1222dc2648c451bbd37c674d8d791ea63cfc5798baf2176433c6168e771be230d485d8a55173a0f7c6b584f112a22f0c7938edd175617cc61e8c811c362d447998520975f2e741ef8d031a1a16a46c28ced06061be45d786f909520c0c5ce83df1a06311480d8b9d07be25440618f271ff5406e658901b1ace1954697501b860630d45ce83df1a0634342d48d8519da3d3c80d8ed3195e30b47b08c91184d2ebe8678db31cee25447938baa95e73a6c7c98f991f8a29cc7704c539db23b6c5ce83df1ad613c461e8c391756320484ac00f179a33a264ecc3516b235e46b58777193a349c5c18995212a398a771cee320353e4e5ce83df1a0634342d48d8519da298c7c94fcd9f9a2ac459d4fcd94e6348c2788d791ad636747a98f3f1d363e647e28ee11f9a29546bc8b171a722afc5a88c3115923a6c5438bf9173a0f7c6818f531822314c17c8579199e2bcc6938ce304de24145e98cc5175e29f45928f5b047a1a046978a389f9b35ac7e28d4b1dca17cc7e64ae798262b9a75bceb71a0235f275bc28b1cc5416e2fe905a961f26a42678b0f1bb1314e5a88d791ad63484693826f08963982691c4f11ad636745fa8e9b150e3e647e28d23206e3dbc4488ee51dc22acc5fe8a791dbd2c5e74d8a87173a0f7c6818d0d0b5236146768d6b1f323f142788aaf162e16cc79d8f1718a63674691903711223b945fe8eb70be63e4c7704c53962e16cc78b8e9b1f323f1462989e7145e411c58b85b318a6279c78a8a2f1f522abc74d8d6b1f323f142788a731dc229e46b98be11bea3b7c63188950e8e320461c8d529beb2e741ef8d0313ce28bc7cc8fc51dc229e45298fa921763b5c6b584f117c23b7c6408c3914e237d46728cab1ace34bc28d84089ae716cc78b8e191d362a1c6b58fc51ed635cc62b8d7b16063b92823d0471b323b8278aca871d362f445578bf914a62ebc5178f991f8a062c78a840508d63b8278acf171e2a2a1c6b68df698a72abc74d8c53147239dc7d48b9d07be340c8048d2f1dc6030c80d4c53947239dc7d490bb155e3a6c5438b9d07be340c68685a91b0a33b46b584f1201234bc6778c5314722e741ef8d031d362abc73b8fa91ab240246978cef162e16cc78b8e19150e34342d48d8519da35ac55e8b8315c635ac55e8b83147239dc5ce83df1a0634342d48d8519da40ac7d490bb1c323a6c7a78f991f8a17cc2208ee1175631fc37c9097173d2b8e76f8be115c642ac62b8b031711314e6408c5317e6431c6d94d6d8ad23db2771cfa92176431e6d48f09000d2c5e5578e9b173a0f7c6818d6b09e22c5c8638b1720822abc5438d6b09e23b8c55f811507ba35b46fd8e051b3a31c4631818b1872354a771ca3f1d363f147728b171dc613c46bc8d6b1b9e367485d8c711f8a3b946bd8aaf173a0f7c59d8d271546157c76f8441185a2c746af86e31c3a365c61e84a91ff5431e8678e771a5e431c5578e9b150e3f146e78c6d168a2cec7728c031dbe210477150c798963674804d00914e135667cc8b9d07be340c68685a91b0a33b47a78e7313ce40ac6458a871ad6293c0c58d590ade431c557902ca18f1c146fb5009973a0f7c6b584f117d630f461c8bab1902110476f4d53973a0f7c6818c2d14e234bc6a98a391cd6361c65782d9047a12948048e5494e330b485d84a91c36001c69f8f089dc72abc74d8b3b18063e3a74dca73097235e46b58e9b1a7235545ce83df1a0634342d48d8519da3b8c7c98a871f323f145c48a711d2e2f4452990c712a635e474d8d39162e2e741ef8d031dc62f046728cab1ace34bc68685a91b0a33b46698d6b1aaa410473b8d8709723864660867b21c5431e8008bf3218e3daa85dcd6b058a09345c14da99af236a46934e9b9d362d6461a90ba9d372e741ef8d031a1a16a46c28ced1dc63e4c25c8a8717f235ac7cc8fc509e2367466f8d2317ea40dc70c88911a962e2474d8c8117a229745fe8a3d17cd42ee85d8d79173a0f7c6818d0d0b5236146768ee31f2612e45438bf91ea63e647e28ba517e631fc5c48bc119a629c474d8e971dda2f445298bc519ca29740618cab198230945728eab1ace357c5f58d2f0dc6431c8388d2302de3a425d2cb9d07be340c68685a91b0a33b47718f93150e2fe46b58f991f8a13c45d28a4f14ea04544488d4b17123a5c6408bd1156604847884a7594ea35e47a98d6921863cfc77184b9150e2e741ef8d031a1a16a46c28ced1ed2348c5f48cd315ca357c7528d269d23386c2548f3ea18f2a1c5fc8fc5022a04848638eb09d4b1b8c6d44a759dc62e741ef8d031a1a16a46c28ced1e9e2e7a5d2cd791ea635a48618f3f1dc62e92650c3031ad61ddc53a8ca0974b2e741ef8d031a1a16a46c28ced1f4a400465787770bde2e92861cb9d07be340c68685a91b0a33b47718f9309722a1c6b58f991f8a40bc6738f6f1eda29c45f08115218535a685d8ee3173a0f7c6818d0d0b5236146768c4f1782334c8008ce5200a3302691cd6b09e2367466f8bdaa17735e47a984b920763cfc6b58e1919be2efc7718577173a0f7c6818d0d0b52361467690bb185a349c6918d59200236a46b48ae49a4729cc69150bb89722efc6278d791ea640ec79f8d6b1c32)) (q (ReplayFast.packedGroup 6 0x2d4486884cf19323a1c57590b4a1a3174c66286e50702333c17c90b51bb22d847ed90d0961f35e46a58ac918a634e474d8b9d07be340c7058cd7161e34ba817d02f15622cea7bfc7771eb9331e6638f7ea05f40bc74d8e0b13ce3c3c59d4b0fa04a2d446b58d210ba62c3a817cd791a961c347a9902f1e7e419c4f18ac91af2314c69c8e9b173a0f7c6818d0d1c162dec68d8cb1196636d46574cb39d36382c4f38a53173a0f7c68190d519ca2a244818cb31bee28ec5e0501d9af2314c69c8b9d07be114c0348caf1b0e32cc80e506797ee419c59d4dcf9d36335a817d02f1d36335a817cd4b15922e741ef8d031a5e35e46298d39204a35ac6908b511d36382c2e98b0ea13335e46298d391d3642647054c539ad613c45578c5312a640bc6a58dcf1af240bc6a583dd18a6254c5458aaf173a0f7c6818f53187230b46778c831bf617443a38c7b1e7e337c69788890952386c74d8d3e99bf3a6c66b4dcf9b3a373c5a24cefa05e30b461c8d791a963a6c7a98cef09ee3cfc66f8cf919ad33be6778c71205e30e46bc8d4b07ba314c4a98a8b155e3d4c8208e052172318c0c58d531e7d337e74d8cdea05f314c4a98a8b155e35e47a98d6b1f3213c4640902f0882301466d86b91b9e3aea66dcd9d19b63a6c66b8f871ad62e0c629895315162abc74d8b9d07be340c73b8d2f09522b847748c6313da361c37e8cd919be3c62774cb9d07be340c7c38d2f15c212a473b8d6b1706314c4a98a8b155e3a6c7748b9d07be340c7c38d2f15c212a485d902f18ce35e46b58b831bf235ac5c188af095242ec2908f291d8a233459a8e5e9bf3365c2af8d269dd3361c44a86fd19b2337c78c4cdb9e7e174466d83a50dfa3aec75a8cbf16763ba41e98aa51a922a0278cd0bb1af23c646cb4f8789e235ac640902f180a11045578cef126a2cec7c38df91dce182c7e98bcd178e279c771502f89e235e46b58c811706314c4a98a8b155e3d4c7cc902f074a2b0456286b91e7e36747d48c7b173a0f7c6bc8c7119de3fec7c48e9b19bd3ea67d4874719b21bf459d81b51f36272c2588d4915013ea674d8fa919ae2e741ef8d031cee34bc5d58c3d14e140be2788d6b19023aec6298953208213c46bc8d6b19022abc74d8f531f3240bc2788d6b1b9e36746168b9d07be335c66f8e7719f230f45d5502f9e7e174432b8b3b18062a9475a8cbf1dd20f4c6a48a809f13365c78cc55f1a4d3aee5fd8c5312a62a2c5578e031bf62cec5e98c031f1e3aec75c8f9b0da60b9c78c4f8f97a62abc5458e031f1e0e6c4208f8898a713c46b58c531b3a373c74d8e0b13ce2a2c557902f17d2332c6408bfd1e162cea817ce9b19ae2e741ef8d03205e34bc2788d791ad6314c6ce8dcf1c1634345bd8f531dbe3cfc5458aaf1dae312c2678bf717de32c45d0867b031e3d8c6af88191aa13b5e6658c8113ce35e47a98bfd1dae2cdc7858ce29daf35e46934f8f95162abc1738dfaa05f13c46b58c531b3a373c7258b3a98a73a6c66b8e771c16279c6bc8f531dbe3cfc6b590bb18a640bc74d8cd7173a0f7c6818f8f1dae3e3c6bc8f531dbe3cfc85d8e9b173a0f7c6818cd71e5634fc697502f970640bc74d86e31abe382c6168fa915c940be6168fa91c3a157c6934cdf99ae2e741ef8d031daf33bc76b4f8f985a35e474d8e0b13ce335c73b8c531ea63b7c79f90bb173a0f7c6818cf91e5634bc2548ae11c3533e685d8b9d07be340c6388cef19f2386a795cc5d1516332c5f48e9b1c163cac4f34ed79a5e34fe69f8e0a9ff712a437c8ffa9dbf3f1476f84f7074a3b9276fcf991f263f1476f898d14e63b8276fcf931f323f1476f8a5514e63b8276fcaaf1dbe2cec2788d6b19022a2c74d8ed719962f847c7838d13ce382a76bc5d1155e2cec76b8aa508113b7e5578edf18062cea74dcd791ad63f145438e9b19be40bc67383151e2e3cec8438d2316b230d46b58cdf205e3a6c7c98b9d07be340c68685a91b0a33b47cc8fc509e23c5c0518edd1e2e421c6b58cdf205e3a6c7e2906b19be0aec44880a3210e348c5ac8c351ad640bc55f8ff90c2a2d446348dff18c63af46318d23157e30e45ac8c3518e6398c45a8dad185a386a75ecebd18ee365c3718cc71bb141ae772906b18062cea76ecee114aa090476e8f2717ca2f0c5e4906b1b66433c6168c811dca39dc5a88c391756051470d86e3198e37647308c630bfa350c6ff4f3b9e7634e455785d1179e380c7728b3b15464302673cd6b19be40bc74d8f931f323f146738bd51dc1421e6918b59186a35ac66f902f1d363e4c7cc8fc509e231ac32b880f131a32047708c39214e339c15d90870a4231a46168e1a9a473e647c98e9b1f8a348c5398ee09a4735ac66f902f1f26348c78b84f11b3a3a6c5ce83df1a0634342d48d8519da3f1452a898d04823b745f28bc3179241ac6d989e7219e3b945648d2f204a270c6158f6117761b9266fcf931af23d4c6b58f3f19be35ac6aa8b1699bf34e466f8d791ea63cfc85d8af314aa3a6c6b584f1186a2ebc6f88bc91b52254476e85f31e6632042908c39185a386a6d4caf31be22f2461a8d791ea63cfc85d8a551d3636a46f88e9b1af23d4c79f8af3175e30b473b8c53179230d485d8a55173a0f7c6818d0d0b5236146768f4f1c36001c2908f331dba313c2028c9d195e33cc7694da99ace) (ReplayFast.packedGroup 6 0x2eac7f78c0114d532fe61d8c2d1eae27f457286e51abe3b147c686e31c3601d486484a91bc5382e7058408980b30d44d78d0b19ee40dc6424e0b8b0e1cb25bbcd3716622ddc5944fc79a1a16a26b5cb55191140ce61a885520653e564d78bf9155e2a3c6e68f6f1d4e078c7ca8eb095732ae46b54da19b422ca422c90429b43198c6d084f11f8e35da859d0b31ad5360e6c18d6aa0c7418c6b54add95ba35aa6cecd9d1ad53ec67d88d6a9d370904800506181124182564c5b1177d3f2e6008fca9f272fd45468f6e9ff318547fc880f1c2d414e2f98bfd20a5331e6638e60a18b3c7c6768fa4957700940cb8aba996f1ed47294af195e22bbc1254adf95be32dc73590c494f729ec7b74d47985e051470d4a7b94f63daa5c6cd47171932062c08e1a9a7f3d346468e74968f2d245a38efa9703157c1628d96958b30d44d78a8717e6254474e8ac51edd2d66614811d1c3928de51b865b028a30da66acaff15fa3352604caff15fa3022764caf115da3b22629cb7916f535e67ef8d26973b2e746c09083166137064f38aff15fa3702723cf4d094a391a674c5df1fbe349a5dfcc35135e2efa61acc3519d235e46298d3916b22e0469f8c7d1a4d2e066748c2d170213c46bc8d6b19022acc7c98c63159233a474d8b9d07be340c6868f5318d2382c5bd8cd713ce32c473b8d2f14a6146c18181451e7e2eac32b8c05179a36c44a1860b197e3ce48704b8197021b8c6af8d3e986b33a46bc8c531a722d6461a8d6b21322e0c69f8ccf05f20a2c731509999d230b46bc8c531a722d6461a8b51213134fe6748e9b185a35e46298d39186a2b947054f9399d23a6c6168ac9173a0f7c6818d0d1f2633a474d8d3e9f272e0432d8b7b19612b266bc8c531a7233a45ac8c351d36382c5648c2d15ca31f46934ac989e235e46b58c8117063a6c70589e7178a294c5ce83df159239dc6298d3919d22d6461a8f531f26352c8108ae51abe1b8c6cb8e1d18d22fac61e8c3b1756349c6718441143636544ca860b1cc63ce4631907ea04330b46744f9399d230b417c8ccf1d36382c6bc8c531a7233a461a8ae49a9735e4674855f1a4d2e066bc8c531a7233a45ac8c35170235aa564ce9b19ad2e0670d8d9718722e02674ce9b19ae33a43a8870d1592279c5e884f11ad636746a58c8117fa2acc5fd8f9320422fdc5e28e010cae27e40498eb91d6a38247988be7189a186470a4e019592279c81080c319d235e46298d39159213c46b58d9d1a9632044f3847d204238047a98f3f18b22f1457387dd204a12f45298bfd15662e0c5ce83df1a0634bc7278587099e34842208d950c163ce43964ae79af2314c69c8ac909e235ac6ce8d4b1902279c674847d204238045c182c30822311469050259af2314c69c8ac909e235ac6ce8d4b1902279c674847d2042380462c8b83204a0b0c2088c451a4140966bc8d6b18a634e42788d9d1a96320456489e719d211f48108e011706030c6228d21088213c46b58d9d1592279c8108bc51a9632045298bfd156636543058f390811316673b89e7173a0f7c6818d791ea6316428d800f071a34bc5d58ce3204a0f5c5a78c4315cd34865ce83df1a0634bc8128d791ad6348473b8bab07ae349c4ca82ed1cc634047124e01973a0f7c6818d791ea6318c7008f3f1352030c6974e0197fa2acc7c9865713f2024c75a8c4d1c0140866bc8f5320423cfc74d8b9d07be340c6598f4d21aa3392659ced1191a13c46b58d9d1592352c67489e3170632cc5b98caea04335e46b58c531a7213c46ce8d4b17063a6c8109095132a349a84acd7918a634e484a8d6b1a422b2474d8f93173a0f7c6818ae5199e0be47318d1b1a2940865ce83df1a06343461590209a2b26a43bb8d2f1a2a32ba84acd7918a133a674d8b9d07be340c6868ce9212a2b244f380c309e235e46b58d9d1a96320456489e71db2314c69c8f531fae3cfc6908b83173a0f7c6818edb1cee2eac697902513520f5c75b8d269db73a6c66b509596f632c276cced91db64252674cac913ce33a47cc8f931f8a2f245398ee099d335e47a984f11ad636746a58c811fae3cfc76c8edb1592279c6228a3f19d23ff46828e4b0caa338c6bc8c531a722d3c6b58d211d362e741ef8d031a3632bc615835f0eee42627fecd791ad6314c69c8f5309e236746a58c811fae3cfc6908ac913ce2acc5c18e9b173a0f7c6818ffd1e1e2e741ef8ffd1af2314c69c8e9b199a335a787cd2719c63c3c6388cd71a5e26a475b4ccd9a0639dc6978bab135233327ebcab31fad4346631840895933a6c7054d4b973a0f7c6818d4b159243446978d791a4e40bc8688e77161e278c6388c531a722d4474d8b9d07be340c7a98d6b1c16435468d8ce5099e207c6628ccf18fa0be46908f3f203a112c6f64c7d96a231f2868ce9b19ad2c3e8178c711af2352c5648c531a723a6c5ce83df1a063d4c76d8b0f1e7e244c8688dcf1cee34bc70590d51a36279c6728a591e9a2b9479184cf1756333c40c8d2705da42d46578fb718d21adc0498b7f196a3b425c7c44b171d43466bc8d4b1ea62c3c79f89131db640bc6388ac918a634e474d8b9d07be340c70590d51a36335c4f38ce51cee34bc52c8f4d18562eac76880931f6e32bc22990d09f6f3a6c5ce83df1a0643546728f931f323f147db89031966428c79650d1899e)))) (q (q (q (ReplayFast.packedGroup 6 0x41347904d7795de39ac7e14d67950a2d5455e8d811ace279c6bb8f311e5e34dc6518b511c4e2a142e88bce9aef321462c8d769acf30d46bc8b511b02389c6b3838d1fce2cc448289191e422eec3724d67986a35e45a88d811c4e24146b38c351e6236045528aa91af224147978d3719462d447138a8b16c62d7c5b28abd16aa2a147f18c1d0ba22f3c7018c8520c635dc48c8f21188e3e843728d5f1a6a33b47618c950dc6361460c85a90b022de26b3cfe7166224647908bbb0dc929be6598a6e95bf3cc48108ca30ba22f3c6428d77152a2a6c5404f2f986a3cc45a88d811c4e328c55e8b55150a3cbc59888a31fce2d146428d7714ce2b7c7988d81157a2d545a88e2719463cbc59888a3150a2d146428d7718b2279a56fccd319da36141c68d65186a3cc45778ca316a236047138a8b16c62d7c55e8b55150a31946428d0b1aee349c6238fe31a6a4064598810b17ea37ec0ca8f6a9e5f35e45b18b5f120a406448c8f210dca357c3718f41181e3e2a62cd02115362a5462c50199232308c61686f9203131967988a8b07ba20a46fd4e2390321b8c7118c21187d414e61a8c79180a35ac012905297632bbc6518a8717b6048463c8bf91a1a16a46c28ced1762319461a8ca3150e2fe452990db1b0131966238c64976330d4559905317122f445d84c65965233ec5aa8c04969f2d3c7664e8f85163a3a7a5cd031a3e0f7c2ae8d36978b2f145e48f4a9cff13244728e7e9a932d4480a4e0b847a3442565cf311c062b2c66c4e679d7240845e68a53145a301c50d8ab1094e3bac3968e671c16242c6a48f2f18c9335e75c8be117be365273bce7714b939ae56c87a71a7129766518aef14ba315c7358cd715be359c7a88a871ed23dac63d8ba1069229725d0cba100be2c446dd8b231f72357c6678c9f10323a3c11e8c4f0f6a004c72a8ac31ac2400c60d8f010c763e0a561d013195633927dccb91202632ac6724d299562338a52ece6b19ae2b7c6b38f5114ba2c646948ca31b772efc6278dbb202632ac6724ff1986a2fe45478ff09a53328c6948d67174239ac66b8adf1ea2297458c8fb91586313c3da8ecb12a232c43928bb71ca52b0e5778a871ea23dbc5618f68994b30946524f5197da3d445d04a5d99ae29746518bbf189e359c6518cd714ba2e8c56f84c91d2639ac56f87b51ece2e447fa838116963d527b3cf67200a3cfc7358adf1a763a4c3da8b911ac23fd41c0833d19d63bc477e8f77006616ea5d1cbbf202632ac6724e938ba62b7a60dcc1b1d2540166518adf200a27c4670500595de297466b8e19177e40145568c7b1cd62b7c3da8cd717462bbc56f8e6b189e1ed46b38cd7206e32ac6fe8ce51fd630b437283811abe32ec75f8ceb0dc62c8c2dd844b1b1a404c51b8f569747348455e80251bfa3fac372838119d62e8c2dd500595de328c70c81e3105234866908f5294bb328c6948d6715be335c7dc8a5d15de2a1c5d08cab19ca2b0c7b78c4f200a404a52ecaef1ace32ac6728cd7150e3da46278ba115be40148094ac3986a04845438bd117f23b2c5288ea7179204545618eaf14ba3aa45538f349ecf30d46948d6719ae29dc7654f5197e632c4103900496eb2bbc5ba4ef79dee3ed47a88f669cd734a47358caf1b7a359c76550c595de3da47b68bf51bfa3cfc1ab854515b934a64f38d289fdb37f479f4e4581be16b47124dfd99ee3d4a6a5cd4b0a3637f2659ca671f493a5e8108cfb13ce3dec1378e9719663a5c67d8c791c8a3a5c85a8caf204209bc7bd8cfb13ce3fb463c8cfb156e35ac8628c0519453fb6598904b1fda357c66790d09c8b34dc137881f173a2de46228cc5199e0be4225903c99672cc48258fed1966357c66790d11a6d40f684e89a91cc532ce67d909d04de3fb46af8ccf0dc60be463e8e8b08962e0473084a91b262de2868c2f914a62ac41c68c7d1d162ca44ca865721a2398a85aceb916623434137881f13ce08f46628ccf14b22e7469a8b7905da42d274bcaef04de207c67d8bc119ca32ac2d48d8519da3e94657823d198a0e046678d751d2e31ec8258cb316f62da45b68b67194638647448cc115d230947214e97903e09bc2d48d8519da3e94657823d198a333c17c8d5f0dc60e046ba8cfb178233946558b7b1d2e328c616903d15de2a1c6c28ced1782339462784a5177e34dc6608ad90f763db47838d971c3a315c8008029182e391281ec44b207a32ea74bcaef1662207c13785a91b0a33b47d28caf047a331466782f913ce28b45178e9719f62f046728cab19662dec4ca8ca315762fd470c8a871cc23dbc6608b23189e309465d4cb3978233946558b7b180a328a6e5cc35149626345e48dca9f272bbc2698f929a03228c6c04d219a16393e6b58c84a13332ac2d48c2516f642646604d0f9526343a821d021208537263dd8dc8a04b30e41268e1a95cf04ac69c4c5994a60e343964f8b985a304470e855f0f763b3c6188f8a9c2b340c69a8e1507be2f1c6c48e789fa33f4465887dd195d385675c8d031a6a0f7c6038e79152a3652626c38318693cc642a8c349c1324fc61a4eb9854230d2700c77d1869408622c8c349a97039461a4aef935e30d27c2c70f186b30d46514a5f8ba6297a548ca91155e3e125decbbd1f252bb65768aef1ca52e0e66090d5213310145df4e179c2e29e47084f399cee) (ReplayFast.packedGroup 6 0x174c7434ab397fe36ea79ccf4d191a3ce479f8ab3195e36e45cd4c5d9a7e3d344f380c31da22e4464f80131abe20646ad86e511ca146c62e85d31f7639e41ef8c8d1736106c2648e7f0caa316c657820720ae306452e900318362c8c6348c63181a352c5d58c711fc24324694506da0da3d346468d3f13ce174c7048d3f0ba641b47a68c8d18c62ba46318d3f0ba641b44f38f4d047a12946888013193e42b47688e87152d2ba6657826103162d8c55684cf0a9633146af8ccf103211245358ed10fc230ac7128ae91aa138267048caf1c8e08f46218d3f1e9a32347048caf0f6a08f42e989e717223ce464f8d5b183239fc5b1801318d20c0c62d8c271a9637f44bc8aac98873b4454b80df1d0e3442704cd3f13ce3d345358ed11e7219545b14f399a7e2e446af881911ca30ac2648d5094d734fc3ee89e6a0db3d34646906d14d62acc6578b9b1b7334fc3da84cf0ba63d348308ed1099230645c88ff5193e1eac0098a5c956734fc4f38dcb178129ae69f89e71e9a32345b18a971da230ac5358d3f1722333c17c86e51d8a356c64f88e513ce146c2108a530ba61ed41038b9b0992415c60c8e7f131a400c5918c6918b637dc6068d4b155e2ac45598de318e22ab46908db91b020f7c6c38f390f2237f470490a718f63a3a535ccaf1a662f02747ce8f1cc141b67a68d3f173641b45358ca31a7e120411e89e7173634dc1ef85d3188634fc51f89e69887030c5b18c4316462c2c7438de707d6114c6c390331559310e4f38bc901862d8c2e9823d1a6e0f7c5838b37004e3a1c66286e518862eac83c8c4f1a2230d406f8fff1fa929ae7688c1918d2081c2648481047a34dc1ef89e70ba62e4482b8ff520061b9464f8b23181a3afc0098bab1fde3ce452e8a6b1bfa1eac6038c37208541b67a68c8d1a7e279c657906d1a7e279c5cd8c2b1a6540ce5459032960f174c240823d13ce294469b83df1e8e3f540ce8e87198a0e046678ceb1f6a2ac45838b111ca6344458c8c6307d6114c2dd8df71fc2361c55681b118d62eac8208a8b2066405461e8c7b1f012c2e7f5838119d630b42e98481047a2c6c5918cbb16162c1c2dd8efb16963f52821cf571e8d30661038d60a13f3654603909e9d87195465750139e9a3b4469f89e717362f245288bf320262a1c5628dcd1a412f3e73c8e27179e34da7f6cd211e7d40ce44a903320820d6c8318fec971b22548194eeb9a6e3bac69a4aff95fe2bf45c64bcf95ca13ac5e78aab1b012f3e5458bcf1c0643861d28d20a0433f8c69a4c83955e328c5458c831c06348481090e095cb04ac6c04db1979a36c2600cd8519d936c62208db09d1b10c46bc50259abe1b8c66790251d1a2e046bc4fbd8e6a1e8c55c4ba19a6e279c5258a8912062e842698a3f1f0a243c5548ad919f62a5454d8a809743279c69b89030fba2e846e58a4b178233947de8e2718023c7c86a8ced2002279c73b8ae50dca357c7618c950dc63604558838d1cce31646bc8df71a6a33ec6358c3d028a412c60c4c3f987a051461f8d789f7b279c69b8fbd074a13dc69086ad149639e45579043071a36027decd8113ce292c69b86ad15122aac7018aa51c0a2f3c5e882e71d4e2fec6908fbd1cf13f6632b8fd89803279c5988c011a6e240c4f38b311a6e3e4c48989f91a4239e451f8de89f27279c69b8b311f26311c82789e7149634dc5448f5116623e4c78f8c470fba2e8467690011af2207c73b8b651abe20641c086e511ca0bb4620504f8caa2de2600ce271b0228fc7f34e0d979a30047064c419ef632546868e67089641bc558838d18b234d477f8df71652303445e8c6b1882413c71784f51c6d310e6218e1e9f731d546bc4dbb871a375a5d0ca891ea23c7c6768c2b20013d465258a3b0e523e12623c9e70fba311c5bd8c2b1961311e4f38d33178233945bd8caa96cb23945b24c1d988a2d967e08e7784de35e284cced11e9a339484c9000989b06746bc4d0f97f22dec6874eb9899e3ed280ccc3d203130165988c05004a35aa70bc1e3105234827d2cf4f1da63c1c4a88fa495233c7c70c8bac94bb081c6884a97952e2972798cf3115212ef65778bbc9c13382470b4f3994ba3ae479c4ff99c123fe27cacf95186929ee5778a7a9f9731347e54f8f9e623e3a5edcaef17b541868308c34968b3cc45a24e1995de38625bfcb7f1ced29ae75c8a6aa137426c61a503795de40da53bca771869436e86d8c349dd73ae47754a599d7229626ebcdd718693f8e7f18c34a107420c61a4fe79fce30d285ccf3121713c367868c3496bf2bbc7e150419e62410281dcaef207541c65779070a0ff408483f4de195de37825c5d02117152ece5d98c34979f3cc45e74b21964230d2837d06f186941268248c34949b293461a5079a0f230d2783caef1e0d3eae7d58c349fb33f6461a4e9d9d3a30d25d5cbab1ced37365778dcc9b0f361c73b4b639a5e29727ded0211f7937a68108de89fc340847f04eb39d6630d2753cea718693fbe7f78a5c99073cc46414d3da04234f26d8ceb91b613dc65778f709edf2bbc7b74aa995de3db2720cc4d1c813dae5778f6a9ed32bbc7b44a81a0422a02797d0210e59365675c8d949c2338247084e0d9d7238326eeceb91bb938167988e049c073cc47014df7a04210226fdcf311bf533667988cd89f0b3e146fb504d8abe)) (q (ReplayFast.packedGroup 6 0x37745528e409c1b33b47d08e0d1a6a2ec486a4e0d91023832659cca3156e33b46598a6f21662e846578c45156e39dc5378fa10f6a28d46678c9f05f2004c6c08d791b8a318c5298ab117152ade69f8cfb20962cc473c90b31a6e31ec65d8cab156e2ca46908d6716ba317c65190371e3e43545bd8ced16f2296465d8b791cee30445988d37156e2ca46b38c3115a232ec5bc8ca31cee2cc469b89e714be133c2e98a530dca0e046af88191af23fe485a82ed18563102568cad11cea34746158c0d0dca357c7428ec915f23b1a52ccd35094e29644408fcb13ce38445fb87911cea35bc68f4ad1a0c2334a7e5c4a711023f2c5688e10a16b3d3c69b8e751da62e8485a8cae9ff339e469b8ff920c2334c5d08e969d8341845c44c5f9ace412c8598d3718f6318c2ae8c5f1d822cc262fcc5f1cee404262fcd3f1662347c5d890d49d8334fc2bc8ec105f2318c65d8cab1946317c81b90d516f63d2c5bc85fd193604a47844c9b840a326c6308b151cb542ce859909d19f532ee65d8d850b5234346c08d7915623c7c5728b9d185a35e448c8d81036a3ef47b28b9d185a35e46678c4516913d9617c8f6518fa2ae44ca8b8f1b26398c6318de895cb389c57287471e1a2a3c69a8e0318ea31ec735810b1a6e40645984f659232308a609cb37182532ee6768f4f1ce632ec7b289e71f4229948158d931916328c6168c83027e36cc1818b8f179d320e65d8c2d19da3d946518fa11b2635e44828919171e3c848128bce9ecb294c28d8f651c4e2b9469e8747190639e27b0d0251ec13d9665d8c2d1eca35e2609c6e51abe1b8c7668b4f1876304c86490a700ea386a7b2cf7b171e2ac47b24b8f9cee35e47de8b8e99772cc48418d809ceb3d3c7698e7494cb29945c44e0795fe22dc7034dc995162fd40858f6b032a37ea5acc6af16b230a434f8c171b913a3e5ba81151a41429e3728ccf193e429c17c8e8e9ecb31646c94b499ec22d247b24a679f8e3d3a836d06d1ce63d3c78f8ceca0db41b45338cbb1a060f7c67d8ca320a62cc45e48c091e822af45f28b011c6a2dba7a0cbc918121b8c65d8d0307be299c67d8ca320a62cc45438e7920da2ca46908de116de3d046704bc9a0da32ec68183df14ce33ec6519053166234945438e7914aa279c5e48e9d20da32ec68183df14ce33ec65190531662313c4a88b6f0606358274ece9d18d617cc5948d211ace42946f086e517222dba5f2c9511f5537865f989511b9932ee7398d0d0b5236146768f4ea0db39cc8368f4f19760f7c69b8a6719f62b641208e7919da299452a898d209229dc6f08be517c62f7c4f38f9516423dc466a8e271a420e042ab8bad1cee405a65dce731e9e33b46c285a91a063432836ce731e3e33b47a74fc79f8e33b269fcce51a7d3f1e7e38d849b63003c6d84ff981fe3fe27f7cbab1fde3f8269fcd3f1945438627b90e09a7f34fc4f38a3f20d93d5e6168f57164632ea836d06d1a060f7c6bc8d3f13ce3eec8368d0307be39e47bf90131bbe32345bc8b7b1fa231147f38dfd185a2f0469b8f4d1da21f747238919103e33143728c9f204a004c63486f91c1632dc69a863b164636c45bb4fe79f7641b468183df1cf23dfc8098ddf191a2de45bd8bc11a6e3d347688cfb1a7e279c51f87dd1fa2391c6c08d791fce2ab484e877704de382c5638fb4991b3dfc69f89e71e9a030c7684bc19e9a3dfc768906117813dfe8368d0307be34fc4f38f7f1a6e360464682071cce34d426490ca991b41b468183df1efe34fc7a68c8d195e2e846514f7f98563d346468f7f195e34fc4f38d3317813dfe7dd906d1a060f7c73c8f7f155a36042528d3f0e4a279c5298fbb1cf233ec7ef838d1fce37f461783031a4a388c67f8f5d18c6320c6388f29068a32e27aecf5d1a7d3dfe69f8fbb20da340c1ef8e7919f6279c84e87771efe075467a8e291fbe375c7da4e29a0da340c6c083de9baf0e3463884311bae2ffc6fe4fb58896398a6f1cde3214d377e8368f4d191a377c7da8caf1a7e340c1ef8e291e9a34fc4f38d0307be36043ee8ed11f7639e46bc8dcb1bfa196c61785df02d60bb47224e299742328a722cf29068a0efc0688e451c52292c6478c329e533ca45c08f4116b5372e6e58d3f1e9a279c3ee8ed11a060f7c5448dad172634fc0b582ed1f7639e44f387e11bde37f42ef8f4117022c02544cba11945372e45a8d3f13ce0e347dd8d0307be39e467d8bff1fce36ec5568c711b96112c81e4dcb9a060f7c69f8ba1194539162ef865b1c4937be1c68bff1fce36ec5568c71135238927dacd3f20da340c1ef8ddf1af20bb46c08fbb1cf2279c7a685ad1f6a3b445cd848120c234dc25280df1caa287c0098ebf172637bc17689e70bbe3bac7224def9bfa2ffc6dd8c711c8a37bc1eb8c329d672ac460186571d653fe655b80931a42244c7fc4eeb9a060f7c63484a90b023baa69dc5df08a6412c2258e629f6b34fc2648481040e16b47da8d3b11f6372a525cd3f13ce292c6318ca315123e1451d8bc09bbf3eec8368d0307be39e459b8ce09b9734fc7a68c8d1a060f7c5cd8dcb195e16b469b8fbb1cf2279c8308ed10992377c45e865b1a6a29646fe4dcb9a6e372c4f3506d9e9a323469f906d18ba2d8c2678f391da229ac6578e871a22391c79f90611781344668880df1e7e41845cd4e87899e) (ReplayFast.packedGroup 6 0x3ac65298bd11916343c86a8d03150e30b46e48caf1f8e2f147698ac517e637844a88eb11d5e2efc83c8f971eb22f9a6e4cf491a6637245cf4a6394c6381a681cd0314cd3f1e6818fc719592bfe5318afe9a7f34fc6818b829a1b340c68685a91b0a33b45cd8cad19ca32bc85086551a5d2a5e6818a9696ff3c745bf50d59a06435469f4f9794c63e5a5d5cd811755322e6818d0c9b0f36046c34b639a062d8a7d6cfad14c6322a660ccc11a7d3a667d68a631d3137265318fad0fba1bd46454f539ea63cfa73acd031a1a16a473a8d8519d9351e61e8d469acb33dc5a14a639a06298a7d6cfad1a07340c6c0cf1d07bd2a2e5e98f069c4f10146694fd998063f6278ecf1d1c4e2a2c5558d8095172a2c6b28dc9166236046bc8cbb151616a45bc8d651e3a33a47de8e6b1a6e12a4616902518453ef665d8a8b0b522de46748d791a1a3ef478e8e271946410468f8c4d0a2a228454887bb0d5e30a477f8e891e4a06fc70e8f0518722d647454dc99e3a389c6518d011b9131366268ced1f7a35e448288a10a2a2d145988c2d1e4241343728d5f15721b8c61c8d971f16196c2c08c0e968b3c747138d01168a2acc7d08e78951734fc6c28ced19463c747138a8b195632ec6228a551ce604841738db3147e3cbc67d8e79168a43845988d37185a3d845b18b7916f6385c7b58e191bf641045f98cc118e2347c80b8265213640947ef83030f76145474480b11ce936ce69f8ca31ce60b9c6228d8519da3c747138a8b195632ec7d08e79168a2cc48708d371ec22de45bd8e171a7e36146168ca305ce04846768f1d1c4e2a2c7b58e191bf62fcc6608c711b66405c1819024a1c3438485c4e7394aa36146768f4f1ce628bc5328a2b1a7e31146518f1d1c4e2a2c6558cbb17a228fc7538ff11e5e2fec5bd8e791b562de45a28adf16623d8469b4a2b9916328c78e8e27151629546c28ced1456279c6698a9321b636025a2cf1d1c4e328c6808b4517fa34827b0cc4d185a12a47b04a559b0a33b45298a5513ce334a6cbcd791b2e386c2af8c391571426e6678d3f0b52405c6608f1d1c4e328c6558b7b1c32042c6bc8c2316612ff678e8e271a02328c5fd8bfd21361ae47c78d8097a725446694f1d9af23c744828bd318de279c5dd86e497a731146624c6f9a7e31bc69b8d79120a3c746c08bd308963a346558cbb1562294c62c8cfb17f231146628ccf05f240f46294c6f9b022f4c7468c6f19da2ac45298c591e3e33ea637cd3f18de40846c08d791d1a2cc46518cab15623b0462c8ff9216a2dea78fcf1f17f32cc46518bf9150e3014753812117b540866c08ab11e3a408469b8e8d166241bc58e8d792166417c3728c7d165231644f38bba9f0b15bc7c24b1d9e3a408469b8d811af23a3459890b319762de42d4906f156236146768b1d18fa2ca462c8fa09e3b09bc6bc5021a04235e458e8d5f103230ac45b8c451e39408665d8d791b02408422590b31ace35e469a8a849acf2ae46b38d351cc14086638875520422d8a69ac2f9199e2c766158b1c950b35e42258d81216632ec7308e63150a318c4d4877716c62de469a85a9143636146768f4f1ce62d545278a531b812d565aa907f1b413a367468de3185e30fc1819025183930fe61f8d791d1a1b8c6af8c22987f34dc6bc844b1b02378c6178e8d216632ec61f8b511a7e378c8598c2f187e34dc6bc8e8d194632ac65d82f90af23c147628ab90abe2d646cb865b16f216a45bd903b19812d467308e63150a2d446318ab90abe365c32d8b6316f234d42d48e67143636144f38fe119da334a6f1ce8d1af2378c17c8ccf1845378e69f8cbb1bc636045588d7908962de42d48d8519da3d3c5b18b211a6e3a348598cab1cc6318c3bb8b7b171e1be469a8a1b1fc232b45cf8caf149e16c45d94b8fa1663a345c74de3964234dc74690b31352378c7468b211a6e12a485988b51b5a365c5c989a91af22d346228e249bc7398c2258d7896432c846bc4dd988a63762762cec51bc52c8669f8b211b0a33b42258f7b195632ec7608b7b21aa2de47758e309d832ac46518ec114ee316454a8cfa9d833b046d94eeb8b0231a47758d351b66301c6358a1b178e3652590c44b1ef6328c65d85a91aca34345bc8e31150e31a42c08eeb1a6a301c6358a1b1642335c7478e14952b2b645af900098d73a348598c6b152a1f7c5948d671872331a718ccbb16f233a47de8b8f9af230b45c78b1d16a2357c55c86e31c612d4e5a98cbe9e5f2a5454d8f2e9f7b36047de8d372166389c63d8aaf0ba23acc7018a8b19453ef67de824d058a2ae2759d0b31c4e3acc5458ca29d6731ec5528eb318f642cc71385d1155e38145408e791a420f746514a81a166389c2e88a9515362a025c4ccab1a7d298e5178d0d0b5128be5178d8519d928be5178a6317113d268368f4894cb29946c28cec9f5b3eb46e14a65945a29927decca316623ef473c90b31c4e340463d8aaf168a36046908bff17f63e3c84d4fbda166389c5988ca31f7a33b455b8fa09f7b340478f8aaf1b912ade8598e271a022acc6c050b398f642cc55b8fbd16622a646598f1f17ea31ec6518a871ede313c8598d3716be2a4465d8d850b522de47dc8ab71b022ac462c8d89185630344e188bd1fe6405a54ccd811a7e34dc54a8a991c1a2ffc6c28f1f0b522fd46868d351102))) (q (q (ReplayFast.packedGroup 6 0x3b3e39a87a31d9d2bfe2e989e7172242c47618b629f4b3e946574f4f9e92322c7a78b8916f62bfc6ce8c8b17122dec5df8a6f18e2222448c81e516c62df46858a8f155e1d1c7018acb202d29be6518c8b0b522efc6c28ced185a2e245bd8a6f1f9e2eec3724fcf991616a46c28ced1f9e3ac45e98e7494df29bc73a880b1f9e357c64f8d5b10321b8c0098d4717562bb46278c8b0b523614676907919a5367667b8d9d18e231445c38a5c9b3b322c2d48d8519da367467b8c4917e634e483186e50702357c64f8d5b1aea33ac40c801319462a1c5378e751856202c5318aed1ea6313c81d90c51982315c08a826515ee3214763828b174d418e7e78e7514de328a5f9cc8b0b5236146768cf7151e2fcc73a8c2b10163f3c6af8c9f1ab620640098aed189e17bc8628f5320c642e46b28ad31fb22b725f9ca8f17e62f4c6e690d71edd2bb65768af51cf929be5e98a6ea02f078c7274bbf977e24646934bbf99462efc6768c8b0b5236125dfcc8b17122dec5df8bd31cea3f3c5dd86e4977f322c2d48bbf1982405c5dd86e494df29bc5438bf31e0e37346698fab20c2355c77285be9d63342c5438c8b0b522efc7588cc1190a09946b58b8503c63c1c73a4aff99163d3c5c48b7b1f3e2a3457f8cf71a7e31c46288d39155e062c7988acb21ad34fe64585a91b0a3d3c7c28ca29d6304544148aa895ff3d3c57f8ca295fb19542be8fac9f3f3d2457e8f9e95ff30b47a48c8b0b522bfc4448b631d6236146764aff985a3d246458b8916f616a46c28ced15fe34fc7588d3316c6318c0c589030236361c82d8c2d16fa2ab42778f3f0952439c3718d5f188a3d8a6e0cf4914a6293c6e04f859e9233b469f901717761b92699ca4f150e334c69984051f0a3eb2758caff0afa3eb46998cd29a7f322c2d48aff1a7e334a7a7c9e71916343c7a78c711d6239fc7a78eb1154a2a8463889e71916343c6178c2d1fd6357c3718ca314a62a5c7f586e51abe206437190770f6a08f464f80131506279c5298a9f1946333c17c8c8b1a1e43546818a8721b604845ba8f531e7e2c2c69d8aad160e385c5cf8bf31ed52a5e5b18a9719623fac66786e51832081c5b9905709920c0c8018b231e023b3a658ccb116f62a1c86d8121150e340c5298c71191616a45cf8b75059e37dc7f78a79187a2efc70e8e1b19821be43dd8fd49fdf36047f74e7f99ee43546818e7f0f6a08f46108a35193e004c6518a8714a6436c0908b751ea6309c5418ae69cff174c86a8cf71a4e36744f38c8b1a1e328c5438a53178a436c5c88a7d05ce1f141c08d5b19d6106c2648e7f1d7210b40588b4b16c62dfc6c385bb03e2437c02f8bb4a1bf380486f4ae795ce2d8a5baca771f662dd2617c9e7185a328c6178a531916343c2d48fd116f62a1c86d81211b0a340c6768dc9195e32b4769895120e13ac675890991e9e31c46518ebf21323d1c32d8c189e8f42643da8ca3047a3fac64f80131506357c3718f4f13ce322c2d48d8521aa33b47a38c2d18e2279c61d8e1b190231a45d58db116862d4c6444f479e8e2d0c53b8ad916be400275fc9e7152e3fac6af8819070235d411e87b5191616a46c290d519da3afc53b903b200233041038e3e9d7f327c0098d5f0dc61b9475f823d19c633847a384a5184e395455682211c2e2cda758ccf716852cde8208d8699c32cdc6705099a132328c5d489e7185e3ac284cccf716852f1668190d5191616a46c28ced178a42646574f4f9e9e37f46514f4f9e9e3ec45d48ca3185e2c6a7a7cf4f1946316c6178b1a98b730bc75889e69e9f3d3c651507791ca132483b4a5d9a722d8c5578747151e2b2c70190d783c62b726fec7b513ce322c6878dfd13ce322c6878feb1abe327c371801321ae3fac64f80131ab608f42e987b513ce306473f8a5d18d2196c62d8c631a962d8a86bd0d714a62ac47f1838d1b762eac5f08beb19022a5c6588b7b150e436c0908d031ed22e7c6278a791c16318c6fb50d79fd6327c0098d5f0dc60e0467586e51d7e08f42e98c2d13ce2f4452990d521ae279c5298feb0dca333c17c8d5f0dc60e0467585d3185a2f4464585a911122d0c6858b8d1a7630046bb50d7952e2d0c6858b8d1a06435c5cf8a7719c62ab46138c131e8d37f66fe8cf721aa08f45438d651a4e294c6dd90db17c2300c0908add16ea3da48578f3f189e34e43bb8c510896407a610c23d18322e44264820716e6415c3728ccf193e400c6c18b23002630847808f8d0c762972640cc2d11123202671cc2d19c63cfc61d84a51c363d5c37c8c369a7734ec5a78dd89aef2ab46718c3b1c3612a479f8a771aee40025c6ca87155e3fc45c68c6514fa361c60f8c849e9f174c7a78b911ab6106c73f84c9199e0be41c08ceb11ca435467b8a871aca349c1768b4701622d2c5b18d871556398469c4aab95561ee437e8cd89e9f328c64585a91b0a33b47a789e721aa2f1484c8cae9d87030c7698ec2a13337246129099159233025e2ca87191616a46c28ced1e9e2f147698cad1bc229445628adc963730b44f38c8b1a1e43546818a8714a636ec6e490db17c232bc0908f691f8e25447694e619cc22c6c6c78d48985f132461790d511ca2e446af88190dc641dc58289e716c6146c6868bcd0ed241e453b8c4f1ac231a4181909e960b2eac0a28b04a0ef30bc32d888920ed) (ReplayFast.packedGroup 5 0x3e7c7a78ba921062d8c5c48c7919452ef60858d0b1a713e7e5de8f9e97532e245d48ca29e933d2473a8f49018604fc7d64d0b804a065c6854e759cea31245314a87950e3d3c5fa8c8b0b5238647b78cc1189e3614612826519da2a2c5c28e7497533d3c5438bf517523d3c81b80251a162d0a5d4ca7b17512ef67a78c8b0b522ef46c28cec97533d3c5d48a9d1686414c74c4c798ba6133c5438f4f17ea31e464585a917b638647b78c57189e33046128acd0702327c6ba8ef908360f0c7218eb91df63a0c5b887c91ef1342e7278d0a9713322c5bd8b889e9f3d3c5e28d0f19162e245bd8c7b19ee322c2d48d8519da2e245bd8ca3185a31ec5438a8b1cea202c5ef8d5f1f822d2404d8c7116f933de67b8fe51945343e7a48c8b178a2e245bd8f4f18f6343c7cf8dc1151a322c2d48d8519da389c57e8f6f15522d8c5f48bed18ae33048588a8d1c4e3dbc5ee8be9155234cc6698a4d003a3a9a858c26521621b9467583809fcb322c2d48d8519da38645458cc11cea30944058bdf1abe2d246934bdf950e313c2f78f6f15522f7c08a8cd31fca41247f64ceb9aea33ac57b8af11d8d3a9e0908ea6970b2e144058d5f9abe327c6ad881900262bb25e2cf4f19462f143da85d3047a340c86a8cf718f6322c2d48e191982309465286e5070232546ba8ef906920f0c8208b6d1c86399477d8d391b0635245a68f79182e30546288b611d9a1f244bb89111c6e43225e2cca30ba6340c86a89e718f6322c2d48e19178a330461588e5172219ec1c08d5f1aea3be440c841b06923fd482a8e4316ce2d348034b6d96ce2db47214d03a1aa340c11e8c2d0ba63fac37283811abe20646518d75191616a46c28ced18f63864660834907862c4472190411d9e2d9c69c8aad1a16349479f8c85022a2bbc5438fc31d363db2681d0d513ce340c6168a5317a231ec64585a90ba62bfc1c08d5f1aea33ac40c841b1d8634948258dc911ca13245888cc117da38645478aad1e7e29dc7e38caf151a134c7b74dc9985a279c63d8dc9194541068208d8713ce294c5e88ff1155e2a1c539873f1df604a45b187471a7a381470183dd113a04ac54e8eef1ed63ab474c8be10be63ad2638caaf18e22224701874716c53b0e61689e71a062bfc372841b1abe20641c08ceb1aea174c5298bd118f6322c2d48ec311ca13245888cc117da38647678a8f1a713b0e61689e71a062bfc37283810ba631ec7618b63099e372463a8b68951f2a3c7f88f6b14fa315c1254b118692390c467905496d33b3c69c4c75883633ac4f38a5317a231d47f88a7d081e092c5b48b111ded372664585a91b0a33b46818dc91f49)) (q (ReplayFast.packedGroup 2 0x2ea47a78b8918f231ec08584751a163d4c69c8d2718a2420a63ccba917123d3c6518c791ce92ef65c48f4f17522ef47cf8c7b1a1611d47a98d2718a2420c64585a9194636147c250838896420c5b189a914be32a47314e75a1062d8a7cfcb891f3e2ea47a7908316c62e2463c8ca2977b2e247a78bbd1712) (ReplayFast.packedGroup 1 0xf4f1712328c6858d27021634e46288bbd08ea3d4c3bb8c7b175224142258e6305f2333c66286811e922d8a651cba9177a2e245438ca29753))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001001040182049000000000040440000020040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001001040182049000000000040440000020040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [9,34,58,66,77,102,106,114,156,159,162,169,175,176,186,192,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b57,b78,b79,b81,b84,b87,b88,b93,b96,b102,b117,b121]) rfl
