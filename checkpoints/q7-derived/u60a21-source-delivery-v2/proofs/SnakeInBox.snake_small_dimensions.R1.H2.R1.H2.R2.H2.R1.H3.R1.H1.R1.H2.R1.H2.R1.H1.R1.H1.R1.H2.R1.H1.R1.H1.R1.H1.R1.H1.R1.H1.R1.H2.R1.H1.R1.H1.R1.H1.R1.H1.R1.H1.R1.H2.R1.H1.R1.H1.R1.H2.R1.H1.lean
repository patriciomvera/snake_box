import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53328528793617)) (leaf 4538783)) (.fork (.fork (leaf 96210421899303) (leaf 69827109511223)) (leaf 4268551))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 35738356146207)) (leaf 46843117578)) (.fork (leaf 136905775308983) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4227401)) (leaf 52229017165851)) (.fork (.fork (leaf 70927023349823) (leaf 53975463)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 56367819) (leaf 140204578889967)) (leaf 4596271)) (.fork (leaf 132506789388457) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 123709622395033)) (leaf 35737416605737)) (.fork (.fork (leaf 130303739125805) (leaf 4489631)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4227393) (leaf 4440571)) (leaf 445254361817)) (.fork (leaf 70927023825015) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 55531042054213)) (leaf 57730333810761)) (.fork (leaf 990414902064898750246514917392) (leaf 4358465))) (.fork (.fork (.fork (leaf 4424185) (leaf 4243781)) (leaf 455590388467)) (.fork (leaf 101716973494325) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 136905775440055)) (leaf 72019286728707)) (.fork (.fork (leaf 123709622493337) (leaf 54843921)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 438945358537)) (leaf 629)) (.fork (leaf 53332555767837) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 132506789388489)) (leaf 124808194449539)) (.fork (.fork (leaf 4571529) (leaf 841863304062557166928214392852)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4407775) (leaf 99509359386645)) (leaf 56138415)) (.fork (leaf 4424129) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4391293)) (leaf 136905372803303)) (.fork (.fork (leaf 53330676293661) (leaf 732911281978543932467369508872)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 141304224686305)) (leaf 926053502972486242928262037558)) (.fork (leaf 123709622509721) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 134702859460661)) (leaf 1005271996146377638875499642902)) (.fork (leaf 53008689) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 113810124972175)) (leaf 139104127393965)) (.fork (leaf 35738356211759) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136905775325399)) (leaf 56531679)) (.fork (.fork (leaf 140202833862871) (leaf 140203907735783)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4522453)) (leaf 4522491)) (.fork (leaf 66527500738601) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4456951)) (leaf 48934106603603)) (.fork (.fork (leaf 96214716899367) (leaf 112705378295877)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4571575)) (leaf 112707257376845)) (.fork (leaf 4211023) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 127008962797667)) (leaf 53331750395977)) (.fork (.fork (leaf 47834058006599) (leaf 4309321)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1178586625400023222798062420060)) (leaf 85214231765019)) (.fork (leaf 713101823203226734181224742928) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 139105067032699)) (leaf 58006419)) (.fork (leaf 140204578660475) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4571585) (leaf 62125695688749)) (leaf 4456945)) (.fork (leaf 85214231748619) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 455858856691)) (leaf 4522421)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 135805726941411)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4211019)) (leaf 851768033450251791294591041608)) (.fork (leaf 29138736029701) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 762606125262424593148619816980)) (leaf 35736342749201)) (.fork (leaf 4530727) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4538779) (leaf 990414902064898750246649167888)) (leaf 140204444672231)) (.fork (leaf 130) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 53332555735117)) (leaf 29140078370853)) (.fork (.fork (leaf 4227457) (leaf 85218258296859)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 673482905652448238364382052364)) (leaf 42336097181701)) (.fork (leaf 62127843385361) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4243717)) (leaf 4530727)) (.fork (leaf 4407767) (leaf 4227345))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 119311441272983)) (leaf 54680061)) (.fork (leaf 455456154355) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 131404458745903)) (leaf 80823433846787)) (.fork (.fork (leaf 135805190037703) (leaf 99509896421429)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140204444672215)) (leaf 4391289)) (.fork (leaf 53332690018391) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 2698708711537573147103288501221146424141955106)) (leaf 464718308107)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 4243805)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4587983) (leaf 15971647750865510403)) (leaf 599)) (.fork (leaf 655) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 56695539)) (leaf 139100905971885)) (.fork (.fork (leaf 4243837) (leaf 99517815234611)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4358521) (leaf 454113813233)) (leaf 58383297)) (.fork (leaf 95117218521101) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4473337)) (leaf 443509318355)) (.fork (leaf 1049843277800734667185862017064) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4571561) (leaf 53025075)) (leaf 123710025162911)) (.fork (leaf 105015105871919) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 122610110881991)) (leaf 4309317)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 141304224768237)) (leaf 5218911))) (.fork (.fork (.fork (leaf 53598585) (leaf 4374835)) (leaf 122608365592731)) (.fork (leaf 4374813) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 441898509007)) (leaf 134702322458677)) (.fork (leaf 136905641205941) (leaf 4424141))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 56875785)) (leaf 4505997)) (.fork (leaf 935920755438411884356153589818) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 42280214599)) (leaf 645)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 53332287348761)) (leaf 4325717))) (.fork (.fork (.fork (leaf 57285435) (leaf 16084304263614980227)) (leaf 4596271)) (.fork (leaf 53331750035473) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 139103322218709)) (leaf 140202833862815)) (.fork (leaf 131403384741935) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 58039191)) (leaf 125909315919971)) (.fork (leaf 1059748007188411278803332268172) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 460154348287)) (leaf 4424161)) (.fork (.fork (leaf 4424177) (leaf 4309347)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 70925010329693)) (leaf 51944013910)) (.fork (leaf 31339638497305) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 70927023743041)) (leaf 98)) (.fork (.fork (leaf 4473239) (leaf 55531042086981)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 69826975031351)) (leaf 4489727)) (.fork (leaf 101716972740661) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 72019286777859)) (leaf 141304358985975)) (.fork (.fork (leaf 4571573) (leaf 140200551833759)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 55450203) (leaf 141303419347177)) (leaf 53332287299617)) (.fork (leaf 4407711) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 688339999733990172990103502854)) (leaf 69827243532351)) (.fork (leaf 117111747322053) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4506083) (leaf 1010224360840251973481320742936)) (leaf 136903762026697)) (.fork (leaf 458812007165) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 119310501748873)) (leaf 35736342732817)) (.fork (.fork (leaf 54663675) (leaf 437468783299)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 4292893) (leaf 4538849)) (leaf 461765157637)) (.fork (leaf 4309329) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 140203773255855)) (leaf 66526426865737)) (.fork (leaf 464852542219) (leaf 56711925))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 72018481422339)) (leaf 4473301)) (.fork (leaf 4555201) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70926620958809)) (leaf 4407731)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 871577492225609516479219892256)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4309357) (leaf 1242968575382764907675556167798)) (leaf 250)) (.fork (leaf 53332287348809) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 1163730740281207899548793618518)) (leaf 955748349207967563039883952259)) (.fork (leaf 69823216672815) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 140202699514015)) (leaf 58384669)) (.fork (leaf 437603017411) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 467671458581)) (leaf 4243763)) (.fork (.fork (leaf 69827243728991) (leaf 53332555702301)) (leaf 4522389))) (.fork (.fork (.fork (leaf 54139323) (leaf 1143928535577249675704961974350)) (leaf 4588001)) (.fork (leaf 58022805) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 673482904471784551806394269704)) (leaf 132507192058031)) (.fork (.fork (leaf 4489679) (leaf 473711993635)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 70927023808609)) (leaf 4571537)) (.fork (leaf 458543538941) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4342045)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4292909) (leaf 4276569)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 54696447) (leaf 4342039)) (leaf 4407799)) (.fork (leaf 52212482138) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 451026428647)) (leaf 4260193)) (.fork (leaf 4243795) (leaf 4506023))) (.fork (.fork (.fork (leaf 58384741) (leaf 69825364418639)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4276533) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4465183)) (leaf 4210967)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 836910939368709853920291733522)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4489713)) (leaf 436126442177)) (.fork (leaf 136904298930329) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 101717107974297)) (leaf 134705812644067)) (.fork (.fork (leaf 55528894341157) (leaf 4473257)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 53926305) (leaf 4563499)) (leaf 871577492225609516479488393296)) (.fork (leaf 46734143692805) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 100615985504407)) (leaf 457066963705)) (.fork (.fork (leaf 469013799703) (leaf 7129)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 128107668906181)) (leaf 134705544077493)) (.fork (leaf 4260169) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 40266702889)) (leaf 639)) (.fork (leaf 57105189) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 57056031) (leaf 53331750412305)) (leaf 463241732871)) (.fork (leaf 4260215) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 62129722662957)) (leaf 80814775779332)) (.fork (.fork (leaf 53565813) (leaf 464584073995)) (leaf 57269049))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53286355050)) (leaf 4358525)) (.fork (leaf 4473319) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 48934106603545)) (leaf 128104447402121)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 47832447000599)) (leaf 4522493))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 85221748859011)) (leaf 96218475782191)) (.fork (leaf 861672762837928402911926845516) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4309289)) (leaf 58186665)) (.fork (.fork (leaf 453979579121) (leaf 56515293)) (leaf 4538755))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 53328528744465)) (leaf 55958169)) (.fork (leaf 68727597867061) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 119311441764563)) (leaf 4440573)) (.fork (leaf 4522451) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 49796268086) (leaf 68726792429613)) (leaf 67626341195803)) (.fork (leaf 48933703852101) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1084492905179650891422031331382)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4538845)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 14844950634499)) (leaf 123709622509769)) (.fork (leaf 4325697) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4506059)) (leaf 4309253)) (.fork (leaf 140203907735727) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 1247920940039705221737177874552)) (leaf 4440493)) (.fork (leaf 140204713140347) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 648721082183211673325238550535)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 458677773053)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4538831)) (leaf 4456953)) (.fork (leaf 58399683) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4555263) (leaf 66526963769429)) (leaf 4456961)) (.fork (leaf 56187573) (leaf 133))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 643)) (leaf 4301323)) (.fork (leaf 35737953558581) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 141304358969585)) (leaf 4391241)) (.fork (.fork (leaf 42682916941) (leaf 18144022454287)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4506029) (leaf 4489645)) (leaf 4407719)) (.fork (leaf 4211071) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 931005867666333557035696324664)) (leaf 4391267)) (.fork (.fork (leaf 58203051) (leaf 4227381)) (leaf 681))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 457335431929)) (leaf 123709890928845)) (.fork (leaf 112711552868493) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4211043)) (leaf 54303183)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 51129505521691)) (leaf 4522419))) (.fork (.fork (.fork (leaf 58384681) (leaf 625)) (leaf 105015105904687)) (.fork (leaf 110511187435657) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 26)) (leaf 53331750412361)) (.fork (leaf 44) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53332287234073)) (leaf 53582199)) (.fork (leaf 4432411) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 693292364427837482149534138376)) (leaf 55401045)) (.fork (.fork (leaf 56548065) (leaf 1158785629363652716749034913876)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4506097) (leaf 107212249784323)) (leaf 39035280089091)) (.fork (leaf 120406926319643) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1238016210762704572061983604852)) (leaf 139103322218701)) (.fork (leaf 68725718556701) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440523) (leaf 64328745918563)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4424105) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 92919001391241)) (leaf 4505993)) (.fork (.fork (leaf 62125695672361) (leaf 135804116066455)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4407727) (leaf 4424089)) (leaf 56892171)) (.fork (leaf 1188499817268455153417153937504) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 35736342749209)) (leaf 4342049)) (.fork (leaf 141304358969569) (leaf 4571545))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4555261)) (leaf 792339655980340863884071403552)) (.fork (leaf 4424149) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 54155709)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4374849)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 455724622579) (leaf 140202833862863)) (leaf 131407277777123)) (.fork (leaf 439213826761) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 891386950410734484999266664520)) (leaf 4440531)) (.fork (.fork (leaf 4522423) (leaf 4456849)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4571571)) (leaf 85218258313243)) (.fork (leaf 56908557) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4555259)) (leaf 62129453998121)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1188490447982663666200514658400)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 469148033815)) (leaf 111610833232003)) (.fork (leaf 4227417) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 50064736314)) (leaf 127008023060679)) (.fork (leaf 14844279480323) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4366867)) (leaf 4227357)) (.fork (leaf 871577492225609516479488393248) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4555249)) (leaf 66526426767385)) (.fork (.fork (leaf 4276601) (leaf 66528305913909)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4325753)) (leaf 140200686117039)) (.fork (leaf 4588027) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1109252612881106658073752371264)) (leaf 123710025179351)) (.fork (leaf 64328477483107) (leaf 4276579))) (.fork (.fork (.fork (leaf 450892194535) (leaf 48934106112023)) (leaf 118211393167559)) (.fork (leaf 4473315) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136904298930391)) (leaf 99509627953173)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 33538661785629)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4588009) (leaf 58219437)) (leaf 95115071070253)) (.fork (leaf 85214097530891) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 56154801)) (leaf 120407194820635)) (.fork (leaf 1143928535577249675705230868558) (leaf 54483429))) (.fork (.fork (.fork (leaf 4424109) (leaf 53762445)) (leaf 4407803)) (.fork (leaf 68727329169461) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 112706183602245)) (leaf 4342105)) (.fork (.fork (leaf 4440533) (leaf 57629541)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4571533) (leaf 443375084243)) (leaf 4260161)) (.fork (leaf 124805644050563) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4522393)) (leaf 4587977)) (.fork (.fork (leaf 444985893593) (leaf 30239724199943)) (leaf 4456919))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 96211495673871)) (leaf 4555235)) (.fork (leaf 119307280507029) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4407683)) (leaf 68726792233005)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4571567)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4563499) (leaf 4358445)) (leaf 931005867666333555936184696888)) (.fork (leaf 4424133) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 990405230067978467210733617168)) (leaf 56171187)) (.fork (leaf 137997233119323) (leaf 4374825))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4440501)) (leaf 25839664226311)) (.fork (leaf 4325725) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4571565)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 137997098901595)) (leaf 56351433))) (.fork (.fork (.fork (leaf 42817151055) (leaf 1138976170440675999679115264076)) (leaf 4210999)) (.fork (leaf 99509359501333) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 55974555)) (leaf 44535388905541)) (.fork (.fork (leaf 53795217) (leaf 4555257)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141303956119769)) (leaf 136901614280857)) (.fork (leaf 48856629288) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 135805324288227)) (leaf 4407703)) (.fork (.fork (leaf 105014032031895) (leaf 931005867666333557036501762104)) (leaf 55024167))) (.fork (.fork (.fork (leaf 435992208065) (leaf 62126769446957)) (leaf 53332689952847)) (.fork (leaf 18143888236565) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 53332690001999)) (leaf 1084509830362490931464203714614)) (.fork (leaf 132507192107241) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 443777786579)) (leaf 87421577486363)) (.fork (leaf 4440461) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 85218258280459)) (leaf 4309265)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 120406926254107)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4538837) (leaf 127007486189767)) (leaf 1158785629363639204299945443412)) (.fork (leaf 53823291506) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 478275953455)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4276505) (leaf 56924943)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 649)) (leaf 4227333)) (.fork (leaf 99517816021045) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 54712833)) (leaf 99517413531813)) (.fork (.fork (leaf 4473237) (leaf 132507057823917)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 4325757) (leaf 53221707)) (leaf 136905372803301)) (.fork (leaf 121509793800269) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 95110776004621)) (leaf 4555181)) (.fork (leaf 95115071037453) (leaf 4522461))) (.fork (.fork (.fork (leaf 4391269) (leaf 4473303)) (leaf 470758843163)) (.fork (leaf 4506055) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43433863553039)) (leaf 615)) (.fork (.fork (leaf 7194383321030331514884) (leaf 633)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 87421577420827)) (leaf 141304224555201)) (.fork (leaf 4243811) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4473305)) (leaf 57088803)) (.fork (leaf 1134023806189555049689116655690) (leaf 4440451))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 55040553)) (leaf 473980461859)) (.fork (leaf 4555177) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1025081454921766890906921844766)) (leaf 4506061)) (.fork (.fork (leaf 4227437) (leaf 136904835899561)) (leaf 5021748))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 445120127705)) (leaf 55056939)) (.fork (leaf 4473335) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 131403384938543)) (leaf 53332555767885)) (.fork (leaf 68727060930605) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 43433863536647)) (leaf 732911280207620468745741565960)) (.fork (leaf 635) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 48933972287513)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 4465183)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 76424849481731)) (leaf 4260177)) (.fork (leaf 4489725) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1188499817268455151218130681952)) (leaf 46732801122309)) (.fork (.fork (leaf 100617059377319) (leaf 585)) (leaf 4342113))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 136904835915945)) (leaf 4358453)) (.fork (leaf 4522463) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 29139004497941)) (leaf 5014110)) (.fork (.fork (leaf 4276503) (leaf 119311441666201)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 42334217674757)) (leaf 4399639)) (.fork (leaf 631) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1049828770395719859609753681960)) (leaf 1143928535060736335292688089166)) (.fork (leaf 58384725) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 35736342732825)) (leaf 970605442699177659059233914888)) (.fork (leaf 48934106505241) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 945862961526514563876414799934)) (leaf 4424165)) (.fork (.fork (leaf 130307497500845) (leaf 34637770743847)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 119311307448473)) (leaf 469282267927)) (.fork (leaf 4456905) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 30239321546759)) (leaf 40669405231)) (.fork (leaf 57662313) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4571523) (leaf 1109271653573455062323789299776)) (leaf 54122937)) (.fork (leaf 4497955) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4440541)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 141304224751841) (leaf 1262776220732490710621275799678)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4555241)) (leaf 4571547)) (.fork (leaf 105015642808479) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 52642485)) (leaf 439079592649)) (.fork (leaf 66526426865689) (leaf 4276553))) (.fork (.fork (.fork (leaf 4456959) (leaf 4268551)) (leaf 46440415236)) (.fork (leaf 139105067245805) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 679)) (leaf 54532587)) (.fork (.fork (leaf 67626206978075) (leaf 47380054034)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 66524279136309)) (leaf 47833655336967)) (.fork (leaf 128106594902153) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 85214097530899)) (leaf 95111849811981)) (.fork (.fork (leaf 457201197817) (leaf 4407779)) (leaf 127008023109831))) (.fork (.fork (.fork (leaf 4571543) (leaf 139104664461493)) (leaf 70926889394241)) (.fork (leaf 59928820162629) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 95118829920301)) (leaf 135804250415255)) (.fork (.fork (leaf 623) (leaf 70922862534689)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 105014032031887)) (leaf 653)) (.fork (leaf 4506031) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 124807791796355)) (leaf 693292364427837485998026178568)) (.fork (leaf 50601672770) (leaf 4243789))) (.fork (.fork (.fork (leaf 4538769) (leaf 106115557138605)) (leaf 89620063739907)) (.fork (leaf 101716973658265) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1138976170883411369896697168012)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 112713163448397)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4227369)) (leaf 673482905652376172523805573128)) (.fork (leaf 58384693) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 466060649233)) (leaf 4588031)) (.fork (leaf 99515801968661) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 68727732084829)) (leaf 69827243728959)) (.fork (leaf 55530505150469) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 141303956250849)) (leaf 68725718556749)) (.fork (.fork (leaf 461496689413) (leaf 657)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 127005338443943)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023611969) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 136904835670185)) (leaf 4325661)) (.fork (leaf 443643552467) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4588021) (leaf 4456841)) (leaf 72018749874179)) (.fork (leaf 121509793341517) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4342021)) (leaf 123709622493385)) (.fork (.fork (leaf 53017886822) (leaf 4588033)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 62127843434573)) (leaf 4276521)) (.fork (leaf 4235779) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 140200686117023)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44535388905489) (leaf 103916265447477)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 54352341) (leaf 4342041)) (leaf 452368769771)) (.fork (leaf 136901614297269) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4424137)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 134704738771141) (leaf 141303419248833)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4260137) (leaf 43435608825863)) (leaf 127005875314855)) (.fork (leaf 118208171548823) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 51133264076869)) (leaf 45501833335)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384695))) (.fork (.fork (.fork (leaf 122) (leaf 5021876)) (leaf 31339772813337)) (.fork (leaf 138003407855771) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 96210421899279)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 58384705)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 67626072694811)) (leaf 53330676293649)) (.fork (leaf 4432411) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 43891023967)) (leaf 98416693764227)) (.fork (.fork (leaf 4587981) (leaf 58384767)) (leaf 53746059))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4522395)) (leaf 671)) (.fork (leaf 55073325) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 100617327796375)) (leaf 4456887)) (.fork (.fork (leaf 21441483431939) (leaf 11545744547843)) (leaf 172))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4292973)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4374837)) (leaf 35737953542169)) (.fork (leaf 4374789) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 124806046703747)) (leaf 14844816416771)) (.fork (leaf 473846227747) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1208304440340565946931072008296)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4227361) (leaf 29139004465157)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 55630449)) (leaf 121510330736837)) (.fork (leaf 1005271995260933923337441165334) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140204578824415)) (leaf 58384717)) (.fork (.fork (leaf 132506789404841) (leaf 4489665)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4374809) (leaf 30239724216359)) (leaf 53332287332425)) (.fork (leaf 583) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 137997233135739)) (leaf 4301323)) (.fork (.fork (leaf 42334217707533) (leaf 4260113)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 51809779796) (leaf 822053844696854088489839919116)) (leaf 101717107974313)) (.fork (leaf 1228113899115946189564484649072) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4358523)) (leaf 4587989)) (.fork (leaf 70926889607261) (leaf 53401953))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 812149115899509319876720754696)) (leaf 4358451)) (.fork (leaf 136905372803273) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66524816023605)) (leaf 434515632827)) (.fork (.fork (leaf 4489697) (leaf 110512261243017)) (leaf 4325657))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 46574649350)) (leaf 4473241)) (.fork (leaf 4358441) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 51132727140421)) (leaf 105015105675311)) (.fork (leaf 4440475) (leaf 4473289))) (.fork (.fork (.fork (leaf 48453926946) (leaf 58384737)) (leaf 139105067180253)) (.fork (leaf 4243835) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4489647)) (leaf 57645927)) (.fork (.fork (leaf 4473321) (leaf 106115288703129)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 53331750395921)) (leaf 1049843277800734667185996464168)) (.fork (leaf 96218744217647) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4522495)) (leaf 136904298930377)) (.fork (leaf 45636067449) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 44964896879) (leaf 66524279119897)) (leaf 831958574674898568059919368264)) (.fork (leaf 970605443289509498214958530568) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 26941189365801)) (leaf 132507057627309)) (.fork (.fork (leaf 31339772813353) (leaf 4506057)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4424189) (leaf 1257824460501553204927940493436)) (leaf 58384685)) (.fork (leaf 693292364427837485998026178580) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53331750363153)) (leaf 54876693)) (.fork (.fork (leaf 141304358985951) (leaf 138003542139035)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 476933612333) (leaf 44535522664463)) (leaf 18144022437905)) (.fork (leaf 53959077) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4292929)) (leaf 4407759)) (.fork (.fork (leaf 51407077454) (leaf 1129071441495734758279226654792)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4489723) (leaf 767577834835439091427274276902)) (leaf 66526426882133)) (.fork (leaf 437334549187) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 841863304062557166928214507588)) (leaf 136905775440087)) (.fork (leaf 4276565) (leaf 4440517))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 141304358904033)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1163737994057491022556762914902) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66527500738633)) (leaf 24740152582149)) (.fork (.fork (leaf 4374801) (leaf 70927023824991)) (leaf 4506063))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4243741)) (leaf 4456879)) (.fork (leaf 464449839883) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 39058595863)) (leaf 52822711)) (.fork (leaf 575) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 46734412161093)) (leaf 53331750412365)) (.fork (leaf 58384761) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53385567)) (leaf 53778831)) (.fork (.fork (leaf 123709622509781) (leaf 70926889590881)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 461630923525)) (leaf 1109271653573455062324326301760)) (.fork (leaf 931005867408065628105368862776) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 57072417)) (leaf 1138976170883411369896697167948)) (.fork (leaf 35737416622125) (leaf 56498907))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 693292363247137775041065943048)) (leaf 4522465)) (.fork (leaf 52883652708) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1143923699357457876775989264462)) (leaf 58384647)) (.fork (.fork (leaf 4325683) (leaf 125909316690019)) (leaf 4260225))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 970595771292620742025836265480)) (leaf 454248047345)) (.fork (leaf 4588017) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 16084238292916330507)) (leaf 70926889607285)) (.fork (.fork (leaf 647) (leaf 140204577906811)) (leaf 55777923))) (.fork (.fork (.fork (leaf 43756789853) (leaf 577)) (leaf 132506789159081)) (.fork (leaf 30238247673863) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1158785629216065251710269030484)) (leaf 54494462076)) (.fork (.fork (leaf 53205321) (leaf 54499815)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 42145980485) (leaf 21442020302851)) (leaf 53942691)) (.fork (leaf 141303956250817) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 85222151577731)) (leaf 4407783)) (.fork (leaf 1079557465668652625655670014100) (leaf 4555183))) (.fork (.fork (.fork (leaf 40132468775) (leaf 46173003905)) (leaf 1129071441495734758279361364040)) (.fork (leaf 665) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 68725987057749)) (leaf 141304358772929)) (.fork (.fork (leaf 58384665) (leaf 1228113899115955198962762645616)) (leaf 4522391))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 72019286745091)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 881482221023039860632889884708)) (leaf 70926620958785)) (.fork (leaf 127008828317795) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4342099) (leaf 125908377215173)) (leaf 118209782210711)) (.fork (leaf 4506001) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4391277)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 106115691372719) (leaf 980510172086854270676569718796)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4456857) (leaf 53332287348821)) (leaf 4325755)) (.fork (leaf 16079734143533146123) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 45099130993)) (leaf 45631544647683)) (.fork (leaf 44535523123217) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 4440525)) (leaf 4309293)) (.fork (leaf 1228113899115955198964373258352) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfda654c6f509f20ec2653c747184d32961fe8c26994701446134ca1947a309a64fc6d9184d32761aa8c269937309c01a82cc96572cac6134c99984e1c741664c9793ee309a64ac6a3184d324e18c8c26992320dc6134c8f89ce309a646c125184d322e48d8c269913171c6134c87841e309a642c3f5184d320e6128727184d32066128399184d31fe4588c2698fb309c2b38c2498f7309c4d08c2498f3309c3e98c2498ef309423e8c2698eb309c0618c2498e7309c5048c2498e3309c3578c2498df309c1918c2498db309c5248c2498d7309c15282cc98d3309c3e282cc96072c0c6134c67984e0aec6124c658916309a631c0cd184d318650b8c2698bf1aec6134c5d8662309a62dc84b184d316637a81e698af1a7c2aa85a10f4609ec47e8157114624ac232807c98ab30c40944c5390620b6a628cc2510da0f6c4618687002231361d58536983b30742d98312984730f42af88a913fa173451c8c22989f245435c856d188a174c23b8c4f183a2f44621834509120c4c1ce85b309660aac0978c4c989f0c141f38312989b14ac1034c4591de2f446224c4b853e1f045de8bc111f131265e98c4791de31164ae8206988730645328b5316a20a340c78707183d31064fe85cd147130fe12f8aae9857267c32882c0955f27245578aa9155624dc2808089095d2abe60b88eb01da1ffc0448937155e140261bcc3715c22b74353855f13fa17344548c2a987b1a9c61bc215187721bc12f89c9187230ec5558aaf186d30ee61d82e10f0a21bc1a7825f143602245b88500987703b425788eb182e2aa449b4c39955a2ac461bcc17126e30d63ff88ea98670c141f38476986311bc1c781050f4e297c2f880d5136603a446e4c2d91de18544ae8805185930be21b8500985b0fbc5e58206985719746118b911472140412f8088985309840344c25938e3092613c673184b1e942254c2395ba19745c78adf1435308622f8b4f0f71307e22f8bf30f7130764f48c1b92fa30665328374982f1bd42f54c158e1a15e2609c8970af130460c98578981f26042bc4c0d8c6a15e2605c28f0af130263d88578980f11642bc4c058b6e15e2601c1ff0af130061f5857897ff00f42bc4bfd945215e25fdc6c90af12fe6121857897ef15e416881c697eb15e446881c697e715e41da81c697e317843334bef8456199a5f6c7590ccd2fae207866697d3017c3334be794a6199a5f2c2090fd12f8e02287e897c328c43f44bdf90c61fa25eec51d0fd12f6e3fa87e897b312943f44bd781ca1fa25eac7350fd12f4e3f4865f09312f463f482bf09312f3e3f480d309312f363f48a1f09312f2e3f4885109312f262bc81e101b92f1e2bc83c701b92f162bc801701b92f0e2bc8a8f01b92f063f487f107612efe3f484a107612ef63f480e107612eee3f488db07612ee64ed8666976f0fa43334bb58cce00ec1664bb38cce216c1664bb18cce09041664baf8cce1db41664bad8762028c3f44bab8762279c3f44ba987621a443f44ba787620c0c3f44ba58a5203725d1c16701b92e864ad80dc973f184c06e4b9d84c603725cdc78d01b92e6624380dc972f037450988cc972b037419688cc9727037427e88cc9723037449988cc971f03742f188cc971b03743fb83b09717037425383b09713037407383b0970f037446f83b0970b0e343334b838762157406e4b818762068c06e4b7f8762265406e4b7d8762191c06e4b7b876204dc0004b79876224b40004b778762176c0004b758762088c0004b7387621d440004b71876210240004b6f89b2071a5b6c5bb038d2dae10281c696d328bc0e34b678d9a071a5b2c341038d2d8e03c81c696c326ec0e34b5f85ae071a5aec7ef038d2d6e24f81c696b3071c54f857896af071c39d857896ab0ea40e34b53838e0b0c2bc4b51838e288c2bc4b4f838e215c2bc4b4d88860b325a5c09505992d264ea82cc968f1a141664b4585e60b325a1c81505992d060da8498967f26b424c4b3d8cb6126259dc2bd09312ce63ee8498966f12642f487e8966b08c424c4b33838e04c44664b31838e249c4664b2f838e17544664b2d838e086c4664b2b94fa0b32594c17305992c9e4b182cc964b186c1664b2384da0b32590c79505992c7e22082cc963b27441664b1b8d020b3258cc2ef05992c5e40782cc962b0b3403b8666962719ac1664b11859a0b4c3334b0f859a126c3334b0d859a037c3334b0b859a234c3334b09859a15f43334b07859a07343334b05859a035c3334b0388e20b32580c48111992bfe06388cc95fb28344664afb8d6a233257cc75311992bde52688cc95eb1b9c4664af386c62332578c8cd0f360372577c8cd01260372576c8cd10260372575c8cd01f20372574c8cd0b3a0372573c8cd07a20372572c8cd00520372571c8cd14e20372570c8cd06fa037256fc8cd1136037256ec8cd0aa2037256dc8cd09fe000256cc8cd027a000256bc8cd126a000256ac8cd0bce0002569c2cd0692199a568c15b05992b3e4a582cc959b18241664acb84ae0b32564c77d05992b1e21782cc958b000416e88cc958714b40004ac182d6000255fc95f00012af6133800095771e440004ab9803e000255bca6700012ad6000890b07612ace000885907612ac6000893f07612abe00085fb07612ab6000842107612aae000807507612aa600089b90761) (ReplayFast.packedGroup 6 0x38e2711cd091772291c7118e269cc334245dc853d011e0ad42b78a3f1cbf36340054d2f899234bc32e4e5d989a2a5a712cd09177214cc2568e249cb717d41674dad922a174c6d684769b9f123c6e783a29c77341471d4e598f7a047272bc96d1cab0f340594dad97ee36b2729ccb312561a1a6d6cdad169e1ee41898d311ca30f9c14683049c9f32945504e4d89a2115431888931841392e68882289c9321044ec4e47981e185a722c74d04c9390e3d180fc985b30b42b64e41856a185a71fc30700122d5271ec8ef0ad938e65dc8e389c77219441a4e399a1222f271bcbbb177a1d5270ec6571c3938d65e984b31b42081a719cd17154138c62b481d09c5f147c3f94e1d97762ef45df8e131c3a132a708ccb70cae167c70880529c5b31142b64e2b9a521eb2714c6231032093a6edcddb1229389e523853e9c4b14fc711cd6d0cb1388646e87f90ae5387e056845f18321a4a70ecd550d51386e2dc83ab01793866624856c9c2f13443dc889308a938562a4828d060a0f9c1894dfd896637f430a4dfb9a6a1854259839d0d7212242b6834511de37ec3c74e1389de2ed40954d998b0e36626cbc1bd1b2d372e6e5801c98470a0c6114dcd9b9a0ae260ecc1d0cf536866d0852a9c2335c41644e0f8d6e0eac11b4e0d94062a141894e0b81b2000c278873c9c130b6c703c5c10ef535ce6718bf119ea243c6b9830b1c0b0eac2dc4e0389e2000a700cd210e322da40fa4dff889e0f3420c4dfd862624541f38dda9bf72fd422f8313122a18c43a684d1150a280a6fcc8a308c937de0648df582860eca6f9cd15171937c62558629041937be1d586b6983f134422a86311126307a6f6c2b10d2937ae68887569bd30eac4e94cc999c635ac4b085d114160f8c2da84d5121e3324658cb7d196134d669a83129bcf0bec38f4de582ae01f429c829b09861c526d6cdad0625378e29c84c29bc320943b14dbd8e2a36f26efc2b1141d37763a6878e9bb711dc2e94d7798460a0c52f85f11aee03526bacd7513653766671890e985f32dc6174dd79a961cfa6eac4191ba70f341784dd185f60514036862c9b9f05140368972984f34146134c25942a2952613c4350f02309c0998c249b9b2a4c6e5c2e5183b05a46d0cda1183a0aaa6e4c7150f7936ce6d9862c9b831c546e04dc78e2a10446e2c6230985370e6c786b69b830a6c203807c9b7f311c45d80429b7b0a6c03e4c1b87ce306c0564dbb934a20f26dcc5690dd936de5168ccb0d9536d63f088529b6701b446e81450ff215cc2474db1891e05140364daf879a05b26d6cbf508be30ce48a8c191866174a5c6cb8d17822f1c0e74cc9998e33245db4dab81de26a26d4cc4d046d369e4d98da58f4e03542f88a5e9b4720142b64da1825e24526cfc16d1b3b0f341d04d9b83fa2eda6ccc6631b2f288411c86fd089a308a6cac8fd1145364e2b481c89b23352c3974d8f875624926c6c4f10259362e65b81c29b13050c0894d8784fe361646e81d50ff223126becd7d155224dc2578c3709921e9c52f85f101aa26cc07488dc9b072d5c2114d8199722f3c5e683a10e5e0c9c50588430b6a32a45be8b81176d35fe0c18afd04f935f660b88eb01da30dc26487a714be17c406a89b301d223726bdcc3d143535e63d388dd14be03a42f889b301a935de4d98d7581d223726a3cd47154935ce68b82d9125632cc0a84d719abe24926b7cb2519f610e413e4d6d8772050c49c4d6b9a4e258432b8a3e985f33744654c39956630bc61c4d599a1235626b4cb75155d359e4d281da9acb2e146b08d511361358e5c28d611aa20b026b0cb8517e212b441d4d5f87562a926aecb85177e2eec4d88d511245356e41289fe9ab3061445e4d57825a13c42f74d55879a113a6a9c9a5077135464ff88251539353e2b485849a9b0cac6a5c8250405352635b8d47875600426a2c3bf09e2002a6a1caa51a830eac54b4c4195ba2b7c32e8a1b0e3e310269fc9fd0b9930f651c825e984716ac6118903034a30f2611cc23036e097c69ecb73155d34ee22f8313183234e618283e69a6f34c43dc4d35851a0c141f384770ba62452699c4d10c62117a698ca650e0d306660c818e9837306c0524d2f915230f261dc921187534b604f89de9a571a3417b4d299036131a693c0ff11fd34962d381f69a470f7c0194d2194f61c6a68fc389114d34762ad819e9a37264c3224d19853e1f0268bc469016d34564fa86a09a2713940914d1187e6012a687ca330da134361a588689a1714840af4d09929a182a683c25b0efd341621980869a0703ac4724d018b12077a67fca8b0e4933f61cb88ae99f7267c3284cf9855e1f4267bc565184933d60d48c2499e7266c6124cf18c963092677c2a9184933b63e58c2499d71bd43014ce98dea0932673c6f50ee5339637a842699c73094224866697732ee46124ce18b46309266fc1f3184933761ed8c2499b700bc6124cd994ee309266bc717184933561c38c2499a722946124cd18aae3092667c19d1849333616f8c24999730943fd8c26999330942548c26998f30944708c26998b30940ee8c26998730941e08c26998330940098c26997f30945438c26997b30943918c26997730941c98c26997330943d78666996f30942298666996b1bd40414cb38cde3092658c6f514fd32be37a891e995b1bd42e54cab8dea)) (q (ReplayFast.packedGroup 6 0x3dfe69586649efb34ac06c4f7b9a36194a7bccd2114f13dde67f81149eeb33fc1874f739a4207d27b8cd210b493dbe69083dc9edb345c0e54f6b9a560dba7b4cd2b0dfd3d9e68780969ecb343c2224f639a1e275a7b0cd0f04e93d7e64188ac9ebb344c23a4f5b9a421c627accd2100613d5e67d827c9eab343c3cf4f53966e22fa7a8ccfb12e13d3e67d853a9e9b33ec3124f4b99f6060a7a4cb5910553d1e68986489e8b32e40404f439a1e1d527a0cd2700a53cfe67d81ba9e7b2d645354f2199323c8279dcbc31a3a2542776cbb91dd93ce65e28d1f0f853abe6848eae9d73311c75c4e879a063a1a79bcb2b04493aee6818eba9c73336471c4e379a1e38da737cd0f1cdd39c66848e70985f340c6174db79a2e36da744cd2b1d113b3e67f8ece996b2e1c65a4c5998d231626c1cc9b1b0530866958c209d6733fc7594f359a2e233c63e857a9ab32ee46ac4e2799b2389a77ccef908293cce68784510372275a798cd17165a2cc465388c1119d3cbe5dc8cd91dd93cb669383569e572c0c6498a609e5333ec5df8bbb0d1e35926f6c15712de23f2736cb57177e2eec6b08e6d1bda11ca793c4f10c5d3c9667f866100220efc1d584f10a6e17bc4ec8b9f11153c8e68b89af09722a82790cd0900d20a042f64d519aa2384a78fcd23102d35de6598d769b132f045dd8cd91c7232cc1dc8d890a253c765e88e2a9e37341441a4dd1970a30aa620cd0509c5381e67d82e90cc13bee54b8bb906be3bb26d3cda70ef6237410585c10c0e3bec70387f904be15cc620848f1ba206da624cbeb124535066a088c89c6b38d41ce86b9091215b41a28dad18913c6654b8f1787561efa78ac3d905353a064808b191d013c4e28c88fd0eb61e8a788c7371e1f32a41e688429e1b344c0834ead85c23ab2733c7e110a6106c7334f0b805a3c0617a8c19830237f61168dcd9b9a032c1ce8dfd060a30642598f010c2936666cc88dc9e130e742444da791ba369c61f4f078dde3c1604d8f038b42314e2aa8e998d3e30f661e842d1d3131160ac8eff9dfe31147708c529e033b841a24eff9b5a311261ec0490ef60fc461e4d7d9afa1dec2e08b7905b530de61b8efe9afb35f477fcb77036d30f674d82da9c0f35a416d4ab5956a381c61e4ab596ea0b6a60bcc17186f3ab42648c36987b35f460bcb73036d30d661a8c169dfb3bf461e8ab5155d3bf65598ef914353bee5bd82da9d372dec74d4ef99df23bec06e896907613bee77d88cd113e037277dc00113120ec277ccef91df6000431d83b09df723341bf80dc9df303740bd83b09def2c5c6818b03132e321c2f94ef59a460c9442088169de734ac1634c399ad2097c5bc8b750dae28e44a98c3914353bc67568c3716f613240db4eef99420bac2a14eed9a121962758cbbf17763ac2775cbbf177a3ba668985ac9aef345c5e08bbb026a33c442f4e8f9a0632dc67d8e8f118530c65b98aaf04be2ddc50d8a39175230c46bb84eb074630bc3ef4ee79a4e33ec32b80a100a63b4c3304ee599f60044492866105d2014a771c671074d3b865a98b511d513b7e682894e9dbb34b43cc4edb96fe2e0430b4ed999fe09e2765cb3718d231e47654eaf9932040458c8234987f04145cb8c41187d311e5bd82db188e04745a88b530f7a3abc7548c489d5f3abc38a4ed797522e9c0f78cdf0aed365e0748d96971b345446a8b8c9dab2e145f581bb06ae3b4e6dd81da9da32f0c5e4883a9d9f1e8466189d89d9b28e43074ecb917e31dc0e98c590a960b9a764c9eb0ede2c4a763c50708ae213c57a80689d8b17d42834ec38a0e17d44274ec190ca111a75fc84914a93af63d188fc9d772c0c11d4eb9992a32441d187f3129235da60dcc1b06253ade37a82129b2b02c43d18d949d6b344c5de8bbf05f93ace26d8c770d313a366818e8c9d632fac41d4c458c2a12cc1ce80cb045a060417a802d0c82245c41887bd05b61c546228eaf898615b431186b908213ab607684af11d624dc5548c169d5734ac43d84cf1d113aa669a8ea7986634da623cb7b17a638d416d839d023a1ef438a84c30c46104435c84890ada0d146d68c469d4b1e242094ea38b820952750cb371a0631a4530814713d623c43988c5918fa22fa6d8cdb10c593a7e5dc8d09117934e65df8bbb17e219dc41d4c43988634e41894e9d8416181a74dcd7d036d34c65dc8d09135531065ca8b93188130860378c79111930665fb8bf5051a30646988c209b4f03a46d34e999b32237274bcdaf0e6d3a5627883be9d272b2433c88849d2333ec5d48ba70cc23a3e6a388ca9d1b21b46174e8b80ca22e430b4c299656342458c8c91097e30a2744c493198a26d2743cb03158617ca740cd0919323a02742cd2717d60ad40478a3e9d07349c5f582b5139e28fa740c8ed191e17b273fccb71196351c6154d9d9b3a113a73ece6f1a9230aa6b3c3b91ace30aa73dccff022939e668b8bc1177636dc52e8de19bc2080a73bccfb1636170c0c14e7592921fca739c28d0d2539c65dc8659027e22f2737cbbb177a089a736cce3095a2fc44874e6b864e2a6c5ea4e69977210fc44381b29ccf061c4f14e659a122ee454b89250ade202451f4e639a122ee445e4dc787562322629c3451b9a08b40c082f5005a190448b8c530f7a313c6e34c3397e6117c61983129b1f363c4644e27830a) (q (ReplayFast.packedGroup 6 0x2efc6888bc90565345668a8adb144932c656984f10b5232c265acc670756094c65a511795a616040818cb0a22b019c28089370dae3b2a889cc67104a1de465a511195a620941f18cb0a21f319c3028cb4a21b340c76b4ce79a162eec6734ceb9a162eec6754ce59a162eec6724ce99a162eec674510b962a1e240bc879ca2132c5443f879ca20f2c544b3879ca20b2c54139879c9e8b2cdc41287771e89440e59b842b1e89311646e81d5188a19c439c4d9791ba365c0ea4ee391ba31147714db5874636d420d854098470e8c61180d50be1379e0db8de70cb934be69781b69ccf399c0db5101836e0bec1c750ff836e13242af4e519ca20c4a60ec3ef0086201445d4f0987de0d1460e8f089b330fbc0218c1d0e55368e6d183ee9b5736ac1f74f05868a14647828a1500c1372e1a280431b96122272cc34509663c22612cc2506893c1e783832f0689314e0ab824f18a625bc07e4f039e0609ec0ab4de382ae37f46f14c1998321a241274e43849e390c6294f0185b61dd478083d91cb13c2e16d807d1e16263408e4ea385b61fcc7518d989b930b6c6e4811ca1fb1974082871ea1f700dc32e4e739ce602b26e6cdcd0bca146287cc75b0a313c563ba807d1e023c5287bc77500fa30f453a8464a1eb1dd453a80b09d333a641c287749bf301f46fc8c3c9c8b245472282069bbb377448a50f392ba081a6d0cda1040d43c602184b30e553bfe02188ef117538be77f8e2e966b1e2450c8b3496271e242ff8b1298b31e2425a8c58a1df1e2419c50ed8f1210a2875c78914a143a63c48854a1cf17d435e8b3498ff17d41e28c7ea1cb17d40788c58a1c717d411e50e18bea291286fc5f50dd543762fa807ea1b717d414950d98bea092a79ec14301ea3cf25fcc14310ba2fe25eac1430b062f525dbc14309a62eda86bc143154543560a1896aa1a7050c32150d182861b7a867c4f103b22f52866c4f1021a2eda654c4f10faa32a2865c4f10c41432627888b4a18f13c41e950c589e20102861c4f106b5430627886c4a17f13c423650bd89e211ca85dc3ab062a046285cc3ab077a2f52666c3ab010a333285bc3ab018a32a285ac3ab06e542ce1d58276a1630eac45950af87561fb2856c3ab053142ae1d580baa15303444738c7e9e6f03441948f36a14f03441738c58a14b034450e50a381a21b0a850c0d1032d427e068822e96ab277446b8b54a13b27740678b34a13727742c58c7ea13327744a18b129b07277428a8d82a12f27740a4509593ba1b02849c9dd066d42462c082591999423e2c08823176d3ee62c0874b1f712e662c0856b173142362c081ab1951422e2c0819aa113160415050878b022642842c5811485420e1e680231e7942061e685fd17f141fe1e684df023141f61e683591f7141ee1e687db173141e61e68544a0ef0f340d05075879a1c3a839c3cd0a1941c61e684629e931a5c1868f48a0df1a5c4268b34a0db1a5c01c506b8d2e0e42834c6971261419e34b8424a0cb1a5c3f150638d2e148a830c601076e2d5282fc60106662cd282ec601002a31fa82dc6010492360a82cc601125e3cda82bc60111e2316282ac6011511414e30087eaa0a31804162504f8c021b6a826c6011381412e3ef82a3063941263ef846f09d530ee3ef89fd18753b3650d86bf07f2058a756ca1b0d7e3b347565047904a25045fc5045904a003c5ea5043904a270c6665041904a16d45db503f904a0adc5cc503d904a1acc654503b904a21aa81cc825093940de41281aca06b20943675033954e3d22818c8611b0540be0a98d82a05b1d046c1502b8afe2d52814c48d1669409e5468c7ea04b0cec63f5023848a2c4a810c50f1625407e09c8f36a03b13ec79b501b908a3cda80cc5dd1e6d405e2fc8f36a02b107c43a5013900e3162808c59318b1403e0398c58a01b166479e500b83d63cf2804c4bb1e79401e47b8f3ca00b053c5fc5003867a2fe2800c51117f13ffe2188ccc9ffb24345db4ffb88023ee27fcca411f713fde02a8fb89feb06c45cc4ff3934e2e627f8c65519513fbe0f289a89fdb228c0584feb820a0e3a7f4c46f0251308e52f8c22986b149461a4ecb92a630d621b8c349dcb349c7724d899a2e362273ecd0f1cf93a867658ea09c23340c7084e259a4238927f3cd211c4939966938e649acb33ec6b24d6399f6358a795cd031e5539e66908e789fcb291c6938beb1cc9392667f8e489abb33ec6ae4f2399423c8a777cd2b1ddd3a4e67d8e929aff33ec6bf4d139a422972729ccff1ca538766898e1c9c9f345c7274fe39a2e00127f0cd1b08fd3f7e6938a3e9fbb349c3a44fdb9a4e1b727eccd2707fd3f5e696821c9fab34840354fd39a420db27e8cd1305f93f3e68984ca9f9b344c40f4fcb9a2624127e4ccff13dd3f1e67d89b09f8b33ec3304fc399f6230a7e0cd1b0a613efe68d82689f7b346c0b74fbb9a0a04827dccaef10e53ede67d88849f6b34640124fb39a0a17127d8ccff10593ebe69585429f5b345c2894fab9a561f927d4cd1710bd3e9e68b81509f4b345c19f4fa39a421be27d0cd2111153e7e67f84469f3b33fc04c4f9b9a4214fa7cccd2114b93e5e68c83ce9f2b346407b4f939a1e102a7c8cd0f149d3e3e68782269f1b343c02d4f8b99fe1a1a7c4cd0f0bbd3e1e6958a629f0b2eb405f4f839a0a05827c0cd231139) (ReplayFast.packedGroup 6 0x48165da8cdd10da30ac0088c4d231a33744368bb5185600446af91211a9e141454e903b1cfe0a2c39b88f3079225ec2ca8ba9240a2efc5ba912517d225642cf907519f6446c659803f18a141d67e98bc520ea13a483d5075a0ee355483a91ff23f544965ba8cdd1abe44848588c4d20f244945fb907b12b207bc2cf92031d9e0d1c9005125977e35545de8bc1177633746af9121216237bc626907920ee374c83a9071224a45fc5c98be9210145fe8bf8ed903de44cc5e08bbf03de167c7da51259aaa3f3c83c90771ba641d48388ecf1f1e44945c98be92101449689291591f2a07bc899520599ba357c8908bd71cd547fe5c99080a40741e49018cb3070647fc7bd52039db227c4900cb9f22ae40228ffc6a520f947f65fa8ff29f2b3c348968f949f6b32cc1c18f7b1f6a20a47e791249f6b3c348968fb4a3f73e6c7e983612296454c7e751f99de2305c61b903c9e2336946118ef1182e30dc66e886d1cfe30ac5d48f10a3ef3df46c78f2ca3eb3fac8fa9183139641228fad0ff139630ea8f9c6571e8147c669691ef8cae3f7a61ec89903da3a9a6f2cdf91d7a1ae461284111b4e37146de4fbf9c663f8c7df849106ba419468a4fbf9c663f8c2488fbe9bfb37f40eb87331bc9315e62b8c3ca3cf2ad47048ae11d46479c8e28d7d1af62aba8f6c36b1e3547ae72a8f1aa3d3323489c51dd9c1a37728d0cca52341442642082211bda37e28ebcc8f1eed479e5708c991b4e35f469f91e7144e0cd4281884f214a152470a90e91d4a415462a8d751b4a3fac57190ff08723c1c6ed8e19184a2b7c56e8ac921fa35bc8eb8ac91d7a46546ed8e0d175633ec143810912ee37e4721919922122d3400d85911a6641646648c6311d23c0a884d10903c6416463e8c5b18c6416c8248f031a6625846b95109a21234743278cc91a65442682c8c7d18c6416c7818d3311d233228ebd1d715922b7c62a843915c2318476585c31f6d475e82c91e3237e475c5648adf1d7a376c5b191091a3a2ea438083712332451c6fc91df23ba4122884d10916823edc87291e4a3af3edc2e1882723ae1d7a8f3d1e7087244fc63a8c7708722b8c5648c99022204044c18fb70eba295c84c905916c641828f3c439227947962e18ecaa3c73edc3d991e1991a44e28efc84119ba28dc8918d931c0614144418f99173e39228eed0db191e3f247db8f771576231c872875ea3b7348c7c351d9834e44e28ebcc691d9147565d489fb0e7e448c88f831b1959474e5a39020a3a30c9452c810b05da46ac72a896d03823b046658ef2a39f3edc4c1913ca39b37147f690f5239a46ec6f651cd9b8a3fb487a800d1bd9472e56e8d2ea393470c61d51c79fd22b7487d51c5955a2ac488a51c395ba379a783cebf1e0e3af48e0cfed1b4d360e3278d82a37f35d461151bd994e45a28ddcacf18ca403a8dcc7cf15a210ea71ac6b91c6a3b8470c51b79fda3af420890f91b8a37b471490f51b7a26bc0fc82511ea946d675e8e431d3207e46fc51b3a10646c620c8fa0a35f43cc6d551ad81423f1a8d5cbad1752042c6204e4d8a9239328d4d0f31b55469e70a902d1a7546965e991a39b4243c28d0cfe31c9e124468a519f9bb635d470a8c23029a3bda8cecfeb233735d46d251839dfa460c5568ab12229466677f8bd321e5465e6198ddb004e306a8cacfef17a639128c9ca270a9242946998e73004e32748184ed79dae3832597cb2d165e3dcc3a18f70a32330e48c1904496e32dc469d518f8c0e36ca8c6cb8717123b628c5cb5316a246267398e1f16e32fcc69b518396ee460a756cead16e21afc36b816296e32dc45575187988e46163038e20a30735ec69e518199ae448a8bfc9f122b145f666b828b04fe448c6a18e9e9daf2d4c5a88549183d3c966908f2499932d5c5f48cc898a333fc6284e919a063a4273fcd031cfd382e6958cdf19da25840f78e0b1dad388e6908e229d97019c280893714360fe47654c3580ce140449b86bf009e30d2760ccff19a63b028bdcc991a120f842f64e619a4e39826b7cac91add35ae5f48d6a9bb32d5c0a189ed1bb145e663680d112521b8a8bbcc6d13ba175c3714f858b0226747c25175879a11e47c2517398da1a5c02b86e29ea731ac30087311ea545c66368601080a1b8a8b7cb57104a13546ec516d904a1f347c2516b98d6074c7a9516998d607147a9516798da087c371516596ae043c6ec516396ae0c2c6ec516196ae029c6ec515f96ae1a546ec4f5f83f63d7a8aec64d1f093bbe64b8eee9d57118443e8eaa9cd334247344d7396ae19dc6b9515b971233f418b5159971233f408d51579a520a228aacd290319454e6868bbd052945465818d030839453e5818d030ec945365818d0314c1452e68f8bc50171452668580e29bd72ccc6f54e4b9666392a8a3cb2d1a3a0e528a2cd290ac1450e68e8bc30c192b5e67e8ad711b1450664c8d090ec144fe64c8d0900d144f664c8d09082d44ee5818d0314c144e65818d030be544de64c8d09046944d664c8d090bd944ce6948978a2632e2467e84e0a25f2ea46808768a25b2ef46868638a25734245dc856ea25334245dc89aaa24f34245dc81b2a24b347c5e2846aa24732dc68188ca9b17340c6c551219a0632dc164511f9a0632dc2bb511d9a3a2f0c12e511b978634743c14d11977e34445e487d6a233)))) (q (q (ReplayFast.packedGroup 6 0x370c7c45313895a384a988cf9b095a2fe2987c43f0a66495a986cc971eed4c2e2f78fa0a61344d44c18fb6a60f3b3c5cf8fa0a60b13a47d05303a50a3e2a980c62b1f9d4bfe6e18f2ca5fb2fac7138cd91fce0e8473091fea5f718ac0938fcca5f326bc7b052f7a5323e6a97accd71dd94bce776912919ae361c978cef71b9d4bbe58d811f1f6d4bb67188eec9f27167c4208f92a5d743e43558c2096df3884303820b1fda3af46128bf517ee48f2584c7fd1c51470690f8e2923814b8e5718e210c0e082c7f68ebd184a2fd49715141944e491463e8c77227e45045848b6f186e3a9a974c64f18654b9e64e8faea5cb023c0b8835f249d4ae666b86d525714b8e5fb923ea4b7496c94a52e1a202412290fd21f1c853d3e5de8bbf01423d3a96fcb19191e44fa624cb85177e2eec62452dd9ae23f6a96dc171208d4b6662d91d7130e2c1c3da4baf96363af474c8ae3243a3fbc7788bbd177e2eec70692d71c2a376c77f888f13ca37947218fcd17d6195c0c487a912ea42146ad8dbb124647cc5d78d230b3e185c6e78d01191a48e475d52d78ed62c6c5648fb71d7a3a644c78e4325ab2b245708adf19f2170c70e82331a3a318480b52d3a54625d2968cbeb23dd4b3e63187cf202d4b362e18e92a59733c408990d71ef94b262798e32a58f1ae42088bbd177e3af47148c25178a3f3437d8fd0a4a73a6c7178e7504163fb49298ebca58b4a0c9118e20a58738a42668dbca583324c7bb52bf98b6491295ec35f03de4aee8958d43242d4ae62cf8df79bee38da95bcc9522754ad61458c44a5673c647d952b198ba2b3c72252af83de485a944cfed246638b46d68c4f082237147718ddb1c2a49142288c631b7a37b44959288a4eb030461992751a6d4ab67ed8d71242d4aae6488f21227e34dc0138c32a5532e4c94acc251c42488e75e92a7a54e181a935c6b9082237147f68ebd184a4a0c77f897713ca49ac71452a198b62b8c6128ebd15be35a45bc8ecd1592346c6ed8e152542405c6f28d1d24464a5494652a196364a82953cfed04154a9668e858d202e318c781523196f63fa47109230a54736ec7ef528b9de22ef45dd8f8f1f1228dc691928aa5432b243b58ae115be2de41ea8fb70b863b2c630900ea4bf289c5928ac924be44fa94fcd1d0b1a405c6318deca4472ef45dd9222a53b376c70a8a271ca22b7c61c8b791ad23fa48248ecd18b6323c5928ac9202e44fc7908b5f1d4d4a6e6ed8e150ed636b46278411177a2efc17f8fb71c5233e47a752999ab61d8a70dce1b1b6d49ae5de8bbf17862f1493586a90cae35547e85223854e488c05e52979bde3e2294acddb1dc2346c5de8bc117760a1c4bb92272506379491289110e7a36dc78182eb112a306c7828cdb06be0f5c7c48e891efa0cac4848ced208d4a4e1eb8f88a52328dc708528f976e1f1a911d0891bde488c7c7528d977e2eec7098e98a517373c646913aa4d72efc5dd926a960f42545718c5b191e416489f8f2116be2d52944cddb243a3fbc7068db124f6289c944913f163e36d466e8a37160d4a266408c91191a306c6da88fb146e3e4a943c5c304654a166658f7ca5073b846d68c24a5032dec7718e66a4ff3fb493ecc251d792c1e2cf8f929e9f195c7e74f93977a2eec6fb8f929e9b3d345838f4ea4f748747f78e151dae376c7108e2d0c0e082c7f68ebd184a49e65fa8bf71c9949c67f68ebd19ba10446e28d1b09ae0fb46dc8dd31f3a312c51b9270a4ef2b247ab5275963249ce080913ca4e336f41bc90f8a4df193c932526d9d0643d2935ce1321e949a623d9267994a40b2932cc5b15a2405a931cb4d20594986649814d243a2f445e68b172272069c87982331b56317456783bb201d497e63b9016a4bb44fc58f8e211b9d496e5fb8bf524b3394492bd24d1a75495661c8d3f16f64942929d25317262b8c6125253987234fc5bd8e211b62494656e8de6a49f387c739924d969e34da925d04924932b7487d5247962e3caa922cad1140a405a921c0c1202e4906588902ca47f166c1bd923d9a6e34ca91dcbbd17763e2291cc14d1d8a48dc427913e9bef37dc89052378a92166c1bd8c1ea46b34ec60d879319da07bc8b785751ef948ce716859b06f63aa26cac607184a365410552319b624402917cb791ad248b67668aad15622acc61a522ba20238846d852299b42368a913cbd1234548966ef90bf177a2eec73792239f120c6c65752219e06487e5718c249dff48745e890f31dfd48765718f06a4372f045dd8cf51f5939162b8900ea2eb31b48ba4fef9fde2f4472252199f92436c42752178516447a90acb91171e40f2909cbcb1b45484662f8fb0a41f30cc30a520d9dc21852905c0671df2423261bc6ad0b3640b2899cf7f241233c43978de3226647e260bcdcf182e30dc87f8aaf1a7e35ea904cf7f240233c473a8de31b91481e00385751c6247e46e7912519b648028accfdb1c6a0c7c2e889251b2647e46e38e890e9e378c6e486071c4245646e74f9599be447a8acccdf24053ed63b58b1b2042209c7a551339b9246146e7517f9bb62fa469d51b99cb247ec78486151bb638541658497162a26bc5f48d3b237a2fac23d89af18c646e42608e4ea40314f4895520392f6447a8fdcbcb1b41314658c907587c244da892ce2f1c4130366048c131fa5305660a8c0d1fa5) (ReplayFast.packedGroup 6 0x12f46768d171fc14d9e176826b24ad4d0e9a18e509b83322c6c24d1790da3c7a9b0d3571a362dec7168dad189e10446e2935921ea082c3038e211b62440474c92271bb63854513823f1ca230e458c92ab18361d3c1928ded2092318c8eb5357a69638b46d68c4f082237149ac90f50416181c7108db124aa1a3c5bd91011d32489c6ed8e151d3630e45e08bbb26ae489c9a58e2d1b5a313c2088dc526b243d41058ddb1c2a3a6c63193611a2e489c9a58e2d1b5a313c2088dc526b243d410586071c4236c492a868f1bb638545138e511de22c649558c1b1b822b4c7e38a9d03b6353c81d8dbb0a0a3e847cd84e9223634dc5f48f211e5a32340f78dcea6c339d498d933b0a0a2b4c9b08f9aa6af37b49ab904918b64d9c7168ddb1c2a289c7288ef11b4a2c649558c8f18363c8489a917b1a6e341c99a8d84a6cf39d498d933b09ae2b4c6db93619a3a405a9acce2d1bb63854967934b15c22b7c91380db1b5a313c20893591a364d847168ddb1c2a4b3c9138a271b5a313c2088e5118722dec58c9347255630cc60d8d370e9e0c947908ded191e3fb49af9048a6c34d8498d933b063e4d4c5da8fdf1e5a202415a82e91a4644a4801800b1d2a3f1437493651bda314c6fc81f91ec63d9c2b89366a6b3489c9a58e2d1bb638549678ad11b5a313c2088c3916f64d649138ad11c5a376c70a8a271ca22c649a392ab186634ec60d8d3717d233b47908c77202e34748f85359a6b24c6c99d8505063e2ed47d08f9b1fbe4d2468e82b524ca400c82488e926b94d9e4a38232a6cb00fc9b1ccf522c14d8668d92271c5a36b462784111bb6385411f8e9b18722dec8928e751b62082c8808fed1bda1d3c1108c1b2092325c62d8f76a6bf082c8c79100a6bb44046f68db126b73fb474ece9d1c414d667168ddb1c2a4b3c9a592271b5a313c2088e9b18722dec5e08bbb224a38bc73a8db10416440492a8fed0d1e37b49ab904924ca34746f0cf9b1bc236da9abce2d1bb638540a68dad1de22f045dd8cb326ab4a6c26b85051f523e8467a84e920054a6e6d28d4f1b723f14760886d25e34bc46c251f19f36376449c534b96f638b46d68c4f082237149a590f50416181c7108db1220248c49178b1b1592376c70a876b1d32489c74d91f1262e39d498d93531c5220cc7db51f19c5a36b462784111b8a4d2c87a820b0c0e38846d89255246248bc58d8ac91bb638543b5934d1d32489c74d91f116f638b46d68c4f082237149a590f50416181c7108db1220248c49178b1b1592376c70a876b269a3a649138a27029a3944955929d183637046f68d771222377c793928b253643da8f8ce75263606140c4850522524a6c7d0800b21ee4d249125317a44e38b46ed8e15144e394495593172539370670a8c63202e34741568f9b1a7637fe49c8be919da37629a5d34b244e38b46ff8dc11bfe346c7168ddb1c2a4b3c9138dad189e104411f9281150248c4303820b1fda37b43a782211836412c62d8c971eed37069178b1b1b8247c498d93529b83376c70a92cf1b5a313c2088dc50ed63a6c7178e752462082c91793451fda0a1c6e08deca3e3376c70a92cf0ed636b46278411245e4d1408482871c52314c2038df8a6a70c7c0c48e2d1b5a195c6b58eb5123a400a6ffd34b1bfe2c6c917923126a638ba6ffd34b1c5a376c70a92cf15a2489c3b58dad189e10449408c391bfe4c6c9a98505245e4d147d0810926923e6c68e9265249613a4093900311d2314a6ffd2271c5a376c70a876b1b5a313c2088e9b177a2efc8928e2f1cea36c4918820b24aa48bc9a28fed021238a432b81270c5637fc7e75349a44e38b46ed8e151b5a2de45ba8cd91e5e388c3978a971a3a40fc6269017173e319c7cf4dff9bfe3e829a5ce2d1bb638549678ad1244e289c6d68c4f0822394458c934b268e4d249558c331a7648bc60d8d37021233b40808f21227a31dc5f490171a3a45bc3b185d11f3647c43a78c52a6a748c4303820b1fda38b46d68c4f0822376c70a92cf1bda4a0456e8fe921f606148948a97189a4c6c26b922715022f045dd8db71a3a23a493290032096336456880710a0a013426b92271c5a376c70a8bd117e630cc15a84e90c9e40247d190172236319c6bb9350a59f2b4496753519d823e7c9a7c34722ad4d369178b1b26894d2e7168dad189e10446e28ddb1c2a1dac58c93452462181c10590f526932dec7f491011c5a376c70a8a271ca22c649558c1b244e3b8c9408a8115a24d1c6198d371e42320463b8c8d191e405c6da904b1a3a0c9491acd3b17d248d29a3cad116322cac513864f169a405c63d8c772042044489a5345a4ee48ba9a1c961139e495a9a0cd6d1f414cfe5c28e2d1b5a4cfc3478f291f8e1cdc0ed933d21014cfe7168dad16f22dd45df8bbb1fe62e6485e8d8d1ac23a0c801533d9b763a0a99dd33b0d1e061499c8fc6a67738b46d68b7916ea3fcc7fa8e951aa63f1c25b9128a673351489453379e3e3cb299ac2b509d2042c8d953339c0e2ed47ef533199f61a3c792532f963221b46da8c8d265b47840549134a65726bc7b1532985d23f1a993cd451dd94c966088fa0a647210473ec34d1cf94c864179228a63f3d3c05081891a9e3f1a987d30f1ca14c762569002a63738b46d68b7916ea38c45cc9319830a44a298bc32518354c561eb8f2d1b87)) (q (ReplayFast.packedGroup 6 0x2a5c1d08c4d1dce2dec7168dad189e10446e290f50416181c7108db122023a6475e93051bb638544db8e5126e23bac74c8dc5177a2eec68d8efb252643da775ce011ee634dc68f82b51dd64d5c8414ee798364dd477380c126c62fa469d53759d323714046867d11ea412487b8ded19b20d347294efb987227342cb8d1720913a9e53789851d4d4dae5bd8e2d0c0e38846d89101260a376c70a8a271ca23bc46d28e9b187239d458c9233262e4b7c6e083e1190231dc64692551b0a373c82492750d1e0a2c436901715a63a3a951cbeb189235743e382e92545435e97f93051c5a36b462784111b8a376c70a89b70ed639449408a8124824c6c24184d70f2e435c303820b1fda43d475e8beb15ba4d347f490fb26d64a0456e8fe921f60614894872f1fda4c147168dad189e10446e28ddb1c2a26dc7288bbd17764dc477d8d1b26ea4a0454089cd0b2e4d729bad2931b794dae60d93631dce346c43c808d0e163d6482590f91a3e0d1c62553639a3a0c840608ded26c634ea9b8cd1d01824dbc69d4efb99b62fac7008e611a6d4d5e48493571c514d7668b904aa1af38b46ed8e150ed648c49a64ee79c023d6c69b8a6f186549069828e2d1bb63854513876b1ca24d349188e2f163248cc98b92751b82040463c8c771a6e405c9208c32a6e734747ac52ffa60a38b46ed8e151ca24bfc6c89245259e31f46338c7718b64dcc22885af1dce38b46d68c4f08222ef45dd90d726ba336c7148c531df637e46f783d726e13b9e60d9109186634ec69b8be9130a3b9c5f48e2d1bb638541d78dad189e10445e08bbb2636062426b831f1e9e3cb46298d2319ea3ebc68d8fa89dcf38b46d68c4f082237146ed8e15029a3a6c7788e75224a3b9c1058d231b7a167c9b55373a60a38b46ed8e15248a316c63b8c7d140a364497f83af136e39449b993051c5a376c70a924518b631dc63392cf140a364497f8d211b5a2de45ba90d719b63bb477d800b0e5e0e847028e95207640fc6f8868f26ea4c146908e2d1bb638544db8e5117822eec6788fad1f52447468d8bf326c14dd679d936f21023f1c5da8e60a6e7306c8848c331a7634dc5f489851c023d6433e87fd16d63e1c691937326363b9a9b9c31f1e5934e667a8d390cee42f48af53718bb23e22773ce2d1b5a313c2088dc51d3630e45bd8e75224a082c6d88fed1b7a44047149049069a3b9a9b7cbe926db33b48b750d79c5a376c70a814d1b5a313c2088e9b18723bc45bd8e75224a082c6d88fed220237b48248cf11aee338409a84d7022636e486b8f8b1efa21b4691936b9b9e4da658b914ca6bb336c776800b1e4e3d3a9a4d07d074147c66bb8f3aa66b33147764d179aee37b29abc8e321f14d867008d369b234c147168ddb1ca2385458c9233262e37040808c791a6e30cc3569262a5ff38b49828dad189e10446ed8e1525022a049228a05259e319c63b8c5b1b824bfc918904b0c0e38bc66c820b1fda37b46c89310a5ff4c147168ddb1c2a1dac97f934c9b2336447765311a60a38b46d68c4f082237146ed8e15136e39445e08bbb1aee306c8848c331a7634dc67a8fa91a3624ac70084511b794bfe4bb922e9b834c147168ddb1c2a289c58c9233227d4d664198f50a62f4c147168ddb1c2a289c919913ca67f43ec7f451098d5a2d345379108a60b38b46ed922726864c129b3d3671ca1442664e902ca6972fe408952779b624b82974c68f09d23f1c7d08c3d9a9e141258ecad1163a289c61e913f227a31dc080901725d234da594d22f1652062c93b52f7977e2eec97b8e12a60b4c149a592271c5a36b474d8b7b177e2eec884933f262e44249828d1b2696489c5f58e2d1bb638541d78a271ca236b46278ef11b4a2de45ba8ebd26b20a9c3e38d5b210e2e6498d8dbb0ec63a0c7ef8f2d1a6e2fe440488f31a4612b47e98dd9097a2e7c6418cc5197a33b487c8f1b183637843558e2f1b823daa98bcfed0416181c9188e21245e36c458d9101262e39d498d82a7063e384c742931ca2134c149a59227267e442294ccb851d624a647e951099c5a376c70a92cf2696489c3b58dad189e104461c8b7b2212346c9138e2d1b5a313c2088dc51bb6385411f876b25022a045bd874f0442101c60d930d220236c47108607041636f497e904b18b6325c7bb51099bda3fb41058607246238849a692fd1b62078c884910124ca412297ed22f050e4d32986cc392092316c9864de196324aaa982d34b244e2fac7168ddb1c2a3a6c61c8b7b260a37847f6820b0c0e38846d8910124aa4cfc97e8fed0416181c918922f16f638b47108db12202376c70a8a27029a1dac728929d164a4d14955828718364bfc6fc52fd9cea4c6c97e850520923e6c68e9264a60b4d2c9138e2d1bb639445df8bbb260a38b46d687c71ab636ec3b18e8326214c167099359095a3fb469d820b169e181c69b8e211d0636c46c692550bde4c129accbeb1b5a313c2088ddb1c2a2efc5dd8e1312462b4c94f52ff87ae4bfc9454de19bb638549678ad11b5a313c2088bc117764a7c6f08deca697489c7168ddb26864d2c7168dad189e10446e2935921ea082c74d93611cea181c7108db124aa0614894800b1d2a4c6c18f817d0a0a1ca49ab8e99244e376c70a8bd1179a4cec5da8ad31fbe3cb415a8e070dd2400c9b28ded18c6405c68e8fd322c2) (q (ReplayFast.packedGroup 6 0x193c01390591ce6318c19292210b1a39e299ecc7b2131375e56892ff1de236945e08bbb190231dc6488c85191a41647398d851b9e34743e7832503de48846db8dd7242d4a5657192949acb2e145df8bbb0d1e35947e3873703b64cf48ff532fa65e2e4c97f92ab1a6a48d2955d2ff24a62c649978b931b2a1dac9178acb1ead34d65719294a537273c4b0923ca2832ef45dd9140a4b7310c92d5235a5fe494c58c8b93144e053461c8b7b1b622b8c8808ad1259e488491a8b9325fe36c45718c251d7a3fb41058607259e48845bd91011632289c0a68c391de24d1c347929b1bb634d469d934325562fa44748cf5183637643a7937aa5374a6c5688ae115be2b8c58c8a271de2369464792df24c23c848bd8dcf1c7e36141388cd105163b749c192ff0daa4dfc96c5383a7023f1294dd049196608849aa929b139e258480152359dfe376c72892ab183648d4327926f202e412463381351aee49d46709382a46b376c5138e512556306c5bd8db1220230e47788c331a6e4b547908dcf190231dc64790172092347409a9234a7074df47c553819a8e448a9bfc43d262d4d565c98ef117822eec659822126a94df66dc84d6a6f724e47cd4d95a4622b8c6ca537996f644047f4934ca65f48747f7932f1c194dde9178b2526894d8666e8f92a65f37c497f9253163249546d88ae31dc630e49408a27029a1dac56e90fb1fd24d349a38b6f02024b54790913d1b6a32146478d2d24964cbc902933b1d1a0a2c62252a597863094952536391e616547ef8ed31f894cee6c98d5f063e00447038fde983f15240f68899183d49f674c8ae324f939f673e9316a1af2d3461b535f880e39e2938c80b135e3cd28a0c8411f1d4a263ec8fdea62f2b8c6f24f93946e3e4a5b8ce5106f6166c5b852d5963e32347905275a43a3bc45e88bcd069a21b46f28dcf163e323489d92419b421a7460e52ff9c5a376c97f923324812ede6608bb6a62338b46ed92339ca205c40479256a6d709fc74f4d919ca219fc30c9256a48338b46d68c4f082237149208d9126d6082c87a93059c5a36b45bc8b7518922fac1538d5d0d1e2e626c8cd91260a48cc2288871248238b46d68c4f082237146ed8e151d3630e45bd8e75224a082c6d88fed1b7a440492292cf24ca319c6f6904912564c441a689111bbe39ba919cd9125fe34b49828e2d1bb638544db8dad189e104474d8c3916f639d4892820b1b623fb488092551d7a491450292cf18ce316c7ad8f591bda412468d8d1f06124c4487c83ed068e374c6255241a48248cc93a820b25fe38b46ed8e15144e394496a8db1224a2c646f09317183604044068d36a5ab38b46d68c4f0822371487a8fed260a376c70a876b16f644047f4922f163627945648e2925aa3eda919d27504164c147168ddb1c2a4a045408b7b246625dc438922f1fd24a249185233a5fe34b49828e2d1bb6385472892331b6245048925233a4ea082c7f68ebd25fe34b49828e2d1bb638544db876b1b5a313c2088c391de22dec88092551fd248cc9228a05259e49949a2922f224a319c7ad8f591bda41245908d1f06124c446e790f9068e49c2944d10124ca38bc944904aa6bb1ff469b4b2996f644047f48b28a43719dc90d53758ffa3de28a0c9b7140a45047ac5233a60a48cc7168ddb1c2a3fa49178a0524bd4bfe97f9375254638b46d68c4f0822371497f90f504164c149ba8ddb26ba306c9b5935f1d32394475390d71c2a26dc98d933b03122ed49b18f4f1ede158c714535da5fe4dd495192ff26ea435c9828e2d1b5a313c2088dc521ea082c9b58cdb1dda002c74a8d8d1e4e3a646e28f4f1c52133487b83d726514d5e45c8fce9b83316c80b53299e5a3f6c5da9328a6eb4bfc9ba8e2d260a435c6ed8dc118364c6c1538bbf177606249ab8e131a3a0c7c7288ea71c2a26dc6d68c4f08222fac9498e851fbe2b4c80186570cee4d747148ded0ac623d47b7535d9fda082c3039231245e279480b8c6318a54d5e6d68c4f082237145de8bbf21ea3a6410586071c4248c46d8922f24aa279471493018cae4c02949cbbf17762fac4918eeb854e1f1c7188dbb225220247ef4dc1a5fe4dd486b93051c5a36b4627841119b63bb40058d8d1dce36b462784111b8a2dec87a8e990416181c7108db122023fa4917888f13ca43dc71483d726e13b9e5f58fdf1e5a195c1eb92c30416181c918922f111e279477352c39b8a4b0c7f653718cae3f6a9bad0d725fe4c147168dad189e10446e28ddb1c2a289c7288e9b16f62ef45df93751c5a36b462784111b8a4bfc93a820b21ea3b8c6ed8e5117d64dc46d8912516324c5c6e083e1020232046468c451a6e36d414582b503de447c6b88fdea6e338b46d68c4f0822371497f90f51fda435c9828ddb1c2a1dac5bd91011fd248bc5648b1b13ca38a496a8fb6a6eb306c6f08e75224a082c6d88fed21ea44047f4922f13ca38a45f586571fbe08646aa8fcf0c56495293ad3051c5a376c70a8a271ca23a6c73a923324ea38b46ed8e151d36181c73a923124be48ba98acbbd17762fac98a535f9b8a30e45bd90f526be4dd2773ce291bf14dd6046937520920d9c6a98f2ea1af4bfc9828e2d1b5a313c2088dc51bb638544db8e5118722dec86b92a321ea3a6410586071c4236c4880936b26364954241818909ae1a3c0c291290e5e) (ReplayFast.packedGroup 6 0x65473c53478a9234b458c8f2122f644d470b8d851a0e2fcc2748e83056a34cc10c9083004e042c7394e79864a39ca96ccac925fe494c58c92d8963b4bfc68e858d20b24d566319220968f324464692af1ce6373c6c981ef063e3cb26ecd2ff246a49f45f58ac915c62e4c6128ebd1fda082c30392a924a62c647788da5177e2eec51392a51c260a9c35487c71ab6421c6dd87631d063f7c7e991ff101223cc32b8b9f1bb2487c6628cbd05fe3c6c98b8d85168e45ea8a5cd2d25fe48d4951927ca50f4bfc95a8b931b2a2b8c9298b1919324ddc917876b0de21d7452b8ac90a9242549438ae325fe2e4c6128ebd1fda082c30392a9243a3fbc706923524fa494c7788bbf177631dc95790590e7e34746ad8e12a50f3c8489a8e3f02222d745af8ec918f6416295acadd15c648747f78e0d25fe494c58c8c992502495487d8db11fd24b1493d8eff144e4ad49178ac9250e4bfc91a927d243a3fbc70692551b6249ec9408add21f63fa495a8bbf17762b8c9178ac9254a384c6ad87630f8e36ec35490771a5a4bdc7e984bd17d63a0c8f7914aa50f44fc89e925f18ea0404088902116c62dba95ad21d1fde38346d8927b144e4bfc771923524fa494c58c8c39170a4ad497f923524fa34b495152b5a5be44fc8248c81190a32346da886d256a39fa872cc8d227d35364368e8ea51734b4951530b9b1a4c2a7accbc3178a3f4a93ec6b90822371487a8da724f94b4e432907ca46b4bfc929921d1fde383491a92d30a923b5c93d92371b6249545028b931eb2114498b8ad116f636c4880921d1fde383497f8c3917822eec58c932f066a140c85290e920b231f46338c6318b6375c91090491a6633d4495928b1a9a3ea27acca0516f648747f78e0d24f636c488092371dae15249978b93140a2b4497f8c3917822eec2819095214a41643458c7d18ce318c62d8f591eb648848248d1f0612346c78283471bae312c699868319ea352c7d44f379e6e0272957cda5190232446428c8d1ce636149578dcea5574ddc9178b251c1d4cbe5688b19227e44f463c8c7702023cdc80c8e3f1baf2d348184e0f8eba295c84a8e0f20b14b4e5139235243a3fbc70692ff24a63bc46d28c3916f62c645719245259e30a46338c7718b644fc790917b25c6166c8c48db1220249548248b9319c230949108ebd1aee04d47f684d7041636e43038f9f10ca3612769cdd11da63cb298fd31f0cae3d3c5da92d2a6f72b2c7ab4aeb95d64aa291ad21d1fde383491a8e151bb63bfc93d8db124aa4bfc929937b25fe494c91a8e151bb63bfc61c8b7b243a3fbc706927b1b6249546eb8b19267a2e4c56891011fd24cbc91792fd02124c5c90f9387024e078c5488b4725562b8456f8c5b203e3edc8729286a55741244208fa10bde377c945893b028e3b1442792aa9653425480d4b4796f636c48808c391de232046468c8f1b9e3e4c8245235a5fe48d49298b27168e289c90e8fef1c1a2ca46d88ae326aa44fc89e937f02022dba594d2ff265e48d43d59317120e494c593876b16f6440492a8b2917264a5490f89e1163a4b3c97f8b932442053461c8bbd177e049c2038fcd1cf20a1468e8def24ca4a2c8244b1d9dfe376c58e8e509c1f31dc89f5235a43a3fbc70692ff246a36c49628eff15c64aa47078df125fe36c457192a91dc6494c58c8a27250230e49a38b6f02024b54790913d1b6a32046478d2d2676492a707d21d1fde383497f8add24a62c643b5928121f63fa497e931725fe2b8c7718db1144e494c9408c39268e2dbc96a8f211b6a32046478f93249548d697f92531632289c0a6876b265e2dec571910124aa3fa49678b93252a48846129235245e4bf40849317243e383c77f8ddb253a394462b8de12516306c9c2832aa67721b4902933b26c6448a9c3c12717262ef45df862b1f9a1ea44ba8d55207636ec20c8d6b208e273c7d08fd3080e446a9c2cd4b1aed383e5c992ff259e48840a68c39080e049c73c8d1d24be499469690491f42383c945532f9a4e4cba9bfc64f15a231e463b93839b06406a6b0cc8f226940162c69004a52b2e4c94a500597262f045df8bbb1b6e39e44888e0509d242f46b09004a6ab07b444c8b6ea65f48747f78e0d25fe494c9978e1524f6376c6d88eff24aa48747f78e0d16f649ec6d891011fd2375c9bd93769f73355c796537b96324cf45c98ad116f649ec6d891010a924bfc61c937b0d1e4cf490e8fef1dae4bfc5c98c251d7a3fb4105860715a249ec7788fb9066a140c87493551a6a48827dcc68f163215246d28fb9190232446468e731b9e0c9443693309f7344fc89a8f2122f6341c70b8d8517e613a415a88651a663fdc7dc80271b1a14148048e731fb6052c7d0537ba092316c9bd850320b2347432787cf1a66488467a8be922de1d8c7cd8d1b25b14dee6478c5b16324cf490e8fef1dae4bfc5c98c251d7a3fb4105860715a215247788da525be44d4790917b1a0e385c6c28bf309d20ad4699864f004e416473987b5021646cc68d8e7a9a6b1f3c6319058a67b273c4b08e4c9baf2e4c90e8fef1c1a49ec76b854918722dec6d8910115a21d7458c8a57160e412484a86f125fe309475e8fed0416181c90e8fef1c1a32646eb91351e42044471f864f169a4cf482c52ab97262b4490e8fef1dae152470692ff227e3c8470b8e3f09d2))))) (q (q (q (ReplayFast.packedGroup 6 0x30e469f8b7b24fa2b2c5d78eff1bb64b146d88de71c3a4bba96bd21d1fde383491a92ff177e2eec96b8b931b2a48bc9398dd9030a452c3b58a571c2a376c77f8ac9163a384c9bb82a6a2974b5c97f8b931b2a48bc9bc8db115d62bb458d914a9bb349cc96b921d1fde383491a8dd924e64bfc96b8b931b2a48bc91a8ef10ed64d1491a8a4725494d1677f8ddb258a4d149678b21244206149198beb1b9e44a466b872f1cc24c048234dd99c2a376c77f8b471bb149ce97f92d7172636549179273243a3fbc706923524fa0614565937b1c2a49ec6ed8db126f21d7452b80631a6a436c9108eff16f649ec6d891010a9248d45e08bbb261a4d3468e88e920b234cc63e8b4d1b054d366db84d726ef38c48948b47887e14cc726537ba5fe2e4c6ca922f24fa2c6c3b5937aa5af48747f78e0d25ae1dac99f52d7a4f636c492a5273a46a4bfc5df8bbb1a5a49cc5c98d95245e4b5c5a38d73030a44a4005872f217a36347098d1d25ee3bfc6ed8e151592405c63192210cee3a1482352d7a5fe49cc5c98d95245e34b490e8fef1c1a48d45df8bbb25ae38546ed8eff15924ddc6ec934d030a295c8948b1d001642f47095377a4e62e4c97f921d1fde4b5c76b8c251d7a3fb410586071b2a48bc61c8b7b1c1a49ec6d88ac91656440470a8ddb1dfe152469692351de236945e08bbb24fa4ddc58d81850de2295c031912920c6436c3978a971a96313469a9221261a36dc68e88e920b234cc63d8c6718de31dc62d8b4d1f5241247648cc51f3e3b04100811119fa4d1a97bcb93246a12b47429046a6af2ef45df862b26ad35ce5a38b93246a4bfc61c8b7b03c60a1c0849317243e35cc0938b9325b24bda6b9ceff1bb64b1470a8db117d644049679265244241247978d7300161cbc6c69289208d459625691649e932b8c95452d997d6002c3978e311b1a14147ef8fd30fb212b482352f7a46a06148944b47972648d497f8bbd177e49f40c281092252487c005862b1e4e195c7e74dd9a5fe2e4c6ca922f16f649ec6d88ac9220215245e08bbb1bb2295c0318b1d1a6a436c910930d1b6e352c3b18f9a9bb349ec6d89378a68f3e0c6c2530d9a361d3c110930d1ce54b5e97f927317263654917876b16364de46d88aeb15da452e7ab8ac70466170c7a653018cee33d48b752a5a5fe4a545f5923525fe2e4c6ca922f15961dac7788bc117762b8c9a292a5259e061459092212252373c39783a11c62335c6a58e6115d236da963cb9d1c913b9e72f8f2c95db2bb49544ae9a6ca47fa97ec76b245e2c6c9a25377a5fe49cc5c98d95245e49f458d8acb1ead49ce90e8fef1c1a49cc9bb92fd1a5a3baa939d27b1b624952775d2ff249248bc91a9281187234fc5bd8eeb0ed64bfc924922f24aa36c49628eff24e62ba497f9249245e04247738bc3178a369c7e98fed0bde3c9c9634ee79b624bfc5748c251d7a3fb410586071c4149ce9498b1b023e2b4c7db4eeba1f6379c6d892c51dfe2b8c56492a51dd6078c1439265262e412466c92ab9082388a775cbeb246a2efc5dd8eeb1c254a4e9499234a6ef48747f793771c194d7e66b92eca6ef49546d8927b0ed64cfa97ed2ff249248bc61c8d3f16f649f45658baf1dfe376c9628e151b621dac9778de6975f48747f78e0d175e1dac97f927d0d7210449408c391a7e2dec56e92cf21f6379c7f492fd262e4ddc5e18bc51b4e4d7c7f653779b622b8c97f8c251d7a3fb410586071c412ebe93d8db124a938763b58e14a517251c7ae5249a50249247f452e39bbe002a9afd35f1bd94ad663a8c7320414cfe9408add267e4d3291ad2ff246a49f495a92e31b6249543478beb1ab94ad657192ff25c636c492a8b93184a2dec8808fe9256a348491a927d24a62ef45df922f2516279490f862b17d6195c70e8fcf0f5225d46dd8fdf17fe411c03289f9175d4a2e5bd92e31b6244047f4922f15924a2c95a8ae325fe494c58c937725561bc43ae80c1212a49cc71f528ba5c636c492a8b9316f644047f492b5243a3fbc70692ff246a49f492986b908222ef45df8d2d06f6166c25f9237251646243b5922f26ee3b9c4f28219243e355498052e3a56a2b8c90e8fef1c1a4bfc9298b1924f64b8c513913f227a31e463b810124862dba95acae325fe494c91a8b191de2369461c8b7b256a2e4c9548d95184a36c475e91011fda082c303914b25ae4bfc95a8b931b2a48d493e9347256a4bfc57192a91726309475e8fed0416181c8a58dd90a922b245bd8db1220248747f78e0d246a49f49298b1918723bc45df8bbb267a2fac5a3913f0282140c58e8e1325ee1f1c6ad8d1b1b761d8c96c8e831fbe3f4c8248e171a4a347c2e4832502023d2478286ab1ce54d1e6b2922ea5af3bfc6ed8e151ca21dac5138de125be44fc89e8c1b209232046428c8d1a0e04046c28dcf1a6e2194085828b1f660a747018e8d245e4b5c9bb4dd995924bfc9298b190ed6289c89e89831f6d499e70a92671a754a1e63a810102223b245b18e3ea2974bfc95a8b931b2a452c91792871bb2452c94392ff256a2e4c6ca922f15c6309491a92d71c2937666ed8eff159234b457192ff1726309475e8fed0416181c5bd92a91b62440490e8fef1c1a48d493e92531de2369461c8bbf17762fac6ec8549168e4d1c2818b1d1c264bdc3e38d1b1b763a0c96c8e172092) (ReplayFast.packedGroup 6 0x3ca670a8ddb1dfe4ae46e79235148e31bc96b8c39162e06143479129001638c474a8d8d0a0a3f1c7e28bb5069a3cb48248d230dd2316c7958f9b028e347482c5377869a4da2949d29325ad2ba66378b93246a4b5c90e8fef1c1a4bfc5688ae91c2a376c77f8a4726ee2fac7948e4d110e13a4894929925b2002c718858d163a47046c6850524420d947968fa1135e348c68d81f91ec54dde5748e151bb63bfc91a921d1fde291c2a48c3918de2dec6d88ad11a1e44045c992d71c1a4bfc0c2868f2252002c74a8d8d217e3f1c7e28bb51e5a3f7c15a8e4d16ae4ddc8248cab18b607bc7398c97087a3ddc4c387b5212634d482c92211a3a4a329bbd235148e4b5c63781852252002c6c6868f1d2a3f1c5da8fdf11e60ad47968e310a0a2a5c6e390b51e2e31348658bd1179a336499d8ef51e3e3e8467685c9173e3bcc7cf8e2b19763c6a574cc3916f636c48808ae918de48d496b8ef122963762574ce7d209134e66ed8d3b17d648cc69c4e7d98de499468e926f17264bfc9679221029a4b5c347928d98de2e4c97f8ae3184a3af47f6820b0c0e48d496b8bc117764a346ed8d3b19ea39f2946ceff148e4a34005872f074238c474a8d4b0a0a3f1c6db8fd3176a13a4574514b8d1e389c0058e951f8a21b458b8dce9bb331bc5c992ff259e48840a68d0f246a4b5c90e8fef1c1a3bc45e88bcd0d1e389c005872f1d2a36348658d4b1f8e3f146bb8bb510da373c78f933f25ca3cb29b4ccd91c4e39747294edf99fa41f29aac86d224139f670a814d18de2e4c97f8ae3184a3af47f6820b0c0e48d49198be9251a38c48b04e4f969646f272dca05246a31bc96b8b851c4e1cbc81d8d4b15a634845c9921d1fde383497f92e51ce635dc9108f3b135e165c631936f203e34cc72d8e4ea4e748745e88bcd176f1a748d44c6fa5ae31bc949d2ff24fa2e1491a8bb918924a4c5f587c7217a05c46ae8d5106ee2eda6a8c00b25fe49f45c29235177e2eec7388e9f096e40047e38bc31aa131be90e8fef1c1a4bfc9408c3918de49546d892c524f649cc77f88711cfa4bfc63792551b624b149398eff0b5e47042289317243a3fbc706927b0d72104491a92d716f22dd466c834d26aa3c9c7a753559106394c7f98da7259e4d5273ed265249549ce90e8fef1c1a49546d8927324f5359e797834d1acd31be90e8fef1c1a31bc93d8db124a93b4690e8bd1179a3ccc8798daaa5fb3c6c8ab4c6fa5ae2de45ba8bbb18de2e145f592fd00161cbc85e8ed1207d4bf696b8c6f170a4bf44db9235243a3fbc70692ff250230e4502926524963cbc69692e51eb6346c33e8e7c98df4bfc5718ee324aa30e494092fd136e053496b921d1fde383491a8adf15c22814922926518de31dc630924b0466336476f800b0e5e377c9b4923519b24bfc77192551bb23d6c696933b1b6a2c5c0d39138a6d34c5c95c834d1b6a38dc69193689dbf36c477186c7029a365474f92e51a0e09fc8848c4516de28045418ede9d431a747504dd99a961ae42088bc11776346c2cb8dd91786369c6db93549bb32de45ba903ea6ab37b47f6536b999e4daa946d23525e63bc297ed2ff24aa36c496292731dfd4de66499138a4e74954771814d246a2de45ba8a471b2a1cbc71885051eb240fa6cacdb122523bb413f8cd7188a3bdc6da526b98723bc495c834d1b9e491c824533f992a1edc89d52d7a5fe492491a92d7267e48bc4bb89e524fa47049358b93030a18ac6ca526ba5ae4cfc97f9249245e3484571925524d636c410586071c41365691a8bbd177e195c7e781890f5225d47188dbb22523a1496d524996f63fa4924910115c64aa46d8533fa5ae4bfc99f8b931b2a48bc93993790ed6295c03190db243a3fbc7068ac917264bfc76b8c251d7a49f491a92fd001642f46c6928d1d0a3474726935520b14bf661c8b7b24f636c48809235030a389c7759129209232049728c5b24354de697f933f172636549178b1b26f23d5c97f8db115d62bb456382330b863d329aac67726a9486e0468f76a5df389c77590491902316c4e68f76a4e74bfc99f8b931b2a48bc96b921d1fde383491a8c3916f62b2c939876b0de2295c84f85491dae49ec04e8db12202281469a9059244231f46338c5b20924bbc90d84d71c62389a939d21d1fde383493992ff267e2e4c6ca92fca4e749ec6d89378a43735dc90d8e731a6629bc6eb4eeb9dda39c477552ef9a4248747f78e0d246a2f045dd8e270e5e352c81d8d771ce64bbc68d8db71f52300c88e52ef9c023d6c5378e3e9dd705c472652f798c215c46b9cc5920394cfe90e8fef267e3832971d2e31f112ebe66b859f1dce3bb28e0c6b908224702950c59f1e594cfe92a8db124f61dac99f4e1d8cfa26147bc52f3a5e6369296bd23525fe30e45bd92d71c3a2e4c6ca922f25424bfc70e8b931b2a48bc96b9235175e48d45238d72975f06145d792ff24fa2efc5dd800b0e5e42f46c692f71c252ebe5239128a5433bfc6ed92c51c2a36c411f910115924a846ed9235246635ca950c18525424bfc93e8ddb1c2a2e4c91a8bbf1776002c1d090bd1b1a384c68e901718c6488433b8e8523fd4a867138e9f2092320462d92a11eed387670e8eff1bb638545d792d7246a48cc7754e1da43a3fbc7068e1d24f636c492a4e1d975e4b5c91a8a471dd52ebe97f9249245e)) (q (ReplayFast.packedGroup 6 0x347c09385c91c863c1441982ff04a23d1a9b1d2b71c123a6c6ba8da51fd64e147048d751b4a2b846be8ab526c638246ba8da5243a2e143478fc718de2a7475191f90d1e2e147e38d4f0a0a004462687371caa36bc54e8d751e22369c5718bab17524d345ce8c8d162e31ec5e98bcf0d1e2e147e381db1b7600448598c8d162e340c6d391371a5a4c7477a930c973b37941a688411d9e4c745cf8b9d1f32185c2569346a6c74d8c90e8b851c12369c9c4868f170a2ea46a691bf15c63c1c8ca8c25191a4e2c3478b85175235348df8c8d162e2b8c783924104c231ec944538b9bca0d347e3873700223954626934d2716289c0a083350a06213c2a48e1521c6376c8cc8e0d246e4e348318ae319fa21941a38d971e0a265c7c18c2718e2266471f8b3501822d2482d538d9d9e346c62b86b11ce632847d7831116694e2e3478b851f8e1cdc72a934d0022371c626834d175235348df8c8d162e2b8c7839289226e098469691991bb64e2c3588e78a7173854363814d162e2b8c7678cfd10ca0d1c6cb8f05132e309c75d8d290f92348c7448c1aa71331bc7515363a1fe34fc8e28aaea70b30ec824918321fd4a7670a82cb1c66328460d4e799bb6394460d9197032a34da944c68f170a2ea46a691bf191a2c5c89a934d053a3a547e3524197a62f3c8cc8ddb1c2a0534920913aa68f30248234c7b82820cd4874930122754d365d68ba91a0e0f846cb886519a63c6a986cbeb1e594c763478b851f8e353c28292e9263a3e6a6a6ccdd1a994dee89a8b478e8644da980c69d20dd4a96820872ea38b47146bd52b79c12315274dcd7d156a2b7c7668aae9d5b4714756521d8d7210446e28e9921ea3af46d38ae318494a067048d749cfb01346658cb31e7645829beccb326f92c7658e8e7d25fe4a0461c921d25fe4a0461c8b7916ea38b46d68ddb24aa492c7fa8db11aa62b7487d8fe9245e1e1c21c8e9aa43b4924917925524963b8c6d892c515ea1e1c21c8eff24a633646d8921d1fde383493d814d163649f45df8bbb17d6291c7308f2f001642f46c68e131e5a3f7c2568d230cae470441992b7243a3fbc706927b0ed64dc295bd31710824d8498a92b6a6e30bfc7a54e9ba24a489c9878f2e9aa338b46ed8bbd17763ca47c44b1da5fe4a0456e90fb1fd24b5e33c922ea657202c99551bb801a46ea95bcdb5256e493a73ece7d25fe19e4940922f1fd22b7487d53458fce251c80a82911eb939f69408c39249639f49a29317249248bc97f92d7258a2c745bd8c391a7e35446f38b7916ea4d844208e9b24a633645238e231dda2f0c81f872e963b1e1c77f52d79b62495274dd21d1fde383493d92c51dc636d46468c9916362b2c90e8bd1179a48d48798b4b1b55354696292ff16f22dd440084b11dfe494c523884119b23cbc7118d5317863fd29a2ce7d249248bc1438b1b15964bfc90e8fef177a2efc92a8db11c1a4b1493d876b1e9633e441991c10cae3f3c0c48e31268a10e497f5345a4a63cbc52387871dfd39f69408c39249639f49a28e7d1c5a376c70a876b25fe0a1c6a88e9b1c5a36c4710860704163fb45658ddb1c2a1dac58d82871b5a313c208934325ae33647768e3126a62c7296bc28717a22f3496b8da11b453a6e3c39226a68b4bfc9a28b1b159638b46d68c4f0822376c70a876b26863a6c66c8eed1c624d4c9b88e210c0e082c7f68e29021220cc7a55371a6863364776800b1bbe2b2c70a876b187234fc7788b7b177a2eec6d88de71afe04247148df910824d847c48f291b9d3a6e7168dad189e10446ed92ff1d3610e48924e9ba6862b2c6e28e150ed64bfc61c8d3f1d363bc45bd8bbd177636c46f384b11cea082c7f68dbd10824d846e78f291afe3e2408480c91c5236ec9b853458f0e489a946cd1b1bda32847d74b1d9c524b664198f4a9cfb4a049178fe915ba43ea794ce15029a348c1eb913b192a306a574c59f146e37da6ecc69d24513b7e32b8e28a3630c948d852ef935e165c7b152c1905e396e5a59168a29708846db4d179a2e306a6a8cc391a7e2dec8808de71fd248bc5658b1b1afd41ce4d78b4d08f610ea96bcb1b159638b46ed8e150ed630e469f8b7b18d62d2c6bf8de71b62449464c8fb4a6fb2f045dd82211f164df46db52938642405a6a2c68f19ae1b546ac8d451f8948d6581814d2042080489c4c6f8d1e389c6a28fc6a5ff4bfc63792351e924a4a91acc6f172648d496b92ff17a249f40c2868f170a35747e38bb117e21cdc54e81db1d2a411c8398daf1aa635446988cd7199e30248978616a52730e46378b7b1b622b449498a0522022bbc96b923525fe3bc48a58e5b2092316c82c81470f6a1dc49608c3918de2dec5028ad12202396c8248c5b20b21ed426292d70d1e48d40c2921d1fde383422889cd25de3dcc75983a11a3e3b7a960d3172572373c58b8c9325823bdc89c8fc914d2069c56b4e5b8a9231bc96b868f246a48747f78e0d25fe2f445e68cd91c4e002c74a8d8d21963f1c7e28bb510da0d3473093171c9a396c0b88d2b266d452e9498c3918de2dec6d88a0522022e4c96b923525fe3bc49679265244241248a593771bb24c5a949d29325fe4a546375293a52648d496b92ff1de22dec6d8910115a22ba498b8f2918de2e4c97f8c3916f636c494992cf24422ba498b9101246a4b5c9bb8e7d2091) (q (ReplayFast.packedGroup 6 0x2e9c5d48bab18aa369c90e93b71d361a3c5c293ad1f8d4eee61193bb0d1e2e149d68fc6a777335c7049395030a2ea467f93bb27364ec40058e9ea77706146af8a971d3d4ee6644839f1f914ede9d090930eba2c5c96653b58ed608fc80793b39eae0f547bb53b19752380c85f9181995a46029cdccd727354ebe7049395030a31546d391bf274e3a6c3478b851f8e4eb65dc8737153a076c74a8daf2082354c30b8bf12252302480053ab9c1235d46d290ff1a7e2b846be91c5156a2aba9d4c1111d91417e62d8b1913962b346a683350a063164399905ea65b2c5c0a3850326592d865668c6915be2cac82a9059228e2d84873d17120b94e961e58f0498ff38546ed50978eba4e8c84a8d4ca09b31a446390e120aa413484b914716c22d7c63f8675274a1ccc87353a5a2923f0459e8f86a74f2c6c33c8acd18d2316c5958c93274e3bdc0a39093209a416482b875d130e3edc7a38f77104e231c9d28ec8a74f324c58d8679159a2aa462d8add27463edc3d991391276424c8338987167d4e965a09148a747316c56e86f100c6419c86d8b3ea7432c5c64991d8a73f306c6c891ab0216403678b900ca7374e6c8c051ed975a2ea48f6539da2464e6e18d911ea73335c488f51d599ae47529cbccd70daa39fa788cbad175209fc667936b152e42b478b915b98823c6c057915a9c9730f47cc509fa2762cec82f4b3f9eee3f244de8ad6a14f324c62e8c69214e404c84c909b167e40a290ccc8f243244d263dc14d22754d8e9b18e09272947966468b171dee3b0c8bd539595ba4e146ba91831b4a43f469f4f83970a30aa885cb8518563a5466c800b1d3d437669980271ce54c066468b1902820cd48749301227530d67668aad156230d2883cb4116c60c84380914921ba441a8e7c439144e1dac5648ae11636442c8e74f4795922c6c7db8f57104e223c6308c691656415482c8f471d9230c65b19146a70b2b7470493849c4b31947a34e5d9cba3b628cecfe91c1246728b6cc6d22d931c600c85f6a5432fac950519b9a7e466c87f53859af234ba9b1d2b71c124d8c6ba8da51fd64e147048c711c4a343c6388e27152e3c5c626800b218642fc6c6818519b22b2456f8b1b19f6369c7048ae3184a3c1c5708d7d156a48746188d0319523adc5d58ba9271a365c8cf8ef7028e424c3ae8f8315e61e1c8cc938f1e063d1c7658e7705fe390c5f58a4723dd30c66388e271c62141454b8f170016430c7018d53030a33647048d7515922b7c6d38ae3184a3c1c5708d7d156a48746118cb719522ea4618938d223e365c691939519b2389c0058e031752447c6918e310a0a36346a98a97030a2ee45648adf1b4e30946be8d2d23ca34b4713800b1c0638c42828d8d1592369c6128c6118f631845e98bcf15923c1c6be909f0f0e46646ed8e15201e1ccc6d08c1ca3cb3b2c8f28f07232a2eb465b8e4b1a5a2b243b58e7705fe4b447214e4b8a9238546ed91991c1a1e1c84f8c6718c633347818cf119ea39cc5378d32a72b4e547839195175a2ea45d58e271c62141400590c31b1a2a5c397818519b22ee45648b1b184a31847258cd917723c448078ccd074a3c0c67a904717d63982725c5491c2a376c7068e4b18c22b243c38f8314ae415c82c83a501823c0c6998cb319ea3332725d199148e31ea9cacecb272a291c8f25395a32a4e545d48bab05fe390c3158e4aa72b39dc3b586f10eba152470a90971bb64664706910d1ce619f46458faf193e41ba712cae31bca389c7188505152e3c5c00590c31c061cbc0c28cd91aea2c6c6d38c251e0e35f455a921d19522eac5d4938d1b2e4e44611919f1dee424c3ae8e1d233221047129047272713a421f8fa09c3b2b243c38fb71eae33e44c78e1ca72328dc8c0538f996608847c54f47874a415a725c6570c2d47968f28e4305fe251c73b86f100c641a483590df1c963d9c7a38d1b1f414796093862b1f424a260f88ffa98f731ec3788a5720d241ac82b8e4b074a3d1c78182211f4131ee58d8beb23de390c9b8c83326e13e0e7db8f5719f2263c70ec6170cae390a84fcf07232a2b2458d910b0a9238546ed91991c1a223c7ab86f114ae427c82c809d16be24648868e3f1c3a39ca638cac915be2c6c571921d1d46479c21c8c711d4610e45648adf16362b846be8f831636479c7518e091aea36945708d7d184631ec8e28d3f21fe2b8c783919519ba10e45648adf16362b84885938b1c1a4a2414e938d1b2e353419a93891d4a479263dcab5155d31c66f28b1b1c122b846be8f831a5a35d458d8ae31e0e308c66e8a3718e230c41d68d931c0639542828883271a365c6a68a272716210463d8e4898e335d46d28ae11afa2ad487f8d3f238a2aba7c1cc271d96170c0d38fb71f064782613cb1b23c6260c0548fb723d23e0e7628062a0c7170c7db538d86d638ea944c5491c0636348868e831ce649060ca8e16a2172b2456f8b1b0ed6442c8f2d1e51f6d4e2e8ca8e151bb6466491b8e0c9a9b32148bd538998c22b2458d83350a063a9462c905520b23d5c1d28b5f111e451a885cc6118d22b245958b1b0ed6405c8078fb71eae2d7c1d28733104e223c1b891472042442c1e14e3b975a2ea471d5347a14614228f1cac7191a2c6c89a833521d23a948f14c7b973e3e825cecd571fbd3c466338cb3201e0e947814f47984a) (ReplayFast.packedGroup 6 0x348c8d4924f1d024b943588d051cca47dc6268def216a371c6658f8d1d123e745368e2aa3530c448d44fe59b0e344a9cbcc87272d2b5e054843922693ff67a583691f6d344e4208e631ada344a891cfed1d7a2b8c6124c71869a361c88553c38ba23cb261ec1a7176e453a745c62b1d154a6e5a98b5125354c76256936ca0bf2c6c0a688330f66209c7149139229e4ad464a8d23162a4b948f993c19cbe44aa8f1c43923c54e5e4cb8eba9c37195c786515b97d612147a0537196364dc261ad363243a30d49b18fed23ce3af2947d28f0b9d41c68388e5522b530d67f68ebd1d7e46549418e0d188e181c8c18bd3179e3a6c61a8b9317ea2fdc61f8e4d1b4a38845138db1103a492c70d8dcf272e311c3038c351c4230fc7f68ebd1d362f3c5e991831d7e46549418e0d172636c440e924b1c36373c5fa8bf71c9a289c11f8da515e22f245e28bc327822eb45d4905f263a2e4c8c18c470c0e38846d8881d24962fd475e8ebf25062fdc61f8da515e22f145e18c3d1bca4f0c0459199275a291c77653c3a306311c3038e211b62207492591951c1a393411f8bad17524f0c62d8eb31eee33f46448d851b0e31c298ece75191e2c6462d89cb23ae3f248bd8d6125be346c67e8d851a0e34b491f8f1b2332395420c8fd4a0bf471c8c1924b047e1dac5b98aaf188e2ddc916905f16e62abc5bb91c7245a311c30393b1263a460c9258679163632249d8800b1fda3af49418ba91d7e1ae4208912316363a7c40484b717723fb45d38bab075a357c6aa8beb1ffa2b4c7db883315ad448e891939b1bca32b48558fe5233227344478f771d663d5c56a839f158a1d7a98ec00b1b0e3a7a82fce75191e18445649308a72f334466b8d851cea0f8458c9396a75b38c42828a471eb12b5e7868e289c37181c5fa8bf71c9a289c0a68c3f1b4a3fb475e8ebf162e324c77b91392276361405490f31a4636ac1888beb249e33547408e75272f272c6b04e81987e36946c392e523ab3b9c8954c359fda3af45718c2495572e9c5d58ce317e24102908c80b2421391e5d68ba9175636bc72a91ed18822e6c72353c1a7822e4c62386071c4236c440e91c72306492c62e8bf51fda3af475f9195250638345fb8e4d144e08fc61f8da515e22f245e38bc517862aac5548b73155e2ddc5e98bcf1d3630d48c18db1103a492c62e8a27029a1dac6238bd3179e33ec58d8ac7201e342c9c48dcf0cf23edc4c18d611c2639d46ad91d4986b30d462e8e4d029a3fb475e8ebf162e4e24566900e986b373c61a8e81170a460c62386071c4236c440e924b18ba3af475f919525063834726823f17521ae42088cd7272e3c446f28d8519124f0c7bb8fb1152a43e4566808b201e466468583a51bda384c1378e1a9d0339d46478b191d02272c8bd8f771f9243bc9d68ad6987b2e145d49396a78746547068d1b139a4f0c8cc84b718794f067f68ebd15c630925b0c3011de531c69b58f191e354ec65d48e0327364ec2877cf77137a3f229c4cc93227643cc59e8daa968f0f845a3917a9d872c5c1f08ef71d8644da8f3c6b9082237145718c25172a2e5c55791c5212e372430351c5a38a2acc6bd50979a7e2b8c56e8e21184a36c45c98de6a77b2c5c89d53af962e4cfa996cbef00f61d1261ecb851a2630f47e34ad78ee22b5a8f2c6370f6a3a947a3506796321bc43ae9067212a45ec56b530996321dac5139308961f324c58b8c5d18d22ab4554823f029a3f247bb913b1dee26f456b89450ee242748bb909f167a4174587900ea6934d247314e9b95c630946bc8c3ea787346c4e6843d2332493c73186e11c6214147cd53bb952e3a7a9d5cb1b158e047c2c78fb6a6c74d8c9d58ba91c1231546ba939515c6316c5708adf1656369c6be921d27763a8c64789cb16324f0c9dd8ea316324d8c4e593ab1752382462a8d75272a369c5718c2518b648745668e9b159a2c644e58c8f18b6479499693af277a4eb48eb4e9b98463a6c75189cb1632323c5549097159a31a45718f071656479c7db8f57130620cc4138d61144e0cd49c4938b21de2c4c6908c709d373a6c34793bf23ae346c5b08d4d066a140c62c90591a1634744638f032782417c6f24b6195c6365c5b08cd1270237929e1cecb27862c644e58c8f15c63c1c62d8da727424edc0a690931d8a3a6c4c3884f23ae44fc68d8d2d263a4e2a9e1cc2327862c644e585c315923a4c3ae8b0714ad4f0e74d868f170a4f0c58c839f07c248629e1cd9719a24e049e189870f6a4efc84a8b0b1e4244fc5aa917116b641729e1c36b191e2e9c5d48bab23ae3f2468d89bd19fa3c148f6829d08ce421c86190c70f2e185c9e18bd3182622e4607912d1f2d4f0e8238ce317e243329e0cb850daa4e0479f8cc3198a2a746a58fa6a77f4ef43da4b619552272c6478c5b15ba475c7e489bd1016273456b8b610ee14e065c286d527023cfa9dec9cb160e261a9d6c9cb159a2aa458c8add137a2b5c5838944a75f2c6464792191f9202a44c3909322714eee9b193ab174e2ea45d58e0918aa35d49ca8da715c22b7c6be921d030a4eec7049395030a4eac5d38ba91756369c90e93af0d1e2e149d68fc6a75f48749b193ab17562ea45d393af1c124e549de8cd7030a2ea49cd8d5f152e3a7a9deccd7030a33fc9d8800b1d3d4eee76593bb1c124e540c293632756)))) (q (q (ReplayFast.packedGroup 6 0x4b6472181271c3a33645dc8bad174e32cc2c682211f3214143b18e31212239a45544e1d9e0600348088c5920ca19a49fc8d33095a14cc9e98f2ea7fb4ff475153f3a7e630945678bad174e2ea45d58bb919b2389c005872f218632c48668e1d0ed646ec96c8f031c8632cc7458aa9208538767138e310a0a002c8618d530e5e33640c28bb9163630945678f07175a2e9c5d48bab18fe31849e492d91c3a390c8cc862b1d16049c8238ffb0a6630046028fa30706410a9f9cea327e62b3c21c8c6127a94fce64c8b1b1b4e30945678f07232a2ea463f8e0d087231849f98c611e0e31fc5678ba914ae4f2c82c9057191a34745028571237e46648ef8de4a7e74b649f9928f27c2390c8cc91bf1bca33742cf939d267a195c96e53ab964a2b3c630843927a9395e66c8bad175221943138f1b1cae3e7a9e9cd6d1fa52aa667a9046a79333645dc8acf1e0e2ea452b93c920ae3c0c2b88cb31bca2aa4664d391237d46765dc8bad174e33d40b88677233935e68248d791fd5419e7049394a7ab3844807529199ba4a426cfcd9f0c2d46768489160a72333649c88a371c06220c7294aa9a32a31fc7068549175a2e9c5e98bcf0eba295c84993c91dd63c0c397904319e239cc64a91a9227550068f38f07232a311c3038b73155e2ddc90e94011fda3af46128b9317ea2fdc7068e4d1c4236c440e91c716aa48b2a00d40118ba33fc90e8acf1552479c783919516e62abc5bb8bab1b4e3824612919d15de4adc9168b1b16aa4f5433c854918fe46fc7069067030a335c9d8800b1d3d419e7518c8f20ce4fcc58992d91f6e46646998e4313062ca468e8cc8a33b479c5b98aaf16ee46748f38e092306317469f921d27a64eac87e8d751b49500690e91e71e0e4654623860716e62abc5bb94011fda3af46128b9317ea2fdc7068e211c9a36c440e91c7186a48b2a00d1e716e62abc5bb92b7280219e49165403a7e246628ced19d245950068f38b73155e2ddc90e92b7245a2c6c6b94b47990a2d1a589cb1919322b3c6348b4d0c9e2ca480e81111625427e58c909ea7ff0ad404791291cbe3f7a9fec4391ae54fee6ba8c22a0bf417c61d52b3a6d6333c95953f988f646826d4cecf1b523e6299ace31266a45ba9fbcfa127eb00fc88d4e5d830a38e466c8e5ca7a72b3c3788a5727a6415a9f9c9770a4e3d5a833cc8f00c6436c87790671f912ca65949134a1b31c4c7be53cd98c22b3c2b893cd2021427e6468c6116562b3c4e5909f21b24b5489a901f0152193c9bc8e3f12754fc60458a05203d3c9667d88411e494fbe6458d96a0bf35e487f51e998ba403a947cacf16363edc41387b318d2323494791e8a3cf479c75e8fed156a35f4557905f23894f8656793e0a7db2c646a653eb96d634da7cbd24f192244fc7908f96a7d32f847a053e7940240ca9f2cd851b494f8e2ec8cf11f494f861438f56a6b32c6c0849358a7bf47145574b3f9a06323492e4d479a8e362a86ccec521b643645548c93167d386e5e48bc51c354f768e28aae9ffb31745678ffca13f0cd48748ef7213d4f6e7a18dbca7b3323c58f9138a7af319c67b9042a1cf2f7c8aa509f98ba31a455683350a0643a484f90e6a79731845688ae314ae4f2c3279058a747335c9cd8d5f277535ce6308ad11ae63d5c52b9057100641629eacb1b18c231a45688b2b0cf2324c9ea8c9315521d749d190931ded4f567db87b3104e44e4947d28f20ae051a6b9cc6115a2078c5488d72a7a70eec8374b3f9dee2cfa9e8c37b0b3638fa9e7c8411f314f36750906ea7971bc43ae90951e4238fa750c571159e2d2c75053c9959e00346329056a5b32c6c08492d8a0bf38248cd4ffd8ae231627d3cfa71f5a18746f9528f96363d5c7db839b0f66408c76291389a2738248cd4e118ed62b447084b558ed6318456886791636403c708d017116e3d5a56bcb4d20414f1e66c8e70a78b38246438c8d1b2e3a8c3138e38a247338492781951f2f009c91e4b8d9f5a2e347d34c3598ba2b3c33c900f1006405a75fccd71ce14d8e3908ddaa43b48749b18fed1d7a3afc74d8c351f2e2eac5d48b73174e2ddc6239195155e181c706912317262f0c5e48bf517ee30fc7268e21029a36c440e91c7278a3fb489193c716362e4c62386071d7a38846d8881d238e2fd475f9195250638345fb8e4d0ed62bc45e48bc517862ddc74d86b908222b5c66e8b1b1d7a3afc8ca8e0d1c9a1dac5d48a37273a1cfc6c98d5b0a0a38444208f989c2346647088b1b1c9a1dac380878717d63d5c56985ce9c232fac70885cf1c522b4c41989e51e952b5e6f2912d23322b5c5238b5495af473c73a53c7988e181c8918e21187e373c58d8c470c0e3fb475e912317ea3afc8ca92831c1a2fdc7268a27029a1dac61f8da515e22f245e28bc3174e2eac74d86b908223bdc6c28cd3278e2c6c6468ad723c14f1e73a8bb91b0e4f1c0a68ef716361dac75e8ebf232a38346238607174e2eac5dc8d871a2646645f5928f15a6417c7fe53c79bca4cfc5f592e5251e44ac569800b26e236349688e28a78b48b45c28beb0b9e4a3c15387c71772353c6c98dbb1cea3a3458c8dcf191a44ec7e38d2305d23d027cbd3631fda479c75e512d911e1e1c5648f5696ab33749d6d3ad1dd948668d493969f73348c8d4924f10f63ee47ea53c1a7823f7a740cbf517ee) (q (ReplayFast.packedGroup 6 0x316c9dc4abfa3ce4fcc6ba8da49f8321ec0f78cf123ed500e5d4939b1abe2a5c66b86d51cc612dc74852b781423c329aed1091ef24d746995389991e289c58c89cb24de3c8491e539194020be481952ad99a24ab29e2d3c523ce4e445c98c251d7a3fb470491bf230635e46498adf15c23c1c90e938915be2b8495b814d1926376c5958ad1162e3bdc91a913b1b2e2c545a68d2326d634ec005817126f14e267518b1f256e289c6ba8da523ea49bc7908ea8a56f05345e98bcf162e4e8495b875ea6f3363479653c5a3ce4e445c98c251d7a3fb470491bf230635e46498f07232a500490e8c7f1aea38346d28ad118b64f148f3918327222e4c6128ebd1fda38246bc8d751b4a316c90e8ad11e0e465470691bf19262b7c5708aef2802343c9bc8c5b15a22cac783919518fe383456f8ae1174e2ea45d58bfd176a4e248518ec50a12360ca0153799d462c7c8fa93bf1f9243bc7bb937915a224ec0a390931d8a48e469a8403109e4ff47e05379a6f22afc84f875ea78b37949e291831af2316c5688b2b1e0e31fc8df8adf15c24e240c2868f1d8a4fc48cc8a471a62002c74a90bf19563f129e2cea3163e47d49df90ef1eee3c1468d89cd2332172499e8fa10bde3a5485f8cab258f1a3c7e24d838d1e06142a48c93172630949ff8a471c9a385c698800b1c623a546c685051f8a3cb469186e907ae3e847cd8e730b9223a47828f03112a1aac853cca11ed54e2658b8bd3179e4de49d08ef704021d7c9c4901122e6429a5fec68f030a2ee45c98fc70e6e2a740ed8daf2082354c30b8d3118122ff482353f3a3064fcc69f527f9c22373c8df8c3f24fe38229a0cbb722754e567049394957734b479653919c2236c440e91e71e0e460c90e93911fda3af49418c25187e49e49258abb1b9d4e467049394a0e341c410c4abb829a2f4c5e78b1727423f9495bcacf18ba4e2480752a5974e2eac7758beb254941d66429074a7e72b7487e540195c6479c5b98aaf16ee4874a0093f31726309475e8fed1c124adc570922d15be1d7c55d9391157650048f393f31726309475e8fed15c22b7c3af8b73155e2ddc95b922d26824fcc8f38b73155e2ddc5c98c251d7a3fb495b922d16364fcc8f38b93184a3af47f68e0915be2b8455d94010ebe48745b98aaf16ee4adc9168d8323ce3c1c3b58c7f1726309475e8fed1c121bc452b921d159634d43c391990f9e318c8ca8e0d20a641942a48ba9258e1d748498e0919b23bdc8ec8d97278a189c78c8e3aa58f46fc9638de5135e3c8c9fc8e731a660c947054d83972630947818cb31e0e46543b58c7f1c1a1d742a48ea519b22ee45d68ba717522eac6c18f0319661d74849876b18fe2f4c5e78ef7187a365c62b8e569b0746fc6c18cb31e0e465463f8e0d0a9233645dc8bad174e2eac5f58eeb233a002c3978e311c9a34cc70190cd20861414443808f169a193c88683fb190640bc73993c114de30348cc4d83830a389c005872f152e380c8618cb12086313488f910d2082320c67a82e31ce62c5469986171b062e6c5378f9f044246629a0ccd923ce2e4c6128ebd1fda382490e8acb1e0e2ea496c8e771c8625dc1438de52682053471c8d971dee46fc9ce873f1abe2a5c7978e7125b54d0666c919518fe46647068a47024e21049a08eeaa7233a8c5928acb172630942e1939108723eda955c80d1c994e465928acb1e0e46543b586f10eba295c2a49093212a4e447068439237e34d46a68cdd1e06365c65993fd1ce604d488688651c06220c7cf53fd99223c8489f80271c7d38e666c86271c7639541d08e38a0cf321c83352c799b24e7451b8d5f1c062a5c44192c71c712aeea0091e727e62e4c6128ebd1fda38245708adf0ebe48745b98aaf16ee4adc9168acb230635e455d921d23ce3c1ca0093f31726309475e8fed1c122dcc5578b77256e48b49fe91831af22b8456f875f1636170c7494abb9d462c943088abb0eba2c1c52b4abb9f6e2aec6b9cc8f18b64efc7e453fda30635e45658ae1232a1dac3ae80631d4a152463f909321b635d47068adf0cf2316c3af93b9203a365c502864f199e189c8cc8d330a66449c00593b12742308a9f9ce111b622074a0091e716e62abc6238b77243a49e48e3876b245a2b2c7f293f327fa38247f68d731d7a30949418bc315964aac73b4d739cea2c9421c85c31f6d4ff674d8ebd1fda4e52955ccd91e0e25dc1439199255637929f9d1e7280238446d8881d16e62abc5bb91c7245a460c9258b1b24f21dac90e8acb23ce2b7c57093f29fcb2b7c570875ea7232c9464691d89c23479c62386071c414fce33c90630ebd49e68f38f07232a383493c8c251d7a3fb47049394a0cf22ac89c5401a3ce3c1c8ca8c470c0e2dcc557918316ee4874a0090671fda3af474d8c2517262fd45fb8e0d1c9a38846d8881d238e492c91693f319b23fb475e8c470c0e309471086b908223c1c8ca92831c1a2fd45fb8e4d237637b40a68c3f1b4a2f145e18acf1752371458d8c61201e39147088dbd0f0e4e448cc8dcf1dee3f929f9d3ab1ce9419e8f39183280238248338d7916e62abc5bb92b7245a369c90e8b1b27e62c6c6d391e71c1248749fe8c25159e2ea46308d73029a46ec7228f031bca315c6598e571b2e3bdc6644d739e0e46546128b1b1ae61e1c6308acf0a9231fc8cc8e0d2792) (ReplayFast.packedGroup 6 0x49062a490dd1ce62fcc9205403994a375a708d12b10123f6a9aec5af136e34b49ae92e4a78b479c7839195243a4f147088b93184a3af47f68e09280637945d08cd719a2337c7518b191c1a4efc5138e4323ea4a046d253bfa30635e42a48e731aea10f46d291f515a2316c9df91d69743479c7088b93184a3af47f6940117424bdc9328ea323ea4a046d252f797424f1470891e723062e4c6128ebd1fda38246bc940325ee428456f8ae1243a3794958875f01b6289c11f94010d1e3c1c5d68ba91a9a479c5c98ba9243a27346b98d23223e1cfc6af9047152e3afc5898ea29a9b46649328ea3163235346b08d071b2e4e9478d84671e2e38048234e43963235346cb53f7a7ee3f4a932c68f17262ea45d581851ab2002c39790c3208e0ad430b4ba1a3ce3c1c9e28e1123062e4c6128ebd1fda38246bc940317424bdc8508adf15c248746f292b10ebe1f9c06d940124ca390c3478bd316e62ea45d58bcf030a35640058e311c06430c86390c91e4e141488f86172232348c69291af1f99390e75191f525023692932d1e71e0e42845c98c251d7a3fb47048adf15c248746f292b10ebe1f9c06d8a27047e50045d68ba924ca1a3c5b98ba9175606146ac800b1c62380c86190c721923c9c282911f0c2e44646918d251ae63f32932cea316324b7c6a68d611a5a341c6cb93a518b6499478d924523ae347472a91991a3610647cd51af939a3ccc8d74fcda33214cc7e68e43236a251c4f98f191eba346c68f8fa0a143479c5c98c251d7a3fb490e94010d1e2ea45d58ddb2142479c5c98c251d7a3fb46ed8adf15c248746f292b10ebe036ca00868f17522eac5b089cb1d4606146ac800b1c06430c88f8617221a382a5b0cbf323ce2e4c6128ebd1fda382462d936315be2b8490e92b10ebe289c11f8bad17524b3c9dc8f031b2e33d41b593a51e3639541d081c11ab23a8c6478b1923ae4b7c8778f211a3610f46968f051a6e2d8473950a1a142272c75181851ab2002c39790c3208e0ad430b50a1a4de34ea700c4e91ff1382e69186571c863c6421e8c1aa74b2e4c67e85bf274a3aca97bd4011c221a3ca018de523ce460c5c98c251d7a3fb47048d79278a3c1c8ca8ba91756383497b91e7230638445c98c251d7a3fb47048d791aea369462d921d15a23c1c8ca8c7f1c1a15245d094031bca2b7c57093c51a0650045f98e171c16316c56891951c1a1a3c5b98ba9175606146ac800b1c62380c86190c721923c9c282911f0c2e44646918d251c02022c8cc85331f9a390c8da910d1ce6325c21e8f630ebe3c644a389f31102103483590a11eba3ec468f8cfd269138065d48d590016380c88f8d230d1e061471885051e4e431c62d91951c1a38048cc85331f9a390c8868e73192e10f47bb863721d63ff478c875e9c173a8c58c91f5277e475c7008d1b087a46647058e72a5ef393403292f713963a8c6ac800b21860ad430b52f7a3ce38248c1921d0a9234cc3278e4d00ca35e462d8ad115be2b8497b90590ebe1ed49dc8d971c8e0eb41d08ebf1d4644349c14f638ae2415c1b28f629f9b2f4c0938fcd26923e8405591529c03316c5688451139a281479b8e009743500c6f291e71c222e4c6128ebd1fda38248c18d7928024f147839195243a2e8475193ad1f82337c70693831c3e47d49408da49c3f08fc589843d24de387a7e0d3ad1c222e4c6128ebd1fda479c90e9401278a38248c18d7928062e847518de51e0e3f048c18d7917262ea49b18c7f22f63c446ba823f1a46369488f91f50e7e0eb462d926f208e39548eb8b5914b246ac21e91889f833f049f891f5250236929f8d1e717262b7c570921d1bca4ac43af89b701b608fca008f0717524fc45f58451139a35cc7598d231582447c7b08d9310060c7c55d8f5aa7e346649f8831f1d06400a7e0d1951c1a460c6bc85491a6635d46d291f515a2316c32790590f6a475c68d843d101627345f58e731e063f048cc53839af2152469990dd1ce635d45a68c9d1b4a47d45688c5b0c9e4e0a78cc1f9128e3d9a9f8cd4f0d1e2e147e353ada3ce3844a008b8515562a743478fc69627316c8eb4f1195be460c6bc8ae118fe08fc958875f18b63c428f5cb85095a25847e38ba31fa535ce22889cd1d662b047b3517ba30635e46478adf15c231fc6ba823f01b64ac46d2875f23ea316c9328fc903c6200c5608f5497432e145d38bab1772335c7258ba11d7e002c5f590cc9c97335c555872f02e23bb25d0cb851726411c54e872f1d3e2e847e35403a3ce460c7088b93184a3af47f68e091af250049e28ba9243a500c7518e4b144e45ec8fa92811b4945ee58c8c8f175a2ea48bd8d611a0e365c668939d15a235cc1d68cfd23d5392e58c91831af2323c34786d515be2b845c98f07232a15246ba8e0d1b4a2b4462d91f5277e3ddc8778d1b1e0a392c5f98d330c9e2c4c82c875f0a063c4489f859f056a34b49564e4b95a2465463f8e0d1632385c0808b291a3a28148cc85c91c963f12a01ccd72736350c6ac4f119aea365c6d291f527712afe5c28c2a9c2338446d8881d23ce460c9259401278a479c7839195188e487493c8abf1c123fb475e9283184a2fd45fb8e0d1e2246547068bf717ea311c9c494031ce93c466f293891cea335c788808b2332291c9d64f11a5623f949f98da5047e311c3038f111b0a))) (q (ReplayFast.packedGroup 6 0x31749d953bb99ae36146c3828b277642ac6af9180a54b3bf4756938b1b8a2b749528add271637146978da5187e37146e486071a5e3bf47568ac718ba31a46878b1b28024e8c6448b2b270a19e47108fed1b9e3af45a28cd7090637bc6c99184968b2d1433c8b2b19122b1c62e8c691a1e2c6c811876b047e405c7db8f571eee02d441388c720422d8c5a090eca04719e45958c89158e31746348b1b1c7a31fc8118c7f0a92342c75e8b2b191231743ae8a5700c6416486d8fc921de3ddc8268d1b018237ec87c90f309ba06647c450239f6e20cc4138e29185a342c5a090f32046066448990db1f12346c7bb4b45a01e415c8098c590a9231fc52b87b50a16407430a8fb71eae3ddc05a8833104e17dc714909916862d146d18dfb0cda00ac72052a5a22a34bc6e48da50c0e3a4c9d18c3e9d27170c58d867918b63a4c9dc90db00c543b68a39149a29243b41e14e41a1de3ddc87c8d1b0b7a3e228c2d3bb07924e6a9d1cd2f1b4a38849d18dcea78b3d142ba53a39b0a361c14593a2a71737149c593c51b8a34fc56e9184a71730ec6e4860715ba379c7108db0a6031a7461653c59dfa4f147564c3f9aea372473a51859bce36c46e491849d374b949e053c5a74e4edc88a521d9b3243c48f3cbcb1b415006571940123ce48749e28e9b1726309475e8fed1c1230fc0a6868f26022ea466c8e2700162a5c7018f171d1a4e348df8ef71b2d4c0675193011632053456f8ae11e0e4e2c5d48bab069a39041a68c8d16321a3c513814d254a2fa47e2873703b639546dd8e49269a34b489a8f2d04c2348c8cc9397176e3c92720c68f17263f1439b8daf1c8242029c5cde523c2069c9e6875ea60346fc66e886d1d2139060328e40976f334c6cb52a597e60d343478ddb254a34b45f48fc503b636ec79683d71cf146565688c611c893a5e5c28aab153a1a3c7e34e49963e323489b913f1c923a5a985c4e91f4138ee6698a591c7537ae1eb8f2ca54b32345138eaf1a6e394261fd1e71d362e4c6128ebd1fda38249e294011e0e487461f8de5254a1a3c6f5930b16321a3c8ca8c7f1c1a152456f8ae117522eac6468bb7260224ec0a3909321464e2c834904f00ba4cf49e6875f1bfe39346998065056a13a4761861721ba36bc8d8530ba37e33744368e909bd7500474d92a50d1e30fc6f2921d23ce2e4c6128ebd1fda38246ba8ad11e0e465463f8e0d0a922bbc9e28cff19f62f4c5d48bab179e3a8c5dc8cd9030a389c005872f152e38c47018d8d2186432c78b8e8d0c2e4e346118d971dee051c84984ed00ba0ad432b8e4d236a05c45f48deb1a420d447968d351e3e3c0c474936e9bd746547068bad174e466473e904319ea33b47818e730f6e4bba6ffcc8d267a2b445f98be91c2e4b547578af7248233841928ced1bfe47dc4748d231e0626bc6f591b5024e4c2c6b54deb92ae3d544a38deaa54b30fc6f291e71d362e4c6128ebd1fda38249e294011e0e2ea490e8b85254a4c1c5c2919518fe38342a48ba71756323458f8bb721463b144278beb198e2e148ca8c7f1c1a2fcc5558e17153a1d8c96a91eb1d2d331e7268d332716273c2748ec321ba33841928fa10bde08dc6c690cd1b8e3f7c6638c0f1de54a968f38f07232a3a6c5c98c251d7a3fb47518bb91c1a50045c293c519b24a92983d1bf19ba21b473f4ec38c9e32346eb8ec3193a365c739927999a647429c5cc7f27164664130913e9d2f09848cc4c3fa3ce3a6c5c98c251d7a3fb470493c5280248741a6868f187e1a3c1a68e2700163a547e24c3f9d4630fc347834d1e0e46547068ba917563a5c347834d1e0e46547068fc50022353c626850524f2210499e9306a4f3323458c8ad11e0e465463f8e0d0a922f4c5e7938b23323abc1308503247234d48a68f032352394c6708e729d2f385c03282b51d2e3f1261fd1bf19ba3a4274bce970c2d39269a683e11caa365c4b6886519a639226ffcd2d248237fc7cd4e9ba78a479c78391952802311c5d486b908223a6c7048fed1d7a4a0c6128bc3178a2fd45fb8c3f1c1a49e41d78ba11cea4a348f38c471d362e8473a8e091fda3af493c814d1e0e4a0c9e2940117524d04a008b8523ce311c74d8ba11cea38247f68ebd184a49e47839283278a2ea41a6927f069a2e1451391951c1a30fc5fb8bf5247e46649e785ef1d2a30aa93fd27f19ba39fa9a0cde5268249fc746886d1abe00447c1528da51a2c64513814d1e0e46547068bd3179e323491f934123323794420834d1f3217bc74a8d8d18563f145da82e91f723f92946d27f19ba3a344368d931abe380c2828a071106481499d8ee51a5a348c0f7924f1fae32447cc938f25193f967ef8ebb1a5a2cfe0549136a6832f4c5e78c8d163e4d0291fcc470c0e48fc1308b3ea79f2f145e193ce9743479c74d8e091fda49e40a693c528022ea490e8cd917423af461292831e0e2f4c5e78b171fca2c5c66c8c3f1b4a46547068bf7188e181c5d68bd317522f3c1a69219176a3a049cb8d851b0e4dac0058a971d2a3c5c85a8fc518823c6c17480af27820d7c8aa5219869a2c5c66c8d671856076c6a98e9f25ca48646c34fe59fca37925d0d27f1d1a21b46af8011152e3a7c25b8fc4a7cf04ec3fe93e69d373a6c75e8fed272949a65a69268976f2f4c5e78c8d163e2edc89d4fe5987a3f948798ea11b55) (q (ReplayFast.packedGroup 6 0x4f8c6858b8517922f0c2e78aaf238a2d1481e85d1153a3fc471086071b9233a468d94011c1a4e8c1d782cb17ee2fd45c992c91fde2fac6d68e210c0e3724a008e0d1c7a38646958f251e5a3d04972912504c24b3c6f1807b090a2f52964d24f27d2396c6f18ca1259231dc62f8faf24963744616831110da36d272dcd0b19d236b4a00861500f605546d18e5b1e154b3e96793a29c373fbc8c38b95172e2abc8e28dad1c3240f43d48e210c0e37246e28ce91a36500470693a3136e18545fb8bf517263c0470d8c1919d63fbc8c38dad1c42181c7808b95172e2abc8e28e19207a17443b18ff11b9233a470693a3144e2fdc5fa8bc517862e4c7bc94011c7a36b470c887b1e4a3cb47ed8be7090a2f527bcd24f1fa634b4523912519224e24757924b1a6e088469992691bc533ae8788ceb0b5e3de492785d90d621b946f1924b1b9a13cc04588e31ee533ae7f791871b5a38843038f0b1b922e5c5ca8e19207a1ea470d8c191e022abc8e285d10e5e3c3c67494011c1a38f49d18bf717ea2e4c67593a317ee2fd49f491091a6634dc2288d1b274626dc3fe8a051ee133ae9278f2519d604d4925808b2712449486d8cdb1c213de68c385af1a364e8c4db8bf717ea2e4c9f491091a6634dc3fe8f791ee2022c279924b1256378a70dc0a11c3533aea008e3d1e4a0d0c6d686151bc633ac6fd8da317ce33bc8814f259b5a3c9256bcb1919324e8c5138bf717ea3abc89b8d3702222b5c6994f2588c243ca674cdad1c322f245e18b97172a33a47928e210c0e3c045c28beb0b9e42341534f25972e2e546d88b45156635ec5574dfb9fde461c77181b9169636b470693a3059638645fb8bf5172e2e545c98ca709e6165c8de8e33105e1a7462f924f155e40f48e2873f168a492c6da8ce126a933a67f78ce91b5a50047068e3d2746369c5fb8bf5185a43cc5a58dfb1a461eec2308f25249d37eea008dad1c7a43cc2428dfb1b5a500471e90f3185a33a47eb8fef230e50046d686151bf643c46168b371c7a43cc6748e0d2746289c70c8bf717ea2e5c5ca8b931d863f6c7a08d2d17d64374489903d155e3c3c19591c506862d146728db11f2238841a686072496372404591851bc6306489280f326b943766748dad1c322e5c5ca903d1e1e0cac1a18ce51f113f5e7f794011b5a18548788e0d274626dc70c8b97172a40f4557873f0ba213d48e28fdb168a34b46d88e210c0e37247858de3135e11442cb84f31fae3d6c972826122493c9664f91691c822a647924ec39b5a38645cb8b95211a0c7a792cde31b79466666e9120a7d34e8c5fb8bf5130a442491e504da56236f2964cca111ea4b226fdcdad1c322f145e18b97172a3e6465485ee97bf3bcc5ef8f7c96472c8c89d4ce99fde33a46d694011c7a37ec879904d1c1a38645fb8bf5178e2f0c5cb8b95207a2abc65490b70ba215d48e28911017a2d146db8db11a1638843038f0b1cb6493c6788fa5198611845f593e91f55396e5c293a317922f0c64f882f1cb62fac2e74ce99bf62cdc8268dad1c322f1c5e18b97172a32a47878911068633a29a6c733029a2c5c34e913b18f231dc724d1691622403a674cce91b6d39060dc8e5a9bf736b46169400a1b73fbc70692e527462fdc5fa8f0b1e0219f49ae50eda2560f2488f502399c23df28c2c16525bd4f8e5e48bc3170a20ea826d04d1dc6461ca008dad0c2a43c471e93a3047e38645fb8bf5178e2f0c5cb8b95172640f45578ca91fe21cfc2e8857509ea47144888db71a1626fc6d18bd523ba1eec5a28db11c423f5c303924f1b9233c49f18dc51986319c65992031f56492c6da84cf0116324c8778dcc9faf3b8c9d18bf717ea34ac64f84851fb63d047eb8b1522d20c446da8cd724052d1669f8dad1c322e4c92853a39fde2fdc5fa8e4d1c1941366d68e19178a2f0c5cb8b95207a1d8c7cc53b3962e0c449cb501d99b61b84776501397d23f7a9ddcc470c0e460c6428c8f1b0a41246d28feaa01b34b470c8e7919aa042c15a900d2355377639e8f7c9f1f42bc7028df31b6d3ab677e8eac9bef34fc61f8da521fd487e918922ea36b39646ed86149b3f335c6cf912aa6d3489c77f92c51b62495477093691bca4a0c9248cd7030a3a7c0058e951b1a3c9c8da92831d7a36b46ed828705fe3a6490f923325a146d6917868f1f8e2e147a791b4a6d34a0c75e8fed0416181c5bd92c51b62440463f83af1b5a3b8492492ff1de236946ed8c39177a2eec66b9255030a351474f922f001619e47018ddf20924e6c51b9369051637dc7c792211b0a348c47d8d1b1496306c7828ca119161f247b54dab9e0e38f4a008bcd1b553fbe7838fef2802377471e51e59726461c8e34e679502461e40e8db1230e3b8c7334f0795c63c1a924d24928012ace5588aad1566445282bcddb1c332dec70c94009d372fac32b8e9aa54b4e2c6e28efd1d5a4a9456e905715ba4a949c58dc51a5e369461f8dc51dfa3ab48f28dc51b92181c6978da51c424eec6e75057a22a3a4c6978dc91b4a181c61f8d2f1b4a38849dd8dce9f932ad46be93dea3cb32246978da5158e31746348b1b1aea38246de8b2b0cf247947bb89cd10163f2482b901318b2295c1e1901d1f6e451c4138b6321313f2662e8c890cf247947bb89cd21de3f245958ac716364ecc3ae8a5700c6413482c53b3958e) (ReplayFast.packedGroup 6 0x26dc0a68da71fda3af45e28f4f272e470462287fd1ee2346c4bf90f9008e312a6f2cfef1e0e2e4c6748b1d1b5a38347168bbd17a22eec5e68af11a4649cc6f2834d1e86120c8d48e3125ca3cba727ca991c9d2f0e7f78e0d2746053479792e5192a44ea5e3cfef19d238345dd93a3075e2fdc5fa8bc7178635dc6598db71f5a493c68d8c83192a3eba758cb9319d22c745e18b851d612b5e6748dad1c5a2b5c7718b9319d24954774937d1b692b5e9298d959dc633a45c99255274605345e28bc3148e3f4c2828e311b294df67f791871606323458f8dad19d22e4c58e937d15ae3fbc8c38ce91c1a2e4c61c93a317ee2fd49c4912324952b5e7f78e0d15a22b5a9bece0d1c5a30e49d1814d15e22fdc5fa938924964df41a6935f22754df67f79187172633a461c93a31b5a38345fb8bf52712492c71686b9082249546d88a271b4e3fb45788bc326fa37b49998d2d1d5e49a45b75333972633a458e8bc517863f4c2f78e951b1a4ccc615535fa4e63792774cb4517933fbc7839187172633a458e92551b6236b470692ff1c5a30e45de8bd127462bc45e48bc51dd233a46d68e2d178a2f0c9af8fef230e2e4c6748b1d1f3236b471686b90822383461c93a3075e369c7f68af117ee2fd45e1938924963a3466e886d240a4d849be933b1abe37946f68d2d10f63b949278d231922328425c8faea6bf494c523935e9dd336fc04582612496494c7468cdd10da0eb4701917d1aaa002c6228e9f1e5e341c40484b71a5a4b94774910923824f9c5b74f99a30e33a497f8dad1c5a2e4c58e8c39178a2f0c5c28eb1054e364c746924b01163bfc94c8a471396494a5a2cf07230e2e4c67492551b624bfc6d68e2d18722f4414583c9188a2d144798595172633a458e8e951b1a3f1c7e28bb5092a3d025a2c00b0bde2d147f78dad19d2383471693a3144e2fdc5fa8bc517863e647ac89a31a5a291c9279253191631425a2cdbf01160984925925319ba3a7a9afd35f1fa533a667486071c4236c45a28b9715662e546bd8aaea6132b1c6479308a7c74f8c08482ff1e294f8e60c8dbd050e43d2964c66d1e8947965e38bc3196633c409a8fa499d333a496491e49bbb380c6ee52c9a80236b430a92c921e21e1c6d6940127c642dc4928e1b1c7a4b3c6d694010c2a4b248788b1b27461dac56589771ead4b3e7808beb1b5a3d0424290f2a5932c6c7f792c9259e3dcc6d893e31b5a500470693a3144e2fdc5fa8e1b1f2e36b4a0093e31c364b2466b90b7152e249473188091fb53e5e8928f97216e08dc4928f25178a2f0c27b8fd49e4b3c2c7928f0117ab2fac7964f25850e4e8c3b58acb1ead42de6d68e19172e2e5485b52c99fde4b3c7b98db11c1a4e8c5138bf717ea291c43d92c922494b3e7b98db127c636b470c8b97172a40f43978439224a291c97a535fa6be14127b9cb97172a2d145598d7b155d35b66b6901ca7c73b8c9f18db51ee54c0664b895524353dce5cb8b4515662e546bd8aae9c47336471152c9964a3e5a9f1cfef1c1a2fdc5fa93e3230e4b246748dad280238f49d1814d1c322e5c5ca8b93155e479481e91c5164215d45a28db11ee62e545cb8aaf238a2d146d88e210c0e36b470c903d0ec633a48f28b2128024e8c0a6876b0c2a2f145e19301172a2e5c55791c5168a36c4670940119d247949678f2517aa31149d1814d1ded4c067859301225a44ec8788c8d224a1b847d14f73a496324c792913b21e6348c74488211dee31129f1d24f162e4f8ca004f7984fe44aa675cc9f06220eec8b44c73967a2d046394f0f962e4e5a9e2d3c51ef943666778be723ed3c965a28db1164236b49d18a270c2a34b41af887b224a43c4130913ea59f2e545cb8aaf238a2d146d88c87191a31148928dad172a2e5c70c903d0aea3fc4a008e3d1e4a4b3a5eacb97172a36b470c903d0aea3fc46168bd519de4362616c8210c7a3a22967c35f1efa3a24677882117a94b267f78e0d17ee2fd4964924f259e30b48c38ce928024e8c3b58dad0c2a2e4c6498f0f1b6238843038ceb24960c9435890f11e164794590912c99d72e5c5ca8ab31af62aba787cb97172a2d145598d7b155d30b67718db5172e2d145598b951af62aba967d2cf185a4e8c0a68b17227530b67718b97172a36d45a28ab31af62aba967cee3259e3fbc5fb8bf51b5a500470692c9249e185461690f109ee4c0478586071c4236c478752cf9b6a3c3a616cce923ca3c3c7f78ee317ee2fd46d694011c1a4b249278b97172a36c46da8e210c0e37246e28c2d0d3a3c2c2ec86b10dca378c6e692cf230e4e8c11f8b930f0e492c62f90eea59f2acc6bd8aaea3cb47945cb8b951cb748b45574f0f972e2d145598b951af62aba964cee319d250048f28b97172a2abc8e2922d168a36d459093e3992a4e8c0a68dad22760c4461652938f0e4a4a674cb97172a33a46d88b45156635ec5574c73962e31ca70dce3d052e43ca55ccc5d201d31ce634814d2276453c63c8c73040245a455c90209687329c5a188c1022e45a2674cfef1c42181c6748dad2802383470c861517ee2fd45cb8b95216e02f470d8beb27c64b248788f0f0e9e396c9274f0fa80236b470d8b85172a38645cb90b7017a2fac9f18f0f068640f454e8ce9185a2cdc673817718554b267f791871dc62e546d68e19172e42dc05e8e1b17d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4c84052619726411a7facb931fe93c165c98f04a07f2e4c81f4d3997263962706ce0d1fdd30965c98c24958b2e4c62753ff962e376c939814d227631e45e890f31b563904951927c95872b7c570814d15864d2c0d3919504652b0e8f0914f24a6348c797800b1d2a363493a534ba54649f293acfdb1e5a2ed41748fc69c8b2b3c72252f3991a2c7c89d50c19b5a0d3497f90c125e63b8463f8ddb029a44bc93a8b9318722dec8cd8c7f1bb6313c2088dc517a22f349a19227214e39d41058fed1b7a4c146ec8b9315c22b7c06d814d189e10448ca845125de08cc6f6915118361e4c406934b1aed49d692992831d7a3fb410586071c4209849a19274a60b2e4c62784111b8a4c1487a5151992a19f48a88ac31ecd429e13092fea25f4bfc7788dcf252a44949a18261244d4bce7f790c11b5a0d3497f8e2d1c1a4a549299317191a2c7c939913b029a098499e8efea1833fbc6d6834d218248cc6ed50c19c5a383494a931725ca43045ac8f29029a4eba860cfef25ca3834860814d275d43060478e169e5305c472652e59fde4b9470651a798fe38b46b29252a5c3469c970522b987241245bd922aa34f022c97f4dad9dc62e4c6d68e2d1bb63bc48d38dcf18722dec6da910120923594892923317723884303820b1fda31fc1d7823f25fe2de45e88f2900161cbc54b8d531d2a363485f90c1216a24e465592f31726352c61c8b7b1aca44949198e51189e104497f8d3f17a22f045dd8cc1198633146408cdb199e306c622912f214e14f415a93ff1fb62ec45da86e917fa3ea46f38ded15f6317c56250a79726352c627841117822eec69b904714022fa47968d230dd23ea46f682eb214d4bce9798e61176a3f1c3479254a5e7411c5f490131e5a23cc174880907ae1ba47e38bb324aa022c9138fa11f3617245cf8c0311d24554959911325e53ca67168ddb1aca44949199129030a4952979d16d20852b161758fb0a34f36b47168c7f029a376c5e88bcd234e2c5c562923325e636b47168ddb234e2b149198b171d2a363485f8cab1e524ca2979c00b1dda320466d913b183648ee6d083111b452b165c98b17160630e45bd8e2d18fe053462784111b8a2f445e68ac517262c5c61c8b7b1c5a466c63f814d1bb6313c2088dc517a22f3464993a32276489c6d08d232686368c188869d1836359473a820b1b7a13dc91d84830192353c6dd9328958b41248808db11c4244943038c99191a4784105913b034e368487a8da316762ce456292349acb272c97f4ac5958a2b3c119937995aa2b6481251a7972636b47168c7f029a376c62784111b8a2f445e68beb234e461c6d68e2d1bb630e49199379225235946498e2d1bb648cc7288eed2252331466d8ccf18364bcc7108c450c0e082c7f68d390a7a34da6b2c1852495469e8d38c932746489c9a18d651c4244943038b1f041644ec6d08d231b463cb4188869d124a306c6de8def09ee35426b2cdb11aca49528d3cb931c5a2fac61c8b7b18fe05346ed8c4f0822371497f8bd1179a41248808db11c4244943038c8d163e082c89d8d231b42368c188869d16762ce460d8dbd234e4bfc5de8bbb124a37bc7c484f704c2489a8d3cf2d1a5a1e4c57b91a6a747022c97f537997262e145bc8b7500160e8474a907b0d1e3f1a69ccb931c5a376c9198b851ca231fc1d78c4f08222d3c5008d3b1a7239b46f6922705d632847538f68a5e744a46d8818524a936b697f8c3916f64a546d68c7f2506376c75e8fed0416181c7108db1220241245958af51396494c9198c93029a3bc49798b17248e48d40058d2326f136b66d69255274630e45bd8dad2202412497f808b1aca3bfa9bccb1526f14a567718ef11b9e36d494a9254a7473fbc61c8b7b1b5a44048248ae31c1a4bfc93e93a3252a1a3c56f8ae10116272c9308eff24a6061499e8d3100163a546c690bf1f8e32ac5da8f2d1a4649ac874893d1b054e8e92a8dad972636c45718c251d7a3fb410586071c412e4e7719187172636b49d1814d19d230e458e8e2d24aa3ba493e8c4917d61f1c6ae8dbb0b2a0ba47cc8f411b6a348c58b8f2b1d62492a774d1871b5a33a471692ff18722e4c7748ee31e0e36b46748ad71726495471692ff17a237945a28bc89bcb36d46f2937d24a609846df4ee9a496022c7748d951dfd2b5e7718ce91726495456b8db5168a2f22774cce913964bfa56bd18719d236b471692ff18724e8c0a68b9315ae3c1c7748dad19d238b45c98b1d25fe2f4458b937d1b7e09842d7925323822f0c6ce8f4e95af492c0458eff1e562c7c6cacd9524a54df66748dad1c5a36549be92529d6336b46748e2d2746053475882a7227638c46468bc324a53ba67718f07230e36b46748e2d25fe2e4c92a8c3917a23ba46da8ad71b7e022c130924b24a6379458b8ee31e0e461c7f78dad19d238b461c92ff17262f4456b8dbf04c2494c045924b24aa3ba46da86b9082238349d18da71fda2fdc5fa8bc30e5e2bc46a593e9249e47946f68e4f21e636aa578cee31e0e461c7f78dad19d22e4c61c92ff17a22b5c6df808b249649547748db51c5a1ae42088db11c1a4e8c6d38fed15e21cbc6a58bc71bda49a45b78ee31e0e36b46748bd115ae36fc5c992551dd236d42799187152e37a40058f27172633a461c92ff0116492c92a8db11b5a38b435c8b1d2746) (ReplayFast.packedGroup 6 0x48ae63d8db124a93aa66b28db11d5248ac706927b029a323458f8c7b25fe2ef45dd88ed21f63cac6918f430906353c963522b95c6309475e8fed0416181c9154ea9a5fe30e44e590489acb30e45bd91011aca412263dd317258a38349398c7b24f536b65e88bcd1dfe31fc0a6913b0d3a36b2597d2ff17a24b147068dbf24f61d0c27985af136e2cbc7b888e31e0936b66d08c1ca25f38b46ed91f1225e36b492b8ea9183536b68f8912f218238b46ed8dad169e34ec5f48c7f029a31bc6dd8f2d1a464bca6d6ce2d1bb6394463f814d1a6e36b469192f29b5b31bc15a8dbb1fb53b4e5f58ed29d5338b463f814d191a2c7c93a8ebb144e02a489b8027032a3aa2897ce2d1bb647c468490c118722dec5e88bcd1dc644bc6d691011aca489c824933118de4ffc86a8dbb0e6e00446f791411e3e3cb47ed8be9056a4202991d0c117a22f345c28beb1ba24c8c00881db216636ec99b533199c20c949989254a3e3430477891f121822b147788da518722dec94c90c123414a669298e2f1c5a31fc6ed8e21029a036c8cd8db11cea4404105925525324a8c60d8b1727b62b142088dc517d637440ed8dbb1e5a0f5c6908dbca7b74ffc39b8a9d002235546a58c4d1bde3d3c9ed9247272e41246c28d7710ca3b3c3588059236d47c66e791a122494a667168ddb24ae4a8c60d52579ca220343c99256a7b72b142088dc5177a2eec6918dd927b54a8e58b8e2d18fe053464a9275229933ae5a58ceaa34331bc6a991a11f8a12dc77d912898df2de45ba81db1f8a1a3c7fa4efb82e2023c5fc51a196f22dd439b8e9520f644a40c28ff2a0f72de45ba8171011e47fc83d53ff9f8a1a3c92a4dad9de2373c7369124a18343046d6834d158a10446e28ef116f64ffc6e78ee3252a44047168c7f1bb6388406d860704163fb46de8ebd23423bec7168c7f01b62f445e6867d264231bc79992289df7306c6708e6d224a3cbc3978a970742352c6e38efb1aee37b49518451135e46eca018f612696348c28d90f900b23a247be890925314a8e56284111b8a4a8c87a51a1958a10446e28dad069a3bc49ff8dcf252a38b47108607041636f46ed8c7f17a22f348d093ff252a489c6d690c119c20c948f88e2d1bb6348c6ff51f1958a10447788dcf252a38b4710860704163fb46d690c11dc6489c8f88ded18fe2f445e693051c9e36846d151a198364c846d08da3193e3904982529999da4202a01c45125dd39b613092fe98df2b142088dc5254643d2990cbd1179a4c826eacdd518954c167108607260a082a8f8c32519c232cc6bb84d71a9636e43b18f9f1f422e7c92a52cb99c24b2c6bb4dff9ca2429c69d8b4f1a6e4c9415a8fdaa64b24946c68dc70bde4c9474450a799da2fa48fb53ffa18236b41a68ac5082237145e88bcd27fe38b46908dbd0416429c6ff91f1158a10446e28dbd041630e45bd919b18fe05346378b3d167239d464c8c8d163e47840d3934b1cda4bfc9518acf15e6403a736d0f7159e48d28f8cda11b4549d65e88bcd062248a26ffcc3916f6466c63f814d19fe33ec97f92f31cea37fc637906f042d429e7168ac5082237146908dbd041630e45bd919b17a22f348538e7518de36846d14c6f9e5e002c6c68e9518fe31bc691927498df053458b913b229e31e463b81a7269639266398e489bb32f445e68dd89a4338b463f814d17a22f3458b8da11b461a749a6914f034e4d2e5708adf04652b0e680914ea7ff36b41a69317218233fc67d92ff27fe0d3498b8e15162e2b0a9ffcddb1c1a2c5c9ff8ae115be4d2c8348d091a422f445e6821709da424c61e906f1d4208ca690cdff1a4237c46d690c11e5e1cbc81d8d4b0016432c6c68cd924f636c41a68bd1179a49546378bb51e5a398478f8e4d23e24db26ffcadd06a141a69a58e0d24f636c456f8ae11dae30942a4931724e62c0c9298c8d227624ec0a38ec5214641a4829904f109e10346ff90652696383493d8db125fe30e469f8b7b1cda500c7068b571c9a49ec6d88ed725fe48dc5af8eff24aa13a457992990b1a48844d791a0a80744dc57f8de715ee0984a018eff244208848024e6d9dae15247068d331c7e3abc920923719da39b477f4dff9bfe494c9a58e0d24f636c45ab8b4d1c9a3b1c92092371dfe0c9497492549bff34cc71f8eaf246e3bfc92a8dff279a08ca974c2b525d213a45da8b9d1f413b1e762884f028e326476393a9226d49665c99259236946a65c991b49e0f46a47834c3d987a3c1a8e3d187238d36fe6df8f069cb32e4c72c8615189e38d458a8ddb1c2a39448fd8f091b4246e40dc917f169e328c69b91691a4620bc34e8c1b0b6228444068db515aa45644068a1119be480c6c9831f1fb545668ac8dcb186e44cc66d9125182d44ce71a8c231aea481c8994db59cb218546ed91fb1e122c5470a81b922fe328c8b4882f183639445a78d37101a368450885b10d3a348c64d91b918d6313c71a91591b961ab4816859b1b6a337c901873f1b26357c8fc8007152e36949048d749b6b38d46118d75240e44cc6408cdb204a449456c8c16a4432e4c910524ba30e492a733cb930d72372c90690f09fdf2e4c7844c1d983a3c1a76bced71fdd412e733904a97332e4c5cc4ff397263fca83dcb9320f543ee8c390fa9dc73b8c6da4bf997262fe2800cb932001400e5c99002a103)) (q (ReplayFast.packedGroup 6 0x5343b592fb21824bbc96b8ee31bb24e3c8608e2d18fe4bbc96b8ee31bb20534923904aa71f48bc565828716423d2c8a78abd1e093ade7168c7f029a1dac97d90c125fe3bc45bd8db11b9e44046ec8fe915ea3c149178287164245467a58abd229d4b5e97f8c3916f644047f492d720914bbe7168c7f0ed64bec86092ff16f64bbc8a892271c5a31fc0a68d0f25f6430458e8ac508222f445e68b171bb24e5c9798c45224a0dac6698e9f00162a5c85f8c4d1d6e4e3c6f68da11c9e368a977cee325dd437e97f8b7b22023fa421c922ea5df44047f48af5245e0a1c68bce77232a4d2a8a8ce2d18fe053497d90c1163a45047718dd925e644940c28cd91d3e1cbc6a58f051bb211447168c7f01b605346ed8ac5082245449778d169e0b4bfc5798e451d3544be7168c7f25f6430458e8ac508222f445e6818519b23a7c0058a97217e313475b938f1bda393c6d08da2a5f730e45bd90c1163a2b142088dc525fe3bc45de8bbf25f6430456284111b8a4bfc61c8b7b225e3c147168ddb21be348c6ec92751b7a306c10592570c0e487c7108db12202450433c922720920c946708dfea1bf43049b18f04a5f7373c7719295220245047168fe91c422bd49138c7f1bb648bc303876b0cf210e41059049224a3fb487a930f263606249858dbd26e24bec714530b8a0a33644208fe7261530f60d3914e9d372b7c5708232a6c74bfc5798af51c5a31fc0a68b1717a22f348a781a71b424d2c6d18c73201d3c168978b1d25fe492498b922f1e0a4924917912f262e49f461c8b7b163a466c97f8b7924e61edc7708c7f26c64a0c954876b1d7a36c47f6910104162bd433c91cf1cea4dc482481852382336474d4f059e0a49f458b92ff18fe4d8c3b5814d25e644ec99f925319022bd40c293711d364702782cf051c1a492458b8b7917a22f3493d8aed15d6053461e90f31d964d346d54f059b623c1421c92529e0b49249178b1d25fe30e45bd910115c6450457a86791dfe41247138d531272002c79390bd1c6249f45df8bbb1c2612b4801843f09d24d5c7d091c11a360d8417f93711e0a018c12890df1ecd44be58e912f245638b47069249245e3b649158e2d249248bc706912f162e2c7497f8bd12282149c4aa8db1224a39bc93d81851c4e33640a6800b152e0e846c68f17189a42d47839397188a219456186b11072292c72e8cbb1e363eec2ca930d22a93b6677f8ed91e5610e497f4f2ba4a606145238f071cbe44a276cd2ff1db24bfc61c8b7b1e56053493d8db1220219e4824884119b2389c7f38d531c9a24e49c94f2b830a2c5c7788da518722dec7a48db122022b8c6128f2b1d7a41247f68cd91c4e082c54b86071e2e31348f84ed98872494a986cc1120f93c1e5e88bcd1a463c1c972930ca45744bc7708ddb2456181c1058fed1d7a309476c9227264649d460d9257262a1ac49d18e6ea6473b84915860704163fb475e8c25225e3b649138ddb18fe053458b93231dc248ac303820b1fda3af4612912f1db2489c6ed92ff1a364f3460d86b123fe324c6e851ff98fe053458b913aa6474c8c58b9397228236c46228cd5163a2c5c9cb91411b6231141b592ff04c2022c7178e6f262247fa991cc1b192a44ea8ffd1291ac72a5c597cf17189a2b0a8a0d2ff16f644047f49140958721945614e6fa5fe374682591418f0e48ba9e6cddb1ca231fc1d78bd1179a32547538dad9f5e3684754cc9f1b453b66770860704163fb475e8c2518fe05346ed8b171db23aa427b8c1b192a44ea754cee10c0e082c7f68ebd184a3b6463f814d1bb62c5c9a193151836325489d530ba616400a76ccddb24ea306c9b384f7262948ae6ed912f163a4bfc61c8b7b243e38846d891010f0e19e421c9049245630e45bd8e211b62440497f867920921e1c63f814d162e3bc46d2818519b2389c0058a971bbe3c5c6268ed918fe05347788da5177a2eec42091f11a463e2276cd22725063b645de8bbb1a463aa441c8f429db34e5c6c28865158631fc1d78ddb1a1e346c41c86b118ae3b6460d8cbb192a32847dd8d291ed548ae9299227108248ac93a8c1b26ce4c52915cc7f029a2c5c7788da5272e3614669836b2456120c8438db923e148ae4208b171aa12b0e5618f9e9d532ef45dd8f88a25f30e45bd8b1d23362b142088dc525fe3bc46d28bbd177649f487a8e2d041631fc6ed8607029a487c7108db122021e1c33c8439244e412473a930f10823364713818526362a5c2418f17189a47c46918f88a3e3210458b93971b0a21947608ac399762b0c78d50c1a18247c489792951d5247c48979295163e32348608bbf177648ac6d68b1f191a2ef45dd93cd163e32345de8bbb1c1a49ec0a691411ba200446f78f431a4644ea8a0d27d0d1e3f1439b80111aaa37bc7a791411cde470468d892b14962cbc91053cd9b6239b49ff80111bde45047a18eff1a4631fc0a6914c9b5b4c5c63d8db11cda36b49e68dd11ac61cdc8ff89cf26624c8a9e6cc8d163e4c5c7368dad1a1249f49e6934b034e47840a68c7f20d24cf4706522ba3e244bc94a8b1f191a430497f8bd124562ed492a82611b624b1463d8e0d1b7e49ec8a0814d144e120c0648def1a9e36ec7728d231c0e3f92915d1f1225e4a5458f8c8d218248ac61580111bde2ef45dd8f431a462c7c64692551b62383493d814d2299) (q (ReplayFast.packedGroup 6 0x4dc2597d3cd272f36fc91392c4a7ff348c0f78c1b0cfa3a9c6108d291b5a4ffc6224dad8cfa2f445e68daca6c74bfc5bd8bd12202450486f8fe915ea48bc9b18b7b22023fa491792ff163a30e457b8af515e64a1496b8cdd21be466c56284111b8a4e5c96b8b1d1c4e002c85e872f250a33745df8bbb17d6398493084ad1be2384a9cbd2531cea38b41058c7f1bb63fb43b582cb1f264d0c6de9397158a10445df8bbb165e174410c8d5b1a9635549858bc1177616348a5530b9bda3c8c7099371095a38a49ab9260965f4d0c5f58ac5082247bc9b88e28a72f44bc60d53639b7e489c63f8ddb23e2494c3b592330016363494292a1262e2fac8f79371238144be0f783251bfd39be6d88e6ea5074a1466b81851d3d35765c28b7916ea2efc5dd89231aba0a9c3478b989cdf359492953ff851621947d94d499a924ffa9e6d3cd1cdd3c1697f8c390116492a6a2cd4525094b8661c8b7b25c14e1e6489136a3e34b146d892e3963a437c96b8e2724a5430651b9198a52b2de45ba8b989dc32b2c96c91c0a63b49845f8931c95d34a1466e8ae89b5b322c6d64eb7993e390297dd28519ba2ba2911d18b1c4230949115285a50a4bec6d85285a50a3adc7708e2d262e4a548608b1d1de23694571914121be4b5c6128eff24a63af44208a4719b23fb49718f2f0416348c54b8d530c0e3c5c62689391f422e948f852fb9dc238b48608f4916394a167708e2d218249249178e0d029a49ec6d88b1d25ae437c9298cd91d6e4c5c8a08eff10823b14031928525f63bac99e8e3124ea4e1c96c91c09dc33adc8608b1d1de236947708c7f1bb605347829283218244bc91391411dc62c5c860912f244e3a8458e91411b6244947828ee326c64f347378f2f152e2b142088dc51d6e3884303820b272e36f2941d249252a4c5c94192a9245e3af46d88b211fda437c96b820b24a6181c89d8c95190e36143138cd9183636443588b2f152e449a9e6c08b25fd4e5e63f814d1bb64e5c6228627165e346c35893cd18354d8e9198ddaa25f376c9a1912f18fe1dac5bd90c11de24d8c6e78ee31c42440486f92d70c0e3fa4892820b245e3fb494292fb21822c7456284111e5e38c4985938725db4b647144b2f99a62cba9b1cf0526c549d62828fa11f3613a42569002a25f3c1475b8c3916f643048cd8ac5082237146de8df90416181c7108db121be4b5c8978e749e0b376c63f8eb725f6430456284111b8a3bc46918f0524ea3c1463f92851d6e4bec61c8b7b2182466c97f8bd1179a4bb47f6820b0c0e38846d8914121be4b5c9a58af31cea46ec8078b3d18ae4bb47f6820b18722dec860919b0c0e38846d890df1cea4b5c66c91411a4631ec913884125c5315e9418c57183a376c9878cd91a464b8a60ecda1183949d66de93171bf2082c3038e211b62373c63d914125ae4d2c93a92272376306c1929066a5db3b848608ebd184a4bb463d8e212462489c8a08ea11dc638bc93a92e4a5db3b8475e8c251e0a348c6ed8c7f25f6430456284111de24bb45de8ee11d7a30946918ddb218248947708ebd184a348c63f814d1bb6430458e8cd91e863364691884125c53d0e91391411b623b8c93a8c1b0d623bb454b8c4d1b8e3df46658ef71f3e219462252259c5e437c7719275183633843588ea11bfe489a5dece211b62373c8a0934b24ea489c60d91bb1082419a976cd231bb6430497f92d71dc649d460d92ed163a2ef45dd84f71f12489442385ef0e061cf47d08e890b9213a48408f1d19da33547be52eda44e022c7375231a686376a63dcddb218236c48a09343244d419e9658dec9d43098497f4f059a46376c75b90c1158a10446e28ef11e0a348c63f814d1bb64a1475b92fb21822b142088dc51de2369497f8b171d42419c63d8b1718fe05348338d231bb63adc56284111b8a2dec5de8bbb1fd24924918910124ea181c6d88c1b0416311492b8dbd19aa4e840d3904b23c21ac47178f8925da120a63dd22f06d2042463d8d231bb630e45bd8b1d23363bc46d28bbd17763d0c6ed8ee1158a104475e8e29184a49d49138c1b26ce13dc6a881271bbe17bc7d04f439fda082c3038e211b0a36c486f92d71cea334c9198eed0016377c7c488391e8531ee6de9317041649d4913860718364d9c7108d8519aa36c496b83251bfd3c166e78ee3252a38848a090df25ae489c3038e2f041633649878dbd10824b8e5de8bbb25c63bb2942caf525fd3a8663f814d20ce348c6ed8eb721822c7456284111b8a2de46b48ea11b62496c7108c4524ea181c60d820b19aa495c6de928518fe1dac73b5285a45a4e840d3904b23c221943589125250a3cba750cc7f0ed643045bd91011fd239dc9175285952e31346e392851f3d3ade97d90c11d6e49249178acb050e3a8463f876b1cee3c12750d2ff21822bcc75b9295249248bc59092fb15963a8497d8eb7252a4304924922f163a31ec6d8927322a215248a08eff15c6309475e8fed0416181c86f925325ae2c841438acb267e3b140318e76a67f38349398cd91de2369499f90671ce636146c38e27064a358a750d34b1d4215c48379010a2a32c841438acb0ed605348a88f0498f73adc94a90c1249248bc59092fb050e2b2c6878b1d18f62bb45758e0d258a31dc93d92731c8a1dac0a6914f04662af47a54eb79d6e38849538e2d18fe) (ReplayFast.packedGroup 6 0x2b942f78e951b1a4ca42cf8d2303de2bf46b28db11d3a383493b8bd1179a376c9628c1b1d6e36846d152239c5a488c75b90f31b552bf6706927701b630e45bd919b24fa2b142088dc5224a494c73a8db11c5a082c8808ddb1b7a412460d92b1087a3c649a54ae595ca36c4705931f26b62bf47069277092e289c78191251a9e4ca494a8e210c0e082c6ed8e5116323c0c6c98b01188a41d493e9285158a10446e285d1124a36ec85a8dc718de1b546de81f91a923884303820b1fda376c5df8b191e06353c6c9927d250a2b1420882b518664ab46229075004e306c66f8dff223e1d3c2ca8ded1f8e2b4c8394d49a4c234dc6a48e511a6e2c649428c4520ea065460d8cdf19da21f478e8f7e9a93065460d8cdf214d4a567168f4925292b96705931f26b62bf470692770fce036c93e9285158a10446e28c391a7e2dec8808d652092494c7168ddb2336394473a820b1fda2b9494286d51a9238da572cdbd25622b949a58de713e6251c3478f031a9e422c7e38bb51e5a174410c8f5d056a019427492e921064ab483e845b22613d7693e81f9158a10449308d3702763d7468f8fd31f4223a468d92f91bd940561cf901496034a1457dccd1242d3c0e18f8f2d1fb62fa415a900295fb4a1456284111b8a30e45bd8d230b3e07bc57e8dbd1d3a082c6d88d651cea466a9adcac5082230e45bd8e2926b63fb46d8919b0416359473a535b958a1044714935a95fb30e45bd919b15fa2b8c7818c2495fb3af47f6820b0c0e39d46b28e211b612b9693e81f915c24bfc5728afd15f62c049a28232a4ef30e45bd927b234e49da705d27d250a2efc65b8ac50822371495c8a4725ea002c3978d531c62363479389391e9e382c303820b1fda36f471481f9212e382c303820b1fda3af456284111b8a4a1495c8dbd148e4bd40058d8d056a3f6c69181ef1e062b8c6125097a0062d5c5f4901326ca425c7968d2511e61c246f68d2317fa26bc569932b1b62383493d80db239a3d544a38e9a9e0749f45e88bcd1c5a31fc6ed8c1b1d6e36846d14e0ba50a291c97a872f16f22dd4705903ea12f2de45ba903e9c174a1495c8e0b262e291c97a800b1e4e3d3c8e08d531272363474a8e3119ae30e45bd868f030a425c7e38bb515a639849e08f2d200634946918b5726ca3c0c9958e211b614cae93e81f925fe30e45bd910115c641245798af710164cac7b1888106ca4d2c832906b20a627cc4a38e3f24e23d744e28d14a6cb23a49b28f9a9c174a1497f8a4725ea002c6c68e952572335c93e8c3916f638b463f8ddb1c4208fc06d8db12202412492a868f030a3f1c5798bb51cc24f0479688f303de306c7058c97030a4a1497a8d5312722a5c85a8ef11b4a2b148738ac51a3607a47d085c921f1382e75e8df92562382c9a5527d977e2b142088dc521ea082c3038e211b6249545df927d1c5a2b142088dc521ea082c3038e211b6230e45bd919b18fe1dac74c928525fe2bd498d8bbf0d1e2dec93e8ac50822371487a820b0c0e38846d891011872466c8d092e11aca41249138e751a8a4a0c87b800b1d2a4acc5df92831aa606149428cd724fa38b452392ff158a10446e290f50416181c5798c7f047e376c74c8ebd1de236947308e652782357c85a88f3223e07bc60d843d192e439a98dd21f22824b5c86f92271cea291c9b0931b21ee4d4c56dd3711c51357669181ef18363a9c6d652b3976a3f1a873cfb119fa3fec2e490e721f24acc54a8d84a3432efc93e8e2d158a10446e290f5041630e45bd919b1bb64a1466e886d267646849a18e751cda489a5dfcbbf17d637c46ae4f3595c246ec16589af1e6a2b6c11980db213a146c7b2509d8596393c4d78f351662345484e81be9d3b2b142088dc51b7a3a726b4cac5082237b49ad4e6fa72e489c737539797a24e5a574d2ff16f22ba46b44bbf963a4a145df8bbb26c636c45f58b2f1da233747988b1d250a4d8c6d88beb165e3b447c78f93068e17241b08c4b01221a0c6e98d8d08323a0c93a896124c13e4e66e8f931c1a496c6ed8e2d262e4aa49114f31a24a389c730800b0e5e498485e84ad1be2384a7c7d28519ba07bc43d83251e5a429c2e8932524c14aa67168e0d25d64aa47168e0d24f62b145dd8e210c0e082c7f68ebd21f23e3c01082cb17a23cc48798daa9f1f48842c682211f1e08dc5a98b511f423e6c27484ad24794bae94d92a8a4b74a1466e8f9324b64d0c89792eb068e17241b08dd524e944be9a1928519ba44ba93ac5c906c23e82768cb2f26c636c458e92ff16f235a47688beb250a335c9418a471cc21cbc54b8d531c622ebc93090b1127249d425693651fa64dbc25e8fe09da34494574c4391396412c91652eb958a10446e28e2d1c42181c1058dbd1bb6306c9908c911fda3af4706927b075e43e401092eb15d230ca975ce0d24f60ebc56284111b8a38b46ed8e211ca2306c3038d37041606547f68dbd1d7a4c849754ae9804e4b9a597d3631b622f4459793631b622fac706927b075e4a1458e8ac50822371466e8ae91da238b49138ddb1c423a8472886071c5e082c713818524664c6c6de8a97063e3c5c9ff8f2c9da34d8c6d8928515d22fac706927b01b61dac58e92ff177e2eec92492c5262e48bc77f8527224a389c00583a1217a363483d8f2d23de348c0f791c1244619f4768892315a6)))) (q (q (ReplayFast.packedGroup 6 0x4b5c6d88ae9224a4a0c0058d651de1460693082b509d2420c8c0828b0b2a4d24898845b1f4146069708b1d26c24b5c6d88ae9224a4a0c00590bf1c064a1466b939d23014d869708b1d26c22dec6d893971d4235945bd8db125c22c749b093971d424494941800b1de24a1478181ef1a462dec6d891411d3a4b8458e8bbf26c24e5c750912525062a5c85a8f170e5e40ec6a583a1030a49ec06d911d24c20ad496982b5250a3c0c0f7914125c22c745bd8db126c24e5c750912525062a5c85890b5189a38c46a9818519ba2e8c7308bb11b3e12541458e5d20114b4e84192d3250a337493e8bd117822eec5cd8595280635a46598db71f5a05d465e92fc9e074b8458e8b7b1b624d849cb8ea1224a4a0c7188f02a2834b8458e8b7b1b624d849cb8ea1224a4a0c0058e0315ea4a125bdd36124f64b849428b7b2202450486f8fe9244e3bfc929922f23e24da40058e0325fe4c5c57ac59f21814bfe97f8af50ed6345c93e527b9c1a4b845e88c7f24f636fc6d89140a6c34a1466e8e0d25c249f45df9361187238b49249317245e0a1c5658ee103de21ec1928b7925961dac52b92210a9249ec82790731b6234cc9718ced18213b865df92e1187238b4924922f24fa2b2c9429361262e0a1c97f8ee116b2273c5bc876b0de2295c76b8e3f209e2d3457b843b037241ba770d27d25c230e47169249245e2c74770928526c230e4716931725c22c74706927d25fe1dac3ae8a570a92385c726909520a639cc9f18af315ee494c7918185244223a467a8d889dc33b845bc81270cae3ad44b08f272001304654b8dc71ef92de693e92e1187238b4924922f163a3b8409386571d6a3c9c5bc52d3a5a6019454b83a11aa642d460890829873376c9a18e5118fe289c3b5928526c230e45bd92e1163a466c93e8ac5082237148978c1b18de4a146ed912f2686394466e92e1163a2f447788d3b169e34dc15a84e900ca2dd465982211f4246cc28282371b7242d49a84b75a5c24a145df936118fe376c9a1912f18363bc469d8b1d16ea4a0c7288b4f1a6e0ad479393571b1a3f6c6918de9163a01942748a3520763cf43b18c751f4137a688d9285177e376c9a18d8d1ca23bc469d8b4f1a6e0ad47ef8bb11fb6348c79392e1163a4d5c03284e916ea4a0c8618e03225e306c63f80db26c22b147e98237127242d46f48f3d18ea30bc24a921f24fa2b2c3b58ac508224b647148c531bf211ec25c8f34a43f185c90f8b9b0c0e312c8db820a985f4a145e88c2f1b520a2c9a74c6f80164a0c6378bf31a6e2de409393e31c5e39d490f820b15963fb456d8dbca7c732440ca8eae96f34b8458e8c6f17d2338c2f7928519ba32dc5bc8fa11fa6300c9f18b1d250a2efc65b831f0ba236ec6c99117208215343198377251230ba9f1cfdf11e60ba44048ff710ca07c41c18c2f1ffe45b439f4c6f8bde1b4c5df8c6f200131d66948c9d24fa2d3464d83af18722dec8cd8bbf1a3630847b5802718ea38bc73a921f04162b2c9f18fb49de32efc9708cb11b1a4a1465b8ce317d2404c38490cc96eb354c49c872f20762efc9308c6f89d23e847e9822122354b8694292e110da33745df8c6f16ea36c457192e1250a3bc46d292550d1e4bec7368b19244e3bfc6128c7f1bb63af45138e511fda082c3038bf91a5a495c83a8c1b1b0a32441b5828b10ca3abc7468d37075a302c83e4bf9a5c22efc9428cdd267531be99d8c6f139e25845fc52fba5fe2dd46d88af715e6495494292e110da4bec93e919925fe2dd46d88af724aa4b8497d8f7b18722dec8cd927d158a10446e28d2d20f6494c73a8e2d041631fc6ed8dbd136e0ebc72892571836114433e9109264230847b88c3327d53dee94292e119ba2efc99d5199a44e3bfc929931718fe376c941907b0596002c701919903de397460d8f23244140266089009173e1a947bd8ece9cbb4a1497a800b1c0630bc4798a97216a1cbc5bc917d22da38c40c28bb919ba32dc5e88cb31cba33345cf834719ea455c804926096eb38345bc8b7524f6289c7a48efb1a5a4a14970886d163241d4622828b1d1a37d46374efb9aca449477d8ff49e934e5c97f8261250a4b8497d8e9d10da2de45ba912525ea002c3978e03207e35747a44c1197a230449a78ffaa5c34b846d88e0b272e49dc892928525723a7497592f50016380c98f8e2d1bb6335c706927b01b63c140c28f33257a485c60d8d230cfa2f32799ce0b25c236c49cb9277224a4a1495c8e9d25d64bd498f8e2d1bb638c4706927b075e31147998e2d1bb6394475393211b593cce60d81ef1e052f3693e8bd1179a3ccc9144d5d9c5a376c728928519ae383493d83af22fa44846ae8c44a5c3382c975927d250a3bc46d28c3916f6440457192e12092489c77f8e6f184a31fc6ed8cd725724bd475e80db262e002c7f692b11c063c9c105934b0c0e3d3c8e089f3128e2c0493e92851a4607bc78c843d18352c06580911f1b0a340480a52eba5d64e5c93b8d651e094bae6d892e11dfe39bc9198dda9acb449483dd07b07424a0a93bc26125fd382e5bc8b751c16383493b9343139e25846ed8bf91c5a3fd49298d6525d636c298fcae3184a3af47f6820b0c0e388293bce0b1c1a49dc98f935b24fa4a145e88ae50bde3a546c693291a46167c0f78afd1aca36c474e92231c164c7c9ad927d250a) (q (ReplayFast.packedGroup 6 0x32a439e4ddd963a49448e48ead064a37749aa4e3f829a3b5c77e8e0d1276385c71f8b0b214648e4a00814d247638545c980c122d643c2817ce211b4a373c6c293550216380c39e8e88a47350048518b191616053470a8ed7127638fc7068e171dfa2e4c76290e9247250040a68e152146383470b8b9304c243c417690f30b6211845088fdb28024a140a68e151c1a385c8518b9304c243c4176905716163b5c8d484111b8a37243038e211b6217444928dc71d120c9490a91c8a47348ec8b590f1246e48e463c8c77205e2c4480f523b9c2a1184879516ba50a0bb40a68e1520ae3b5c8d484111b8a37243038e2125aa0ad487985b11fb60c7c4928d931b8e480c7448dcf064a45aa9f2d3e521fd45ae87f8c3aa2334b546d891011a7e412492890ff15d2373c7019202a06331e45ad9136961b21b476950a39632053476b893b1c7e3834762884f0a92428c0a38c99248239cc83a8c91193a4ff48b98af315ee41745869030967f4f7c8e552d599c2337c735cc3b1b9e43fa585d401029a385476b893b1c7e2e4c4e58b0b19462cc46d14b0b829a3b5c49d8e3f18b6323c762884f028e24ec64c93ed25be45cc5af905d1616407a805c461273d3bf6a0092851dfa053470a8ed7235210446e28dc90c0e38846d8905727be428c8148fc91726402c8788e0d1d8a213c73592d51c2e323458f913f1a5a490449d8e3f1692328c87985b108c22cfc8e48ab322312cfe0a68e151dae46a42088dc520ae428c1928b3f1d1236f439e869d1b1a45ac0dc926c9cd74a14a00814d1c2a2e4c80590f11dfa4f7c8798ed7235210446e28dc90c0e38846d88e0d20ae3b144278549139647247359401250a3bf40a68e151dae46a42088dc51b92181c7108db120ae4f7c4e591c915ee2e4c80590f1214640a48798e0d0a9243a45f98d331692328c8178d2d24820c94230923a9cd7385c72693e31ce633841928461214d48ee508923aa017323458f8e0d04c248e277ed401029a38546468b1f1726383477e92851a7e053470a90a3205243cc82b8ed7235210446e28dc90c0e38846d89101191a2c7c70690e9127a3b14427854915ba379c90a857520162d647908e4d139641246ed92411ce644dc64f831116da3e1a805d285029a385482b8d3f1dae46a42088dc51b92181c7108db115ba379c90a8b91171e32a4851902922023834874893b1c2e38fc2748b491946402c57b89cb205e41245749240a017053470a90f3191a2c7c7068ec5109e44fc89a8d2d2482341c50885b120153bf687882612471376e1358ced19c20c945ef4b319c2a2f2c87953df97222e3c9ef5119991a2c0c762884f028e32644e58c5b27da45c482e52139726484c879518b97e6385c70651dd811649125a8cb51221238548d44b53a4b248f65a88b53247945d65f481711e593f76676873d17d2338c3dd8f7d1efe1ac45f08821221e3f747ff8219171645d27d3c91105aa3e9a71ece3d23ba306c8c591a895b31f3c6318e329fdf50045e58da31fde310c5c94c6d890a49845f481711fb13b2e77b8d84a76b2b1c9da533b99ba4cea883c88f116e441a76accfb1a4e3b52613cac7184d4b0664f81b925814a4e5649292968f2c645a3535599ba4d5277ccef91d953e166368f84a2bb31b48ae517395b245ca8b6cb8b22d92e0e5c191189a232e0c6884d1596623452879ce3d1bb643ca5c9cddb0c294abe71092aea46b2c5c91a53658a0a4d92992c2ed2649429e3c990a6a1b3154c86c4e4786d6391a823cb93208d4a4e63192929647117459153098c224c22885c34d22154b6656592d8a6b32b2c9ac538d99a64e329bfcb4d26fd497e21c925ea35733548d55075963241d28f4cac723d139e673c8e189a6b2b4469a536f8f264dba8f0cb1f23c1472e9f991caa22b3bf488a4b3fa50a1ac44068b3f17ce0ad47ed85d1124a41146e3900c967f4a1467086b1101a4e7c59f90d91cd540362d88e88967f203410c81c11fba303c744539f901a28442d88fdd1b1e3a228e8c69d1c814e5ea008e1918fe05345e98bcf192a36846d18311229948ee9928fdaa5072eac5d486170d1e4a0c5d18e8b19f2386463f8a27029a311c3039057247634ac9cb8ef723a236946ba8d85273e39d464691e1201a2cfa8e8d4012506386463f876b1a7a460c6238b771fd63fa49168ac91f6e19e421c8787209246948e8832505da467c7d08d6d1ce94e5e9418e1918fe1dac62386071c4234f45bb8dcf272e3fac7f4922d08722b247db523ba80248ec82b8c1b1c3231fc513814d1ca2311c3038e211a7a2ddc58c91971922378489b80a92272373c7f584391fd22b7c766523ba0ae306c70c8c7f029a2f4c5e79397192a48ec89d5283988e181c7108d3d16ee2c5c58d8dcf245a3fac7f45397a50a386463f876b1c6a10446e28c470c0e388469e8b77237e373c7048e751fd63fb474f8fe91c52002c9168d8d15924b6474290f4a33f38648cf8d969acb0bb419284e91f412ba6176832509d217bc7d053cd959203043c39016a0f341e48408ced22a949469288d3ea5af2e245c58f1aa3cf34e48f38feea6c334e430a8d3b1bb52c7656e8e211b9e34ba970ce2b1de54a4669392909c7b38f4a00d401250b4a149708b1d26c24b5c9e68ae91b6244946b2939719ae4a0c0c2872f152e0e846a990ad127246049708b1d26c2) (ReplayFast.packedGroup 6 0xc7c5df8dbd27fa456a82ace1521e5383ea00928524f63bc42088dc5177e36f49fe8afb1632326487a8e1520ae37243038e211b622b7c8808fe9172638345708d4f1d3a383c82a8439160e2f2c9018da31902337c66e8c6b248244fc19a85031d4a472c6d28d8523923a4c5648c5b1df23edc62c882716823b22583ce1521e5383e36a8b851e7e16546c55055a50a385482b8e9d1de210446e28dc90c0e38846d89196a7fb38540cc90f2a6e70a5c87952af963238fc8ec4bbfa50a500470a90571de210446e28dc90c0e388456f8bbf25ce2c6493d8fed172638345648439255e472c6d2937327da36149fe8c271dfa415452b93711eae3edc714888f1306195c878913d267a490491d92aca7fb4a14a008e151de210446e28dc90c0e4abc8e58da5177e4b9c21c90571c4236c456f8b1926e64fb46c28ac924f643d48808fe9172638345708ed70a923be42e18fb70de21d7452b93fd1c1e272c5834e0f9ce64f7c66a8e0f1a5a48dc8a190f1124a0c9491d8dc7214e4cb4744505598c210e45648e0d20aa38947a390591c1e2d7c91b9146a65b43cc943c5b11c99383e52b86f11632326476b913f227a4a1c7075373a50a0cd475285031592385482b8ef1082237146e486071c4236c48808fe915c24dca957d285177e4b9c21c8ac916323bc42088dc524f643d470a90571b92181c7108db115be44047f48ae1242a17448a192af066a140c7529372a55f4a1470a8ef1082237146e4860720ae428c69f90ff242a1cfc58c8e0d0a924abc89f53739e8e3edc2e18ef8a2873834696924117d648ec79652e7a50a385482b8ef1082237146e486071c4236c48808fe91d5a465c58592d3972248b45574bbfa50a3bc42088dc524f643d45c28d0f1b92181c70a8e0d20ae15245f58bbf063e17446c68d931a9e40d481b8d5b207647e495792d325ce49ec5df831f1a9e174481b8d5b1de210446e290f517d62e148a18ef10822371493d90f526e616345df85d1206a343c5988ce6a287248c8d68d10a5cf4b9c68889230b9e145c8a15373a50a500470a8e0d267a49ec6878bbf1b1a0c7c6a790570ba240d481b8d5b0a9247e477884111b8a37243038d93255e4b4c7268d330bde43d45f58b8517261d142e78d0b1a2224747ea8d1b26e64cb43a78da31ce6490464f8b49105e4b0c7d753739662339a961cf530ecd4b4ea008ef10822371487a8beb170a38545c98e0d23164b4c77884111b8a43d45f58b851fda383491b82611d5e429404e92e71c524b0c68887fd26e6173a969d0f1267a12b48af874519e633d467352e7970a46b25dfd4011de210446e2927b21ea2fac5c28d0f16323fb470a8b931c1a2efc878923725ce4a1470a8b8520ae3bc42088dc51b92181c7108db124a248543478a9d1f8d4b9e851826125ce462c96981011a3a2ffc33b913d25a237b485292c30b2e02747ad52d3a50a3bc42088dc51b92181c13091cb1c1a48dc58c85492316040489e884f214a438c04e92d319224abc739936f0e7d4b4e9428e1523163bc42088dc521ea2fac6878fed1b92181c7108db11c1a415c2a492d328022fac70a8b931c1a152481b8d5b26de1d142e78e731a2219f48f98d2317b63aa47d752d38aea4b4c68d89cd0cfa165c8e48e731bda48ec678879320454b4e7f68ef108224b4c8f98e2925864dd2973ce0d246e152472682b51e8248ec7398c91227e4b9c871884ea5cf38342a48e4d1a660ad47a08d23247639cc33e92e6a5a738342a48d23247639cc88ecfaf193e4d2293dd2851c2a415c55a8d7d1a264f725dfce151c1a4cf477884111b8a43d45f58fdf090a43ca74ed28517222e3c84652ab8f264aaa8a0ce0d011e3ca2711c58d1c453c0e71f92f29d43209c8839020a3cf2dec8f35213a42650025bdd4011886484a9a4d4011c2a2cc45c98da29de3385476b91a8a387221c894533990820d346b38f2f26722df43978a97207e31345c48ecea7bf44048248c3b27be470a99cd1811f422e8c5d293391f8946063b192852429468e8d19400a15b4a146e44de199622eac5d390cca32f3ab492891c7203d35b67cd85051c62407280fcb77245a34f28e2cda1188634e2585cb8f1b6736cc928516ba50a38248cd8fc8a1272d647268e0ca0274a145f58961095a457c6c690cf1e5a2f748094efd9b9e2c7487f8b91171e34fc9ee53d1a50a1cfc1d690411caa2e0496b903ca1472e445c793dc9c7f5004942814d0a9238547068e3f1d8a213c9f18e73214648ec5ac8e4d17d22e4c49d8ed727a243c46968ced02022c6482b91a9082237146e486071c4236c48808efd212645ac9429401029a152470a8e0d1c7e3b1442793e31ce6428c91d8b9312763b5c9e890f11a5a2d647268ced20ae46a42088dc51b92181c7108db122023bf44e5843925aa37745c88b8f161641248e28aaea2d73c846b08c8118ee45ac564901b1a3a4db42ba8f7d064a41249ef91c8a2d74a140a6923b1c2a3b5c8d484111b8a37243038e211b62415c6ee8b91171e2c2c91ccdb1220241248e28aaea14705342a48e0d1c7e3b1442793e31ce6040458c8eaf227a3204647923b250a50040a68e151c1a38fc5ac8e4d17260984878826b087233b482b8ed7235210446e28dc90c0e38846d891011dfa37745c88b8f161641248e28aae96174a145c78b91029a385482b83251efa))) (q (ReplayFast.packedGroup 6 0x8458b90f127be3e1477e50099c624d92712d1411c2a3bc42088dc51b92181c7108db120ae320464a8c9719163bf49ef82971c4a36946c28547223e4dd66c9831f1bef0a5c2428fd89e532d2c79451f79de210446e28e1520ae30fc6fb91f696cb3ebc5b28f6a9cbb397470a8e0d172619f4878933d004212e421e8d1b17d24dd466090091c2a415c5d890ff1a7e2cfa72ece151c1a2e4c33e90f1267a008425c843d1a362fa482b8ef108223e1482f8bb31fda37b447490b10ec638547068b930cfa43c499e8d1b1f353e1665b8e0d267a2fa466e8f851fda49ea7c2cce31de210446f68f1319ea23a48588cb322c2458c0bf8ccd17163e140238f9ea0133bc48048fed17663f749d393faa013334c2088ded1e2642c4659804702fe3e7a5d8cef1082237146e486071c4236946e78c3f1b0a38fc7874cc19a1e385477884111b8a372482b8c3b20be43fc6608e74a6eb38547068b930cfa43c499e84b9087a2fa49ba8e151de2104482b8eed0e5e42c46f68fed22d542c667a88e922dd4dd670a8ef1082237146e486071c4236c482b8cd927bd3ef677884111b8a37243038e1520ae336466793e49e53327c0dc8f529d532cac75492f30d564d2464f8f531f5e3ca454c8c5b1f79408e64f83bb1ea53aa663593489c4b385482b8f2f23f21cba952d28525494e569429394a43b4874a004df7a50a37da61fd285187d4e2e942938a9a274a146895385a50a4e1290ad2852429482e942920a9b333664a00508da50a4232780d2851e0143c687894009f974694a004dc9a50a3722822d2852089433e94290cea1734a1485c4ff1a50a3fc276acda3280132a69428ca89e174a14785503da50a40f25d9d2851c113f769428ea2a3ef369485191ca9d4b4edc928514397e245ba9fec18522512f6e8b69042977f38543dd90f2968323d47b44cc1a50a3bc42088dc51b92181c7108dcf19824e9a62cc9bf1e894f969f28c3aa0ab2fac15a8f409e5341747c38a0122e54aae9558e0ca73320bc9a44cc1a50a3bc42088dc51b92181c7108da51b9e35d46608dbd1c112ca6a008ef1082238545c98325026a43c46f6826106422ca29d3ce3f191a44ea88ec26b26d9330634e9348a5e74a1477884111b8a385482b92f319824a14a00911d1c2a2e4c9d390f10a9238349cc8d331e52415492890571de210446e28dc90c0e388462c911d1c2a4dca62ccefd19264edc874893d247639cc64e8c58998330fc6fb8da52587428c8e5511da50a385470693991c9a3bc42088dc524f643d46e486071c42415c88e8efd19ae4b0a88ed4011c2a2e4c9d390f10a9238349cc8d331c9a3ca482a92511de210446e2927b21ea324c9db90e9127a2cc46d18ca32586336c7398c5994de02347d753a79c1a4e64726853d1de210446e2927b21ea10fc894800b1b1a3a0a9ccd28528023ca482a92511de210446e2927b21ea385482b8dc90c0e38845c9918b17e24e6477e8c93274e2e149db90e9127a316494294011c2a415c77884111b8a37243038e2120aa494479493991dfa4edc874893d1926462c5c98e0d0a92336c739911d250a33146608ef10822371493d90f520aa385482b8dc90c0e38849cc8efd274e2e145f88bb90a6612b48af8e95219a0ddc7e3511da1e202344c2911c98b331645a090f10a6612b47f38eed00161cbc8628bbf22de2f6c4b293fc98b33bc42088dc524f643d462c8eeb1c192d0670685492692451c91d8e72a28f02344c28c9f1f5d4ede6498b172275360665c8d80a74f4a149288ef10822371470a90571b92181c7108db115be44047f48ae125ce4e9c9db8ef8a73349ec70a90f31de210446e290f5052e4e62794d2851de210446e2927b21ea38546e486071c42383482b8f29250a348c70a8ef1082237146e486071c42415c8a38efd19ae4b0a794ce4d1e522d048a18efc9e5350049428d2320aa3bc42088dc524f643d470a8dc90c0e38845c98e0d20ae15245f98bf1166243cc6d191431dfa1a741888f291b7a39cc8098ea5090a457c66d838b0e7a3f6433b91f727823f747bf85d104321b940c284b717662f9481b8d5b1aaa3ce49c58ed51f9638927add20321e54b0e5f59141160d451e6918e0d0a922fac8a08b0719b639cc7a3c311269138960bb932d9a22248a8a1cd231de210446e2927b21ea4e6666b8bf1228231649cc912a9683500470a8b931c1a15246798ced1b460c447394c599d4a002a9ccc80907924e647ec52c997de33bc9644e939c2a262c8794ea5a2822fac70a8d8d1fb212148794b07856a480472f8fd89b031cbc6c08e0f970e2e2c82151e3a40635c47ec50559c1a41549e38f291e5d4ff61238ce6977f42f43a25055a4f63bc42088dc50016363487a8e1521e62fac8a084851fbd389e94292150e5e389a979d2851de210446e2927b21ea385482b8dc90c0e38849798efd20aa364c18f8bbf1b7a4ff48ad90f2a4a34a1470a90571de210446e28dc90c0e38846d891012392412485152f3a50a323493d8ef1082237145df8dbd163238fc87a8e1520ae37243038e211b622b7c8808fe91c1a2b842a492f31dee44e4957934921e6348c68080a91df20c447398beb090a456c18f85d1124a3a7481b8d5b23f249448f18da51d5a36145c28cd5104242ec4898d11124603ec853939f1c99415682a8ef10822371493d90f51c1e) (q (ReplayFast.packedGroup 6 0x36f477e8cf512562efc51b8cb719ba448439f8e03242a410c4418b8b22ba3e7481f886702ba2df49e852419c1a490470a8b9321e240649798ad115ba4dfc77884111b8a37243038e0d20ae3b5c2a4923b232637dc6309325213e272c82c8d1d0c9e424c69987630ba222442ba8bf317d233b47448f7d1fb22f8466a8cdf1c562c742e48fd4a64b4dfc70a8b9321e2464c71f90571de210446e28dc90c0e388499292d51dee4f92920d24120a1424e70692f30a923474327936f1a6537de9bf8e15172643c48c990191c7e2b7c82b8ef1082237146e486071c4236c48808fe915c245ac77c90531fda37dc91d901925e62b4477884111c1a15244e58c5b1a6a41646f6864f19e234cc7be8be9212537de6fb8c8d255d424e8588574a327385477884111b8a37243038e211b62415c97983250e9e45ac9ef8fed139634d46f65325a4764aac70a8e0d214e43cc7268a11264a3f6a829cae115be385482b8ef1082237146e486071c4236c48808fe91df2338466f93df27423bf2828d2f320a22d2c9a450519652152470a8e0d1ce62e4c878937f20a2414c979919321264e6484c8bd12732213c87190e1028232449bf93490622327c7548f8697a32f446418cf31daa307c54c8ad918c63f8a5e8d09325e62b445e884ad198238548498be919c64e649bf8b1919323bc42088dc5172632dc9c2831f0ba2364c59890f31daa0a5c4bd8c6b1b163b24582908f22221b546de927aa32738349798ed72316418432791929e1b2e0c7864ddd99222c6471f9349062244ea80dc65725593f8e2a78d151fc52f465f48e0d267a45bc2e88cc1270b2fa470a8e0d267a43cc14b84851fb1330670a8ef1082237146e486071c42415c77e5099a1264bcc3e79399183f2fa4706933d1de210446e2927b1fda36f46f68bbf216217447964b298a9238347398c9126fe2c649798ed727c644fc8308b4d193a2bdc82d4c85895a450a80cce0d05da09ac72653e59de210446e28dc90c0e385482b8ce119aa4f929bfc5031c2a4dfc80c93ed21e62bcc21c89cb190a0f8470a8e0d24822e4c91b90f11a5a2c6471f8ef71651406670a8e0d26fe490491d8b93246e43c46968b191de210446e28dc90c0e388482b90191c1a4dfc9208c1f246e34ac30f8503163238fc9798c8d2132340c70a8e0d248248ec5c9923721e234b44e586f719822bcc4e58c8d1a062f449c24cc19c9a33b45f48cc1064a33847be873d1b1a3f6424290f2998348ec6848e1520ae3bc42088dc51b92181c660905f23ea2ecc6d28dbd1b0a13dc66a90a6a1333c8489a8edd169a193c89c8b0325e62b4456f8b191932385482b8ef1082237146e486071c4236c48808fe915c2069c5158ef92132318480d5019a032272c21c86f715e6296c96a8ddd1c9a4e1488c90f2a03338547069241172648dc8788d2d203243cc91d8c8f1902494470a8ef1082237146e486071c42415c943873d1c06480c77e50199c2a38349208c1f24762e4c91b90f11a5634b4979861f0f6a140c64c8ef1082237146e486071c42415c7908edd0c9e2d6c8b58efd1fda337c80c8c5b18c649446f6832519e23df439e8e031eb5406670a92f315a22e4c80c901b22e6426c6358ed521b2385477884111b8a37243038e211b62415c68d83251cf64f7a594d23b1c2a3bc42088dc51b92181c7108e0d20ae4b546ee8e4d270a446688c90a2a50f0c947068ddb250e3a226fbce151de210446e28dc90c0e38846d88e0d20ae4f7c77e90f31bee385482b8ef1082237146e486071c4236c49ef83251dfa48ec2d88e8916521cf26fbce4d17d2376c39e8d8d1bed2ca67018bb0a70b48ec9798ad11c2a3bc42088dc51b92181c7108db120ae4e148e48fed16524c947ed8a1121e54dfe56f85031932385477884111b8a37243038e211b622e4c706905725e6152483a932f21e24dfc4e5843915ee2bcc93e8eaf2316385c6998b3f24fa2bcc57b8adf1632326470692f30a9246047398c9d1bae45e48548c6b26912cfe8e5919723922cfc56f92f3193a375c8bc90a918d64d2259fce7305da0c9459f8ef1082237146e486071a063a4c8174b3f963a2c0c59f8ca326912cfe6eb9179215146064e58ef1082237146e48607230236946c28bd11d26042c1768e151de210446e28dc90c0e38846d89057167e3a2419293dea303385482b90ff1a7e428a5e8c2ed09d2272c6848e1520ae3bc42088dc517a236946ba8bb32302385482b83251a5d46066608dbd09ee46047d04bd19c2a415c87f8d3f214534be74e85051f4149f621c89cb15ba385470690570a9232446468e7324fa15247068c911ce6323464084391396377293ece4d24fa43fc6978d3f214549f61768e151de210446e28dc90c0e38846d890571b4a373c6c28e93021649f439e8e03167e465c9aa91c8a4fb385477884111b8a37243038e211b62415c744832527bd2cfe5c78b9119521cf291ccdb9000d37761358ced1c2a3bc42088dc51b92181c7108db120ae48ec6ee8b91171e48e41928f7d19521cf29bfcb191c1a4bcc2a4913f227a4dfc080918b1a654cbe9798ed7140a09849974bb199be480a7c2ccdb240139761c08f2ca733424c5f4934925e606e464f939916963d4c28193e30ece385487990931de210446e28dc90c0e38846d88b9320ae47dc7128b651cba346c33e843d0972) (ReplayFast.packedGroup 6 0x311c73a8ea31d72365c7f68a5921a6500470c8c55186631dc63f8d3d16ee2ea49f98e3b053a380c6c68e8d245a4f3474191a4a1a738ec43290f521a63fec31592eca7332b249b84f29856a38d42088dc5184646fc61f8bb30a7a43d49368beb063e4f047188b30a72f2c5c9cb5155975a2f4c5d4827f18823c6c05791549663415c98793fd19ae333c82b8c470c0e388470a814d239636946e78ef71b09417e82f8fd89e8f2f4c5e78efd862245da8a0ce4d056a002c6c68fdaa4f7335466f919e9f573e1466d8a971b8e3eaa8bbcda11da934569978acf157246ec6398ded23ce10429eecacb12ee3d5a8eccb1b23b1344e55a8d7d1a264f72812ce29252236f257fcaff227d4b0e67081351ef92bfe57f9136955f1e4c40692609d9b3b3455750ffa1fe34fc96152bb84fe4aea5ebcbd71b0139de56582871ced3db62d882ed1d114aae5f78737153a076c6dd8e832102258495552f19b4a4cbc0a68e2125e1326e997814d162e325489c4eeba65e289c58c8c8f1396405c5af913ea5e733540858f7ea31f2e445c78ca897032e045be90409c9b14f48944d1999ae4e6c1e4912aa7872fb495593c29de337142088d1b06c221f41378de315c634e47788e3d1a3220bc8de8e4d1692483a68ccdc50822346c1b0887d04de378c5718d391b4246a472885351c6a3c2c3038e211b6234648c78dc50822346c1b0887d04de378c57191a90a6a346478586071c424bcc775518fa41e34dc9ef8d3b268638f46538ef1075e325c62f8b65253a348c1888d1d17d2181c7788a271c6a12149f18fd9063e17446c98e3122de33149018c23163a35d49fe8e749a332b8c69c8e3d194e31ac68c8ef1075e0b2c11f8b3d231e39347778c9718be483c5af8adf1ed6326c7b68d15204946f6460882f2379345668a81bf22ee19d47d852f398be0ab494e4d579aae3f4a775ce351b624f7a726cae31a7236848d493431ca234dc71e8ca71de20ebc71a8b651916325c64a93df090a36c47718c45052e4ab28c7ce3511823c2c8c793dea47747148794fd5939e3a0c6ab8fd4a55733cc256916e9ce73bc48f392c11c79396e5c88b8f1cb534ce31e91c521e547de710932f029a36946e78f0f1b094fb69978a2727d94cbe99791f71a66363473992ab247638347ed9175056a3932699ce731c1a002c6998cdb1dd534ce99791f6a693333454b4e738a9238547068e73269234cc9798b4d265e2b7c82b8ef1082237146e486071c4236c48808fe917262b8493d91f722823bf47068e4d22823854879829723153bf677e8b171e8e2cc476a8f291b7a4e640a38ec52046018c77c8f5318b6494456892e715e6418a7a9c5491c2a38349a48d33193a2e4c5988ed51e8e4bcc5a69399028e3d4c6858ae115be415c77884111b8a37243038e211b6244047f490231df243a431b927b162e3ca46de8bbf1c9a43cc5088c9516064cbc8fb91411fda326c82e91671b8638545c98b311daa38349a48b171e5239348798a1124f63bc42088dc51b7a2efc99791f7228238349a48e4d278e002c6c68fda9b8749441cf8fb11a3607a478984dd1b863f6a973d2f3169a38545c990570c9e4b9c82d933914de43c29cccf47192a2c5c89d4f299e8e32549798f29028e45328c5ccd72402350c901537597d24dd29a4d32f23ee385487991412692462c6918be91c1a12147ec831f1c623baa8f1c48523c54d2670a918b1e8e3bc42088dc51b92181c71090572692335c77e5349a65e47da8c5d2f323162d2c9a4518b9c2a462c9cc8be91de210446e28b9320ae2ca48a0916b1fda36f45df92411bda43cc2428e6b1c2a462c5948fbd1c2a3bc42088dc51b92181c7108db120ae335c66c8efd27be3a949a391469f7b26145c993991de210446e2905722d636f47f692411bda3ef476a8c9f17d243cc7128bbf228212147ec831f0ba2364c71891f91b4a38548a08ef1082237146e486071c42415c89592031b0e3bf45008f0f268e3e1a735cfd921e242c42e85241a48238545c992f319422cc476a8a991ea5417e6c6915e9f7b33cc8a08be9177e26fc7a285d11e592ca699791f6a48338548c5932f1de210446e28dc91726415c0a38767248243c48a38b291f7a30fc73a905f19a633746cb8f0f18452ca68c5939916513ef670a8ef1082237146e486071c42415c7de8cd719b23c3c7354b299de210446e2927b1b7a2ca45df8e0d1dd6002c6c69174a28f325c8a39348a48349ec3b381471c2a462c9cc932f1de210446e28dc920ae3fb46de9241267a4edc7878fbd1cea2edc82f5241a3164e6477884111b8a36f45df8b2922ea0c7c7189240a67b2efc99791f719023854706933d17d2462c77884111b8a37243038e2120ae45d466b8cd90ba2373c85890ff1bda30ec1758ca116c949067758e0c96534cbc8fb505b993a416a76bc00b1dd93eae7be8c071f554cbe9978ed716524aac91d8e151c1a490491b937f1c7e3bc42088dc51b92181c7108db120ae4bcc2a490a515a2098482c8d3518fa316c6308dd727be45ac8298d331fda2fa46768ded026a3df439e8d8d1e594cbe7069241246e4cba76bd241140a4bca594ce151c1a490491b8b29214a1524739937f1de210446e28dc90c0e38846d8905725e63b5c5688a0504c234d482c8c7d18ce316c6eb93df22d634cc8308fed19c62fa49cc8ddd1bda))))) (q (q (q (ReplayFast.packedGroup 6 0x392c2cf8fe71b7a421487a4e4ba0ae306c71a84111b3635d45d98fed1ca23ca45f98d37130a3f2c5f48d2d1cf2371461f8b310e5e42c46f68ca117562e9c671800b219a432c6c68e951c2a0ebc623860723062f4c5e78f2d1fbe392c6918f1f095a44449f78e071b0a0d34645900720912cc65988eec9c97415c60d8e511e522fcc69b89851f962fa46968e15075e460c5e98bcf00161cbc6a98d8d219645bc49c8f2d19063e6c6918f1f1a3621045b28c9720913f9e7949057183639445f98d37130a3f2c2568e791c6a10446e28d9b187e2fa46968e15075e311c3038ba919ae4bd47f38e4b00161cbc68d8b851c064ec48b7911f1c72320c6918cbf1b09366e82b8c1b1ca23ca45f98d37130a3f2c5f48d2d179e36946cd90ef095a472c5d79057183636947f58fe91e523bf474b901e975f308c5d792f500161cbc6a990bd218a4324858893919ce3f4c0938d111be2384a877d0ef1766366c6d29057183639447948bf31a6e26147e58be919c634b48c18d3f174e2eac9f78d9719163c8c6118add21fa4ff4804800b0e5e354c866893922224cec8898cd720ae306c7288f2917e634dc4c28fcb17d2338c6968e15075e2eb45d38ba91cca357c88f8d232086320c6018e8b16c93bf664a90571c2a05345e98bcf16423bf489d4e8b9a363e6a791d0571c2a05347a38f0ea7df3ca45f48bf31a5a333c7328f17216a4552877cd9b20ae306c7948be91a5a38540a68e35082237145d490ef1c6a10446e290f520ae306c70a8bd3179e4b046d08ed4a1df36f48a08c23192a3d1c58b914ca01340249fe514199ae4e6c6af8e649b37415c60d8e791c6a10446e28e1517a62f3c7ee8d9b21ea450469190ef0b3e36f49608da11da9450673c8fdd1fda415c60d8e511e522fcc69b89851f962fa46968e35082245049f78e791fba38d42088dc51b3643d45708da51fd6415c60d8f2917d2338c6968e15059605348c18ba717562b7c63187cf1e4636f4796831f0ba2353c84791110d1e3f141a686d52376412461193a10ebd4fbe6f690b10ba23cb28a0cda5239543be82b8e15029a308c75c8b1722992e9682b8e150ed639dc8ca875e9b3739e46238e751fba3fb46d28feb1fd2415c60d8e511e522fcc69b89851f962fa46968e3508222ea425691cb1b362e1480f8ba51cf2460c82b8fdd1fda306c7288f2917e634dc4c28fcb17d234b470a823f1c6a10448778d231cf2311c73a918320ae3f747f68e511e522fcc69b8be91a5a306c70a83af1c6a32848a085050ec6421c6dc916f198a332c9f790571836460c64b8c8b1af24e346cb53ef96ca346c175854f1af23c4c1a38f9ea1df37b485887631fa63e6c8a085c9044231e463e8f13209219e48774ba59e5a0c7c2e88d8d210e364c858916f0bde37b46628fd3223e2e947a38c22974b328482b8e15075e38d45d68ba9173e2e942e48f1b1e26365c2a78cbe9b3739e48e590571e52306c7288bf31a6e26147e584ad188e39d45f48ce31a5a38541d78bad174e2ea45d58d9b219a423c72a85ef22be0c7c6418cc51e5a348c7e98f9b173e2e9468d8f1b27de2d92842c7cf1e4532fe6458b64a283348c73c8fdd1fda415c60d8e511e522fcc69b89851f9634b470a83af01b638d42088dc51fa63e6c09385c91a3638a47898b651d72167c6de82ff04a23d9a803c2eb16c93ca682b8c1b1a7639445a78d3716be39e46968e350822371470a9183188e2e9c5d48bab272e3ca469190071e52348c82b8d3b1ca22d3c69b8d2d2281401e7ee8c3f1cea36946118c551fd6401c5f58f2d063e364c88f8cbf19ba423c8248ad3170a407c6e0c6791b81401e82b8c551fda348c60d8e150ed638d42088dc516ee2dcc5d48bab21ea0ad480391771b7a3f6c18f8d93210a362c36a901f25b238a47458ff2a2ef415c70a8bd3179e4b048bb50079b1a3f6a794d0571a763ca460d8a6f1f9634b49fb90571a763ca46f88e51169e34dc15a8c1b14de3f2c73c8d2d1c6a10446e28c471fba30fc73a8fed1b4a31548e584e9200e019462a8e3508222ea45d590c31d16185c714868f1b3d401e36985ef200e415c7288b4f1a6e13a45d48bab1d1618ac29790d1206e25d478650079c52401c80f92e927ea3f4a8e1d1c309d24f4a9fbcdf120ae306c9cb90571ca234ec5a78d37188e181c71090f71b9e472c9fe84e90e5e354c81d893927ed43de29e82b516ee2e9c5e98b7317522eac66b92012782002c3978a970742354c5da903f216a391c49c8bfd09d24ec48419157a4ea455a6cfd01f200f415c70a876b25b13ca682b8c1b272e29bc7e58e51169e34dc64e8e791a5a38d42088dc5056a3ca48038e35082237146ba8c3f1766335c9368e5f2401401e6d290071fd63fa482b8e51169e34dc15a8e150ed638d42088dc517522eac29e8cd71b3e48040058e031b1a430c9cd8e8324da43dc74c93950d1e3a2c80f93991c51401e7ee90f524da0c7c6c690850bde3f747f68c471cea3fac7f490571c2a0ebc71a841123062ea45d591cb09d2019480386171a521a3c80f8fa11fa62b2468d929f1ed619e46bc92852802322c64a93f3159213a470c8c8118fe38d42088dc5188e181c5e98ba9179e3a8c7348e39001636146cb8e031b1a308c704911f273a49b46918dbd1d6e36846d14ea3a50a322c6488e1918fe1dac71a84111b8a) (ReplayFast.packedGroup 6 0x10446e290f5246639340058d8d1d094b4696892f5225206146c391cb1e46373a9c8cc29187d4b4682b8e511a6e48cc57f8d7517663fb47258c1b1c2a38d42088c470c0e002c54b8d8d25a238a43fe813b22aa4e446c25155a16a3c5c667915498fb2bfc71a84111b8a415c63e8c3f1ede306c62386071c42460c8b78cd719b2333c6c28f231b9e3fac0459048a2df415c70a8c1b221234ec5f48aff1c6a10446e28c7d187e48cc8b793191ca22fcc69b8d7517663fb47258c470c0e2ddc5b98ba917563bb4005872f152e430c81f8f17216a1a3c0c291550c2e3614692865714020be45849032a633338c5bb8b731bc2002c98c91fca2df415c57f8e350822371463e8c3f2466394470a8c1b221234ec5f98d3717d235d45d98fed1c960ebc623860722de3bb46618cf51902333c6f68d8514022d0267acce3174e2eac67a867722c2458c84790af1c0a28ec5c64b4199422d028b7cbab20ae385460d91091a762fa45d38ce3001643346c6872f24662bfc6ba8bb31fda38d42088bd3179e0fec8b7917519ea348c6f68e4f1cf131f682b8e151836442469d9057183632447258e15144e39445f98eaf1a6d3dbe82b8e151836442469d8e3508222bfc6ba8bb31fda3dbc47a8ded19ea02347288bf31a6e338c5138dc5175a2e9c9f18c3f246631f482b8aff1c6a10446e28e511c2a306c8848d3b17e634dc51393e3187e35d45d98fed1ede23d46f6808d2306492c5d4905715fe38d42088dc51ca2385460d91091a762fcc69b8a2727c630fc9198be91aea2ecc7b7867d1b7a45047f688f51bda023462386071c4205348c19377209249147f58c771b9e2c5c7a3914ca497492c82b923319ea2fa46718bad174e32cc66c8ccd1cc931f663e8cb319b24d247974b2599222c9489f4c7da0964f7480f4f6fa0ae394470a8c1b221234ec5f98d371c960ebc4db8a05248a3dbc63e8c7716d63da257fcda520ae2bfc6d7923321923f2c8629057183638540a68c951e8e4ef2862cc23218a380c5d4939b21863fac7f490571836385411f91832396486c82b8e150ed638d42088ba917562c6c56487871f6e3d5c0c28cf91066223c30b8edf1bf1486e80f8e8d2092325c62d921aa18b002c97a521b8116486a864d05715fe36bc9198da51662002c86490c51b1a380c85e8e3107421cbc5dc8feb1fd2306c5d38ba917562f3c77e8aff1b5e460c69f8da515ba43f40c2905724662cc400590c31b1a3a5471883a1152e1cbc5dc8feb1c96306c70a83af029a38d42088bad174e2ea45d58bfd0d1e2ed430b8fc51e5a0ad4691908126ca32d48658e0317a62ea45e78e8d069a3c7a65ad049196a325c7778ded277a308c66b9141208637e46418d9a9dfb407c77e8c2321ee4e6c8408be926ca35ac8668ce71a2244446f8931295ff36947f58fe91c96415c60d8e15144e460c69f8b19192244fc57f843921fa47d480f939718463374436868f1d2136be6d28feb1fd2415c60d8e3508223714728918317a63f746d7901f155643d45d28fcb2686472c77e8ac918464a7c33c904919ba477c2568d3b169e34dc15a84e900ca3a0c49282191b1a42d472390830bde455a8efd05726863fb470a876b1c6a10446e28ba923be36f49b88e29024e355c968529f9b4a3fac7f48daf203e415c5558fdd1c6a10446e290f5174a3f2c56491cb26862c6c7f68e150ed64a7c7db88331c52049c9688d8d0bde3f4a5d2cfdd1c6a10446e28aab21ea2fac6d28feb1fd236bc80f90571836460c77e8ac90f0e308c5d2904916363fb482b8e150ed638d42088dc51f6e3d5c419888f20492e963c390571c2a08fc64b8c5b24352aae6d28feb1fd236bc80f8aab1be236bc5708fdd20ae4d0c6d28feb1fd2407c7258c1b1c6a10446e28e15174e2eac56f8efd174a351c6118dbd1a76167c6718be9222d2aae9ee8fcaa22f3cb418f9117211d4f7658d90571c2a1dac3c393dc9b5f3f746d29057183636bc7ee8da520ae306c70a814d1c6a10446e291831a7e2aac87a8add21fa3ae482b8be9183638d42088dc517522afc69191771b7a1b546c58d5f1dc92afe82b8c1b1c2a38d42088dc517a62f3c55f86d51b7a4b0473c4abf8d1e3fac8c18abf17d23fb47259057183638541d78e350822316c77791dd1bda3f2c67a88e9268645bc54e8fc4957f412466e8e909d733ae46118b171e8e45326d7cd3b272e308c56e90571ca22d3c69b82b5183632747f58e4b1c2a0ebc71a84111b8a460c69f8ba9175643f434780651a8e185c87a88771b5e2fac55f8d5f043236f47468f412092348c64b8d9b887a3eba73ccda11da92aae56e8b8515562a748c18d3f21fa1a3c7e34d478c9e498a55fc6d50b3e351c55f5263993a498a725ce4b1cf238d42088dc520ae366c61f8c1b1ca23ca45f98d37130a3f2c5f48d2d188e181c7108e15075e4fbc25690851a5a39e471a84111b8a366c61f8b7716e63f9c81f872f25e942166e78c951662002c3978d531b1a45bc49c8f2d19063e6c6918d1b16c94fbe72590571b3635d45d98e791c6a10446e28c3f18363ca45f48d2d188e181c7108e1517a62ea45e790f527de36147918dcf228236f49608da11da9392e7f590571b3635d45d98fed1cf238d42088dc5187e306c7288f2917e634dc4c28fcb17d234b470a82cb23962cc4005872f1b1a42c46f68c631e5a)) (q (ReplayFast.packedGroup 6 0x1a3c5fe8fc5176a37ac65550b595fe415c6c88cdb1f463bb46a98939152e371c85a8f171c621cbc5dc926d21862eb45d38bd317522eac73e8fa3177249b45d38bab170a2fac8664e7d830a1a3c6a58617056a49846768be9208639f4192927525c13e8e57f90571b22336c776926d1f464ec45dc90c31be23c6c0c28de120f20ad494150798e5e2fa49304f1b95fe415c6c88cdb1dda1cbc5bb8b73207d46ae623860725e1449e57f90571b22336c5dc8bad174e2f4c5d48627224e1cbc54b83a11e2e46ac78d8c4124c216fc83c9043228619dc8894fa39f46472c7d18feb1fd2407c6f88aff20ae364466d8eed1aa624e43978bb924da37849ee8fcb064a35949308c051ad93e8e57f90571b22336c776872f152e3c5c6a5926d1c064434949cc470c0e4bc26a5cb7716e64e3481f503995fe415c6c88cdb1c2a38d4208872f152e40e46a58c4d263a4a4c7e5531d9aa624e43978aff064a3e84274931ca4db2bfc82b800b24da33847d18d911dd93e8e7d18fdd18462c5c7258fcb188e341c8728e75233d439682b8e15144e2dc413090e49fbb3e8c6d28feb1fd238d42088dc51a0e3f747d18da51fd63fa4598901f24da21b457f8ce116ee2dcc7f9868f1d213f767ee8fed21ea3e7c57f926d19c22ddc5b98ba910da2e14747868f1fe53e7e80f8aff24da33847258fcb12220b5444190571c2a38d42088b7716e63fcc949d2931bda33c409a8f9e9fbb392c7e590571c2a289c5d98fdd168e365a598ce4b1661341e936829d16ee2dcc9c68ff29f47392c7e58c470c0e415c70a8a271c6a10446e28c3f168e3614936829d16ee2dcc9c68ff2a4db392c7e5829d1c6a10446e2926d1f4630fc1308d06a4db002c57f905724da336c6c88eeca4db460c6d28feb209249b46238fa51fba39d47f68ef31912365c8c18feb2092392c7e5829d20ae385411f91831a7e38d456e808b21fa47b467e85bf1e2629a47594ef3a4da3f747d28ef320ae38540a693a11c963ea47e54ef39846392c7e58ef318b6022c82b8e15047e03cc73d4ef3a0ae1cf457f8e35082237147f68ded19e23bcc68d89cd1b7a23ec92b8f7c9de7415c70a8c5b011608fc7bb4fa3a0ae002c57f8cdb1b223bb2936ce4b1f96415c70a8a2716e246127d2ce4b1f962bfc82b8e15029a337c61193a11f532b7c56e8ae1011637ce587875e9f3f32cc7cf83471be63ea428b8fa4a57f022c95f4e4b80162bfc82b93671c96336c7764e4b95fe415c9b3873d0e0617bc14e8bd31c9649b45f98ced1f4633849c683251de649d47154fa395fe415c9b3926d19da2fcc6718e4b0e7a1c0c2f7829d175a2e9c5e98fa320ae39449368bf31a6e2bfc6768ce326ce38545138c470c0e2eb45d38e751632040493d8d6123ea2fa48af88e9221e3ffc66a8cdf25e149ee57f926d19da338c623860723062eb45d390491fd649ec3a7910f1ffe335466f92f0a4f71cf457f926d19da415c5f98c4726ce392c8c190491fd6338c38185ef0c0e2eb45d38bd324f623a48878fff19aa337c8fb8d231d1238ac2e48fa0a4f72bfc82b936724da33b45f4915e9f473e8c93d8afe9f473ffc887874f11d23bcc7d185c9173e47b4715526d9c962bfc82b829d0c7e38d42088dc51c2a311c5bb8d3b200213a4574926d1a361d3c27b887d1c863fb46528dbd1bda2e6403291311fee18ac3478e29273239d49dd93f720ae385411f8c5f139639ea9fbd04b239d4e6682b8e150ed631549cc901e9c872ecc7218fdca4db2bfc82b93671c96400427485ef1f41473e8e7901e9c87415c6ba8da51c2a289c8fa8b991c85329682b8e15059638d42088dc51fda36f46f689af194a2b62820cced17e212b48af4e4b96ee2dcc7f94d0795fe415c70a8a271ca2311c30393ed16322dc46c2913d1a0e04048d58d3696634f747e54c158c3244aa5cccaff0de646aa9c8cccf1ef12bfe82b8aff1aea2ecc71a84111b8a2e9c5d593911f964d0c5cc8c3f17723054598800b0e5e36347258beb095a410493083fb24d9392e82b93911f964d0c57f8e35082237145cc8c3f1662002c6c68a970e5e35d45d98fed1c96306c70a83af1ca2311c30390f527ee2fcc5f490b11a6e45546f68d851942322c50091db22e9305657f8e350822371482b8b99187e4e447e59343182a14147188b30982b2bfc71a84111b8a415c5cc8c3f27223f2c9a18e5116ee2dcc60a8e3520ae2bfc6ba8bb31fda4e447e593431f363f4c25e8f131a3610446e28b99187e392c60d8e15075e2d3c3558d3b18422fa46918f2d063e4cd42e84c159a6e470c60a9129207e1cba5ccd057183638545138e5117324f8c69b4b99a0ae2bfc7258c470c0e38545138b9920ae2fcc69d8c1b15fe35d45d98e4b1c2a38d42088dc5272e351c87a4b99a0ea36129cbd057183632447258c470c0e388470a8a2716324e5c9c3913f1a0e2e646698cd11b9e47d25ccd3911f962fac82b8bf31a764d0c57f8d7517663fb47258c1b1c2a38d42088bad17522e6493192691a3a37b46078c0d1fa63e6c7ef84e9044241c25cccaff1aea2ecc71a84111b8a2ddc5b9926d063e08647238b98981f2eb45d485ef0a0a36348438fdf181e31029c8d05715fe306c70a8a271c6a10446e2939120ae2bfc6ba8bb31c6a10446e28c7d21ea306c62386071c4248cc9688c7d20ae2bfc6ba8bb31c6a) (q (ReplayFast.packedGroup 6 0x2ad639e8f6d156a09ac8004ab58e7a3db47448be1156a37246e28ce708212ad63038ab516d21cf47b6869d179d2ad68008ae317d246a47ec84110ba237146de8ab4988320846204ad399da09ac7be4ce795c634e25e7cfcb16d21cf48008ced1efa320458b914c96d343fc7108dce9bfb2b3c1dd878a987b2f2c7f68c3d1bfa10445718d389bfb4cbc87f8fed1b8a37b46e48dbd1c9e181c34e8e211b9d30f661e8dfd16d243d45e78b4f265e31946538e331a3a2f545f585d1206a356c673874515a6403a5e7cded08222b8c69c4c3d9c6a3f2c57191a9082237146e490f51b7a181c5ea831f1d3a482c58e869d162e30f25e9cced1efd4a2e66f92031b260c7c4d184851fb535f66e2841115c634e255ace35156a35f481e4b699bc631945a78dc51bc610446538d39165a38ca5b3c3af265d35ae4db932e969f0b2c99751bf892e4cba5d5c0db265d4436513932e9f9705349974bad847e4cba7cec76b265d2e1e5c38b891f39441e7188f2ea1ff38d487f52018cfe48026acce35231e002c6ac4c3196562c6c3b58f571f6e405c4139021220e30c2623ce311dd9383666c8eec9a2738d46894e5b9cb6465a592c4391649433671a8e9d232e10e45924ca99d2a2e1c7c54e959c6a3a546548fc396fa2dfc7e1526d9b0a30fc21c93ec95ff372430392f0a2870d4c8a14e15a65e289c7288c1b27c634da88ece671c7a44749b0505797e634ea71ace3520ae104470a8e511b8a1f9c57f926d1c0636348668e0d188e2eb45b88fcb221a2eac8df8adf17663fb487a8b4f1a762fcc6b58d371c522d9c5b481f915c246543af89f325152d3e82b926d188e34b46c68e51169e34dc15a8fdb17a62f3c7068e3508223714866905715fe49b47018c47221a46fc5d990f51c2a2eac5ad8d231c82368476a4bada19a2eb49368e0315fe38d42088dc5187e44346114c47a19a311c30390571c422bfc9368e03221a373c7f58fe91ade407c5d58d0f184638545138bad1c6a10446e28c3f20ea361466a918319fe412470691bf1766036c69f8add248643f47e5938d10ca1a3c1b5832524f2119c78b8ff924c24dbc09385c9214e23a469191b69adf2eac7068e3508223714866905715fe49b4701910d237e2ecc87a8bad184630fc70a876b050e35ba5d5ce3508223714866905715fe49b4701910d237e2ecc92b8d8d1b7a0f5c5d58f2c9c1b43345d6926d1c062bfc71a84111b8a383461f910d1845383670690cd24da36347018aff188e181c82b8e211c6a10446e28e511c2a2ddc6f890cb16e23f2c8868beb1d060f5c6e791bf1a6e3fac5d98b4f1fd236f469d8ce3174e473a865d0cd24da380c57f8c470c0e38848658cff221a373a865d26d1c062bfc88690cd188e181c71091831b9e3fac8248add20ae38545139075188e181c8668c231b0a38846e78e0d24da432c57f91831a7e2f4c5e790fd271a3954843896d24863f2c9b38ef524f23b048018ccb17e24592921cb1920ae38545138e5104c244fc89e8c7918ee040469b8bf3248634ea67fd0571c2a289c67f91f525bd383682b926d1b1a2bfc92b8beb1e5939265f58f2ca19b43347248d2320ae2bfc92b926d1b1a3cb2866ce491a46415c57f925724da36347288be91a762d3c69b82b51fb52eae9368d8d20ae2bfc92b8e5117d234ec5a78d37056a3f6a724d05715be2b8458b8e15029a2f4c5e7913b229e368463c8c77034e3b54724875e974f49b45d38bab170a433291ed23d1c192d4e5a98e0ca5374a6c7065189a31238325d6cbad1f962bfc82b8d9119b63e8c7768d530e5e38d42088dc51c2a460c5bb8b731fea2bbc9498cb125263e8c5bb8aff20ae364466d8eed1aa62dcc7fa8aef175a3f2c70a814d1c6a10446e291831af249b474a868f170a3f1a6bcd0f517662b8456f8d79011637cc9368e03221a2bfa6f9d1bf274237ca658ccb118aa2ecc87a912723563fac7f4904918b6407c9e68ac91a7637045f88d1d26d94a4e7d18bb924da38d42088dc5174e2eac9498d4b176643d45c28beb2199352e57f90571b22336c7768a971e2e1cbc6a5926d1c062ea4746919ea5272bfc82b8d9119b63bb454b8f170e5e352c5bb8d5316e63fd465892931fd63fa480f93b115fe415c6c88cdb1f463bb471a84111b8a3fb481c90f4a7632ecc8cf4cb195fe49b4701910c975b2bfc82b8d9119b63e8c7768d53152e3c5c397926d1c0638d42088dc516ee2dcc5d68cb121ea2ecc7fa8aef18aa352c886919e98ab2b7c6ba8da518aa407c93693b1237e386463f814d23063fac8248ae10cf24e84587875e99632fac5d68aff20ae364466d8eed1aa61cbc5dc926d16ee2e9c5b98bab219a2b4c6588ff5263a449c9d891ab1b8234748e14cb197562e9c5dc926d219a2eb46584dc1a0ae38548c18feb1fd241246e0901e975b2bfc82b8d9119b63e8c7768a971e2e354c3978bb924da430c7018e35082237145d68b77174e2dcc5d48bab22362ed457f90571b22336c776872f16ee2e9c5b98ba917562ff481f511ba19a2e147fa90f5030a1a3c5d986172386446c67690b12086444c7468d4b233d3e8e57f90571b22336c5bb8b731dda1cbc81f8fa3216a3f1288dcd5312721cbc81d8aff24c2446c609874f1f41470e57f90571b224db48e192609f8b2bfc9368e03221a415c6c890bf1b1a3a545d38ba91756) (ReplayFast.packedGroup 6 0x399c95f8e27209534fe8928db1220144567f49115224a38843038dc91b8a10447338d3f15c646a48e39201238e389c8258c9718b6022c0468f76a40338f466d92011b2236347754d3f99b23c2a88acdb122012df69198f2ea73b335c4bd939c96ff2dfc5be8f3e9cc326148004da59b4a43fa711cde31b793e76299843f24c13f562428fda9e773cec9b7532f9696328c356902ca37b02a49bd53fb992a32449fd4ef1a38a3d9c91e923b155f2abc5d84cd9a38a335c7b3923d2476480c557d18b0e7e3b366c9831f18d947168f38ae3235247147668e591ce6390466d923d090a3f6418f8e311dd93b367668ee315c646a47288d3921fe373c71086071b9237147808aaf1902336c6678cd91c7a31149ef882f193e10f47d78f6b16ca1f248008d371b9a2d245378ef1237a4cba778ce671bc63bc4108858d1fa92abe87f8ecd1b9e38843038f0117d637247718aaf1a363e7471e843d0cfa12e49ef8e671c46378a557d0ff1d9a373c71086071e022fac57191a9238a121491e8aaf21fe3b346e78e210c0e3c045f58ee315c646a48e284851ca248f44178c9f1cc2322c64b8c4527be1c147bc827f1c4e002c3978a9721863c5c76d92d7207d39865b28e611a6d2abe71e8e411fb20c7c7188eec9f3b390491d923d090a2c1c7ec8b53124a33b46e38bde9c5722442ba8f7d1efe204471553c184fe195c9e04ecd9d9a3884303923d1f3a31e46408c95190e38f46228e411ef2002c3978d8d23ce48ec8e88485155e3c027ced1e70d3a4ef2766cdb11d9a4f7c7ce91e69d9b36c476691e715be44047f4869d1c4e2c5c8a781a7222a3be469f8ae71bcd3b369a691e69723465c5c88b8f1d993d362e18f4c997333bc65c901d0016380c3978cdb177229cc4368afb1f562f6c3a791129fd7393c6f14d8199de3602957cc8d255d4e7e5f5887b1c824e7c7448b530aea12b49b74e4188c248ea569ce030e7a364c56990031eda48ea665c793101a2d4a62cccf1026a2f7c91d4fab8cfe3eaa67bccf718b137f63dd923aa47b48cc0b8808f247a46a2599cc95277a0c448f34f67852e48ea559c171011e49829dcc19924752b663dd915a9dd72fac6998f2c95a32b4462d8eea9f3b324c34e93bc96831a7477151d99c7a385401390569fdb48ec82085b116a5447e14b911e964b449483a8c449a270c4464a93bca09b4134689510da21a2c92866d10d2199345668a8fec9f973f2c8ec4b6796ce2d029c3d10d270d463e71a918e9cef3e7473b513b9f9644ea931d263265d4afe95f932ea59b3e7496653bd9f964ef25b2cb6716c92c7671a8b1ca0eb443483a4b0b9c6a2c2a809ce352025389e71a8e269d973f2c7654f139e263fb274ece351d3947468e8932e969f2d3c56c5379a6f24cba818d10d20614b5671a92d4a7c744349f153df9c6a4f7a934d269265d2ae655c932ea69b4d349974ceb99d64cba727ce4f265d4b06960932e96872d0c9975195a32a4cba9d9cfcb276546168869184a54b38d49524c7398e64cba591cfcb16454c26984932e9e1f3f2c7874b47a21a2d1a9eccfcb27b14ebe7e593ae9c8b39149974bad975a4ee29b8cf9d26e14b667ce92d8a39338d48e451e9a3d24cba9accf9d26b14e867e593a0a56b4ad49975235a46a4cba958d2b1265d48465d69210a42b38d490a4fbf969e3efa905ce3524154976886925ca1af435c9975109a2124cba92fd25f265d4b7e88692dea4df49bc99751e19f96478277bcfcb1ded403e807932ea37746ec9975169a2d24cba80bd017265d37b66f68fec9d5f44347574f21a21a3c8287ad0f51a253c5678a8d12a3232acc8c850459c6a4112867ce35219d42e671a90b89fe338d47f84e299c523fb26decdbd1a2540f671a903c9bcf38d46f351019c6a4402816d02d265d4086810932ea39b344c8e6932e9aff3e746bf4e879f963a1a614d10d18513aee7e58ebaa29f3f2c8a7514d9f96453289fd10d227d44f6886913c9f6f3e747db4d6b9f9644ea89ccfcb22713ec65d68fb09f5f2d9c7d75137a21a44da89ad10d226930865b38c209f0f2d9c7c34e33969e38ca759cbad1d653dde5d68f769eeb2eb47ba4f719ad63dc27b5cb671ed53da65b38f6897572eac7b34f6597563d927b0cbab1ec13d5e7ce8f569ea33e747a84f4d9f3a3d32942ce35250a222257cd10d265e2be457b913d227e044495a51bfa37e2ccc5968dfc9f17220c39e8f8b19962f7a846ce350e7a001c86190871db64b5c8464d47a65e34ac70a9057004e351a611cd2b18462b8c7204c239a8e4cba720d36123522fcc70a4be79c6a2f9c8224bcf9b8a306420885af1ccd3a865a78c7918ee38ca8a4c84121e14b2638992c8a7f739d49fd53aba7564cba7f6cfed1a25474e9978c99164e474a800d001172530c683787111f014dee886937aa76b48cc7964b558cf22eb49978b1b16aa31745638c69192e4ed47bb82eb229230c2630cf9d265e3184566900f18d22cac3c3901716363d5c7508fb699cf306c5c9519ba6863f6a7e4cc3d1e014c065d68c5d26014136997904d21e92ece8ca932ea003394460ad0571a6d2abe5f58aaf1fb148060059201030a30548004c3d890a2fac61e8fd89b6738d46d94c3d8f2620348004ab5a4262e4c39e8ab51c6a484c5c98d1b13461d3c9458c3d1766466c7e44ab59eda2ad466f8ad32001)))) (q (q (ReplayFast.packedGroup 6 0x308c61f50779b4a086483b8d550ba240dc18f8e6712ee3d046ba8b8327c6449461f8e751b622f3c78586571fa216f474e8f39256e465a7e8c2191aaa3f447e780a11746465a94dd29b268646a27a0cae31e82447469c9001169a2b7473991c5224a2c64080826122793d065a68f41265e2b7471086071b922d347a092691bc62b8c5ab925925aa39046658e590e9e48ec5088f6d1b1e3f62997ce67265e479a5a6cae31e8246a456e8e73238a44945b8911d16ae2d345af8b5b24b246a456e8e73238a44945b88e6725aa39046658f411cb234e471086071a1e479c6d08a111fb20c7c4928dc71eda346c5a0511d9cce2b8c96a8e411a56332c7a08e591a7239cc56e8e210c0e37246e2936123ce36840dc84851fb21744492911d2162371c68e8de31bb63aac6538dcd23a206447718e3318be412296acf411c7a4b048f34ccba3523d0492b8e3d2582479a739cf411ce648ec4c58ccb25aa3d04739923b1316364c5d852d5863e4b549ba8b5314223f6a96ac98b1761428e8ec91a895bb43fc56e90a31b9e337c7a08ae31cb2478a851d0a31b6244047f48adf15c23be458b81a7229e1a748f350a3a1fe2b747a092b121464b546e78f6524763d047f791e3169642b27b2d0ff17d62b748518dcf1e824ac496a91e39ece48ec66591e2a1474d348f34add9e8238f496091e6a6772e44586933aa09344048248c3b15ba428c6f34bab9756128c7b2533ba6762e427e4cb4718893d067a08e3d1c82479c91d8ccb090a3f2471086071e022fac7ec831f124a371c6c68ef1224a343c57191a91ca2328c58c8bf3208234dc733810106f6098489e4ca3a6c22d24651923b1b262ec48438e210c0e44945a993610b623a2468d90ab188a2c945a38b5f1cce2d063a783251b923c2c6f188c11c663a748b48c5f16824722855c70525e633543798cbd18813f2687f91e71e8238f46658e41247612147e48ae3215634fc87f8d93176231a46e74d3f863e001c7ec8b1517d22d4c9b085b1194631a47448dcf1a7e25ec5f48b5315c646a49b08b71004e399c71e8f951c061cf49458f6c9a7f40b494580c11ccd42ae6d291e71e8238f46658e411de248ec2428d751cea38bc7808beb1fb20c7c6c9920b1d3a2ec458e869d162e33660d3914e9e8336948f3923b1aea3d045f58be91e022d4c66c8f6715f239d491e918a9e83479c91d8f41052e4714855912515f34f8c58c8c9f1a562b8c8d48d3923b240045a48af9205942ae87f93af1b9d3d0687f8f41215643fc7a091c523ce34ac69f8dcf224a476457191a8a15742ac8e291e7105e327c635912519322c6464893e320ea44fc9bc8f871f5e00848a283e520da45c45799026a1574ebc6e74d3f905e2c5c64a914c99b3369487f91c523ce20bc6958d750c0e39d49fd8e211632373c75d8ae3015246a48ec93869e83479c4178c9f24763d046af8afb240633645698cdd1a7e42ac69591d915c646a269fcb251f5e36c469f50ab9b4a479c91d897b1e82357c6c5920319ba2bec66c8ad3215620bc64f84851a1e35d461f8e75224a38bc6e28f011b62361469f8faf1ed634b469487c91fb242ec6e685d11a1a1a6c81b8d5b1eca32b46888d0b170a248a69fc43d27bd3d0691d8485124a3d02569cda51922322c7178d84a61f38cc62f93de9d5f226475751c7a6f604048004fc9a1fe479c91d934d1b9e262c5d88e031b260c7c7e491c71a3a48ec4c58bb119be479c9878ad31a7e346c7fa530f9a3a479c733930f1b4a399c91d898b1762380c39e8cdf1de235d467893fd2476262c5d88d93063e380c61e53fd9e02181c73a8b471b0a20846658f7ea38f30f487a4fc9a1fe48ec8f3934d1b9e262c5d88d93063e380c66f8fc90c0e38848e3530f9bc6165c6324d3f8e9e2b4a8e3d0ff23ce4d3491d84611b9e480c665923b0e7e364c9b7831f16a628447ed50ada37e3962634c69d1e053fd66f18c6598ca075c6538e3297af14f46678d5297b32f645eb4d53952e3c5c00590c31aa606bc3828edb25ae3fd280bcb1b1592420c5708adf1656316c33c92cd202e3be45b18c692042209c7db50839fd2420c2088dc52159420e7f49101210636c48928ae3238e34fc8d4930f242a1cbc9fe50839a7e471c57190831622371420891a91a8e38f48c78e8316ae445492c8ae920953a0e8e3918f0e7a2c446e2841121062b8c8d48d471c7a2c6469c8d3f26c24004741904b1bb6368288ac9cb24dd3a0e64789cb1e412c468568fe8a1073fa48418b111396412c69f91c71fd22b8c8d48d39220236c471086071e023a0c5ac92591c2a2fa4256826b26da15d46ed8da09d07394469b8e9d063e3a0a841c4111b8a44046d88e211b92181a856cdc90c0e38846d89100962334fc8e38fe915c64fb45888d2d215a371420891a923b244047288db11c423114303836b1e02420c78091a923b234b45ac9259231e4102841cd3709d2042c74182b521060862856cfe9220236c47108dc90c0d2c4658c8d3f238e3fa457192df227e44f48258c9102022c442088dc5220236c471090ad0c0d2c468d48e3d1ca234dc8c78ae89a7f2b8c69f8b11082246a469c8e6704c22dc458c8c7896233fa48808db11c42181c6e28dc898f344fc89e8c7918ee040480080c1202e2c448164d3f9fd234fc88a91c71fd244046d88e210c0e37247808dc50822) (q (ReplayFast.packedGroup 6 0x48ec24291e71e7638f494d8fdb063e17446c68e3127be2b8c8d48d39216238843038f01241e2b447269124a1632d4c70a8be9224a42c46f18a9918be0bac94e8c471a3a33148af50219cce4afc9ef4c999c7a326458c91d9204204449c34f2f9e762ccc71e4feba1fe2da491d848523ce3cec71e929b1fd6399c7978f010c0e2b8456f8e211b6244047f48ebb20ee2da491d848525362bd46c9831f1fb53aee6e78ab11df236943038c9f1aea2c5c64a8ebb27660c4463980a91b0a45a49bd8cd3162a39d47bc8fd89e5f2da47f58e67247612148f38f3b1c7a4a6c8848b4b1e5e2da483b923b090a4a6c57a8d93063e3f6a797cf2f237e34e49b0900117d24fec7ec9107063d3cbe87f8e3d22124a6c57191a926c2415c5f48e151fb20c7c718920b1562373c5be91249ea3170c7a84ab1962e32540d38ebaa0ef43fc5b48feb1cce48ec79d8e3d25363d047858f150c0e442471090771b9e363c9ba8ae326c12da691d8f3b1c7a3d0414b87bb1e16181c83b8b689fd743fc7f5923b090a3cec71e929b1fb60c7c6c68d930bde363c5588e3121fe38f483b8dcf044238f47978f9b224a34744748ae323524d848ec926295633c043038e211666373a7f5d0ff23ce48ec79d8e3d1e823fac55888411b7a3c2c78a8de30c0e393c71083111b9e363c6c9831f18b12ac67a0923b23ce3fac8f3923b1e7638f47a08ab118b13fae69187bb1b7a3fac78a4ab1863e17444928d93156240d46f78ce51b1e3db471086071b923c2c7808de31c9e3e447c48311069a244c8418ee317224b6460c4f6da1fe3cec71e8b331b9d363e66e920298b348ec242929b1fb53cee94d8e411e76338491d848518b20c946c78f6d0e7a36347ed4c5998b24a6c91d84851c821cf46c68fda98b348ec2428e4125363f6c6d28f3b2536338462c8e67247639046ba8f41063e17448438e3120762d4c2d88f8521563a243588f0b0c0e39d45a38d849e773d0479d8f0b0c0e38846d88dbd1b8a3c545f28e671c8234ac94d923b23ce377c18f85d1124a36348438d931b8e2ad45d88eab188637349b790ff21564bc29b7cb5317d24dbc8588d1d1bc6329c54c930f112a318c7df4ddfa4761214720929b1fb54c3e653930e9e77390494d8f3b17ca399c27b8ddf1c824a6c8064ddfa1fe2f9473384f7253624946e38ddf166e479a6efd23b1bbe30b430392f09e773f6c242923a97cb2f9491d503ba0763cea5f2cda517ca420c720929b1aea3d047f7848520be2b8456f8e211b62423482f8e211b62435a846cf1521ea3c0473a8b471b0a3354382908d1b8a346c37285d91b9a378c94b8ef927be1cb44e58c5b191e3dd2846cd8f185a1bcc84650d7a57e4f7a82fc4851fde2f2c5f28f410c0e38bc6e48f0b1e02377c58c8d1b0bb2378c653905f1532435c75091c71af92f967a08be523ce2abc3038dc91e163c046ef8d1b0bb2378c6538a99169d2abe87f8da52536390491d8aaf19b6388491e8dce9ef30c7c7188f7897cb2cdc8f3523d9dee4bc46c387051ef2350454b8cbd1e2e31026a0ccdb10423de46a08f7ea52f319482fce4125363474596883f26c22fa4676905e9bbf3d047858ddf1e01363e94d923b16a612145f48ced1fb2363c7be4ddf9a664a6c91d84851bbe48ec94b8485247a34cc94d8be919da3f642e88925206a4dbc6f78dc71efa3a246168c8119b62f9487f8f8919ca23a49788e671c5e3f2458c8dcf237a44e26efcb530b623a2439e8d8d1fb54a5e91d8d3325362fac8058b5319da4a5c39e85751b1a377c8a18fdb17c63e2294bce8917ca2f847ed85d1124a450c94b523d9a664a6c806d23b19be478c9018be91c062d4c39e900c9f933f248924aad9aea3692558cab1155a482a94dcae325353aee1888ebaa537369487f929b1cce48f47a08d752352495c71e8b511846499c8928e751e163c046fe82d924b2369487f8f41247a35d4696929b1cce46a492b8b511846499c73a8f0b1e020b646fe91251c7a3024603905720aa32742e88219206e356c8f3923b1692344c8168dcf1a3a25ec709907f1226344292cd25917f62ffc8f3923b22b60c7c6c68d931f4e330c9018dcf192a0c449de5267985238f2611d1a924ae4a6c733923d1a5a308c6d88e21224a181c70a8dc917e6415c6f1883f24ce2d248f34c23a1fe34b491e929b1cce46a492b8b51184638f469c8f4124ba37247858de31bfa32846148e3c994344946508c9515a6373c57d8d93063e2b6491d4ca1a1fe23d46508dfd1f5e479c6d0831122b6373c18f897b1b2643046c58e9d20921b548cb895518be3dda92ecda51aea30a473a4c239b4a38f46ba8f01185239d25a8cda52352495c71e8d392536399c91e8d2d1e8235d45a8936120022fa45fd8c2324ba4f8c8928c3f1cea36c47858b671e823c2c7b38cb71c7a399c5a8936117d2338c95f904921823374659873f1c063ffc5c08b8b20792d9e6f184f311ea2d9c7b88c970ffa41249488c1896cf13cc47a8b6716d63dc292ed1a924ae38f494d8e6716a234e4800923d27f743fc9f19077224a373a8f9d2bf1ccd41de64a8b1723ce0c448a64c2397d2495c71e929b1cce48f469685af184638f47338b5120ae37c483b4c23984647cc6d290ff1e8235d46918f671bfa3c2c3038e7527f6388492e8dcf0ab22c7c6108b6d26f5308e6d28e3d1832) (ReplayFast.packedGroup 6 0x4b0a744cf7d1d1233b467792610b62433a722ce4518ee44ea5a7cb4f1bd9472660d9212a54b371479d8dc90c0e36cc95291c89b8b371479dc4111e8343fc7a08f3b1e16181c7108b711c7a4f0c5998dce9e773cec6f88ae324763cec56c831f1a9e4f0c8f38ee3235234e48ec90ff2786479c6e78e210c0e372479d8beb1bfa373491d8ad90ba240dc6ad89251bde2e1499682d91bc6342c18f8d4f16e238f41758c5f253a34742e791ad1a214766824834d1f0534e687f91a91a7248ec79d8ad9063e38c49e191e71b9e3b8c8ec912516fa43fc9e191e71b9e4a6c91d8f3b15b20c7c5b88ee322023fa456f8b91124a37bc8448e210c0e37245708dcd1bfa38f48248caf23c63e347c88e6709ba0b64640532da65a3e22640cc8105d6378a8f3cb711c7a479c1888c9527794a6e59b91e6a3b344047f48adf16e238f45718b91235247648864dcd9b9a2cdc8f34dcd9a3637f46e690ff23ce48ec68d8b71253638f49e18f3b15b20c7c7188e6116e238f48f38c9f192a0c447d78b6514de40045718d389cc3373c5718d391cc232446458e409cc3398468d8b711c7a327c7d78f69167240b45b8929b1c7a4f8c5008e40a05b4004060902c9b9b399c29a8841080e32045718d3899033cec5f5929b172632046e68b931ca22dc471e91e7193e48ec79d8beb25360c445588b651f5e400469b8b5d142245a47ec8c73241537366e6800b1b1a3cb26e6d0ff17262dc471e91e7193e4f0c6e78ee31c42181c6e48dc51bc6373490691251c2a476482b8b49055a40b2906cb93190248345b88e3d23ce327c79d929b188a4a6c6678eec988b31143e48f6b1ed22cf49878b5f26c2404c6628eec990343fc79d8beb16e24a6c71e93c31902324464a8dcf224a4ed418f8e311dd939068929391188939865b88e3d14de39825b8d29b1b4a43fc9e18b711c8244946e791e724762b7c5708db11e8235d473a8f0b187e47547338f3b1a6617646f18c651a3a2cb441f936117d24db42e88ad89a67369491d8f4116e235d47208e751e1634cc7178f3b15b224946e38cd518d531968808fe91a361ac463293df27423be2720d0ff1e762fac94d8cdb1c822c1c9e18f41273e3c2c303923b16a633b46a092f0a01733bc715539f9e7648ec94d8cdb15b20c7c7188eeca65b244c9964e2b8e5e336c9c88f851c5547566d291d516e23cec6ba8f41273e3c2c73a8cdb24762fac720900b214e2d4a9cfcd3323aa3cec91d929b17d64e7a66ad0ff2786335497851d5a1fe36944d184f716e235d47a08f0b1cea336c9e186071c42373c79d8ef71b0e39048ea5327970a4c9c61551d597d647525b8d0ff27863d045b88fed1a3613dc7118ae115be3c2c3038e211b62373c8f38c8d16322f848808fe9255e3be457b8c6497c344d405491e09fdb2dc47208f3b17d64a6c91d939fa73e3fb45f08d8d1fb1388e3a784f71c452dc67338ae323522dc469c8b1904c231e27b3c9cb25bd4dd66e38010a78736947a093c31e16181c7108db122023fa49ba8d751cea2b7c79d929b1ece2f5418f8d9315f636149f68b6908724cec82453c395c64f0c79d92a1230a30a49dc923b24063314809897b1b161b5494d8bd5063e3a7457d937523524d845928db11e5e405c8cb53c3a7724a8479d9185253630a45ea831f1d3a17445f58afb26ea4f0c3368f45198a448436a8ae323524d845928db11e5e405c8cb4b25a24a47645925185a7722ec491d52a19b260c7c9504c299e823d9c6148f0b230a3c046c9831f254146169ba9185224a36c48808fe915be2b847a08c291e163d9c7338b9123c63cbc7a08c291e16364c18f92a0a3c744047f48b7f18c23be25bfcb1b259946167a08c291e163d9c7338b47230a36c46228afb1b260c7c950538199a20a2c9c08b7f096e4b5c81e51859e8230a478591851b260c7c95051859e8230a47858f671cce3cbc8c28ae316e246a2950cf3b25364a82614cda51cce4dd479d8d750c0e39d45a38d8519a230a471e8beb23c530a66d28e6726ea35d46148e749e031b546c5897b2475383e90a872f1dd93fae56f91011fd23faa81fcb811c1e40fa9bad23b1ece4dd27f5cb9103162b2c33c8f5698d748ec7448f7d0b6233b45a94d199c62364c68c4f3b9e762cdc8f34f2fa1824122905d20b063d2da66d28d750c0e39d46c289cb27d93cee79d923b16d23cbc6358db126ea44947f58b692476121494d8d93063e3f6a7f5cafb164a476457191a898d73694635923b1e5e25ec7f58b69090a3cec71e8d751e822b8456f910127be2b8c7f491a91df23c048f9937515a239d4785919b063e364c6c586d51cb62c6c9664f019b4a2b8c8d48f2f16d2479c91d8f3b1c7a4a6c6ba8f0115f22fcc73a918b16a52b465718d3927c62b448005375a536462c66b8b5326ea480a635cda524763cbc4bd8b69090a3cec71e929b1aea3d046358db11e2a31ac6d88feb23ce2b3c1dd8b4a9e2b3c547808fdb063e364c6c5939d0daa2b8c73a90a321992d2e8078c5d209131ae7978b6923ce31ac91d84851e764a6c7a08e210c0e3c2c7808b4b159e3f6c8df831f2352364c64c939d22492fce6d28f011e823c547978b692476121479d929b1aea2fcc5f48e151fb239d418f8d9327393cbe87f8f2f1fd6373c7718e210c0e3c0481090ff1e5e373c71086071e0237247718feb16d2))) (q (ReplayFast.packedGroup 6 0x349e6938dc925ca2ab473a926f21062b7a937d04925bf2b8c58c8c8f25be3c8493792bf1dba418430f5303864a4c0a82bce511632372430393ed25a6361469b828b20ae3a340f692df2091369687a89cb209221b49aa8d5f00223e0a7a8cdcf1ea2306c9b98dc90c0e38849728dcf26b2420c6e486071c4236c497290f51b4a2bec6c9831f17a94b4e080889922793d467a88dce9d5b420c6e486071d5a36cc58592d29ea3420c6e492e5155a39d43038f51172223ec6de8bd31c4236c25c8d0831b922ab473a86071c4236c45c88da51596042480d8e289ea34b940f790831b92181c7108ce31b6236929acd0831b922ab473a8db11722369457d8d93063e10e49ac8e290cae3f6a565cacb16324eac21c8f5115c12f4e5c88e7727562b82671d0f519be32dc57d873f075a380c72a873d19c6411441090ab17a5338e90a8cef17de4bcc81f8ce324c136966e486071b4a2e425e9cbd324c12f6e5e58da0a29f07b48c453c597de33bc67086b10e264f12972d2e5229e306c5ed8d8121e647dc6918b3d1b92181c55c8e2717ae3b2a8fbd14f183643cc6e4860717b6340c78791f71b0e4e44667870500161cbc54b90c31e2e4b5c81e84851db52f5e9c88bd700161cbc6c68c6c9b03453c8e44ca98d3a36f277bcca91ded4f1633693c4a29f4b945ed914f1b02336c59e869d1b7a313455c4cdb9b022f6c8a78d232106336c6818acd1b022f6c8a78d23210637243038c4d2092324c9d08f8115c2176468a4acd9b7a2b3458b8cdb264e402c70653279dda4c9c00590bf19552c5e58b90ff2722002c3978a971b8e3a2468d8b3b20920c9409a921d1bda473422889af09e62b847b08ea11d0d2b3687a90ff20164e42654cacf19512ae6841904927422b845668ab896774ac477bd3a115c1402e0058d8d1c91324e6498dc90c0e43d49d0900b1f022b8468d84f718ba3ddc0458d989b032f6c8a78d231b92181c66d8e0f1b663ab45908d8117b6453c77b8b3b167a3cec5a78cd89e77336c7078f3b0d62336277bcd0f17b637243038cdb1c1e36cc756914f1a463bdc7f590490d623b2c9c8800b0e5e2a5c6e38e889def2f6c6e4860719b6383c8a78d231e763bdc358933a9b0336f434e8e211b62360456582871eae35fc6f38eed0cf21e1c61d800b0e5e2a5c90e8dc7064a3a226c0cdc90c0e336c707914f1a462ee487a8ef71d96361c9c8800b0e5e36046c690cf1aa631b266ccdc90c0e3bdc8a78d2326753e0677b933a9fd72c846e486071c4236c47f58f8120de1c428a7d083229e336463b8c4d158e412266ccdbd269a2b8458b8cd899530eec55c514f98ee420c8a78ca91b7a391658b8e4519b22b82654cc77189a2b1c824500b9796402a626ccdb1c1a0d34358800b152e3134654514f9b92181c66d8bb921ea2c5c7878ac7209238340058a971b023c5c6e38ed51b0e36148a78da11a02208462092d71f6632f474a81f117bd2b1e64993bc98ef420c6e4860719b6383c6d98ead1642453c6b58c77158e403c0d38ae0958f420c6e4860719b6383c6d98ead158e37243038cdb1c1e36cc7568b211ad6324c8248c8717721ac46c3933b22562f6431e8da11da92b1e6de8b211ad6321c8a78cdb1b92181c0d3820115c2361c563912b26e24ad40058e29162a36348f7500f958e31cc807533b99b6361c895800b0e5e2a5c6e38e889a874d546a18e0c95bf2b7c99d4b9195be2e426d2cda51b8a49b287fd0ff1b8a2bfa8fbd1f721fd4bc697890fe9d973b2c6d24f419e823c4a61fcdc5187e369279dcf3b1c6a4e2a638cc711b4937b679d8deca1eb371487a4dc99b8a3722714cf3b1c5136f66e28dbc95c32b8456f8ef89b0b36146d2516795be459a8e6cf3b2399361e6c38da49b9f371487f8dc90c0e38846e74bdba1fe37146e4860717b6480c5ed92e51b8a336c6918dc90c0e383c58e8d1919b641345d88e031dad480e7108dcf25ca335c60d8d2321e6480c701800b25e9413666d904d1dd934666918d1925923e149268dc5196e336c7078bb919da38ac81f8bed17e2444c87a8e0d257e4122926d2131ca2493469d52c99a464b247ca4e2b8e7e2ec47154f859b8a336c5dc8f852316002c8678e031b024d5487a92bf2091346668c921d196e336c7078d2317723bb4005872f1c62380c5d89121219e32e48014d199a464b247ca4bdba5ca43fc6e28dc90c0e2f6c6e28dc90c0e336c7078b1d1a322eac4c5904d25e92eae68c8b3722264bd25edcc1b1c42373c9b98bda9eff2e4c8784bdb99ae306c87992031c06002c97a504d966e4b0a889c00b1c062ec48674d199a324b244c58a731b423b5268ccd19131629cc8894d19a106336c7ca8d1925ea371456f8ae11b7a43d4005872f152e380c6e38bb126aa41248268ef917b63d046778e891efe346c4088bab0a363c4a5edcda11da9444e6d08ed49a333e5466d86d52242380c00592f4a00733bc8018bed207d3e566e28adf15c2336c87a90831b92181c7078db31d5a3e5466d92bb1772346400392f5196e002c3978e03176243048678e8919de17648898bda9f2b36f45d98e771df14b0e867800aa09337146e4860725864122964d2c919b62ee47018f9517620f248958d81219d4b2600592f49b032fbc6c0500ba592402a952cdc51b92181c95292c39c4236c25a7cf3b1a3617645a74cf199e2) (q (ReplayFast.packedGroup 6 0x36f283acdcf19f641d45f74cfb9b9e4b945f7908319f634b460a90f326e63ab468484851b92181c72e92ad1b1e41249848ae1175a3612684cbef25ca373c67d8d2d182a4dcc6848dc90c0e43d4710935899f72fbc8868eac9b63420c6e486071c4236146d88cfb25ca420c4e58f77087a2b841cf8eb2982b009c0ca8c1499f7412467d937315bd41d66e4860720ea3614668828b1ece37d48244e5d97d61cfc6c9831f1cba2f547ef8bdd2089443688692e49a8f4b946a3921297df2fbc6e78c3f1dda4bd497292c11b7a4b0c9ce8ab30e7d3bb687a8eed1e9a34b49728c9f1b92181c8c58c8b170a335c36a910b0daa37243038cd71ab236cc5c292e5193e2cdc64b808d1f5e3da46918d2922421cfc1d68d5f1caa00448c88f3f270225ec1748d8520fe1f2426e8f40a217412488583c91cfd322e6de882f0cfa3ebc6458c971b0a4124436917c9e9b3bb475690831e9a3bb487a8cd7177232dc59b92e51a56291c5718e27146e2fac57a873f1c06364c5c04ae3a1062b8c7568b1b21ea4b9482492a5259a4854570873f26024e748d14f4d9b7a3d348c552c3a46643ca97ad2e5258236f459b92f50016380c9ce92c2a317291c9198f7e9ddb2cdc66b8eed23164b0a60acc151ca13d367a68c6115c13e76919921297df37245568dcf1cea2fbc7ce8ed51b4248cc5c94bef9b922ab473a8bef2466484a5c0c88317013e766d08cd7196e3e7439f872f148e2f2c8788bed257e412474683c91d3d2fb68418ead17da37243038e211b6236840158a47179643c486b90c115661cfa5f6ce771b793e765dc92e5242a3e745f6926116b24874884902a9b43368467990831b92181c6de8e771d5a2ee466b92bb1b0a350c5ec8eec9a874b9464592bb1772335c65b90831a8643b4824916d256210f4570839f24223ec49eb8dec9b433b548c58da09cef39dc5d98ae099e7335c67986d50b3e44847018d9300160c7c89588091fb533ce7568cf3210637243038e211b623cbc5aa8b7f15c133ce2cf90ed231641125f6cbed19e640fa797c02b1e5e380c00592f497032e0481f903d17f62e1c4958f5ea59b3ab496690489e9b223c3c38f4c96ab4b945aa91e897972f2c6d04bef9b922ab473a8bef2316368476a518b99ae0a5c8c5911f1d9a43b288fc97b223d3dde62e8f7697df0e0487a8bef19ae383c5dc8cb721da40fc6798b07208d43b666b873f0e5e43b295dcbb919ae4e445ec92ba9eef325c21e8f76a5cb4b946138d2d1ea2323458f913701524782972d2e5187d309e6138dc91ea24b945568e75163e32348b38ce718364eac5939049239243cc8a68d2319523724303834d1faa0c7c6c68dbb1b72353c74e918d1f86334c7f98d8517122d1c8a48ecea393459c8e44b27964e4b7a9d5cf511b924b9455693ab1ce9459e61390831b924b945568e751ea2459c72293aaa2cf420c6e48f5125ca2ab473a9167184e37247a892e5155a39d48ca8b1f16062b3c6468d0f1dee30c48e98eaf022240ac0f691369def32349de5195a32a36f28b3d2af15c1391672291671dee41241a68f02a2cf4abc5704e459b7a1a7472253ab991a420c75693ab1f962b829d5d3ab1d59309e8418dc91ea24b945568e75184e3ab48b38b2b27b241249a68dbd21ea40a464693bc96574abc5705167a1063d446e492e5155a39d48b391c91ea237249728aad1cea4f6482490f5163e32345818d0316564f146708dbd21fe4e9c5918d051a464784054937b243a0c948378ab71669459e9578ae0a053348c1a68ed2966b4dec90e9213166a40a48b390a9190640c47be8d3b190a15d2837cb1f191a4784054906f226d4f168418f511b924b945568e75184e3ab487a8b851b92181c68193d920920d3435893c51daa4bc46d08c2d26ea30aa9eccb1f191a4f644e580a92269309e6468fcb0872309c5704f0399c23c0c8dd8d231bda33c491c8e52a0572cd45bd902aa0df41bc91a8b5d22093d466e492e5155a39d46e78f511a5a181c58c9075227e37245568e7519be36946968b19087244f44c18ac91f6d36966d28eaca27f36146688da51d5a10e489f913d02220404564925f23122d8c95a4df59d1a21b47018d5f1bea220c008918c9b4b34b483a8dc90c0e36141458f6720923a344368e031abe37d4441801123193d469728dc9155a373c73a8f511b4a323c0f78dc91a4e337c9728aad1cea338c6e486071ca2337c9aa873f075a380c72a873d2156380c39e8dc90c0e33bc7be93ed13960984824832517b643c29f6cb1927da4b4c6c292f31a6d42ae82290ab13960984824886d19e23e2c1928ded0d6236645a18dbca1572c649f692d31b0a42ac69b5355a6aa415c4e5904899c74b7c824886d26aa380c6af8df5110600448c64c8f98364dcc6e78c8f19c6380c6af8df51106004496f904919ba21b48c64ce39b9e4d5496f90489b4b3d446e492e5155a39d46e78da5183607bc6e4860721ea338c6c293ed13962c348244da59ea2373c9b98dc90c0e43d49728aad1cea36949f68d8515f635c47244c8f964e412466e886d26aa380c6af8df5110600448c64b27964e323c4e58f21229e44fa5d6c9cb18b62eb28c6cfc3231a3fc296fc9cb25bd349e693898b21e5349e6938db11b92181c7104d2799f637249728aad1cea349c66f89cb209221b49aa8e0311061cf413093031efd) (ReplayFast.packedGroup 4 0x12e517de32549d78b1f210636f43db914ca1072fbc9d790831d5a4abc5704ead97de4ebc9728ead19d6351a756d2e5275e3ab45f790f5270e34b425f8c151efe3e0c8248ac70622484a9c3cbef275e2c7c97293870152326a7c1c34d1f063b4c00892ab0f7642e2756cbef275e4b94756910d164230541889212a75f4b945f793af210630fc5708beb1b922ab45588e74a75f4ebc6de4c3f97de4b9461f8dc917d62ab46388e74987f4ebc6de4beb97d630fa590cbef16424b9464a8d6a95632fbc9728ab127423e749428d67209131c66388bef25ca33ac7ce92851ace2fbc9728c7119d64a147ce8d031b92181c8248d1525e2333c9c88d5900161cbc5eb90cf17ce33da6b3cd671c1a2ed47734c7197de4b946388dc90c0e43d45f792e51a063c3c69183111f3a3924718831e98e34ebc6de4f0fa1ea2fbc6e48607158e3c3c638904897d7420c6e486071d5a2fac5f792e5192a340c7e58e7715c236f4675928525b24bc47148ccf242648cc7078ccf27224f043978bd717cd2fae5f792e5192a340c6e4860721ea2fac9de8d230622484c97893b51cbe4daa942c7bb11424a12718ce3127224bc25f7d2e517de41d460a90f31b9e4dcc67d8d2d12f612147ed92ad063e364c6c586d51b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000010000040180011000004000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000010000040180011000004000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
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
  exact peel_all [8,29,34,47,58,66,102,106,114,134,156,160,175,176,186,208,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
