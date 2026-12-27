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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 99517816152117)) (leaf 5014110)) (.fork (leaf 67626206978075) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 673) (leaf 35736342732825)) (leaf 4596271)) (.fork (leaf 4243811) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4227369)) (leaf 4587989)) (.fork (leaf 99509896388629) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140200551833759)) (leaf 58384669)) (.fork (leaf 4243835) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 131403384938543)) (leaf 54876693)) (.fork (leaf 469013799703) (leaf 4473289))) (.fork (.fork (.fork (leaf 4358521) (leaf 4506057)) (leaf 1143928535577245169356555534414)) (.fork (leaf 58399683) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 136904835915945)) (leaf 454248047345)) (.fork (leaf 68727060930605) (leaf 4391245))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4407779)) (leaf 4325657)) (.fork (leaf 1228113899115955198964373258352) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 139105067032699)) (leaf 70925010313305)) (.fork (leaf 58384665) (leaf 475322802985))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4555261)) (leaf 452368769771)) (.fork (leaf 4407711) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 128107668906181)) (leaf 120407194820635)) (.fork (leaf 44) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 450892194535) (leaf 106115288703129)) (leaf 1064700371882249584611865968782)) (.fork (leaf 458812007165) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53286355050)) (leaf 105015105675311)) (.fork (leaf 1242966761957119472988094644342) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4407727) (leaf 110512261243017)) (leaf 470758843163)) (.fork (leaf 101716972740661) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 46734412161093)) (leaf 931005867666333555936184696888)) (.fork (leaf 66527500738601) (leaf 4243757))) (.fork (.fork (leaf 4489613) (leaf 127008828055651)) (.fork (leaf 4309317) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1109252612881106658073752371264)) (leaf 4301323)) (.fork (leaf 4374801) (leaf 4456919))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 106115557138605)) (leaf 4456953)) (.fork (leaf 128108608643271) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 42334217674757)) (leaf 140202833862815)) (.fork (leaf 64328477483107) (leaf 55990941))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 127005338427527)) (leaf 55433817)) (.fork (leaf 4276533) (leaf 122610110881991))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 35738356146207)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 58384695))) (.fork (.fork (.fork (leaf 55450203) (leaf 137997098901595)) (leaf 118211393167559)) (.fork (leaf 655) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 577)) (leaf 141304224555201)) (.fork (leaf 136905775308983) (leaf 139104127590573))) (.fork (.fork (leaf 66526426882073) (leaf 136905641074869)) (.fork (leaf 4309265) (leaf 121509793800333))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 85222151577731)) (leaf 99509627953173)) (.fork (leaf 47834058006599) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4292893) (leaf 140202699514015)) (leaf 53332287332425)) (.fork (leaf 4538777) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 127005338443943)) (leaf 58384685)) (.fork (leaf 4456839) (leaf 451160662759))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 585)) (leaf 106115691372703)) (.fork (leaf 65426780905495) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 67626072694811)) (leaf 443509318355)) (.fork (leaf 457201197817) (leaf 56498907))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 99517815234611)) (leaf 125909315919971)) (.fork (leaf 55073325) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 68727732084829)) (leaf 55958169)) (.fork (leaf 53332555767837) (leaf 41743278143))) (.fork (.fork (leaf 53332690051161) (leaf 68727732084845)) (.fork (leaf 66526426767385) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 78624276406403)) (leaf 53331750395977)) (.fork (leaf 1129066605497276867736515969096) (leaf 467805692693))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 128107668906183)) (leaf 64328209031237)) (.fork (leaf 4588027) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4358445)) (leaf 4407783)) (.fork (leaf 140203907735727) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 43756789853) (leaf 54499815)) (leaf 4268551)) (.fork (leaf 4473315) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 57730333745221)) (leaf 98)) (.fork (leaf 123709622509781) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4325757) (leaf 4309347)) (leaf 74225826193411)) (.fork (leaf 85214097530891) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 649)) (leaf 53330676293649)) (.fork (leaf 443643552467) (leaf 4276531))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4555257)) (leaf 43488321625)) (.fork (leaf 123709622493385) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 688339999733990172990103502854)) (leaf 4506061)) (.fork (leaf 4243837) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 66528037642313)) (leaf 123709890928845)) (.fork (leaf 123709622509721) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 673482905652448238364382052364)) (leaf 4260161)) (.fork (leaf 70926889607261) (leaf 4243813))) (.fork (.fork (.fork (leaf 58384741) (leaf 980510172086854270676569718796)) (leaf 4260225)) (.fork (leaf 35738356211759) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 66524279136309)) (leaf 56171187)) (.fork (leaf 141304358985951) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1228113899115955198962762645616)) (leaf 1129071441495734758279361364040)) (.fork (leaf 56908557) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1049843277800703140339202981928)) (leaf 105015105904687)) (.fork (leaf 122609976598687) (leaf 4440549))) (.fork (.fork (leaf 4587973) (leaf 1247920940039705221737177612408)) (.fork (leaf 767577834835439090877182820374) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 51133264076869)) (leaf 62129453998121)) (.fork (leaf 4489697) (leaf 4342113))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 53331750412305)) (leaf 4325755)) (.fork (leaf 437334549187) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 92919001325703)) (leaf 53332555767885)) (.fork (leaf 4243795) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 70926889590881)) (leaf 435857973953)) (.fork (leaf 48934106505241) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4489645)) (leaf 139103322218701)) (.fork (leaf 113811198697607) (leaf 4440517))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1158785629363652716749034913876)) (leaf 123710025162911)) (.fork (leaf 473577759523) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4522395)) (leaf 461765157637)) (.fork (leaf 96214716899371) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 136901614280873) (leaf 132507191861423)) (.fork (leaf 72019286728707) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 139103322218709)) (leaf 1015176725534081272640691126410)) (.fork (leaf 623) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4227393) (leaf 57629541)) (leaf 136901614280857)) (.fork (leaf 931005867408065628105368862776) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 96211495673871)) (leaf 121510330736837)) (.fork (leaf 66526426865689) (leaf 58384765))) (.fork (.fork (.fork (leaf 49796268086) (leaf 56924943)) (leaf 1242968575382764907674482425974)) (.fork (leaf 455456154355) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4211019)) (leaf 136905775440087)) (.fork (leaf 136905641205941) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1129071441495734758279226654792)) (leaf 732911280207620468745741565960)) (.fork (leaf 58384761) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 134705544192197)) (leaf 111610833232003)) (.fork (leaf 4374813) (leaf 53328528777233))) (.fork (.fork (leaf 53565813) (leaf 117110136316053)) (.fork (leaf 68726792233005) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 762606125262424593148619816980)) (leaf 54303183)) (.fork (leaf 123709622493337) (leaf 53002939))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141304358904033)) (leaf 56892171)) (.fork (leaf 4358441) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141303956299993)) (leaf 127008023060679)) (.fork (leaf 4530727) (leaf 478410187567))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 70922862534689)) (leaf 4309293)) (.fork (leaf 4358501) (leaf 70926621139033))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4522495)) (leaf 1247920940039705215139034103928)) (.fork (leaf 141304224751841) (leaf 56711925))) (.fork (.fork (.fork (leaf 4489723) (leaf 464584073995)) (leaf 140204444672231)) (.fork (leaf 140204578824383) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 44535522664463)) (leaf 4210999)) (.fork (leaf 45636067449) (leaf 4571551))) (.fork (.fork (.fork (leaf 40132468775) (leaf 140204577906811)) (leaf 55827081)) (.fork (leaf 57449295) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 119311441764563)) (leaf 53778831)) (.fork (leaf 1252872095844639916863203786938) (leaf 4522493))) (.fork (.fork (.fork (leaf 4506097) (leaf 693292363247137775041065943048)) (leaf 599)) (.fork (leaf 4227417) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4424089)) (leaf 4407743)) (.fork (leaf 95115071037453) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4424185) (leaf 657)) (leaf 35737416605713)) (.fork (leaf 871577492225609516479488393248) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 55630449)) (leaf 70926620958785)) (.fork (leaf 58203051) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 66528305913909)) (leaf 136903762026697)) (.fork (leaf 83022322917507) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 55040553)) (leaf 58383297)) (.fork (leaf 4473319) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 96210421899303) (leaf 55024167)) (.fork (leaf 24740152582149) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 990405230067978467210733617168)) (leaf 4227353)) (.fork (leaf 876496006111077417330701516834) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 46173003905)) (leaf 250)) (.fork (leaf 631) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 767577834835439091427274276902)) (leaf 1138976170883411369896697167948)) (.fork (leaf 990414902064898750246514917392) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53332287348761)) (leaf 41877512257)) (.fork (leaf 37934560485379) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1143928535577249675704961974350)) (leaf 98416693764227)) (.fork (leaf 106115691372719) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384705)) (leaf 1084509830362490931463398277174)) (.fork (leaf 53959077) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4563499)) (leaf 4358509)) (.fork (leaf 4235779) (leaf 4342033))) (.fork (.fork (leaf 57729796874309) (leaf 38655893521)) (.fork (leaf 4424161) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 40266702889)) (leaf 4587977)) (.fork (leaf 453979579121) (leaf 53746059))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4440525)) (leaf 132506789159081)) (.fork (leaf 105015642808479) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 53332287348821)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4374789) (leaf 4522489))) (.fork (.fork (.fork (leaf 4571585) (leaf 109410601984131)) (leaf 54335955)) (.fork (leaf 807196751205662006868798095366) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 119311307448473)) (leaf 70926621139049)) (.fork (leaf 55528894341157) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 54352341) (leaf 89619258433539)) (leaf 4522465)) (.fork (leaf 4497955) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 125908377215173)) (leaf 53332287299617)) (.fork (leaf 136904298930329) (leaf 84122371432583))) (.fork (.fork (leaf 31339772813353) (leaf 125907840344261)) (.fork (leaf 35737416605737) (leaf 891386950410734484999266664520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 51132727140421)) (leaf 99517413531813)) (.fork (leaf 130307497500845) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 812149115899509319876720754696)) (leaf 990414901474535384244131266576)) (.fork (leaf 70927023825015) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4342039)) (leaf 639)) (.fork (leaf 464852542219) (leaf 4227433))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 931005867666333557036501762104)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101716973494325) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 56154801)) (leaf 4440531)) (.fork (leaf 4227437) (leaf 4374825))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4374849)) (leaf 4473301)) (.fork (leaf 458543538941) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 139104664461493)) (leaf 469282267927)) (.fork (leaf 70926621139001) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 57056031) (leaf 85221614641283)) (.fork (leaf 132507057627309) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 50064736314)) (leaf 57645927)) (.fork (leaf 1119166711812874212685653246020) (leaf 4506087))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 643)) (leaf 4227333)) (.fork (leaf 18143888236565) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 445120127705)) (leaf 4276521)) (.fork (leaf 50601672770) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4571561) (leaf 103916265447477)) (leaf 812149115899509319876720771140)) (.fork (leaf 473846227747) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1138976170440675999679115264076)) (leaf 45501833335)) (.fork (leaf 4276505) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4456857) (leaf 4276569)) (leaf 139104127393965)) (.fork (leaf 48856629288) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 72018481422339)) (leaf 85214231765019)) (.fork (leaf 4588017) (leaf 55417431))) (.fork (.fork (leaf 135805190037703) (leaf 4325717)) (.fork (leaf 35736342732817) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 1049828770395719859609753681960)) (leaf 136905372803303)) (.fork (leaf 732911281978543932467369525284) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58039191)) (leaf 4555235)) (.fork (leaf 68727597867061) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 141304224686305)) (leaf 4325661)) (.fork (leaf 1049843277800734667185862017064) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 136904835899561)) (leaf 122606218076311)) (.fork (leaf 48933703852101) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4522453)) (leaf 57088803)) (.fork (leaf 4489679) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 118207768879239)) (leaf 1138976170883411369896696709196)) (.fork (leaf 861672762837928402911926845516) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 1109271653573455062323789299776)) (leaf 1188499817268446144018875940960)) (.fork (leaf 693292364427837485998026178580) (leaf 58384657))) (.fork (.fork (leaf 44964896879) (leaf 57731139264581)) (.fork (leaf 4210967) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 57072417)) (leaf 46732801122309)) (.fork (leaf 92918464454791) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 54696447) (leaf 99509896421429)) (leaf 671)) (.fork (leaf 4473335) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 70927023808609)) (leaf 131407277777123)) (.fork (leaf 35737416622125) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 4506083) (leaf 4489665)) (leaf 476799378221)) (.fork (leaf 35737953558581) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 14844950634499)) (leaf 4555181)) (.fork (leaf 68725718556701) (leaf 54483429))) (.fork (.fork (.fork (leaf 476933612333) (leaf 56515293)) (leaf 831958574674898568059919368264)) (.fork (leaf 4555177) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 5021876)) (leaf 134705544077493)) (.fork (leaf 464449839883) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 5021748)) (.fork (leaf 1010224360840251973481320841240) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 39058595863)) (leaf 96217938911367)) (.fork (leaf 4325683) (leaf 4473223))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 53332287234073)) (leaf 4489675)) (.fork (leaf 4325697) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4325753)) (leaf 693292364427837485998026178568)) (.fork (leaf 1168683104938148213610415063128) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 1105924)) (leaf 4407803)) (.fork (leaf 4555201) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66526963769429)) (leaf 48934106603603)) (.fork (leaf 851768033450251791294590943256) (leaf 4391243))) (.fork (.fork (.fork (leaf 58384681) (leaf 140203907735783)) (leaf 53331750412365)) (.fork (leaf 53332287348809) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 457335431929)) (leaf 629)) (.fork (leaf 56187573) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4342109) (leaf 4456849)) (leaf 136904835915977)) (.fork (leaf 4538783) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 95110776004621)) (leaf 645)) (.fork (leaf 130303739125805) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4276597) (leaf 135804250415303)) (leaf 103915996749877)) (.fork (leaf 4506031) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4292973)) (leaf 45631544647683)) (.fork (leaf 140204578660475) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4342099) (leaf 871577492225609516479219892256)) (leaf 141304224751809)) (.fork (leaf 101716973658265) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 118209782145159)) (leaf 66526426865737)) (.fork (leaf 100617059377319) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 437468783299)) (leaf 4358451)) (.fork (leaf 4522457) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 990414902064898750246649167888)) (leaf 4407799)) (.fork (leaf 53823291506) (leaf 4260119))) (.fork (.fork (leaf 44535523156041) (leaf 990414902064898750246649135120)) (.fork (leaf 55401045) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 881482221023039860632889884708)) (leaf 141304358985975)) (.fork (leaf 1104319288916514748262704726078) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4366867)) (leaf 1049843277800734667185996464168)) (.fork (leaf 95117218521101) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 625)) (leaf 439079592649)) (.fork (leaf 127008828317795) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4440523) (leaf 7129)) (leaf 24740957888517)) (.fork (leaf 138003407855771) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 443375084243)) (leaf 134705812644067)) (.fork (leaf 673482905652448238364382035976) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 836910939368709853920291733522)) (leaf 455590388467)) (.fork (leaf 112711552868493) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 141303956119769)) (leaf 123709622509769)) (.fork (leaf 58022805) (leaf 463107498759))) (.fork (.fork (leaf 70926889525313) (leaf 68725718491165)) (.fork (leaf 792339658304644129070137081888) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 53332690001999)) (leaf 4497955)) (.fork (leaf 4473317) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 53762445)) (leaf 70926889394241)) (.fork (leaf 53331750035473) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58219437)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4292987) (leaf 138003542139035)) (leaf 5218911)) (.fork (leaf 52883652708) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4374835)) (leaf 1143928535060736335292688089166)) (.fork (leaf 647) (leaf 4227345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 119311441666201)) (leaf 792339655980340863884071403552)) (.fork (leaf 935920755438411884356153589818) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 48934106112023)) (leaf 101717107974313)) (.fork (leaf 99509359501333) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 42682916941) (leaf 18144022437911)) (.fork (leaf 141304358772929) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4506059)) (leaf 135805189939383)) (.fork (leaf 817101480593356629586108497930) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 68726792429613)) (leaf 42336097181701)) (.fork (leaf 1158785629363652716749034520660) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4292989)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4440475) (leaf 4407751))) (.fork (.fork (.fork (leaf 4407775) (leaf 732911281978543932467369508872)) (leaf 4325655)) (.fork (leaf 4506001) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 136904835670185)) (leaf 95111849811981)) (.fork (leaf 4227457) (leaf 4358465))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 47380054034)) (leaf 4440493)) (.fork (leaf 132506789388457) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 30239724216359)) (leaf 822024830477183337389646970892)) (.fork (leaf 1143928535577249675705230868558) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4473257)) (leaf 1183547452611514839356069757022)) (.fork (leaf 51129237069845) (leaf 4260151))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 124807791796355)) (leaf 827006209981051255601953816590)) (.fork (leaf 4276503) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4260167)) (leaf 18144022437905)) (.fork (leaf 76425118900227) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 140200686117047)) (leaf 4588001)) (.fork (leaf 117111747322053) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 122) (leaf 473711993635)) (leaf 4243821)) (.fork (leaf 4440461) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 438945358537)) (leaf 4260193)) (.fork (leaf 4391295) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4309357) (leaf 4489631)) (leaf 44535523156043)) (.fork (leaf 4424129) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 58384737)) (leaf 135804116164759)) (.fork (leaf 128106594902153) (leaf 4440469))) (.fork (.fork (leaf 53017886822) (leaf 172)) (.fork (leaf 4571527) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 4473337)) (leaf 54494462076)) (.fork (leaf 54663675) (leaf 681))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140204310323383)) (leaf 4596271)) (.fork (leaf 121509793800269) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 469148033815)) (leaf 136904298930377)) (.fork (leaf 1247920940039705221736103870584) (leaf 442032743119))) (.fork (.fork (.fork (leaf 48453926946) (leaf 85218258296859)) (leaf 35736342700049)) (.fork (leaf 4432411) (leaf 1005271996146404661023355322390))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1257824460501553204927940493436)) (leaf 965653078595662189055595044870)) (.fork (leaf 444985893593) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 135805726941411)) (leaf 53582199)) (.fork (leaf 99517816021045) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 56875785)) (leaf 140200686117039)) (.fork (leaf 4211071) (leaf 4260217))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1109271653573446052925511303232)) (.fork (leaf 940910596906454227163330347068) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 109411541508227)) (leaf 464718308107)) (.fork (leaf 1178595087991454503741959667804) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4563499) (leaf 53332555702301)) (leaf 871577492225609516479488393296)) (.fork (leaf 62127843385361) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 135804116164807)) (leaf 51944013910)) (.fork (leaf 141304358969569) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 47832447000599)) (leaf 96218610196615)) (.fork (leaf 635) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 87421577420827)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 132507057823917)) (leaf 4301323)) (.fork (leaf 130) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 4440501)) (leaf 53942691)) (.fork (leaf 4456905) (leaf 4334095))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 452771472107)) (.fork (leaf 812149115899509316028228730888) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4473305)) (leaf 4407759)) (.fork (leaf 703197093815532109814848192524) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4473303)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4440571)) (leaf 62129454227497)) (.fork (leaf 1134023806189555049689116655690) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1188490447982663666200514658400)) (leaf 119311307415701)) (.fork (leaf 55530505150469) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1163730740281207899548793618518)) (leaf 58384717)) (.fork (leaf 62125695672361) (leaf 4276579))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 29139004465157)) (leaf 473980461859)) (.fork (leaf 70927023611969) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4571575)) (leaf 110512261111943)) (.fork (leaf 69823216672815) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4325685) (leaf 841863304062557166928214392852)) (leaf 4555191)) (.fork (leaf 4243763) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4358523)) (leaf 29140078370853)) (.fork (leaf 4292909) (leaf 4235779))) (.fork (.fork (.fork (leaf 470893077275) (leaf 118211393151111)) (leaf 4358453)) (.fork (leaf 141303956250817) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 461630923525)) (leaf 46843117578)) (.fork (leaf 4522451) (leaf 4456897))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 33538661785629)) (leaf 119311441764553)) (.fork (leaf 665) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1084509830141125496230477217846)) (leaf 128106595147973)) (.fork (leaf 4334095) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4292941)) (leaf 4227357)) (.fork (leaf 59928820162629) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1247920940039705221737177874552)) (leaf 4399639)) (.fork (leaf 31339638497305) (leaf 51272843340))) (.fork (.fork (leaf 4440533) (leaf 4276563)) (.fork (leaf 615) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 451026428647)) (leaf 127008023044231)) (.fork (leaf 792339658304644129070137147440) (leaf 460288582399))) (.fork (.fork (.fork (leaf 455724622579) (leaf 443777786579)) (leaf 95115071070253)) (.fork (leaf 110511187435657) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1178586625400023222798062420060)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4538779) (leaf 1262776220732490710621275799678)) (leaf 110510650499207)) (.fork (leaf 105015105871919) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 57990033)) (leaf 40669405231)) (.fork (leaf 70927023349823) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 34637770743847)) (leaf 31339772813337)) (.fork (leaf 4211023) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4407755)) (leaf 4473241)) (.fork (leaf 4489725) (leaf 4456929))) (.fork (.fork (leaf 136905372803241) (leaf 1168690358751333830316596461656)) (.fork (leaf 54532587) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 4374837)) (leaf 132507192058031)) (.fork (leaf 42334217707533) (leaf 4424141))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 69827109511223)) (leaf 56138415)) (.fork (leaf 1188499817268455153417153937504) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140204578889967)) (leaf 4358525)) (.fork (leaf 131403384741935) (leaf 4456873))) (.fork (.fork (.fork (leaf 4391269) (leaf 112705378295877)) (leaf 4506063)) (.fork (leaf 100615985488007) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4243741)) (leaf 53331750412361)) (.fork (leaf 4587981) (leaf 133))) (.fork (.fork (.fork (leaf 4587983) (leaf 51129505521691)) (leaf 54680061)) (.fork (leaf 4424105) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4243781)) (leaf 653)) (.fork (leaf 4432411) (leaf 53188935))) (.fork (.fork (leaf 140202833862871) (leaf 130307497681093)) (.fork (leaf 4538839) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 466060649233)) (leaf 58186665)) (.fork (leaf 56548065) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4538837) (leaf 1010224360840251973481320742936)) (leaf 55056939)) (.fork (leaf 52212482138) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 454113813233)) (leaf 35737953542169)) (.fork (leaf 99515801968661) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 53926305) (leaf 4555255)) (leaf 4506085)) (.fork (leaf 4325725) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 45099130993)) (leaf 70926889607285)) (.fork (leaf 1010214688548219814063071363096) (leaf 4342097))) (.fork (.fork (.fork (leaf 4588005) (leaf 54843921)) (leaf 69827243728959)) (.fork (leaf 136901614297269) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4571571)) (leaf 851768033450251791294591041608)) (.fork (leaf 44535523123217) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 827006209390692394298373619726)) (.fork (leaf 56531679) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4588003)) (leaf 68725718556749)) (.fork (leaf 51407077454) (leaf 55777923))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 66524279119897)) (leaf 96218475782191)) (.fork (leaf 4260169) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 53331750395921)) (leaf 4260177)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424081))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4243805)) (leaf 56351433)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4489713)) (leaf 87420906365063)) (.fork (leaf 132506789404841) (leaf 4571545))) (.fork (.fork (.fork (leaf 56367819) (leaf 141303419248833)) (leaf 463241732871)) (.fork (leaf 46734143692805) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4342101)) (leaf 136905372803301)) (.fork (leaf 57613155) (leaf 24740957921293))) (.fork (.fork (leaf 118208171532423) (leaf 742796666782183246296282071052)) (.fork (leaf 822053845287203943693542785036) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 26)) (leaf 457066963705)) (.fork (leaf 4276601) (leaf 140204310323415))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4268551)) (leaf 4571537)) (.fork (leaf 1228113899115946189564484649072) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 62126769446957)) (leaf 4292939)) (.fork (leaf 58384725) (leaf 39192829977))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 458677773053)) (leaf 57269049)) (.fork (leaf 136905372803273) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 127007486189767)) (leaf 4309253)) (.fork (leaf 44535388905489) (leaf 42414448713))) (.fork (.fork (.fork (leaf 57285435) (leaf 633)) (leaf 4456945)) (.fork (leaf 583) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 64328745918563)) (leaf 445254361817)) (.fork (leaf 127007083520135) (leaf 95119232573485))) (.fork (.fork (leaf 141302345490653) (leaf 48185458718)) (.fork (leaf 1119166712108040132263515553860) (leaf 2698708711537573147103288501221146424141955106))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4243717)) (leaf 4391267)) (.fork (leaf 53330676293661) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4260137) (leaf 4465183)) (leaf 4505997)) (.fork (leaf 100617059360903) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342041)) (leaf 87421443301511)) (.fork (leaf 4407767) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4538769) (leaf 55531042086981)) (leaf 141304358985919)) (.fork (leaf 68727329169461) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4538849)) (leaf 4440573)) (.fork (leaf 575) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4260113)) (leaf 141303956300009)) (.fork (leaf 140204713140347) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4505991)) (leaf 99513654485013)) (.fork (leaf 29138736029701) (leaf 57252663))) (.fork (.fork (leaf 4424177) (leaf 65424633258007)) (.fork (leaf 139100905971885) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fee4c9868495fb2bf40be4aff95fe02aa5fcc7ff16292c4e4358b1297ef029448a4bf58c360b125f9c77d08d92fc6080884e97df14f40ee4bed874e00ba5f5c9a50d2d2fa61a887fc97cf13dc0c44be5919217225f1c2730e592f8621180bc97bf24b43184bdd891a046a5edc3bb008d2f664af865e97af0c543e44bd5898605525e9c8930b292f4611c86f0979f0f9c0454bcd81da20d25e5c52503892f264d8869e978f0d7c4014bc591a217525e1c27f0e792f0627e8b06977f06445834bbd919a2c1a5ddc5d1160d2ee613c8b06976f1cdc5834bb58cee16325d9c67704592ec633b86e4975f19dc1ef4bad960e0ffc2f54aa5954a2c1a5d5c539160d2ea60ec8b06974f0e8c5834ba5805a2c1a5d1c9a1160d2e863498b06973f0d3c5834b9d8ff62c1a5cdc4f3160d2e660c38b06972f0abc5834b95960e1d845844b93960e03ac5844b91960e148c5844b8f960e07045844b8d960e0e345844b8b960e00545844b89960e26b45844b87960e1a745844b85960e0d6c5844b83960e20045844b81960e1c5c2f54b7f960e10342f54b7d8cee021a5bdc5f9160d2de633b89a896ef1afc5844b75877e2c225b9c04b16112dc64b28b0896df19845844b6d863a2c225b5cb0900620a82513ca2716112da6584869905412d9e4978b0896cb18cc5844b6385ce2c225b0c7a316112d7e2478b0896bb04745844b5b90d22c225acc55716112d5e0fa8b0896ab0ef45844b53960e1a845844b51960e0d845844b4f900a2c225a6cb0909fe2c1a5a5cb0905022c1a5a4cb090e7e2c1a5a3cb0708622c225a2cb09018a2c1a5a1cb09127a2c1a5a0cb090c7a2c1a59fcb0905e62c1a59ecb0912e22c1a59dcb0904ea0a8259ccb090e5e0a82500ca0116112cde584828f160d2cd621e8b08966703345844b31928e2c22597c2ff16112cb63d98b08965719dc0e74b298c5e13c429b870d04a221340a687f910ea107c0404b278f3a0ab2592c01316430dd426b4b019602151c1714a238eee2c245138a2316152c8e43086450a0a2c6c2b0842d16462c0455c8b19061e10ec17183690a8e117413d812716412c8e16983ad05c52c8626681ea963720f455c8b1a963f2aec58ec83d1637226c0f54b1995fa264c5278a4d04ca05f43428b02962f23442ea8294962b18d40fc8b1396262c544e78982962b29a453584a71296181418c86f6962727444c14b1185a60eb42164b0d907a167c44d876916192c3e4f685de961b0ecc55b81ea961708fc0314b0791fa2c1a584c5fd160f1c3c2004b058836292c3914b0388362b843914b01923a2bfe4598afd93260d0257dc3450a292be63f7851495ef05fc28a4af5916e1452579c5bf0a292bc6134851495df1c6c28a4aed88261452575c03b0a292ba6329851495cf089428a4ae58a2a0a8c0d54ae38a2a20840d54ae18a2a0dfc0d54adf8ada17aa56ec20d0bd52b6e36885ea95b30f342f54ad780b617aa56ac97b0bd52b4e0f6874e95a3010c3a74acf92b61d3a566c65b0e9d2b2e188874e95931f143a74ac7897a1d3a562c8f90e9d2b0e2fb874e95831d6c3a74abf88a61d3a55ec6ad0e9d2aee3a785e108912ae63a7829308912ade3a787b908912ad628a81c901b52ace28a839301b52ac628a801901b52abe28a89b301b52ab63a7875706f52aae3a7845106f52aa63a780e306f52a9e3a7882b06f52a9648885ea95470ebc2f54aa18bd600e41504a9f8bd6088c1504a9d8bd61b7c1504a9b86f602a43a74a9982ba036a54bc59d01b52a5621c80da9527036c250881e9523036c43d881e951f036c3ae837a951b036c22a837a9517036c073837a9513036c418837a950f0d4c2f54a8586f613e406d4a8386f6063406d4a8186f6173406d4a7f81de0dea53ec83b06f529ee0e5837a94f326d41bd4a778d460dea53ac36506f529ce404837a94e30dec097800094df0dec02b800094db0dec4ba800094d70dec335800094d30dec195800094cf153c0d54a658cae06aa531c30d0355298603d81aa94bf23c40d54a5d8be206aa52dc2a9035529663aa81aa94af113c0d54a558356271428a4a5383561acc28a4a5186e606aa527c1ab052e1452526c1ab12a21452525c1ab0f7e1452524c3f90541291e04d82a0948b242c1504a438c260a82520c2c1054128fe3bc82a0947b14242244a3b8332112251cc8df089128de2ee8448946b0a442244a338e8a1122518c4490ae21d3a517c215089128b60d58129103d28ae0d58871103d28a60d58201103d289e4d382a0944b059c1504a23913e0a82510c5a50541287e12382a0943b1c0c1504a1b87ea0a8250cc60f0541285e15e82a0942b1dcc1504a13854201dc2f54a118bde0a82507c2a1054a17aa506c2a1089617aa505c2a101ba17aa504c2a1104617aa503c2a10a2e17aa502c2a1035e17aa501c2a101aa17aa500c427054127fe1e5881e93fb25dc40f49fb8cda207a4fcc32d103d27de40f870701b527d640f809901b527ce40f899b01b527c640f834901b527be40f87f301b527b640f84ed01b527ae40f84a3000127a640f81350001279e40f887d0001279615083130bd5278e0a982a093c3224415049df8b260a824eec2370541276e37782a093b30f9415049d7872a00024eac0210001274e000854906f5274600083d906f5273e000807306f5273600088ed06f5) (q (ReplayFast.packedGroup 6 0x1b845084d53895a10443db89fb00c535462bd84ac9a9f12b42bd87b69a9b284409f85890dc1352e3e383fc9a931ec44be4d478e1a21326a2ca0104392bfe57f82e29a87120c5a386289637167c22e83690196083c0b782c300561714432879d0e520ab43488b1b1a8311a428285af0c8a0f3a58ecbf50faa11e46984ce397fe2c446004abb94e22aec67182ad06d2045c394869108d216bc1e78645087614141878aad163934fe37d83d09a7b154c11a4d3b94622f3459c898b027e247c41f86a916562d344094c6998d216d269ccbd912f229e42b44c03954a2f4c4084b199632300c1714b05954a2f4c46e4bfb80d22d243f14afd95ca2b8c1328afd17f62c12630c0e918c134de62b882c9a6b125c1c54d33981e2072585ca2717a6285c5b08465161534c62228b8f11cd34be3ca85f3022134b65f88ad9051202544b44d2b97e22b64144890512d134a65bf881d181e2c5a693c88f0eb1349613286209a4706143f488e89a432a942ed81371021347e17b89c11579347608f8cd69a372f1c3cd4d1982ea245a68bcbd3154a26f443785070eda25a263fcbd3154a2042591c37510352c9e1878c87041e05bc161802b0b8a21945938729164631fa588cae108362c441714d15939e3272689c3d10df60c0a626cc4d103534461cd832099a705cc6734cd597a62a944b78cd319a9343e5e98aa509b60254144850712d23436625800a9a1711c45fc85de9a13093c683cb211379341601485f512f1340e0b98ce7137a10cc4e585bb185533260c28cc8955b21842b08aad085932262208c8906d93406394811699ff0e6c05c4aad95ca2ab267ecb7b10ea1852556caad14961c8c1718bfb19f70eb413282d299f32dd44e34cf788f6103c2de87eb160933d65ed820a99e71eac4874cf18d8e0902677c70d01f92c36586850499db0a242d04ceb85aa00245284ce9907a1412673caa517a62042672ccc1085a15844304cdb955e336a627c5f5189d338e55d845d18b607aa670cbe1138d337e28081b499bb13043ac4c8399060ab266dcab515621764083840705ee18dc0ff8cbf1142013a66ccbf30e29335e2d7877b045d323e647886099ab25bc26e4cd3985e176a668c82d0ebe143a667c0b308362bf43104c4f97721a3c6274ccd8b5e11a43488271010202dc4cf86e70ff221344538c73029a15341558433017e32fa665c5f5156a2ac465f8935127e1b5c4c34cc985be0162663c54d06ea02fa662cb1f0a09330e23d87230fd6103a660c4e504ca0b4c1d682e2995f1174657859e995b2ffc2cf845d06d2191421d8505061e20f465686fe997f1254550812098af148462b4c5583423152642cc85003d301e12d8c06990f321c1464b019602182262dcc5b099932f63208375043132a66548856997724e44d582e2986b30d4376855314de0ab265cc2ad0aa61bb265bc3750a9932d63ec8cb3892e000a658c40707360f52657c2e310c20eb46474cad95c6106c17188610b7a1b1c23d89ab1271320e1e78c8299571fe420f4ca98e461fac38c4ca7818e329609d837c99472f7c5474c35986a301a650c4570b6607ca64fc3750c812c0e23d840f0b7a1fac5814c4f9702313a64ecbdb0d9d30de47a8c3699370dd44834b7995022de25ffcbff05c53266164869a992f053404084d904e211a43484aad955a0b8a64ac4d908d130de5c08bc10fee313a63bc69118ed30f66038c3d162630dc3a34c93850a2502648c6c70dfd323e2168560986730cc4724c8d975a216a61bcc2b186e0db2615cb7f1855322e1cd82be991304f403388ac96132f3c5844b07928a25f2584c3e90de62c240958b06990f26e4642c2b31603057c62dcc5b160209ea639c0b70ff231cc4264c838b5e045c2348c818d221ca2635cc6b0b6931fe34883cf18fb16bc2344c7b989a190263ccb1d101e010263bc27101012bfe1d68aff016531d646a87a698e716bc4538469029a1a44637827105560202638c5010cdd31be4ac8b950ca931b63a487ba98d7019c416813d0ebe143c2204c69888204f40334c6787360582556cae308362c464308afd1622158261acc3504b52a3e5478aad156606c2632c0f311b5318e590821898c3239462fc71101a615dc4c44c5d8ed2141262dc12710c131660b0839b06d5313e0428979189e1ba262bc5e518ab253c10d867d080a301a629c14d0102229c20f884d0ff1314628081ac989f1e3417d4c19950e2ad45578c18989b0dd44374c4b892e0492624ca87033d30662ae8c19033d311e5bf81a6988b0954621c82d03721d7c40b4c4194a60f6a61fc51314ee0a7261ec93309f611c461dc711105a2624074857711ca034a61cca69094d30de12d8c35931215dc06988e5186703a44164c278efe08f42dd8a8717020d2c61381a6981f303c4e54c2786fa309c0cf4c31984621ba617c383027621fa616cbf1113a17644b44c2b974e207260fcbd3183d30a62dd881c984f23540df4c25950e2b7c22c87a498470dd44e54c218f1a24d260fc173102130761cd8406983723541c14c19926a1e344e14c178a02147a60ac2fb18271e340f34c118c82303e1ba8012981b0e2c24b800a9817272c604c37513792c56499855a980f301c429818f1629301e536819a980b106c1718afd18070b4c1d64c0197f61c8a5ffc26505a60eb4216856110c12ff623d85bd0835) (ReplayFast.packedGroup 6 0x3c362bd822a957b04ec28e8abc954704ec23e8aa29e1704ec4e44f098276263a783c13b0b8d3c1624b862d02293c0e24b81bd1579274e24b88ff13a53c0624b880a9dff125c01f4efd892e0c8a77dc49708513be61ba82e502293bde1ba838915792e5e1ba8089172d3bd61ba860313a53bce1ba833c9de30dd44034eef86ea1d4a776c0d1106e2d3a6d4c0d105f236a2775c0d1056a2caa774c0d112993b9e068864c9dcb03441084a519226209c5284ee39226033c5174ee19226149c5a74edf922622245084c41922612dc6204edd9226050276dc9130c953b6648983049daf146c3c58aa29c33146c3628e189dab146c1f589d29da7146c4634dad873600946d64ae78736160c5734ed18736122408a4ecf87360c8470c4a9587361d0c54a4ecd87361d944e94ecb8736138a764c39b03153b1e1cd80de9d8b0e6c46b4ec387361a2a760c39b094936ee31382db1b753afe31387b5145d3af631383569d77189c43c4eb98c4e0f7275bc6270e953ad631384c49d6716241c08a509d6316241808a2e9d5f162400b8b4e9d5b16241148c409d57162443b8da89d53162441f8b2a9d4f16244d74ea58b121d42751c58905313a862c488f698731d1c212849296271d1c4998b129ab7252c3248d5b18713a7e3c6888715cd3a763c6801115793a6e3c688fb172d3a663c6854b15453a5e3c6828b15293a563c687cc9d271e342264e918f1a064a747c78d0cb13a361358dba9d171f0c6204e8991163102743c14918813a1635c8c409d0703845284e818366294273fc51914a139f621f8a2e9cf7071c5a74e79860e2d3a73bc227142139d62588a109ce704c46d44e71893a36a2737c7ad1b5139b62b38da89cd716046d44e698ed62caa733c52d165539960388b2a9cc721146d64e61828a2b9a72fc30915cd39762598ae69cb702d408a4e59905e2af272bc859154539561e18e189ca725ac70c4e51832e2a52727c8d91529393604689d29c970ac44e94e49839a236a723c7f9016d301e4c48c069c8b30045ff4e43978a190421980130a1934ee6ab8d3a9a2f2fc468b4cd392de2fc456c8d169a0b2f646824cf3979233ca6cecb711b3934265e48b95171e34246694c4f97b228c456e8c4e9a5f2f246974d6d97ea35b25f0cbeb130d33f65e48cfc99f32f8467c4e4197c2001271fcbf112d138f65f886c29c772fc43314e3997e20f0271bcbeb00c938d65f583369c672f741654e3197ba11ca717cbdd0f0538b65ee88549c572f244924e2997ca0a0a713cbc50a1938965e288e29c472f142f14e21978a205270fcbe5099d38765f282429c372f940b14e1993ea1f4a70bcbc50fb538565e788669c272f3c2aa4e1197921e52707cbf509c138365f084b49c172fd43a64e0997c21f02703cbe1028d38165f0830a9c072fac33d4e0197d61f826ffcbc907f937f65e4809e9bf72fac26e4df997d6261a6fbcbe3108d37d65f180f89be72f644bc4df197b208226f7cbd900b137b65e486149bd72f642b449d393a6116a6f4cbf513192a6e54d80c09bcf2f3c0ab4de597da1fd26f1cbf50bd137865fa80d69bbf2f942eb4ddd97d6268a6edcbc9022137665e482dc9baf2fac0ed4dd597d614ea6e9cbeb074937465fa83389b9f2fd433f4dcd97b20fea6e5cbd9121937265ee842a9b8f2fac34a4dc5978a094a6e1cbd90b59370651888129b7f2f144544dbd978a05c26ddca550f2536e65ee85ce9b6f2f7439a4db5970202126d9cbd90d9936c65f8804e9b5f2f140cf4dad94aa265a6cdcb691b3536ae5578be7112d34464fa84bf1746100c0b98cd30fa634441b54d6b954a35aa61ecbd3187936a651382069a8b2f346a24ce79746339a690cbd31a4130ae5e68c2a94472f4c5114c6f97c231ba698cbf51a612a265e48d5c96fb2a245be4b2b96722caa620cb6b18812fee5fa8bfa9a872f246a14c1f954a307a6d3cba319a536965528ba31ad5368e5f8831e9b430534453884c9b3f125c2db4d9d97c2238423189c69b372f4c03182570ae536665e787a09b2f2a1c58b4d95979e122a6c9cbc5056e178a6bbcc610dda154c6bb4c2996fe2f3411e8c289813302440d4d91937a363e1ba872a9b1b0e841384d8b89762134369870c9b132f740834c398c0a30e44e789829a331d243dd83d71a31361e0158d7d85862bf60b78caf841e321e64380cb06d232bc1698afd08ba35f42cf4c5798ae20b26c2c369087531864168c6117f1360e3388d81814235fe29b8b2789e234de3178d799af20f8c69b4b1b82a235ee6bd8b1b19c62c9a6becce3061d35ee5568b1a9af30ee453782ac9aef29bc1564d75979e0b1c44a4d738b82099c3de8d71942a2f3450088cb16ae15e26b7cbf5053535b65b882b909c135ae5e985da9ad32f742a04d678efe16ec699cbcd16fe2f1469988149acb2fc45e285d9014e013c6af85e29ac717ec1b84ce3949e29346714b1f979e22526a0cbf70e092c3e5e4824e9aaf28c459c8b491aad30f65b48103142e085a61aca6f055a154c3768bc914da066c61a8c3d11320db25fcca6d03362a4c2388bf9161d2aee53882ad1576045c5268a4f0e5235046718b1e9a8335043484c5581d23152547cbdf104a2a3a6b0ca8715b2067c18f8d5f98ea06fa6aec70b171a243a6adc9630b31356617d8d389aaf204c5a381b71656139c15a4d55923e))) (q (q (ReplayFast.packedGroup 6 0x4072812ccfb20434084602502393da3262667cccf1a4a40865258c009e6330e44f68f30a03f278c49d8e6aa03b407450b8f60a03b406c4aa8a1702063d8c6008b49168e2ff40618e6b141e3a1280dc533068e40666008bfca02f050c6a890130f6e3d8a60acc151be140566528730a02713942998347160540460078faea01f142c7324ab99c922ae4678500d9c56402e78787b6a013098c7a55007956e3172802cce30b3d400e31d85331d09400630e8e209fff136c7ab4ffd91623d2a7fdc3a91eb53fe666e8cd09fef2e9c3e78aa11acd3fd65498ae69fe7301c5d387cf1acd3fc66f08c4d1b453fbe55181be9fdb29b4799890116253fae2ec8db09fd3176471f4fe7847a226461c8d5a98a732ac6a38645160e0f3c6bb8c7d18ed38766708e411c3a110c1928eb717bd38766708e410886387264bc529055637c46378797194532be65781bb0d56325a6bccd79001e142c6294b29965235e2528c9231edd3f8e32e817b11322e9c7ef83351fc53f9662b898313e6276459c8b6907da2cc47f286d512fe3b6c7558f610206043476f8a6114a13f9659883ed13b22ce45b48e1711721e3c7b0813906062cac5088a3b1d7d3f8e6158b8506ee3f8667f8d989fbf16ec5d388991e9e32d45874fdd96ba3d727edcfcb18553f6665d8c909faf351c677811319553f567ae871d1c2d33e65ba8cf89fa71eac1028da119553f465558cbe9f9f2d7c6ed4fcd986a12fc7e5cecd06ed3f2670b871d1f8f2d747ae4fc598fa391c7948fc11f5e36827e1c95502862d747ad80af1eb93f0663e8e471e52003c6d04fbf975230fa7dec9ed1a153ede7db8b129f772ea46144fb993a2260a7dbc9ed1931360e6a48d831a8e391c6bb4fb592aa292431d84c91d0a2d247b14fb38ba631027d8cb771ef53ebe4f08fad966a399267bc4e519ed3eae62d8f2299f3390467c844317bd3ea66198c5e9f4f25542728ee917fa34940138b6d1d153e963cb8df69f233e4465d4fa394de29b474e4f9d9f3a30127d0ca4f149a3e7e6928ccf1f3b2b846004d5b94d6356a55dcabb1f3716446684f9988de12fc7108b25161d3e5e5d08f4e9f2b2e8413182551f273d3c6058c029f23293c52684e51605332e5578cca9a532f346944cd597d63352681cbcd1742340a61bca3115aa30da613cbc5179a309a6a5cbc9173a352a7c7cb6917a60ea42b94d0f97e2343a664c4c717b2332260ccbc515b23062616cad71859370659d86fb001a37027c6cb3d0af61b243334c8d94a604ec4908c8c9f172cf406888730ccd3e2659d8913070a37027c3cb3d1226158c3334a9b8a36233c54d4f85967a189c02986669f072cec2c486a91b813e0659e8589078e199a7bfca530f1a11fc6464f7d8f1a1ce454d4f7b967606a46e04f79967a080c3334f7794a60b5c6464f7594a602b46464d1b94a618946464d5d97921bd425f8d5c9adb2d9c6b64b1d883a1f5c58e4d2396fe2f342638d2295172a2c68d4f7397e616e27b8cbf304c13dbe5f9817895532f5c55481829edb28045e686d89ed728045e6898a9ed32f540724c9d945a327267aca2d19e93d9e5148be706b93d965eb83b493cf2f1c4f388289ec72da45e980629ec32da45e983d29ebf28045e6898a9ebb28045e685789eb72da45e982169eb32da45e985729eaf2f4c55285069eab2f4c55288dc9ea72f441094f5197d22ac42e54f4f96fe2f3440e4c47979a311a61fcbcd16fe30fa7a6cbcd16fe0a727a5cbcd16fe144a624cbc518912f6e5f38aaf04752aae5558bdb156a1d024f5caab17b62ad41434bdf97be27ac4a94b7993ca125c29f8b7896fb2cdc3c686eb16f93d264f2878d07562de2553c9e503c22de25d8cbd5154e2ec25dacbd5154e2ed25d7cbd5154e2eba5d9cbd5154e2eca68aca2d1a293d1e50986fb02d61c227a2ca13122613543844f43942616242d587089e83284c45187089e7f284c12687089e7b2d4c2bd812303f936d651884970b1e36d279dca3106ea08cc6da4f3994621e343748db49e6f28c40a78db4963720b40dc8b1b0bf61ac262ac82d18aa06e26b1c82d1636358a636c36d18da0f5c26f4c0786da301c06985769933066c64c85de9a17342c0cd4d199a32066a79ac19b05920d52799c19b08e213ea67dccfb05c534f6171835905dd2c061d980410ed2203a6c2c3b3061e2c046c24d018766010458086a498bb31741d94c6598ca0eca6c0c30f097636044a2805c990b0c3c0208c8508752c9e187845d1b092c1e583830e9b07360c17e830e9aff35fc128814c992b05346578c9495fb2bf430b822e99df08bc6778b269afb0ab43738d7d074234026c3c2ad0102361c461811698af0ab43ac8d3d18ad32061568c81022d3cc601a85de9e5f106c05985bd0f1132a6654841a9a4b34940594c87990e15bc25d4f2d8da612ea6c6c6e7010235f46c64f2b8dce02046bc899f083d3ca6373899f016d34de69b834d0dcd32ae0408cab1af133c64308cf103d5324664888609e4f218402880909e4b226c0f54c5b98b607aa791c04108ba1a926bdc041107a203a66ecd7b19b928be37d8949145d284637d858514212cae37d845f16553c8637d83e09e3f1bec0264f1d8df61ef278dc57b0c8e28ba5a7c57b07222d3a78cc57b01ea2caa78bc57b043d3c562bd896c9e2715ec2f34f118af6020a787c57b04d9) (ReplayFast.packedGroup 6 0x314c6d3836b137a363c590800b189605cc5d18c3313b635dc5838d8321d6260c25f81591a22340c5988cf315122c3c5f48c0717ca2ca44b98b85220a31546b88143027e3b646608ea90c3206ec647912117ee374c88551219d923fa46968f509ba71be41788dd2a23f2dec1028deca23b328c706511b82ca3a7a88cc6011ee9445e1b78ea89a272b646d14ff39eda04fc7548c8f0d56442a88ac2cf1fd233ba873c79f21cd3f364ed8d7713e62c1c8758c5707da3f3462b83ed13b6445450c8fe518ae32e46198c0707da28644c19103221e3f8c62a4fcd98a632e488a8a6d1866301c4b08a19097e100c2dd8fcd05be3f5c7f9879f18aa385c689910ea22b260c889ca191f9222e40578e171fba354402f51118302330a887cb551f1d440e59889db14320c0c2548d3f16563a9c7558dc506de296c3f28f66a20b0cfc6cc5109943235dc583898313b2344408f8cef0f3e0b3c6de86731d763af467a8db89a07226468150fd828639947af8bd517da37ca7e4c9d916ba28647ac83031e3a34fc7e44ff392c230ac65987d906ee33fc35b8ba7066a36645c38b851bfa3a7448480fb15ba3ce265ac8991969435e59b8b7b1cca0dbc6bf4cb5897e16ec65a8a88a1f32cd487c4db9960e2fa408f855919de36043cf82cf046236e287fccb921da30cc62f910d197230cc8758a870c3a35dc4f98b071b0643fc65c8c33144e43ac543861d1aee27cc5838e2521ae3fcc0098c57140228545ae8b211306357459889df0f5608146298d7f06de2cac7548f19060604fc7e38f5f03ca02bc20c862b1cee43f47ad50ff93062cc44ef84bf0dea43bc8798e21180e1abc0df8c1b18ea369c62b90ff221243fc30e86f51c42004c5908c3321e6301c87784bf13be2cc44f98b07220a0c0c78e8b2b1ae20dbc62a8d7f173a2dec7cc510596ba28544ef8b311eb227f45f289f3160e43e46bf8b7b161e2e7462a8d71027e3aa43558eb0a213314c594910912aa3b6c882823f05e239ba882ccc1150e187471091050d5d44265ae8a1513be289c7ac8f5b047e360c6bd91090286330464791031d9a2644792510d962629b4799510b9af6167c7928ab7160144265fb8b5d142a44146608f5f21b22fb45098da2a20f330414f8ce116e22bfa882cd7b191e440c76689911e49440e6bd82df1e49440616f8ecca1ff187437a8e210d5e33fc25f8bd1075231545ce833f21aa3e6287eca591e8143e61b78b2b1cce17b487c8ce0a1f72b646d150f996ee3afa87bcf5921eb1aec7ad50f38dea2e9c6b350f18c563afa877c6f51aba2c9471050ed99723ee458a8c3318be29b47994fb99f72356a875c645079e31f469b8f291a8e35dc4f98b06a1d301245ca8b7b1b563dd2873c2cf1b793ebe0078faea16b42d464450e58f3e36f2871ccc102862fb41cf8f5f16ca2bfa870c79921bf291c7bd50dd949210bc1f750db895638d286cca01028639d40f28f5ca1af18746d38c0d1c4942e654381730c3a38940df8c1b18ea2c1469690b8a1ab2e146cc50d39746369c6838cfca1a31f3c7a650cf98e233f2866c63b16da266475650cb942a43263158d3aa18f2d8c50f84191ebd42265cc9088a18b2d9c1bc822112520fc47078b4d1bb5430e5b18f5ca183388c6af8e3aa17f2d943908f5ea17b240c6ed50bb9ad6348485cc16519ed42de5958e70a16b2e8429a90af1ad542ce29a8da2a1630fcc2688cf6a15f34346d14b45968a2d0c73a507b89360aec83d50ad968a040c0868d5514c233aa855caaf156238d2854cc311b4536a66d480a2a14f278c50b8f631ec22d245a381031b5239b467590a594923a2a849c6d512fe3b6c8498eaaa1472f9463750a19b2e357c6d150959db639ba849cb471ec53fde3e78ff7212642547a74fb38ba6278c5a48b471f6639ba84fcb5f1eb1427639d8b331d55426e482889d19ed42663ec8a88a12f241444e9018a12b21042978e3f1abe388a849cc5118460bb40098d931c7d2c0e27281d30fe22c0a848cbe51f9d400e5249002996b32d4615508f85723f3a7ceccfb068e14cc7ce508d94362d746cd508b99f6059404a9020a113095460150879eaa1db471f504798fa411c723503da07a32fa842cad721072edc7bf50819d9e0daa789cf13093d41fe4198f2c9b7f1e7c6df507d8c7629244cc907ca0ef41dc67d507d96da3a1283dc61d092238947009079982e12aa83bc2bb048a4082839d07319f541d601e8bbf1ee9415e82b8c42991b21fc56b8bb71919412e4f1904aa0e722744829020a0e32a8471f506f96ba41b67e380af1eb141ae57b8e00a0cb419467d506982e63d5281ac491051240d2833c459197d41961f984d12041418e5b38ddaa0c33d6482fc8b91c2d41764ee825f1b89416e2488e00a0b32e846b550579ae2322282aca190232385a829cb6d1c1d414604a8165064e333a827ca1716be3d8a826c6a71ead3fa656c8fe8a0972ccc39d8e6aa0931264670504799ae11dc63b5045965a407a653cca71b6536466c88e12a0872cbc4f0900ea08338ec6189008a07f2f9c2948e6b1666368281ec637183a38ba81dcc210dad40e66638c6ea06f327c6f550359896042c7315033968e3992818cdfd172a3782815c5d3205540be6958f28a05b10bc5ba8e84a0572cb44f18e6aa053292474250279ec6286c6688c88a03b25545728ae32036)) (q (ReplayFast.packedGroup 6 0x36065c68b8f1386304c703513f939a24045af8b2d13da3f3c71588f30ede240c4f38a5f0dc53aee36e82211cca44e66e2839d1bb5451e5d09146a27b43ac65c8c3318be3ccc58a913d1f722a1c89c840313062cb44f98d771d7616ec11e913f18ae24046c08a17047a16ec5438daf0026308c6148b9b18aa0ea48068bc713763bd26c0cc531d6208f4543840318aa2e6c6148c23002636ba75dccb91866317c7998b15227a3ee489c8a690806260c4ef8b2d13e643ac6038a1516c63aec65c8c33180e2d8c62f8f33162a44f47dc898313be44e46bb89f3160e360c59690eb1b02023c88a8d71028604fc76c8cc11d5222fc5ea8c1f02e62a1c20185971c4a1abc4e18013037e327c60d8f55191e27c45e38a7d1fae38424f8cc211d8a100c5348ecf220231e408f81df1fa1307e62991170d5635fc60f8bc703de27c47084c1f82e62a1c2018c1f150e100c0058d351c49307e60f8f55171a2e3c67285291c4a1abc4e18ecf182604147034ce59982323c8855115a1d62a1c2018c552112002c69a8e249b0330cc6038b630806277c59689f321d636048758a87080642240058d351c49360662a8d71110204fc76c8ea9117e2f547158ddb13762f946c0911518a61aac75f4ebb98ae24046a78c55076e0cfc75d8c5319ca445c52f89031f9e22fc76c8edb20d936e60868d549d632cb450b890113be443c18184a916561aac7584f958bfe3aba672ca15027e12a48364a5f93be2ce44f78a271d4e3aac7b38a5f19eb3e047574ebb950e165c6d786af13863b148808ff318422aac85b8add1d3942de4ef886d0aba2f545f390b693e30e646c04fd797ca37c2880c9912201445654385970f2e38946088df0a27b32e489c84031306277c59c8c331aee27cc5838b2d144e43ac3038a19229e301c2dd913d16a22d7c5ac8b6718ae31541db91150dba39ac7328e171b8a1e7c3c78fd71cea1f9419d836f0d56455288ac3b702e616ec50c86070806277c4f98b07222a0edc0b9840313e62c1c4f886731d763af467a8ce518fe3e546dc836a99cb2cb44ef897f1d52181c7558a19144e2ce44f886731d7633d436a85bb13e633940618db70f3e1e3c7eb8edf0d562fc47a14db780be19cc6db86ab1e3536de75e85bb1fae24646db4ce59d522f5466084e51b0635ec67285bb098e3e5c1bb8ecd05be323c63c4ce598a6445c3558d7f19ca167c5808add1782324465d90bd1a49445670b8dc50f3e33bc7eb9089001626f41b58cb31896363c7798ecf187e384c1748931222a2b242bf8f6ea27b32e46198983229e301c50c860713be2ce44e691391aee27cc5838b2d144e44f42dd840302e62e848a68a751f2544f662b8fe522a2385c6e288b90f1e427c18184a914222cac7558a3b14c244f28aaca6122a73d1c1c78f66a25f33046474db799d61d8c6db50bd933a30fc6288f36a2a31b548a58edb221d45362dd8a190c0e277c59c8b2d144e27cc8a6879f0f1e3f5c8a889df165a25fc02f90bd225d45466e291310fca1c7c6ed839d0ede39a45958edf071e44b4738514da29a16ec50c860713be2cb44f88a2713e6385c33986d512fe017c75d8ebd1d563aa47878cf51c56376c4798edd018602ec48181f119d636dc7eb514d8b76286430389df139a2cb44f689f32296385c3cf8fd722621c7c3719140a17b3c3c85e4db7826636da76ecb3910323c547538ea11dba3d9c52f8a5b169e17fc70f86ab1e35387e7b48e1f146e37a28a7ca190c0e277c59c8b2d144e2d8c8a78d71027e3b647508eab1d521b5445f8e172262376c3c78819229a35528a7cb631432181c4ef89cd165a27b48a58e170e3a3d744408ed91d7222fc8a0514d94763da28a5cb2d13da19cc02f8eb91e1e45028a3d1471f2d45267a7914785d63d2a64bc3c9192d451611e8ba11acd450e7af8a351d6145066ed8e2b11e6279a89fcba11a653f2e76c88bf1bb536e62638ecf1b72314a7ebcc531fae131c7e58f96a27b00747a1513b8fca371277acd810f2e36bc77a8012a01b2d7c8068f58a017402c7e750ffa1fe44e289ad1351c41353e5ae8a151ae2353c7c7513994da44a289bca87162e44d669a8ba30016300a788cbfd004e34927a0ca3b14c20bc43408f691e223d02899c65d067e44647838e4ca263276c50c8e171b8a1e3c3f2912f96622ce45138ea71d56445c6aa912d94c23d9a895cc670b4144a64f68cb92241449e5ea8cbea24b044c12c89d2a2331974882511b966a445a578cba304aa197460190d79a0e2c3a7becb3d1ef942ce56c90b29fe7044c12c8ecc9f532c547d48f32a21322642dd8c2aa247226461551219876342a7e6cb35221b0dbc73250ff997243fc6198c5f221a32e47e691211f9a32e487591231b4e26f45908ba313b635dc4f98b0713e2260c25f8b312212260c19f8a7718aa2c3c6b88b7b027e445c6bf5109a21205cc6d3800b13e62c1c4ed8ba306d61a9c7498c13137a2c846c78d1113062cc47f984bf1306050c86b8e651ae22c3c6ff8bd506de315453b8d7f220a384c0b48b8715ee328c7fa86011c193fce6608c4b19be3fcc578911a9fe7260c59884bf13b627cc5838ff30daa25fc76c8ea91ae20dbc62a8d7f220a384c5c38af71fea2b7c88c4ff39662276c50c8b071b0644546de8dc50e3a1be47f98bed1a25448e7e68cb91866340c603512193e6) (ReplayFast.packedGroup 6 0x3ee44ec8a1919a22fe462f89f70c8a0f3c8898c89113216ec61586b718a232cc21a82ed0fb23b94629917b0daa25fc76d911b221e36846218b7b0cba2c3a8bdce1721ce44c445c8cd709523d845fb8fe8a2f333f46d0517793b232fc598917597aa39928b9c5d91b1145c656c907f886e36c2772cd471a922b8c5728cf71976324461089d9156a2abc32283cf197e34145ea85f505562f943d58c651b4245745bb8b35165617b41788ce0a07b09645fc8c5f156a2ac4621915f211229e40058d9f1c5d439e50c90e6a2df06ec754515f97f2317c6218c4521122bc44de8b851b1e44628b1ce4717f2317c4ec8a190c8a0f3c63e91630dba050c70b8d711886197419f915ea2c7276450c8ab515622abc7238645079e31f48b189d914323b8c70b8dc522621c7409f8fd51eda2d1c31581d522dd458e63b916316ae3f548b28e1717861e7c5988cd71d52044c5ea903ca2c72fe462f8d4718860cfc32e8c4513b2286432283cf02b245b470b916302b20cfc32e89d914322ad45578d47079e25fc77280a322ca2d1c7548bd5197e09dc31b8cdf1da631c47f98f572232335c5fb8b85123237f45f2897320fe37728b1d15d0f56458a8afcb3122be31dc0ac916ca2df3afc7334ee38daa25fc8b28b471d521aac771516d956a2ac45e1879f19ae044c76a81771c5d459636a8ed912fe2ce47ae8f5f03ca3b8c5198a371dbe2d2c7544f3ba1fe391c6a389f3160d455e53689830c8a0f3c63e91571e7632045499164a15f42bc7ab516b98ea39528b4cb6722cf376c4798e2aa2cb16446358fb6a2c72e8c6218c45211245864de8b211b1e37fc5c29118a2bf276450c86dd028639946e28e1703aa1c747b6515d95ca2b8c67b8d491af632ec6484fd5943204fc4bf8fd49e7743fc7238d4713e62c1a87ac3a921ea3e3a6fbcb7b1b41334e65987d91bf935ce6518e04a22f2f946a383cf068614c47968da1228b257485bcb7b1bf9322e2dd8f4e9a0f12fc6d38d071511455e32283cf18fa32042c88b2f21fe391c6a38c1f1a9243ac8ab8a8713e6277c6688b07155e2ac455a8ae315ca2fe462f877f191642dc4fe8901011e349c8a28c8916c6445c3bf8a87165e165c6d789c3037e308460d8cbf21122f546218ea9027e35c288bcc5321f2368488b8d711ae6050c7088cf7137632ec7968c911af6092466951178efe2a1c6219089001634d471250b78c8a43ac87f8e471a8e307c8ab89f3160e322c1e78c7d19021644668877f17f22ad455790b718a6445c5b18c89047a306288bcbf9156a2acc55789df150e2cbc6a38d491bb6088445f85c10e3e3b64595911717aa1aac6d08df718ca2b745e081fb04ee02fc6288cb71e7638345f68b8d18524564644515b962a27cc4f68cd1160e31a45498c98a2b328547af4df795c62b9467b8cbb1921297e50a90bea16f1dfc4ef8a87165e165c6d786af1386308485b8cbf15ba2f547d18ea922021c7c5e38d4299170f3c63e8c810b2233443bf8bf915ca2b8c55a8ab315622abc5438e471a8e35245f28c8b07321dbc4818f2d1b42297c4808d271bee45146698c891af635c40a18cf71fb1297e2c88b2f14be33443bf8bf915ca2b8c5588aaf13be37dc5ac91590efe2acc5578b2f174216ec11e8c290d6e3294609914d18de105c5ea8e4d1d522f1c38f8e2aa2b332248ac8d711922050c67b8cbaa2b3334c6bd4a5f9a4e2d7c758913f14be1c7a669ca8717c241e471250f1965e28545b18ddb082a22fc76c90f11ebd326e54389f10d5e38927d2c5bb228d37de5fc8c5f15662ac46218c45067e2e646fb914d0d4e31fa8a6cab3155e304c74e807f18dd37de4318417081637dc7098f0707ed322e5f2877f150e391c6a383cf18fa31dc2cb8daf199a1abc4e180130fda322c6108c9f1e5a15743cb8add1bea37bc5648fa2a2af19141e78c7d1902164459789cd21fe391c6a38c1f21d627cc4f689df19a22c1c6348a93155e2ac45598ab519322c547dc86071432455c32283cf18fa32042c88cd121fe391c6a389f3160e2fe44f68c691526326458a8fb9229e32242dd860718be2b945718ab515662ac455789df165e27348758ba1229a2e842dd8b2f228e1adc1bb8c231842322c77a8c4516b23d0c2e08ddb1c562f945e388f31f4a3cb28a6cc53229a2e842dd8a190c0e277c5978e471a8e2f941cc89031e5a326c77a8c4516b23aec7238d471a9233dc65d8c9119a635ea8a6cb011bb6350c5ac8bc71886311477a8c231b1e32dc7798c3f220a384c5c38b8515923bdc560899d1c1a3dbc6d08be3222e45328abcd2716be45447e88e171bb638ac45c879f17ca2f1c479909f19ae3cb418189271bee3d0c77d8096a29b1b8c4f34b018b821c7c69f91309937308c64d8f9714f229d46fb4f4396562f5465f4db7942e418636e895520c13f4650b88bf0b823b6c69f90609a0b131c6828cc91f452a46548811f0a523f42836cba102e6300c00585bb1966451a6ebc7e51b8a375c672cee501453f5e2688f7493e307bc2ac8ece98e72f946098e931c8e351c1e78f2d19461fb46d0852918e528365b18a15165e2ce44e889cd0442050c7158ddb1ebe35c447989e7111a1b8c7718f87228628dc7578a0d1cc942068408c7e983f27cc5838c3b17f144567878fce9deb26f4601513d9432276408c852b1c2d43fe87f8a6d2279)))) (q (q (q (ReplayFast.packedGroup 6 0x3edc303919521fe27b46a38645079e31f4640859122b63ee46688c691f6e286430389f3160e342c8c88c890b762ad45598ab1155e307c62f8b31139a278c26391510b7619141e78c7d190216446688c691f6e43fc5d0914b1f4a348c62284610eda0ddc42e8b59183a35a44bf805f220e3aa47878da117aa428c6ed4d69a1ca35a466b51519a4e2d7c8a88e17117245b45e3900ca32b314c82ec50b20ba3c6402f4d69822635a28c9c1590f562a228a5cba1228e308c77a5133973a44ca8c8ca1916622ce44f18a270c0e2d8c8c88b63139a1b548a58ed91ae1464670b871d0f1e3d74521ca43231f3aa409f518d870e3afa8c5d10f228143a66b89140a3030d1c2998ceaa3131eac6fc4bff97462abc457915d0f563352722c65d1746391c6d08b7b18fa31dc0ac88751bfa05b41988c131e0e38145c38c45223140f66289187886a37bc664917f80523962691ccb31a4630fc0148f02a2fb432475f4ef79806002c4de8cb31a4630fc0148ef6962319cc36a8edb1b3633aa864c50b13c2291c864510793c2003c59a8ea89e7705647f988a5161d439650c810921c9460e2858b2a9c1b381c70685a71945290e50c8dc51c2e0d9c38e8e771aa23d72666ccb91f51455e78c8e7699c7338c5568b071a8e391c8ab8ccd197230cc62f8f33162a260c521912f23063ee479d90ff13c644bc64786f508062cc46718aad160e403c62991071aba1f6469a8e229e77338c5568b071a8e391c65c912f130630cc87f8b132086314c79d8a17142a315c8368c069e7744bc4f18a27197230cc62f8f3b225e2d8c86c8a4916213cee603906d1e75290e6718aad160e351c7238b15130632e487f912f148645f47dc917f18ae1bd42018c33230e278c89786f5097e0a7c2018b3119c62ab45838b5d207a39144fe8bff17ee403c6299189171a2dec6bf800f23022a847118013182e2c846ae8cf321d240ea8c0d0ef0c7e46028c4d12f028646245ce8d7118a9462637a84bf161e1f6469a8e2297ff44bc4aa8c3d18022ffa722d12f12aa42347225187980e2e9c6148c230026388a521d12f12aa338c5568b071a8e391c65c8c3318be2c544c190ff1626410c629916f1f72165c5218c0720da315c5af8a171fda366c7225185897e01842018ba721e616ec6148a9d06ee319c7678af90b41441e5988be5165218fc39d800f220d460e4c190ff22de45f45895181a1de2f945949107191d45fe37a84bf21fe2e8c6d389bd16422c3c5bd8faf1afd45f659890ff13c6351c7238a191f5e39948078d7f18a6056466583ed21a6315a665c6dd13c6332a521d0430286100c65c8b3113c6289c4fa8a1516c635c473290d91eba3d7c62a8a0d070e290c5e583b7066a240475f8c570d1a42245cc8de5001626f41b58bf513a6363c77991010f2e40567b78e12a2df1b7459889e30c0e28647328ccb9cd620346e24ccd99c62ab45838d471c8e44a28bdca491ce93f265ce8fc89a432e8c6904c6598ea36c281dcbe50c7e33845b88ccea07b32ec1e24ee5804e40627e4c65d161d2a3e4e18c130d5e3b1c7068a8f1c0d444e59789e10c0e39943b38e6a9e77315c7f6902b162143ae5d08c3ea2af328487fca6d21fe391c6a39157183e43ac32283cf18fa3cec5fc8c5f130632042c8915b19a2444c5d38ba3173a32246938c4307523f247dc86f50efe30628b1cb5722c527de2af8da2a12f293c52690969f930fb47e4516391963512682c5bb1856308c4de8c5105da10d41bb8ecb0d6e30845728ab5155e32fc68285f5114203ec4b9863f1d3a458c15b8ad91b61458e766865d1ee6300c3b68ed0a2273cec8ab90eb22261bd43bf8c18a2273cec87f8e471a8e19141e78c7d190216448ad8cd113062fe455a8aaf22ae307c8758fb913b2444c87f8e471a8e19141e78c7d1e76260c640859122b63ee44ec8ab515622abc8ab90eb22c622642dd8c2b0d6e0ddc6118cb3184230744de87d913ee1b7460184610eda32fc6c48bd519ae39948738b3522f231da4fbce471a8e22642dd8c2b19661f6461189bd18a210d41bb8c1d0d6e30844ec8a19156a2ac432283cf18fa27dc60184610eda3b944ec8ab5155e391c6a38645079e1be48ae911f1b422cd47548bd5197d3b964bf8d8919ae1e7c8738dbd18ee0ccc68287ab22b927de44c85bb1856314421a8377183a1adc4ec8a1913ee2ad45588645079e3b94629903d1a8e35245718ae519ee32ec64888990b7630ac35b8c1313b22acc5578645079e25fc88d8da116f640ec5ea86ab1c1a2f04632503b96623aa281ece1721ce2f0c8b98cd6a2c73cec5fc89f715ca2b8c87f8e471a8e455c32283cf18fa260c640859122b633447dc8c8913b2458c67b86dd028635c48af815918a6439c81e8cd6a2c7276479d90ff1c8e19141e78c7d190216444fb915721d6458c36e81431ae2457c0ac8c5321ce40f466b5163a2c6391c6a389f71976276450c8645079e324481d8e471a8e35244ec8a19156a2acc5578645079e2f640ac915f16ae35c48b2813f22f60ccc8ae87ab199a332c59a916f18c945ee4ec8a19167235246de878f144e2cc437c8d551d52457451d87ab1996319281dcc531dc6439c66b903d1ae204fc88d8da113b22ad45588aaf16621be4754915d17aa081465f903b17c1444e69383ed222645ec6449177113216ec80a8c2aa2f7) (ReplayFast.packedGroup 6 0x1f6469a8bfea2bb3f2467e8a8918862eac5e3895d11960ea46678b090e663cb26a7cc7713e62c1c5fc8c5f19a232248078b371ae2310c7e487d91a6a2ffa658c29f179219445e3895d1bce2c247968b410e66387445a8ce09f8b3c9c32283cf18fa27cc5838bf918be43746408d8921fe328437a8c1f19723f1468b506f974633f43ec8d3517fd3f1650a859112aa050c7e28d7116f6310c578906f1a4d456e5678db0a1bb19141e78c7d1e4e307c65c90ff13c2345c86e90ff194219141e78c7d19021644793915b1f72362460f8cb91a2e05646588ba70b7630ac65987d919fa3f12658cca11c8e27840a186dd0c8a0f3c4f98b0717f2317c6688c891ae243947e28c4319ae2dec65850dd98ee142c5988e6499632e7432e833f1e7546566218c5e9b133c9c6c48645079e31f47938c1f197243fc68b8c810b2233446348fb7208631dc5fc8c5f15662abc8ca89e1194232c464490dd1a9e457286ec645079e31f4640859119a22fe468b90ff13c23c9c60f8cb9232a2abc5598c5f18d23edc8218c77194232c4644859712aa43747938645079e31f4640859119a22fe468b90ff13c2307c65c9195155e2acc62f8c691f6e410c63b8ca1196232242dd877f0b2e3e945d086b706ee304c69e50dd9a4e2d7c50b8f8f1886428c611801317fd36264f98b069a9f165c7d28c2300262ffa8c3c4350b2e14d48c3814b1b6540563bf859722023a745e0802911ea3ce45508dae9a7b3b2c67f8b2f04420f3c7328fc517aa31bc69e8be50b4e15945ac8d43188631145e39101202932c63bf8597165e16440a18221079e28545b18d71218639947e28c4317962f5469e915d0b2e42240058d3517fd45764808d269a7b38ac6ed9167178e2f947968c6f0f2e304c7255195983e32e48ca8e469e4f351c7239128a217278473283872215448642891209c93097c6e24ff382b23fcc1bb91229b7f28640848dbe9a2f345c4c15151979a2d748134d179a2e19141e78c7d190243fc8a8912913e6391c6a38b0715622abc37a89e10c8a0f3c72491a518a62ffc60b84ab1bf22f941028da10e7643e2724c9f31c8e351c5838d831c923c9c69e8ae30b2227b46858c5f18662cc44f0915d127632c47238d47160e45745718ab51562334437a8645079e2e8c8af8d4f17461dfc6508d831c923c9c69e8e470dea27842728c7d234231dc5ff86af002606fc60e8b21183633f46d28c031b423f045fb8bd10eda362466b854321ba32a419387631e5e210c6dd4d4f991230a4611801317fd32c6693823f19623aac25490a6a3432784285918e9a2f19141e78c7d190216444f68d0b22a2345c8948cd118d23edc32283cf18fa43fc4f98d83160e32042c88cd1234239247938d3d15c633dc5588aaf183e2cc44f68a2713c22ce44e88d4f011e466a6a7d15d1a9e19141e78c7d19a2468462f91a31942278463e919f18ee2ffc0df8c17183612ac8448be118860f247e0918ea34732242dd8f971846468a6a7cd271202353c8d38c89060616ec8c18c7719e2403268bcd471c8e44a2806cbff181e311a8cdc77f0c8a0f3c63e90ff13e6360c5838c810b2233448d08e491e4e34f45718e47183e2cc44f689e11672274449d8e731ce23aac8c184a908d631dc8d38d271e1a32245d08fa506ee31446118c1d2336004c8b98daf19ae2a842a1900d1a2d3c366a88f0f1e1a27345b190e89f2708f42dd8ba11f25469e50b8b5f144e366c827910f1952174c52b8e731f1a2d3a6a7ca1716be278459c89cd233233d46a791671c56366c84f89e7195204342c58a491421469637a87ab20f145ce55a8ab122e536ee272849921ba37546548f2f01fe04cc49b8dba96eb2ed479c50dd949243745ba8f1f1d0d463e8c78d70a0f337e483c8bfea347004c5ff51a1847a165c6448c77233f142c59789e1142a45f4733519d9b5e45fe0098c171846311c0c2917ea3072cbc4f0918299e332ec0c28cf099eb0c0c78e8d7119e9466e5f28995230e1e5c7965199965e278420a85c1231a2caa878c90321e139167ec8d7aa2db308c0098bfe99630d1c2998ca89c5f2b247b74ef797423bda867c77f1b5d2ffe3bf8e22a14705ec5cd914899eb2cbc59c89d1060612a478e914319e945464c191291c8e351c32283cf18fa32042c8915b1f72465450c89f31c8e351c5838645079e31f46408c1f166243fc4f1915104be142c754897f1b8a0fb437c8d2722ba25bc8515151943227cc7238d47160e27b432283cf18fa320455a8ab315622abc60f8d0b166243fc4f18c7702b245441f686f91a4e45745d18bff0f56433c4bf90e51b7a335c5e181131c5e32c46fc51518c8a0f3c63e8c7702b228644f98e471a8e2c1c55a8ab315622abc640859119a2317c59890ff13c6454450c8645079e31f463b81591c8e351c60f89f3160e16444f1916d0c8a0f3c63e8c77143227cc7238d47160e2acc55789e317fe371436a897f1db2441c6b88e45188545b66938b5d1a9e310c32e833f162245b470b5151991216ec5d38c2b1a460ddc42e8c1d22a225fc8728e1719ae2f0c6b4519792de428a806cbf71b8d428e8558c2f1b49433e88391511b42433c2404d69822638ba8a8d1071d5236845ea887518dd2c4659889e313e625fc58885d31d5546566a38645079e31f4640859122b63ee450c8cd118d22cc487f89e313e6)) (q (ReplayFast.packedGroup 6 0x335c5868bd514763c9473b818510be3c3c6f58be51bb528fe7328ea91cd22cac272912f12fe1c7c2578e710b3e385c6e28ddb01761e7c3c7857d19ae3b7c51f8a4118ba32b42fa80291f35290e7b38b119ed23c841c74f9ba2ce376c7968be50aa237aa8a3cef5072e451a8a5cd0b18be33448a58c8898a73ce4288514b98863114131914a994f0b7c2639147030a329a64ccc7d1932314c63e8b1513da3e6a64ccb13190216444f68c9919a231a2578c62b1619314e7228fb8a30728dc586518d942a280451b8a3b1eda07946aa4d4d942a45927bccc331902349a7cdcc9918d232047cd4e45a29e260a885cd011e462f6e55b8c5aa1b7305c86d4ced80c233b282ecb9d18a93fbe4f18b31201d2e465c88b0e9b2f2b7c5d68a871fde365a646cbf7222232346fd502d949240b2888c4e51e22349457091109a431244729517d865e372a669ca871c49338e5438b16a0832e6c82050ff9896368a7fdcb551ff536265368d88a3231dc467b4b0796c2366c7b1802719d53f7651089e116620fb47ee4c2f985e38d27eecccb1cc9316662c85a09b1336245728fdd13e62c1a713ca871c4d43d65aa90f49fbb260c6a38e471b1233347ee91911f7232e44f990ff15c2338c669917d1a8e391c37a84bf19721f745d18d21137a2c846c78b0f1f262cdc5c28c1f20ba446409f8d7118a945f662b8a17230a307c8be8b3116ba285c5b486f5097e11bc6c189e116722f6c61a910b1c8a13945fe8a491ef202bc0868d4d1f8d3de67bc8139060627848c68b2a9ef3442c2728e4516ba285c5b48f5b1e222eac7118b251ef145f68be8caa99a7351c7238ccd1fba46447dc846f197227cc87f89f518762cbc6698c57142e30cc62f8f332306314c2cb8cf5183e16ec8bf8e2299eb285c67a4cd39a8e391c66691911f7232e487f8fdd19a63e4c60f51919432351c7238cb913e643fc4f08fdd232212fc5788c5716d22cc41f68c33162236fc5218e4919de307c7f98c5295e33f746a38e47232232e457851919a8e391c8c88fdca3172e8460f4d7b9642394a60fcc33180d30ee61d8b129fbb351c72391289b2342245cc8d9099f310bc67c4d89930636247ee8e471a8e2a4c4f98b06a1af3e4c6444ce782e6339c5d190d697272ef479c4ebd9d7a19ca8c1c9cd16263fb45af9182a12b42547ac4b8b97162e4c7cc4fdd9b1232e46198fdd183e285c50a8c571f26301a61ad193164a2ffa60fcfdd21fe362465c8c3318be3ccc60f8ce3186a11bc65c89f31b0627d487f8d7b19a62c4c37a8da7001634d45ff4d7b98ae2d7467a8b13097e1bd45ed917d18a62ffc357801322022c848c98f251af530d660385bb047a3e4c62b8c351662351c4f989e1139a27d45af890117b6462c11e85bb08de27cc6c18bff0d5e004c60b8c23095630a462390a3171a2e3c0c28c5518f23e3c254909d1d5635fc5f38a8f0792119c6fc8a971d99462e8c18caa986b2c4c61a8c2300262ffa8c1d1830b161704181918a9f2705cc7c9517d96622784285917d1ccd2f6e59889e1047e24ec7378e6d1db646047b14cf596ba2cc451389e1120233d4786908d1eb239cc05785d3218633ac4404cd382e63284598846f183e351c4f989e119a62ffc35789c3037e3b1c6098e95183642246018b0518aa2e345c791a1231e314c5ea800f1afe2a3c5758bdb079227c46518e089e77023c49d8e7299a7165c8cf8caa987730ec7994b29965e39927eecd8921da286465c8c1f13e643fc4f08a27166230cc8c884bf15e2315c1f68b1121ca39246778c531486301c7f9c5bb1fe5290e4f08a191c2e1e3c38e8b3916ba290c7ee4b11966227844bf8b11220e3aa45a88b5d1afe142c6038b7b18a62ca444c85bb19a64522578c4bf18662cc450c8c1f1a8e43fc4f08ba31a06369c0b98c07137a2c846c7905d027e25fc6b890e518aa33bc19f9119170a2bc479d8d4f195627f468a505d93c2441c7548d7f0a162dec5948dfea32332e46198c5f1e662cc45138a1913e643fc4f08b391a922c4c8c88c0720ba314c8368c5716be2c4470b88b90f1e427c18184a914222cac0788eaaa0bb278482e4d1584be27842858eeb0d82190c78c805f21ca34542658a471cf93de64f08b3913a233cc67e8a891afe18fc722800f1a4a463c5958b6516e23de473d4d499e66181c5894d899b12260a724c9e11c91353e0ac8dc504be32aa80aca7d20293c9e5238e74a1bb285c8874d899b12437437a8f27174e30a4611801317fd3b966678b611ec6366c7724d17933a230474e4f279b123c9c32283cf18fa32042c890dd0dea307c65c90ff13c2345c0a18d4f1b123c9c32283cf18fa32042c890dd0dea307c65c8e471a92345c32889f3160e2abc5588ae317f2469462f8cd119123f148ae8fc51e4e19141e78c7d13e62c1c5fc8c5f21ba32046c48aaf156246945718c1f21fe345c671800f13fa457c14f8b35079e31f4640859113e61dfc5ec86f51a922d7411f8e451af640ec658877f0dea197454488a522023c92658cc4311960ea46588a89114a4404792515f9a4e2e8c87f800f053e2cd45838bd90dea19141e78c7d19021644328915f16ae232c8378bd11806002c69a8bfea0df32c48378be512e633847968b41163e01f46f3506f8dea2a243ec8d3517fd45766d08b7b10ea457437a906ea2bb349c11f8e4522ba) (ReplayFast.packedGroup 6 0x2ad45578c211f5e1572855c55f1c16368a8a3cd8315b22a1c5568cd10b2232045458d8919762f8c4aa8ae515c62ad45578ccf162e270c69a8c210aea451c2ae90ab17aa2fdc4b78ff916c230f46008bfd205a325458683c914e5436e6be90db0d963ebc64a50db9306278459c8ab1155e35fc7fc896f21b638d455085750956312c66f90869aff2b945718ccf16c245ec0c08c011e2145ee50b8b6917c625545728ae3187a3d6c600810d22f62ff2705c41d1e49436e5588aaf21b62c5a545cab5155e2a2c7058cd10b2235f45438ad90aba09dc60b8b169c173624556859f1c163c8c6bf823d20f135fe63489831b122ab42cf8e0b1e4633a45f1814314e22fe45498c89142a35fc37a85971f6e2d8c7af8b0d1e4a28dc6778df514e535fe6c48aad0b3e382c83c8f229c172ab46c48e0b161945462c88be312aa31845fc8bf720a2349c11f91509c172a2c7058d8919d22ab46bb8ab5155e3c9421b8d7f150e2b642ae873118ea260c71f8db1013a1c947e24d7f95162ab46c48ce91e4a10dc7058d771e5232546bf8d8d0e4a427416f8db1154230426bfc983166a06ec5bb8be3053e14c41788ce096eb3a3c5ba4a8b9b06382c5568d89197633a45f18d7715ca2b8c5868f25148e2a2c5f68725083a35fc6674a8b9b122ab46748f25086e2ab46c48ce91e4a2c345458d89155a33a4792909d1b622a8416f8c109517260c5458a7d14f629e472d898315422b646d780131642308c5218a8919dd396e6d882ed182e388a545ca8b153e2a8456c877f13223454176806d1cb638ec8d2877f15ca2a4c37a8daf0d5e319c7608ecd0b4219744ae8f53064e3dca8d2ccef047a46945214a8b930628c47058db105da157c6288c171d1e30845d891470efe290c63c8cee9aff2dbc7bd8d7f137e2a2a7e2ccaf14e546966078dae9a2b1dfc4c18c51182e290c6d786f519dd30462cb877f1bde30446d7509d90de327c84e4df595622abc20e87d51c6e15d410c8c4b164638ec5678d309517325463b507995622abc83c4f4d974e3d3281fcb35001e40fa725cbe315ca2b8c45e907d2031331e8218c76a07f2dc44219048a13b165c5d9c2df1bdd382e7058bb3150e427481f8ab515662abc56c8a7317aa31bc66387a494e7360c6b18ae515c62ab46c48cbb199e2dbc4c18ce91e4a2f8c0a18a71152629cc5f6826f1ef6437c5038a0f0efe306437a8e65168e2cbc7af8c6d1f6d29ce6c18ad915ca2b8c5568d891976333c6748f2514e62b645b78a87155a36246748f2517c62fe455a8aaf05da157c6288c210aba392c86f8d8705c216446688c890fd208f46234a73886e36c2705cbb3150e2ab46c48ce91e4a2acc5578bbb083a2b647058a8710ba34d458b4e0b9c0a2e347058c4b20fd382e35a8e0b1abe2c5e7128a73162d35be6b78ac91bc1456e8218fb6943f287c2438f5e9c17107456c915b1c15392e5438be3156a2abc5b7879921be2b642ae4bb39b122ab481f909d14622ecc30886b70e4e270c6748f2515662ac454989830efe26445208cef1852290c11e8b9b15922b2c7258df5151533be5f18aad14e235dc5498cef1a9e361c6c6859113c20e1c6688e6518d22cbc7db4d4f8d56050c50a862b1ebe2d245a38a979ef62a3e5078e6497672acc5578e8f18262ecc6374d7f833a437a84ecaad161a3622677cd63155a29c45498c6d19de3eda7c7cfeb014e07fc60e917298f31bd47114cef97c62fe46448cd10b2233bc4c14ff389de2eac6f0501d97c62ab45388a931f6e31a47fc823f203933be6c390431af93e6e0ad904e9e5b45d46da4a43847a16ec6234a418dea2ffa8a3cab5155e2a1c3d2503f8b2e36245568ce91e4a0b7c3928def086a305c5ff511d9b6a2172897cb15155a29c4549902297c7360c5728ae319ee32ea60acab3155e305463749e7942a0b848b14d47974a19946b54edd95ae38fa77ac6b51bc1346658a8f7918be3cca648cb27191e167a62ccba118b23d5a6adcd0b1e662c5489c8f931ab52ae65438f292251360e6c18ab91b1232446744abb8f0231a455d8d631a31360e4f98d82a27327444c14cc5991e29c65388cc51b11452e4c189ed2296326463e8d0b18be3de463e8fb9227231f464085911a16317c4ec8b2f1b1233a46198cd11886311465c8c891732098c77a8e4718ee308c6c78eef196e3e5c8048a751b32384c5c38b8515923b743038b0113b2273450c8ce917aa1aac1b78da11a8e44c46e286e30fca0e746a189e71e4a442c5f1912f207e447276ece65225e3c9289ccb591a16317c4ec8b2f167228646198cb918ee289c3038b011bb6240c3b791391d5239a4595897f071e39c470b8f670f1e298476f5139965e2d643038b011bb6240c8b38e2b144e276450c91390daa25fc02f8edd1d5528fe5308f449a8f1b748978b0ca27327645979138a297260c4f68c9918fa342c62f8f7918fa32042c88d0b1f7227645978b3917b228646c4914b16b2289c894860719a2391c6448d47147e2e8421a8c9f18a2451a51fca3f0c0e289c5ac89d9165e2ce45ec8a1914821b741108e6b1c2e37146ed80bb0f1e206473a8a611476290a520c607144e2d644ec8b2f16722864674912f148244bc2728bd51a8e289c5ac8b2f0daa25fc02f8eab1e1e38ac8b38ddb1dba2f940618cad1e5a3c9424281851bd5290670b879f0f1e))) (q (q (ReplayFast.packedGroup 6 0x29c46d18ff10abe21bc5dc8e9d1767327c0ac8bb298cb2d8c5568d8919d22f8c0a18ab5155e3d7c5868f2517da28dc8bd89e513c235f421b8ad918ca15727d6c7870b8634c260ccd8319762b945718c19199e3eb480e8abb168e36245498b631f1e31a46688591210e3cc431f8d872092260a843caad19022a2c6c48be31f72260c4ec8e65215632542b28d870d562c327c7ca8b1b122f8c5568a711aee2a4c8978f8f1f6e3ee4096898313b239946578b0ca03b360c6b18fad168e2b945718cbb1832333c5fc8c8918da33442c8912f13062a2c7dc89d9155a32046c48be314e2167c5498e65203a3edc84389831b122f8c556859f20220dbc5ee8d8709363c8a843cc950aca1b2c6c38f2320862f7280ec983155a32046c48be30b3e0bd40968f23192a3ebc5ee504997c62ab46a78b0ca1572ab40dd8b0c9f5b3eb48558be3028628547af50ab9b06358c7d68ae515c62ab46c48cbb1832333c5f28a8b17c603642cf8bf9191231b4668912f0b223ee46408983215629cc79188af2092361c2b2901c9c972f8c0a18fb9143a3d7a824c50b1b953eb66b18a8b1f5a360c5728ae3155a362465d8c19199e167c8248f2309362a2c5788d870b223344634912f1c963ee27d6cc6d225e392c7dc50499b06358c55d8ae515c62ab46c48cbb1832333c5458be304422a4c8248e4b1b06358c5728ae3155a362465d8c19199e2f8c6348c6d19a216446408b0d146e18ac6c38565192a260c4ec8faca0933ee48978c6918da33442c88c8118fa260c5788d870aca18fc3348c951e62321c59a808f22cd392e6c1898315ca2b8c5568d89197630646678be314e22fe45498e4b130627645f18aad143a2c3451b8a331cca2d2c86c4e4b991233442c88c8121563ebc64a8565025a456e8ad8d869833260c6b18be5151636245f1829f155a29c42cf8a93183233442c88c811c962d1c5b28b6718da3edc8978fb913b23f347918bdd207e325443a900f1b0d392e6b18aad17ca306466885911b12392c6c18aad17ca362465d90491619392e63690ab1c962dbc5864e4b9b062a2c8978fb913b22ab46408c7d17ca362465d8be306f20a7c538859f15ca2b8c5498a731e4640fc83e8e4b192a2ff47078dcf18022c3451b86391652321c0b48fb6a05b2d945f18143155a3d7c1708b0ca1572a2c8978fb917ca36245f18221155a29c42cf8a9317ba3c8c7e68fb7165e181c6ed4fcd93b232045f187ab040a361c7e68c9497bb35f48978a8b1f7232046778d8717ba1be466dca1913b22f8c36e8dc497bb1a0448c8afd04b22f7456c8cda99df28644ec8be30dba1f9437c8dc494e732045f18a7317c62ab45388a9320863ebc7db8205192929ce6c383c9203b404464a4c199b062ab46c48cbb17f232248248b0c9517360c5568d8919762fe45728ae315162f9460c8983203a333c5398c89161a41265b28be306f22b945718b6f05c2383c6e88a6318022ff452c8d15942a436a539caad1b1229cc83fcce904de3c92539caad1b1208f46748f250fd2311c6288c2305da004c539501d955a362480e8b0c9f1f260c5f28be304422ab4538859f1526126c31f8f231f6e2cbc5b1808f1bb540766c48c1917f240747c7907f1b122ab46748f25083a08f43f48c4718a2308c176801314e541fe50a8c88a03b2ab46c48ce91e4a30645fc901d0c5641fc644501d946e2ab46c48ce91e4a107460c8c6915162ad4557901d150e2b6468a855d086e319280eca37155a36246748f25183231a44c18a8b17c629c46bb8a93203a2784824501d9b062fe460c8aad1b1241fc6448991086e10745fa8a8b19762f8c0a1859f18be35dc6c68d7d09360b7c2c88d711e46310c8a88787203a38ea632cc650e6134564c189e117c62ab45388d7715264126824898317ca2f8c14f8aad14e2167c54989e122f63edc17a812d1e46451c64a5049a2f631dc31f8fb6a03b3b440ff517b965e399283fc77f083a08f47dd8c5118460bb4009907e9f1f2ab46748f25083a2fe47c7898317c6050c7af90db168e283c51d8e649f1f322411e8ba90fd23d3c6288c2305da004c539c77f20ff36bc550907ea1b72ce40a18f5f1eda2d245a181e51ef6275473a4c199b122ab4668859119d22ad45578c191942360c6b1898313c23624556859f21b63c8c59c8cd10b22320463e8a8b17ca32ec6748be306f20a7c5388ae515c62a4c5398d83130627846c48aad0b3e436c7918b3919a216446408a8b17ca32ec5f1829f12aa2fd47c78bf720a23fe47cd917b16922d1c80e812d192a003c8244f8f9b1233a45568e0b0efe167c7c78aa115aa317479284371c760bb460b8d150b2e36ba7c7cd8919d22ab46408e0b13062a2c7c78da315fa0bb42a18c511f7633bc5864a73999e35fc81f8e4b20fa3fe464a8bfd180229cc5568d8919d22adc7924a7398ba2dbc1c390df1e4a1e6417089911b0e052c43a85a7194e321c63686391f6e2d9c6e74c199afa1dfc5438ad9183215742cb86370e62361c63a8a73156e3c92539cad9130636246748aad14e2167c62e8d1f0d5610dc5398e0b1b61451e1c38b3509322ddc6704cef93c22f8c2238a47070e0fbc24c8c950aca04b46774e0b955a382a86dcd83130633442c88c81151632ec5f190db15b2260c5568cd10b2232045458d8919d2451c3ea86cb192a42ac56c8a8717c6) (ReplayFast.packedGroup 6 0x132450c8ae319762b9480d8f6316a240444378f61205a41fc0818c0117fa3ed46898d7c9f9b40b45d09011137a41628a8ca1922a135fe4ec833b1b8945466c191511afe3924634902d155a362465d8be312aa2b94571907f1f9a2ab46c4902d20fe45445d09011137a21bc63f876d1c753f367fc8ee51752404410c886f1f9a2ac4557849b1c6d3f366c38fcd1afa45de56c8da29f9b097c5f186dd13ba3712808caad1b1240b483f8c23187d45466c18d7f1c9231a465d8be312aa2b94571896f0faa45447fc4d7f93063924634902d1afe39246348ab1155e2b648088aad1b1240b483f8c4b1b4625bc7e650118aea38d44b78fcc9aff35fc2558cdf07da3fe44b790589aff276459c8e4918d2360c6be8cbb15622abc6fc8e3511a635fc4b78ff89f9b0fb47fc4e49a05a2ab46c48a710b3e2ac45578a93130641fc72486071f6e22647a68cb30aea1be47918fcd1bf139267248c812022260c66d8a1913b22f8c36e8ab5155e45dc70b86371786231460e917315f9404655690111b12167c4c18a731e4622bc4ec8be30dba28646e25011955a3624816907f13062f8c5388a932022314417686b7155a36247248ad9205a41fc4c18c8117c629c46d88faf192a10dc8a65011987e40445d384c722b540465568d89205a41fc4c189d919022f8c5388a931e9a311c7db8a7f20862ca48088d8717aa305464a4e49955a3624816907f130627646408be30dba29c42cf8d7d0b762864724902d0b762ab46be8d89130629c42cf8a930c0e3edc44c8c2b19661f646f68a7319a937b68168aad14e22a4c3038fb7174e22644c18c8117c637b45bd8faf1929392666d8e491b7e22bc6c38afd1e46131c0898a73207a311a66ac6f91e4540b66b1902d18da44bc5458fb91432358c8168c6d225e2fe46448cd10b222a2c7dc8cd51ac6360c6c48ce915ca2b8c5568cbb17c2333c5fc902d191233442c88c811c1631b4897898315163ee44ec8c1917c61b74538859f1526460c81c901d17c61c4c12e8c13193e2cdc8ba8d38a03b40745568ab51562044c71980c91e49407657e8109123223146be8f231c2e181c3ea901d1f6d33566c38ab319a940e66c18ce915ca2b8c65d8ccf1c16260c4ec8be30dba460c6e283ed1ff22e948288de1181235aa5f0caad1b122f845864ab3a05a260c5fc8c8919a216446408c19156a2acc5578bd50a160dbc6be8c95207232fa66ac98313b22f8c5988e6497c3358c8168c6d225e260c5458fb913b22ab45fc8c8919a216446408c191b1233a45f186dd0b3e2ad45588aaf1e4a2f846c18d63155a36246748f2517ea40b4636912f13062ce45458fb913b22fe46448cd10b22320460c8cbb17c60a7c538859f155e2a4c66a8d63155a36246748f25205a31b4897898317f23224668859119022a2c7dc8c1915662abc82480bf193e32dc6328bd50376392a824cd63155a36246748f25205a31b4897898315163ee44ec8c1917c629c454990490e4a2ca47db8bb315b210dc6d84cd59afa35fc1c38ff916523edc0ac8ba318ca335421a8f2318e240fc67e8c9497c3361c21b90e719de2bf479180b11c66367c2ba8be098cb0b7c4c189d917c62ab45388a930e4a2ca46f781591f6d45465108ee4a0932ad45578bd5070e32fa816cd8319762b94571902d18322ab46c48be31306412468a8b0ca05b333c50a902d1b1140ce12a8f5695e32dbc17083871ef5392e6378c949a2b28dc51d8d14a0932a2c5568d8919d22f8c8248bed1c9644bc6348cd10b222bc46a78f250b86361a578cd89155a2c32824d04915e22ab46c4903316192bc655d8bf715162ab46c48be312aa29c42cf8a93064e1f5479189df22f63cc47db8fb918d228747fc8b5d047e3d8a819caad1b1233a47928a8b17c6050c8198d8320922fd45568d891976167c57887d51e4645446408d8718ca27845d58d8917c639948c18b35166e32542408c7102b233f2819cd4f1c9644bc6348cd10b22361c8198b49140a050c7328b4d168e3dec5038f5e940b28147af5163942a458a819caad1b1233a47928be321be3192725cbe31f72392c4ec903298cb35f421b8ad9176636c2824ca8b155a36245f1859f20923ee450e89d918ca421c5a58bed17aa28dc62e8bb91fe62b546294b4b9cca2d2c5a38b0d14664362843cc65175641248438a8b1f72276450e8d8917c6050c5fc8c5f1aee2acc5578e4b1eda2d1c5ab8b5d179639945ea90ab17ba2eac6c48ce917f2317c0ac9079155a29c45598aaf1e1541e664a8c811ef21644621865d20f2001c7698c711bfa2e1412a8d98a0f32ab47d68f2497bb361c63b8591192a310c6378b7b0cba12046388dfe966f2acc5578b37166a381464a518397c62ab42cf8bbb1772325462e8b3503763992632d04918ca2a2c7dc89d91b122f8c5568b631652460c7254c65a10e2a2c7dc89d91b122f8c5568a7115662abc5498fb718d233442c88c811b0e319455689d917c62c3451b8b311cc931967258b51168e39945ea90ab192a3c2e5dd8c6f021e3c2c6f08d6f0d1e2af2843ca8b1f7227646c48be3155a2bc47258b471cca1aac58650499b1244bc6348cd10b22412455d912f18d22a4c8438cd10b2228546325087a10e3cc2824d0491b0d421e6c48ce91c162ab47928bb3086e38ea7c7cbb915aa3fc25d9cbb310dd407656c8bab155a)) (q (ReplayFast.packedGroup 6 0x2b846618cba949736245ae8a1b1aa21edc0a18f91198213944408a4b1516366c61e8ab5195a24048c083cf19762ff46928a251e4632346c4814309ca35443db8a8b1982292c65d8d2511023e445ae8c3d17fa323c20e9181144a3c8c5db8bf717560bd46f08c4d155d323653781431982331463e813f187632e47238c770936323441c84591b42441c7944aaf95ae368a55ac13f1662277c7548ee70d5639f25fcc725098e1fa48598f8f9862311a872ca4d20fa33046c15019955a293e5268a4f20313be621b89911df13c9650e82e116ca3d7a867c597219d3e8656b81651b45383642e82a71c193f665c68c3e99d333a47ec8aff1f42360a515c73b166633826c2cd89156e31746c28b19144927ae21b8e9f15ae059471c49e99ae2310a782c99105be3c126a9ca1717a6354a8a1cb4922853aee4ec8eba993711bc64d4ff7974e3fda7ccc6f51f3133e65268cf89b2309546c84c358dea30d27a0c7e5101a3d026b3c23d1acd35865e28bf11ac12e2e37a8b8aa1c32dbc0ce90e0a1eb285c87a4f3b93c62cb479d50d1974e434254dcb3d15353e364f48f8c9f0b27a47c24f7d951a3df2542ca8513d52aae5428aaa97bf28ac5ef4c8f99d2323c7924a25991e167a7a1c9d91e85418650b9060a1b3285486c5075895641d2835c2bb20d53fc63808ff09fe72ee47f94f0d965e3c3288ccb9d223143be23790eea1971aac8654c3797b230da6bfca251afd2b8e2cd8ae2a26f0c5c89b49dd93ba43927d9ca491f653f0e50d8fc29ff7285c7fd4b2993b22ca2842c70121093f1e50d8fc69f7b29b47de4e3d94de18fc3b88e3d15aa0a2471d855f10de3a745918af49c7b29bc5d5863f0ee240b471e8f8f1a3d2bd62a28d309c7b1dc40ff81a51c7a2bd4698502d8ee2250c2a28e3d189a34c27dac2bb05ea12442ba8e0095631be473550d5a1aa37f2811d02316292f6e5938bdb1b093186593859f180a323a656c4e51f2232b2897c9ed19a232246854ce999d236265378d8895172d840c08c3ca0132e6c8045075907241d46fd4be395423892636c2891d3d40065439000a04b05cc543861d226932465b08f5a9e4f2cec7934db99eb602bc6a250a195b24282810ccfb0ee21c048104af1948e2bc2835c86f18962c8c2ba906b1a613fc65db8ad71fe1354e6a887b7027e2da46a98db91eb52ab655690251921360e5568c90990b2ab43228c85200a3c8a6c2caad1b093e467c88d829c9f2ab47274a95955a2a526b1cd6318d939765568e5c9cc32ab47304e5f955a397a573caad15cd3a7e5568e9e9ca32ab47284e97955a3a5a593caad164d32ee65d8d82a01f27848074a9396ba286c7af4abb82ca33da828cd8320a232ea538c2e118b92ab65378aad14e22aec2c88cd118d22a4c5f18a8b225e3ee44c18c611562349c1f68fb515c63edc51089d9205a1b745fc8c5f156a2abc6e28ae5168e2d547328c4317aa26dc0bd8cbf04ee31448914ae595162aec2c88cd118d244bc7dc8c611562349c1f6898313b236dc5f14ae393b22d7c6db4fb595162aec2c88cd118d244bc7dc8c611562349c5108a93155a29c41f6898313b22f8c7da8d8319762b8c55d859119a231a4545912f1f7231845588d2707da2b945f1895514423b9481685bb224632cc3ec8377183a2fe462f910f1886197444c898319b635dc8b990110c7e2a227dacfb716be4182558cab1155a29c455d859119a231a45498fb51f6e332c545912f1f72260c303907f19b5332e5458abb0b223344634912f1f72181c4c189d917c62ca45978b390dba35dc50c8e170f1e289c6658e6b1cea363451d8a6119de35fc1b791529f6b2ac48168abb0b223344634912f13062a2c7dc8d89155a167c6bb8fb5157616446688c69225e2a2c7dc8aad1b12167c83f8ca70df2465c7914ca7957616446688c69225e260c5458cdb1f713ed62dd912306ee32cc60e800b22e6404466d86f920b225bc7915011a02204241678d8ca0232bf463b825f1e5141fe558902d17422a2c55d859119a231a48978fb91b122ab42cf8d7720fe404456c886f1b4625bc79187e512323ed463b4ab1a05a2ab46c48ce9156216ec6538f2495632ab4538902d17422aec2c88cd118d244bc6918575098e2a2c7dc898313b236245f1859f1aee2ac45578a9317aa2ca47db91891a0a2ab45388abb0b2233446348a93151644bc7dc898313b22f8c5ea8b291f6e40b45d08d230aea36242cf8ab1155e462479186f9115e336a682cf231a0a1be47d28f2919b60ddc48c8c1d15fa45ce12c91729a2717d479c4abb93062f8c55d89e11a262ab46c48abb13060e1c5864d139662399277accb31de92aee6c18abb155a344c6c38a8b22a2260c81685bb1f7244bc6348d8919762f8c1108ae515c62a4c83f8f31155a35f456c8d89205a41fc6748c5105da36c421b8f249e6330fc8918fbf16a22e847988ccf1ff22cbc1f889011bb542f65d48bb92179344e81685bb155a35f46c48ce9098e41fc6238c5105da344a8a8cd89155a167c8a88f230df22ab46c4902d1c9231a42cf91511e4628647e68bf720364044437907f19d22f0c5568d890b3e45447918a1917c61b744ee88af1b892f0e6be8d1395b22ab46d884371e493ed67f58afca0372f8c4aa8b5117423fe42648f629f9b360c5f189551b122ab42cf91511e4639246348fcd1ff2) (ReplayFast.packedGroup 6 0x2c4c0ac903d191d424e36a8edb212544565ec8a310bea423c68982fb0abe46248278d390f6e2f9488a508f930632ec2728d252222413c18187b71e422cac787908f1ed140f65f68403097e44040ff91709b7f45c463a8e4ca2af260c59889df16ba285c5048b6916723d7466581e5146628dc8ab4db994de29ac5348cc120220f3c63e8cc522523ef47278f2918be312c7bc8db922e2323a66ac62b199536e65378a1714d229ac6608e4f196640441e78c7d198a44a4640859119a231a44c18cbb09ca2fb46dc87b71e1e335489785bb178644c48918d2518ee3edc1f88b2f12023f3a6dcca6f142e282480883cf18fa330466291291e5229a45358e4f1896462464085911b7229bc6609011079e31f464085911f7a317c66291291e5229a45358e4f189646247fd8c43067e32cc6688c691736448c6148fb719b6166c8274db9a25e2d746dc4cd594122d747af4ded812622f45b78e0e98572d8c50a8f5e9f972d8c7e58f5e982b2b6455d8d0ca2b70b84665514da036002a539ccbb0c1a168c67b4d1395ba2ee46894bc399822304647501b95762b646608c4b1c7210dc6474d0d85123ffc6868e389f9b3ff46188e389c933bec35e4f31a0220f3c65d84e516de2ddc692812d1b41454656e8bc11e6d3d9e8988cc1188e22c46475131998206146474ea784de323a4edcb3107da276c65d8ea7223644c4755909314b6404c7b34b0d991e42b62a28cf6a12725fc3398a1716d23e447b18f61215a424a682c3031a7e12a48988982a31332ec5fb911115b232346d150539976404c2728cf7051236c46468d2516c23d8c8298f170f6d414e65d84e519ee2ff41448db117da3234692860b20a5465e65d84e517da32346928e0f16de332a8c8c70123212aee65d80951575329e5048a9299cf12fc67351538f1e3d0473a501f966208fc80f4cef88de08f45d38c291846004c7114bdba0fe2f6a803d0071b1141fe6c48b19200d332e6c48cc1189a289462e501199823e446c151738fba3d52641ca6f13e644bc6c18c830b2135de2ba8d35202d45b65378f78a02f165c5ff4fab9f56362266dcfb914da408a525cc5b16322c9a635cc6b20453a2e52a8cf719753b765378ad9113a116468d8c4b1e06368c5638edc94133624537814309ca330465d8a091aa21edc5458d251d16323452a8cf715ae28944408f9123023c8c5fb8bb70206285c6628a4b1db2336c5378d8913de050c2728cc1197628246a887b7151634947458c8d144a22047c891811e462fdc52a8cf7176e33146c183cf18fa32042c88cd118d23cd4525890113f60fb45578b07202e30e47f68fb919123f9c8b64cdb9b36427c5a88b4719b6276c7378be72106346c2af85111c72378c5678f031b6a260c5ea8e6899b729bc0a18c8d19823e446c183cf18fa32042c88cd118d23314583910f202e277c4c1510f96263ccc64490a9a15230fa8b6d16d187d3a2e0a184e5197628246a887b7151634940818a17187a3d845a88b5f191a29bc6c48143198232ec5048a5519ee289411f8f23048a0fb44fd89ef176e33147c88d83079e31f4640859119a231a479a8a4b160e405c61c8fed1f7232247f38c3f1846004c5ff501794de050c6608f911b060f3c63e813f05ea37840038c71130612fc6ae91931bfe43b463b8b7b1c8e446c6d04b07a25e408c7db8fb905ea3bd48684a0982863e445258cbb1102330c6758a09160e405c6c48143191a330451280c31d163c8a572ccd118be322462190d1021632cc35a8d30a0f73ccc58a8fb8a02f36245838a171412050c6608f91110233ac65d8cc3149628946a88f1d202e36240a18cc1160e32ec6618a25047e3c8c15d8c8f0a8a10744a18e3b1b1229bc0a18cc11976330c5838a25047e3c8c15d8cc5149628247c88d83079e31f4640859119a22abc176886f18a22c8c69882f51fda30fc6445017991a3a2c7919013202e2d245a38e87141e39ca646ccc1083a323a745ca6f0576050c6608cc51f22360c1e78c7d190216446688aaf0512323c2a28e3b05da21bc6288b231ffa34c464482f51d1546568ca8f3294170aec5578545128638e4176886f18a22c8c69882f516263ccc61f8c889d173ccc5894fb5955e31a479a8b151872408c7998fb5191232cc7fe4b07942e050c7c8888119d632ec6a887b709ca3b9c09f8b69222234947fd8b6116da2c1c7c289f913fa3abc5058e8a955f2eac5d48d53962632247994a099b12050c6608f91110233ac512890114122dcc6268c5c9413050c7c8888119d62cb45af8d510f6e04fc4408b6921ba413c7c28a5b1d5e28247394f1196722cbc7574f81883a40b2525ca4b13052ad61228bb717560bd46b74c4d99822adc6474a4b9b12292c0a18cc109ca32b465d8cc3144a31347918ab521363e0478882f5191e250c2a2841d1a621ad46258e3a9f03050c65d8a4b195a13945fe89d116ba28046a887b7027e2da47fd8f8116623abc52e8d52a00f28948038c8e989b2d7450d823f202d2ad65378143198233147c88a4b1976330c6c183cf18fa32042c88cd118d23cd465684e517fa2ad46a8909b189a323c5578a5b1e22107459889df1ce60fb44808c3b18723edc6468cb91f722a8483d8c76955f29145ae8a011aa531367738e7c991b29bc0a18cc11f22360c1e78c7d198a240461d8cb918ee126c8358da2995b))))) (q (q (q (ReplayFast.packedGroup 6 0x44445b08eaf17c22e2c6118aa71b722a4c8c48f9b1d5e32ec89d918909ca32ec7cd8d2522222d845b4898316722a2c09c84a90f6e3c5c5988b9516de332a89dccc300c244ea553cf29154e32e46198c5f16623c3c6568a8b027212a43db8f17172a2dbc6654f0f89ca32ec6928b612222285c67b8f0f230a3fb47b14b8b9b722a4c8c48f9b1d5e32ec8888b8b19763e6c88891891b722a4c89d8b7f142e32ec03084e9212633dc5d68e57184630fc660826f191d3abe2728cbb1a4a2d848888b6913062ce45cd8ba71d5e04e425487b71e1e3c5c6568b31172a2dbc6654eaf94de139465d8d2516c2444450b9011079e31f464085911ff63d8c6218c5f1fd93c3e2728cbb1a4a2ff45b68b6122222da44c18b3902720c0c25487b71e1e3c5478b8ccb1662383c6f48a451b823abc3118fa70d5606ec7c285ff13fa030c7158e1a972b3abc6f489371f0944ee5498cbb17c232cc1b187d918a20ddc2dd84032276226425f8a891fbe3b347678b9516f61e446ef84910066041467b8adf1ee944ee6338cff09ca330465d8d2516c2444454985bb142e2da4201898316723e446658c8f16de44ec09c830309521edc78b89df166237a47578f85126e330c6758195148a16845018a10a27729bc2728cbb1a4a2d848888a1720220f3c63e8c810b223fec5458f6319863fb462f8c43076e44ea5f0ccc1187e09bc647513b9236384a5c5ca6f142e40441e78c7d1e523f946b390ec9f3736e46828a92a12729bc5509011079e31f465d806119ee359c56f8f291fca43b2682cbc3175230fc1bb8c670b76100c65d8d05153e2b5c6768cf69a0b46445e18ba9187e31441768cc11c7210dc647518994de36e45499011079e31f46608cbb09ca2fb48c48c5f186632e47948c7715b2402c6928fbf18a20bb48c88e39086e323a8c4cd8917da36e454985bb20220f3c63e8cc1144a32ec6628f33162a46247948c7715b234144c18b3113be2c5450b8cbb202608fc8498f9b16262e2c89d8fb89a0b3c8c84d8da305da31448918a431f7e2c4c7f68fb922223414827518994de36e45f68a9323122f845378cb91b7233046628f331526285c4c18fe507da440c82f90dd16be31547f18b1297c343b4521823d1846004c5ff518994de33046628f33162a285c80883cf18fa32ec79591890806290c11e8a871846004c71051899f723f94888918918623efa8c8d1911975402e3cc8cca9f37240c8058f9a952729bc5498be122ae260c6608cc51fa22cc44ef8f33222a2fb480883cf18fa391c7948c7719aa301c56c903514de36244c189df142e100c80883cf18fa32042c88cc1144a0fb482f8d0516be2d544ed8b13188625fc25f83351b8a439c3f28cd71e46047c8b58feaa06b3ee45c58b131fda2d7c81a83030f6e2cac78788491f9d455e65c9157183d2f865378a17198240441e78c7d190216446688cc517c22c54799903d19112f865378d8915262f8450b84031306330480883cf18fa32042c88cd1144a33148298cb91c8e31dc81e8c89180e3ccc4ef8eb116a22d7c5aa8b13188612fc19a8f991f720fb468289db12fe371470b90e70fca22e466b8f231ec2047c8b591889d63260c6608cc51e663ac482f8fb9150e43bc6c48a171982289465d8d9714de260c59889df080640441e78c7d1902164454386f51c421abc00981bf19fe2c8463a8fc92312310c7fd83031fc22caa6cbcfb907da34147b1901322220bd47914eb196263fb481a87b71e1e3ac489f5053942e282460f8b5d1ebd2e2e6c48a8715b2285c2018cc1144a32ec37a8b8b1c4642840df909b18ea3c8c6d8823f20a61a1c6cb4fd194de40441e78c7d190216446688c5f191230cc66a8c77197144565378cc120220f3c63e8c810b2233446628b15199a3ccc63b8cd519113e6619f8335097e2a1c37a8f99200138f654390eea06b29bc6c48a1720220f3c63e8c810b2233045128cbb1ec6366c7ac90dd17ee404c888918919862f4462190351e45417e4c189df142e0fb468289db1eb225fc82f4fe18d56332a84acd8920220f3c6608a2505ea04b47918da1047e0bc484a4fc9866a3f245c29118a07b282481e4f999f321abc5c28fe097c329bc50b8a0920220f3c63e8f291972307c81ecb5d1ebd2a4e81e8a92a32712fc8c94a9394de36245048cc120220f3c63e8c810b2233445128cc5152632246038f3318662c5465c8e471e522f846c489831662277c58a8a091526100c6608a251976404471e90132222462479182ed10de305c591911519a6323c58e8b5f1f72362c7e891669c7b260c59889df14122a4c5ec840313ea330471e8139060612a43db8eb91e422cac7878f151e2e2f546df8cc1191a44547e78c8f17ca45c463d8d389b7f36fc2728cbb1a4a2d845b48983167227348478e2b1f9e45046b6916716de024c7ca8e1e9b7f2c4c0ac84bf1b7e323a71eca17198232ec66284e51ec63d848278b6102062c4c6928cc3191a38f25f0c3ed047e3fb47dc8f23097e30d26dfc2df13221c946df511594de32346609011079e31f4640859119a232ec6628b13155e18fc71e8ff119ed424e4c189df212540f65378cc120220f3c63e8c810b22334466291571912301c7998c3319723ca44fa8cc1207a36244c18b3113be2fb44e68cc1144a2d7c480911518ba28dc75484a90e3e1b8c86e9140a07b) (q (ReplayFast.packedGroup 6 0x33046628c7f00161a9c4de836b1df632cc7808ef313e241b46dc8e9b02e631fc60d887f00163c0477f8cb31df634d466f836b0d4e37242019011079e31f46608cbb1c8e3ca46698eb50b7630fc7a78fa514ea42042488cf715be11642688f75177a2efc6478bb1158e392454e8c58a0db32e46198c3b183e41b462f85bb187e3d3c6ad8bc314ea352484084911c5e364462a913b023e2aac6608cbb092233dc6628db913ea356c6a48983165e40448b484591b163d0c65585c1154d44ee7958b01154d3ad653790111b723a6c0b9840313e2362c4c18cc1079e31f4640859119a232ec66284e51912301c7998b151626277c5988fb9143235248b48ecf178e0edc6218b5922ce10542e0871f1d6a34fc755913b17ce1c7445c8e35161229cc3998d24a2d3260c6dc8cbb09ca124408f8cf715562b7c22c84d121063d0c69285c122d137265378d891b723a6c0b984031306330480883cf18fa32042c88cd1144a32ec6628d031a22369c6448c07001626f41b58f33186634d45908b1513be32e479490471e4612446618e4717d20f3c63e919319a627c408f8c771f72362c66b823121ce0b3c3cf81331b91411e6608cc51e662c544c189df208e362480883cf18fa3ca47238db91b4e26f4590800b1a6a0dac6888be902e6100c6608a25197630546618a6520363c8c8c98cd313e2047c63b8fb91b16335c11890e7059e1e7c6e45047a0220f3c63e8f291c8e36e46d389bd164234445f484bf208e260c6608cc51662277c7998b151b72369c4de8b211a222fa40b99011079e44dc0ac8cfd1f72341c6d086f917ca0bc46d48dd2a08f31dc8238983198233144ef8f33162a36e46888be906863e6c37a8ebd0fca3ee2823cd8b05d2411c88b8ebd17ca14c46fb8dfea22f36e46d389bd1642404488b8f9b9306330466289df1e662c546dc8d1117d240441e7902519ce3ee45bd8a190df236841788dd69d7b33046628f33162a1bd47dc8a190df237146728ddc9b933af46e4501b9b7232ec27288bd1a4a323480d4c159b1236e46608a2519761394570849117fa3c8c4cc8c151a493a6e5378cc120220f3c63e8c810b2233148978a6f20220f3c63e8e9b19723ca46dc8cc1198a32042c88cd118d22e842dd8f9b196630a48918fb714de33046dc8bd320220f3c63e8c810b2233446348cc51f22408c8a54f9b9b722aec00590591b7130566468c149d3730cc62f8fbc9efb3df474d518999aa40f2549c5c3191d3d9e6608725191d46365379011079e31f4640859119a232247e8903c9687260c4ec8a150daa25fc8b28ed91d522d0c8c64db994de36244c18b391982331480883cf18fa32045128cbb09ca36e42018f671b722a4c8c48f9b226216ec2638c4706ee100c66083b72202323a7cdca6f1b722a4c8c491310b76131c6238c2300263144176837718ce285c2019011079e31f465d8f9b152644c42dd84c7188e0ddc62882ed198229547458c8f15ae3b2c20182df220210dc0f78ed11c721c047b94f9b998601847cd8eaf05123ca42d08fe5153a433c8764f6798ae3de46938d191c8e3ca45138b311ece315419a833f076e377c7dc9141173a28444c183b7067e2cc44ef8403189a362450c89831982289465d8cc509ca317472b86ab1d5204fc4bf8fdb180e33547b68a5f1a761c746928a451b7a2ff43f28bb71dba3c8a508cc77142205646038c4d191e317416f91011c9a44cc4528f07167a384c86a87871e6234947928b651e3a39ea8a0cd891ece330462a8ddf1f720edc19a898313ea331462f8b3113be40441e78c7d1e52391c20189cd144a32ec2728c3b1a9239146038a1118ee2c048a08d051b122e6c4c18b3113be40441e78cc1144a32ec27286b706ee314467f82ed220a2e1c8818bd500fe3aa478c8da112fe39cc13e90e705e22ff466b8c2d1e45440e56e834b1e7134161a59008a28331743558ea90dc645045b38d049fb722647ed4a1197360cfc66084c722920ddc8808c8e9bbf0edc80883cf18fa3ca42018cc1198a3e6461d8ddf1b12260c6608b3113be28946268c5d0d563aa409f8a11150e2e6c6b34a11980e33546154ddf98ee165c78786af2202323a7cccb9d1f313d9e4c18b3113be40441e78c7d1e523d9c63b8ddf142212fc80883cf18fa31dc7948e47080616ec44c912306ee3b346078fb9189a395a508cc07231e1aac6654ddf9b12260c6608cc518be2cc44ef8403144a30ec6268c8f18ba1aac754918f0e3e301c5538c491f71395e6c4898320220f3c6608a25191e317405886ab19ae3aa44bf90e6981f2a1c8794c49847a09bc6248c0f14852a9e5ac8983198233145988cbb09ca35246ed83f11a0b34146924a7d950e100c66986af138606fc6b38ec5183a30845c4886d15462aac2748687023e3b3c53e8e2ca1e3260c04790f09ecf33046628f67187633046478aa713222b6421b8db105da314460b8f0f1f7239146039093898e311a787c59719c544ee6608cc51a92385a553ccc10e4a323a7b3ccc11ece1c946474f67897e05644c18cc11662277c2018c8f05be44041bb87af1ece301c8c78bd51b652e2e47a8f3897c329bc80883cf18fa32042c88cc1198a2d7c5aa9195a32a2c4a5c9cadf0bea2e4a757cad9051236c27cdcbf7051238ea8c4ca6f1b722a4c5b48983167240441e78c7d197613948c48f9b1a4a) (ReplayFast.packedGroup 6 0x42c465d8e3b1f420a2467b4ab99b1229bc6608cb9204a33144c18ccd1f7236e45128d511e4642c477981731eaa453c4de8c3b1642464a812cd8914de36e46608a251aa23c8c8588ef320220f3c63e8cc5204a3ca455c8cd51e56165c5ff81bf183641a48944ab99b1229bc6609011079e31f48128f29197234dc5128d511e4636e43bf90b11de6260c65d8cc5225205cc4ef8f5500160dac66f8d3515722a847118c79202e29d461d8f2b1d9e30ac248813f19ee446c83a8da0957329bc6c49011204a33045128d511e4636e466283cf18fa3ca4894817321623d540058d35162d40966c48cc1144a35447918db90efe42c45358a69150e389435781bf18363d540b98a949aa329bc6609011079e31f46628d51204a2ae458b902514d629a454a86aea1731dfc7948c770b2e3582812ca6f1aa236e480883cf18fa32ec8128cb921723ca2812d02513ea3bcc4c18cc1198a3e4461d8b2f144e277c878808f1e1a39cc17880c31d023b9c62a83b71b7233044c18ef3198a409461d89f5144e277c878808f1e1a2cbc73982f11f22030c7408ee718aa42244de8d8f067e2e645b18173142a2ce46c88d99167a3b646608cbb09ca024c6928787191d3b666ed88bf0e3e3b648a18ee09dcf2d8c5978a15167235c48c782c7027e3c747738ea10b823da47158ddb147a28ec0f884211e2239dc2ff82d91d1940966dc81731aa21dfc4c18cc120220f3c63e86f5097e369c8128ce71a0e44d41b58d3716f62f944f28da105e243e47959101191d35465378ef31b72330465d84e51aa2408c25f8fd516ca2d5c6928d2d14de36e42728cbb1de63f545b28d2516ae354481184bf02e62e8c80883cf18fa32042c8904718be418c6214d2d9972315419f8d910f0e323a7eaca6f1aa236e48118da720220f3c63e8cc1198a3f546668f291a5a002c656901b162a3ccc1b584bf08063f4478e888320220f3c63e8f291b7232ec272914d1ece32348cb8c770c1634927e8cef3142a2f346608f5f1fa2323c0ac91009fab3bcc50a89831f7227648b28fd49a5b29bc6608cbb19ee35446dc90231b4e002c6259011079e31f46628ccd1a5a3ca2811ca6f198240441e78c7d190216446688c69198a408c6a88ef313063ee482a8c5f1a7e36244c189d91de633045128d4d168e2d0a69fcfd514de36e47799011079e31f46408591197613945b28b571a4a3114621865d20c541566c4898313b23bcc6608cc5144a342c37c90551a9a2d1c5a14fd593b2285459c8a2716621be470b8dc51faa1e3c7548d3f1d552d0e6268b4318b935465378ef320220f3c6608cc5193229bc7798a1513062ce46608cc520220f3c63e8c810b2233446348f351aa229bc4c18b2f1b7205cc4fa8ef320220f3c63e8cbb09ca277c8a7808f21da3c347948e7317ce030c5fe8adf14e636244c18ef3165e28546608a2501263f2c6268a7094e734945d28a73210641326a8cb131872289c4ef8b311e663ee462f86f91e4a04fc6a88eab1d52017c70b8dc50f1e34fe7a08d549e4b29bc6dc81731de640441e78c7d1902164465d84e51ae2310c1db90631a4a3c946655063867e36e45cc8cc114e63d5c4de8d8f1c261e1c6474ef394de36246dc8983198240441e78c7d190216446688a25197633142728ef316a22e8c5d08ba5191234947998b1516262cc48318fb91a9234fc537906320220f3c63e8db91de62e846038c3319723ca47238ba31d3605cc8588f5500161a9c1b58c1b1df63c0443f8eb49a7f3c8c0498d3f1bb542c68588cbaa0c729bc65d8db91de640441e78c7d1742301c6198cb91e5242e474d4ef39b1233045128ef31e46418c0478a6f1b12418c6608a251de63c8c6e48e9b1b72331480883cf18fa32042c88cd118d23cd45898c390df23ccc86b8fb8a0c736245379063001632cc6608a251de63c8c6e48e9b1b72260c4e88cc520220f3c63e8c810b2233446348f35197613946ad8f93187e3e946458bc31a4a4004537898320220f3c63e8b2f01262d9c6ed85c113be34fc59590ed18ee1aac665500198763f9c65c89df1662286463b87e51b8a25fc75486ab1995356e6c48a6f20c60dac76489bd1646363c0058c1b0d4e356c6608a251de63c8c6e48db91d3605cc80883cf18fa32042c88cd1197633146448c071e662c54589900122ce29bc53b8a75198230cc65c8e4713062cc46dc9011079e32ec2728d3f224a29bc80883cf18fa32042c88cc1197613945b38b591a4a310c7098787191d44966ed8be5012603dc6928da114e62eec6b78c8ea2cf42e47dc50019b1233044c18b3113be34d45128f2320023ee469f91671322323a8b3cd8914de28646608c331972391c5128f231b7205cc2019011079e31f46408591197613948b38b6716b234946218a73076e364472a82d102162fa46c58cf71ea2265456f9125210631dc5f38dd6a2cf391c1e78c7d1bb6459c71589031b162f1c63b87971c9934fe50c8b3113be289c59c88bf0b821c7c69f8b2b1d56371470b8f410f1e3b7a831cdb91d3605cc6014d5b9b1229bc6608a251de63c8c6e48db91d3605cc4fa9011079e31f46628f29197230cc61d8c1f18be356c8318cb300162aec7ab5063930640441e78c7d011e2cbc6dc8cbb09ca30fc7d28bc31e5634944818b0120c53bce5378dc91b723a6c0b9840313ea260c80883cf18fa))) (q (q (ReplayFast.packedGroup 6 0x27bc2548a1716d2330480883cf18fa32042c88cd118d2289465d8cc5204a13947fd90a71e463ecc48083ed13fa27e454d8f5b187a2f446568cc317fa2dcc54d89f913fa27bc50b8b69197640942728d7b1a4a2db48528f8b1dda2cec6654b739f7a336c7db8b7313de40945b690a51f163bb459d8cca96e7349415d82f516e640441e78c7d190216445e68bc315c92dce8978a0123422dcc66551a1a14a3e2c7764d7b892227e44fe83ed20220f3c63e8c810b2235ec62f8c33188632e48c28b9f1786391c08582bb204a292480883cf18fa46846f18d3116a62eec24d8c411b42260c63b81a311de41d26bdccc1198a3ccc7f68b1505ea3ee425f8d7aa30b0aec24883ed12022f4c6608cc520220f3c63e8c810b2233446348f350216461462f8c89186632e46bb9011079e31f417a918918ee2a4c8c9910f1a6135de8c68c3918ee3ee424d8d771c0146166608cc51e663fb458a82f50f8e3ee46bdc46f1af6357254dc9f913fa0fb448089ed20220f3c63e8c810b22330465d8cc5204a13945a48b5116c22d746928a9b09ca32ec5b08d2516ba2d441f68901160d2a6e67b8bfd149231040d188ef15363ccc6858fed162a124417a8fb908de35748c284bf114a301c767898118852a6e15d8cc120220f3c63e8c810b2233446348cc518be32246198c43178632e40858a9b0d6a32cc8d08cdb21a23eda54dce4720220f3c63e90251bc634c45dd849b1b42260c83a8c76a34326040038ed302f6468283ac36f19f146861db8e12a21f31c40034b07848a2edc6609011079e31f4640859119a231a46628c8d15ae2c1c88782f51bc2001c6388cb51aba41ee644907a9f67285c65d902509ca3d8c7b08fb3020632b45fe50a7a04a3e4449d823f214d3f26357801319fe2c847e44b3f97523ff27bbcba51ffd35ce7498c131ae5432e1a58da29f073a2c56b8f831995355e6938c3a9f073a2c8059025198240441e78c7d144a32ec5238b6f033a3e0c25487cb1516260c6ab89e121962f9430583f108c6008c791909b1eee2cfc6038c331ef232e48d08e472176368466f90749c373d2c546cc5105da2a3259fccc120220f3c63e8c810b2233446628b6516b632246038f331866310c5898cb9167e391a6abccad2016355c812900b0db6386c6654d579aae298c5b78cca9aaf40944c1850b13c2402c6658a471aad2a3613784371c71386e5238e1a972f2e8456b834b187e32cc628800b05da3d5c3b68e3894c7383c5318dd09b3b2cd46ce4f77998232ec512860b1e46426c011846307e22f9456b8cc520220f3c7bb8c3b1972391c6d088391aea1b5c6608cbb144a182c791909b17ca37ea7bbcb7f198232ec84d8ad7198a2e9c7bb8e47196a44a27bbcbad20220f3c6d08d8b177e20e46ba8b7b1eea3ddc0b68b97151a2a6c0228dfe967f2e741e78da11b1635d45bd804502da37fa8c6cbd9198240441e78c7d190233145898c3b1e6646346934d75977e20e47bf51a1a04a330480883cf18fa32042c88cd1198a2e8c5968b13130624dc7998c892342232c59f8d74965b40441e78c7d190216446608cc517462e648ca4e1b96de06747c14ef3944e3bcc812863919962dbc7c18e0f172a26fc5968e1a99332dbc1c38f829de72cec6654dc7a04a24ec6e350b1a0220f3c63e8ba517523de46034a9399822a4a885cda5001632cc61f517f94de45fa8ceca6f2339452e537914aa25329bc8944d89a216362268cca6f1a313de65378f789a2f29bc68b518794de461a666ca6f19993bde5378ef69a4729bc6914d5194de44a2680cd011b1135f65378d7c9e473c8c6c44c8194de320272cca6f1cb1347e5378d1e9d3b29bc74e4f0394de3c0a55eca6f1579317662e8d889b0f29bc6c34cb994de32e262bca6f18ad44768129011079e18fc0968d789c0f36248128cc1144a2f541c38e07223a31726dccadf1efd40966c48a6f204a36e46608a251aa23c8c8588ef314d629a480883cf198a32646c48db9198228946a88f2321623bcc4c1840302e63d54005836b1836312c43f911b1dfe2cbc5b18c2b1e3a170468e8d8913063bcc77f8db9198228946a88f23216205cc7aa800b1896446c615813f165e277c7548bd51e023bec69b9067197534767678e01178e2f947084c999932369474b86a69dff29bc6c48cc1144a260c8128cc520220f3c63e8c810b2233446348f351dfe30e44ef8b311a3a3ee45898f3318be3c9409f8ea91c8e3b8c6c48a6f204a33046629011079e31f4640859119a231a479a8eff1872260c4ef8b311f722c4c7998c5f1e4a04fc7548bd51b7228946a88f23216205cc7aa8c1b10fe002c7808efb1a6e14a45488e349dc736840dd8c4d18b9419e248811f19ee2aac8334eff9b1236e46608a251aa23c8c85881731eaa26f4590800b1e023bfc77d8cdf0d4e34dc65d8d1123263b8a68ecd8914de34dc8128db9198228946a88f2321623bcc4c18cbb198a32e46668fb91a3a05cc55c8f55229e002c3538cdf18763bec77f8f011dc6344268eca6f198233148944ee38922047c67b8aab08b22b7c65f90751efe2b145d84d3794de40441e78c7d1e52330466291291b1229bc4c190251982331480883cf18fa3ca46668fb913b232e47798d37144a35447918a151b722ae4795914f1dc630ec8738d1d1a21446e6c48cc117da36e45128d511e46) (ReplayFast.packedGroup 6 0x305c8bf8a7f230d40562dd8c470d6e0ddc628918714de4052677ca5722b62fb46608cad1f06444480883cf18fa33146778b8d171e37b45c78b8d15ae330480883cf18fa32042c88cd1198a2e845d18c07191230cc4c18f3319722c4c7238c77165e381a6f6cf7918ae317c6038e4718ee3ccc5d38ded162533be65d909b14ae456c5f68ad721523e841768cdf2175295e8128a57148e332a6a9c83917692cb66258d1aa0bb2ef455d8ad71ece23d479c855f1b45295e52b9025130632646654ded93062cbc7b38ad71c0f40944f09011079e441c7548da110720f247034a57998232b48889011079e31f46408a25198a04fc36d8a571e4637b482e8b2d1ef2349c61d8b9d174e31548b18c06a0bb330465686db144a295c7918ded12fe04fc7c1905d142a2d947af4b2d998240441e78c7d190216446688cc5165a2e845d191631aa54176660911120220f3c63e8c81198a386c63b905d15763de46938d1918be301c61d8d791f7233bc7de505d9ece2b5c61590a89af340944c189e1143222bc37c8dc498573d9c65d90bb0016312c7d0510b9982331460f910b187537b65b38ded1995386e6608ad7222232e462b8abb1c35295e09f8cc115ae32ec84d8a57197230ac70d813f142a2d947af4e1b983e323c3f4826f1c3530ae6608cb91866444462b8cc517422e8c6038c2b1875295e36d813f198232b47c1911120220f3c63e8c81198a391c63b8a571af230ac8b18b2d1a4e417461d4a57995a3e0c80883cf18fa31dc7b38cbb21362b5c52b90a91f420bb466f8f909af33d9c65d909b15ae444480883cf18fa35e45a88cc11976426c56b8cad20220f3c63e8c810b2233446628fa117422e8c2af8c891aea3ccc6d08b1305722dc45314d799ef2301c2dd8f8e9f2342ec65d50a9a22240441e78c7d1ef242a46034a57827e28545b28f5e9d5742ec65d49e39972307c61f8cb300164162853cc77180e32e46195111a222429c81289e3127608fc7558b311305444665d9111198228947918a57204a278c4f690a720220f3c63e8c810b2232ec6628f9109ca32346bc89831662282467a89011d562f9c2e98e8b17fa1b5c2af87e70a222b8456b8bb71a62378471c8acf173e2ea466c912f0ab238da504d0a7198228947918d791412331480883cf18fa32042c88cd120d62abc6b89194a22344447564e8b997640942728be70ba642145fe4d7993061b2c24d902513c640441e78b311af23aa2759c00f166a33e2835cc8d2322330465d8ff1191e33dc4a1906b1c753ab68128ead148e332a756cead09ca330465d8d25144a3c8c85390251d663a2c4ff8f830f6e3c5c78a813916c2429c66582e116de3bcc6f449ff93fe2ef462e898313c62cc41c38ea893ff27fc7458ad71f0640944f18edb1976426c80883cf18fa2e5422c8e6f19823a2c56b8bad214e285c5b48a2516fe3ba4176855f18a231346478c5d04de22c459d8c471aaa280c76b823d1e9139be7378c070fb230cc6258cb91b463d9c63b4eb3997640947c88cad1d66174c7d34d599e7235627c2cf8518f633227c2c2891c753e3e2638f8f1b452e5656b8cbb21363dd47bf8c710abe39bc774cad7198232ec84d8c8f04de10dc71c4e6fa04a278c6609011079e31f4640859119a233148978c89180e260c6198b31197239bc63b91931fd927fe4ff8b6f199527fe65d909b1d162b5c5f38983167227fc08187b71e2e0c0c774813916c2429c5b48b4f172a3e145f689371b9e2f945f78983204a278c6608a25177a31741c38b2a97df3dfc36b855f1c722fbc7468be91c053ab62728cbb1a4a2d848538a17204a3e445458f631d6629245b689fd1d59295e65d82bb048a33da856ccc1215a323a8cad011079e31f46408591198233145d58b9f2329429e2548cc1214e295c86e8c8f13f20fb44808b550752330465d9111144a404c7918bf7142e28246b88e7294af330465d90a72222323451290131e462fdc50b9011079e31f4640859119a2331452b8cbb214e4444581901317ea16a42548a17141240945ae8a01179a330465d9111191a28948098f2317ee240433c918d13f224045ae8bcd20220f3c63e8c810b2242547d98fed18be310c4c09184a31b33dc5db8ad7231a0bd45d58de10d6a312c71c8437191d46366468bd31982331480883cf18fa32042c8918d18763fb465c8c5f18ee310c24d8b9f1fe128066cd8f591a8229242e98f5d140240944f18a1716d2255c4c18edf166239ba52bca5712020fb433c89f9130a2abc5838cf7212a12446478a0b128615147da4a57998232ec8888a2520263c8c5fb8a57191e32345af8b51198240441e78c7d190216446688c69198a2f846609011079e31f46408591198a0bd485686b5000e32cc7698c711ffa44bc60384bf188637fc3c3806f170a38525f0cbe11f6e2c4c1db878700de3ccc6448f4b06ee32cc67f86b51c2a2e1c6f14a5799764444581901317ea40944f185a909522da46cd8d410ba6295c73689829ce732346609011079e31f4640859119a232ec6628aaf160e33dc84a8a0b128615142488fb595423ed40308fb91cc6100c69a8e24a15b0bd465d8ab5215a34c2736cb39166239b47398f85169d3ece17a8c8d19823eca84acc8d204a278c6609011079e31f4640859119a231a46628d511f6e391c84a8fb3a0d638ec4a18c8ea14f)) (q (ReplayFast.packedGroup 6 0x43347438bc1181625fc81289e119ee40441e78c7d190216446688cc51b960ae41f88c7b18ee131c2cb8c891e662c547dc8a190c0e37126e5ccbb213613946928cad17fa43341978e8716ce391c38f8b6d19ee40441e78c7d1b9631dc7b38983165e40944f08b3914922dac4f79011079e399c7348f191656384475b8ee11f0e259c2f689bb19f2174c6c58da107de134c0fb82ab1c0232f469c4bc19c8e260c80883cf18fa3304512902517aa142c007838718ee368462e8f6707922b545e08d589a3333047b3911120220f3c63e8c810b2233446628ad921423ee458a8d19216a3cca63dd011079e31f463b8f67198232ec84d8e471b420f24647894305be38ec63d8dee9b97402c6e54e87998228947438e471816330465d84e51a4a32b467b911120220f3c63e8c810b223344662909b22b63224603905b1306409400784e5198232ec6928cad17fa10bc8ad909b16da292467b911120220f3c63e8c810b2233445128cc51912301c7998f79162636940058c4b1aae33044a18c8e9aaf355c55b8c5d1c762fb47b38f8918ee23bc6ce4d579982323a82dcf331ef2368458982051b4a306c43f905b225d3a1e7918c0b198232ec2728d25195a33dc8889011079e31f4640859119a233147438f3318be32247bc8fd31aae2aec61f8cb318a2002c1768f5715f638ea743cb13162a302c866897f198244444f78cc520220f3c63e8c810b2233446348f351d0e2aec7bc8d79180e3f9c7dc8fd31e9a308c0098bfe9d0f2c4c58a84e5198232ec6929025195a2ff431d8a4916da26647438c0b219a25fc67b911113de331480883cf18fa32042c88cd118d23cd46658ba3130633045128da50016312c6e08c5d15aa343a665cf791af2301c7f38fb91fa6355c7a690a918462a840098b169b8340946608387191e37044a18bed1c75302e866813f09ca32ec6058d24a2b7330465d84e51a4a32b467b91111aae456c4a18c8ea2b73f4c65d909b187e31441768e3a9aaf40441e78c7d190233046628ba71742355a7e9ccc11d4d433681284e5198232ec6928cad17fa33dc8889011079e31f4640859119a2289466290cd1e46426c7e9915b1996456c81284e5198232ec6928cad17fa260c7518a25219a3c8c80883cf18fa2cbc4fb8ea9204a13946608cbb1a4a32b45fe89831d4628948668f23213633dc80883cf18fa2e2c7238da118ee3d9c1e48f85191d2e2e8ad8cc11976289481284e51a4a32b45fe90cd1e46426c8888c5717423a9c4f14ea9980e30cc65c8e4718ee36847548bc117153aa6812898313c233045128c5d070e3aa2665cb1318763ccc6938c891982323c1378ffe93ef2cbc4f0850b1d51454603f915097172b5465d909b1ece2e2c4fb515b89ca32ec6929025195a2ff4524898322b632646654ea39d463a947594fd3930640942728cbb1a4a32b45fe8a491fa6456c64c8cca9fa7260c59890251306278480883cf18fa441c754850b1fa6056444c90a69fa7330465d8a25204a13946928cad17fa4334791909b1306292467b911120220f3c63e8fd31f0640441e78fd3179232ec84d9111186e32e462b8ba3183e0d2c8854f83991e317464c8bed1f0632ec84d9011079e31f45d18eab13c626f47238c77164245e27c1cf7918ae301c7c28c76986f31f47238c77186e3682866ca492199302e8ad8b65142a3d7a7ffcba11ffe302c7fe4cad995a3e0c80883cf18fa295c8ad8e1b18ee31346608c8f14ae456c5f68ad7222240441e78c7d1b62371c6608c8f19de25fc52b915b17da444480883cf18fa348c6608c8f15c21adc62882ed13d60bb46608c8f222240441e78c7d144a33147bc8d1905be301c8c38ee91f7235e47914d239a4633046478cef0db6295c8ad8bed15ae289455d84371c72157c6ba8f2319062e846608abb15ae3f346474c83998232b445e8abb15ae323c21b8e3905da337c4378a2518ba2dbc80883cf18fa32042c88cd1198a322464182df1e6605cc6d38ef91eae2c4c5f98b512029348e7bc8c07098e348a6e3d011079e295c8ad8e1b1c8e36846608a2518ba28dc5b78c8f19de2fb463e8c810b2233446628dc714ae2fb45708ba1187e1adc62882ed13d5371e64489831e662c546e38983166a40944f081591dd62c4c03a82b91455371e6e38fb9228a2c4c5d18c2a9b633de460384c70fd2311c62882ed086e36c28a2cb3516ce0ae48c54dc79f420bb460b8bfea3171c7c3038dda951b2b5c5464e1ba22232e462b918b1c35348e3f48c46a02b024c6e74cef94ae456c5f68cc1195a3e0c8889011079e31f45128cc5204a3a946778f23117a405470d8e4718ee348c6608c8f1576405452b8bed15ae32ec21b8e3905da337c85d4d239ef234644c18c5f180e40fc7998c3f1a46131c6d08c510fb2323c16f91871f72371c5f286890126362c8a28b129f9b10dc7e65015998232b45128cef1e4622f47528a5722b63e0c80883cf18fa32042c88cd1198a40945a8901517422e8c5cc8c071912310c61989831e6624dc65c903f1626391c63b8da10126417462e8b6f1b9e3c5c79d5015998232b45128cef1e4622f47528a5722b62fb47c1911120220f3c63e8cc5204a3de468c8c571306317c6038e4718ee40fc7998ba71b422c4c0498dc7202a3ee26e3d0250df222bc6bc8ce51b8d40562638cc1198a40542638cc1198a) (ReplayFast.packedGroup 6 0x39d47a0912ca21b2cd44ec910c9dcb2e8c6b54d9398863de4846c3ed21b9350682b90d194da2ce466086dd1e66289c4ef8b151f72352450c8e750f1e385a6eacc810b22415a6eecddd13fa37527e0ce4718fa36847e08f2916e228aa587ca251e4536e618d8db898e3001c6388b0ea27344e41f74ceb9982255467d8aff1516300289cc56b0df942464c189e11982424459885d31cd54246536909121ba260c59c8cc116d2285c89c89f312aa27b480f8b312096342c6758a6d1e662d445ae8b5f21a22c4a675cf631b363a0c6758e7f1f16092c73c8d4116de28ba6a0cbf11a81434637a8bff0dea12fc0098fc91642308c58790d116f6301c64a8c431c6b32042c8509194da3ccc4c189e11982285c4aa89ed203e2cc48258d0b1cd62f9c23790911c6a42345708c05158e323a846cc0121ba285c6608955020642346cd8f61213e2d445fb8d93162538d65638cfb191d42468488e351dca305c5128f229dcb323c56b841d1dc938d65128f230922241471a85751a6a312c8388e24a1233fdc50b8cc112aa424456b8c04a123305c67d8c011516424457f4ff795c23012848c41d1f55305e4aa8221182e1f5444e8ee4982f38fc1768c4b182e15d45208dfb21222c4a6c9c6f5097e364c7fb80131f92301c5908c43161e16445bd8c951901293e5278cbaa033406465d4ee59dca32ea84bd0971975333e6678cba9f3f3e7c65d5045811e411256fcbb715be116468d4c2f973240ca814c5d316da40a28b9d173092230ba596cb2d1c7144f666086dd130629b47998d0b162a44f45894cf7998227848bd8faf1a2a36845ed83ce9c3744246598e4ea19b2eac0968de09c13304c7498d73194612e4704513da27a3ee28c8c6011b712b365668acb1d9932362a282bb1a61458632e825522c242226a9ccc1028628547ae505798be33040a18cd120ad43fe6608143142a2d947ae4f2d9732289c66089df166229b47968c3b22f62d8c68a90d9200e284c8458d6b21fe002a796c3b7067e29b42d88b991a22369c6c8800b0d4e26f457b8c4b1b1e27ac8828e9d170e2b547964a819982255450b8b5f120239ac52d8f62976b2e7c0858de29fe73fcc31f812d17692a0e5418a811d313cde26d8f549c9f29a45358e4e9eeb292c6474bbd977a11647bf5011a0222f6c8708ce895b72b6c0f48f751e6e11646a94c0b8b86292c647516399a233040a18c5f1912458c62150dd9982255486e4cc1998232ec6058c8d232243346258e1b19ee2b5c71c8437191d386e6608e1b2222250c6475111a2223e844c18c57219a312c8548a151982302c8c88c8d20220f3c63e8a25204a38e456a8c8f18ba3c148648c769f4343346258c0b2322323465d8e3b1f420a2467b50cd981632ec00586b5219a2e9485d50cda15243346608c0b232232348889011079e31f46408a25198a40946938c57130630ec7238bab215a2c347918be5223a18fc0968c771b423354204910722f942a66058c8d197642a46598c4b14f63e847bb8cf6a153302c8c88c8d1976002c8548cf71a5e32ec0058c0b222242c485d4d2f94f6314417682891c7542a66059111216246446468cbb15ae42ec8544a7b981644448588c8d20220f3c63e8f79187e301a7bbccc1181644448589191191a0a247bb8d0d09b6002c4de8a9f1dfa323c70d8ef9132229ec2d050cda19a302c8c88c8d1a5e2b5c6d14d2f998232ec67b8c0b232232348668c8f128638ea866d111219a260c597902513c240441e78c7d1902349c6608c0b191a28942af8d2f171e2e7c8588c55231e2f541c38c5d15aa3ce2697c86f16460bb46289111219a260c5978cc120220f3c63e8c811a4e34bc6058c8d144a409461f8b0d183e2f945b1919f233231dc6ed849b011e3c8a866cc0b19762e9485d8c0b174a33048c88c8d001626f46258b23219a2b5c5db8e391bc62b3c64750cd9816002c6258cc12322323465d8cf7191e250c71d4e1b9982302c2a28c8e961b33046059191191a2c3465d4d2f9982302c8c88c8d222232ec62b8ba51a5e302c8888c57174a32e48c88c8d19762d8c5ac8e1b183e315467b8c3f11564332697cd2f17ca2aec4de8b2316192aee6058ba5217632ea697ccc1197230cc62f911118ae33144c18b2f199a302c8c88c8d144a40946978983204a466455d4d2f9e4646646978ddb1a16181c6a38fb9001611bc69a8c4b17c6368a586cde11a622edc58650cd9966002c7ab4abb93062cbc0478dda981744446058abb219a1c7c36d89831672139465d8d25195a2ff45b6902514922dac4f78e8716ce2cbc4e6863b1332024c7448dcf23422d3c04785ff1bb1273666084e5197634946568bfd130643341978e87165e2d9c495871f0db627345b68a25204a3c8c5e08dcb1656462c80581e31ba2373470883b11ec9462e8668cc117e2139465d8d25195a2ff44c18e87144a3c8c5e08b2f16ce2cac8c58dcb2136302c257902513c22db45248cf720220f3c63e8c7700d615ac83d8c7b085e33842f68f1f1a321bf255dccb918ae2aec60f8fd31742278a83dccc120220f3c63e8c810b22334466284c70b2e41ea595ccc109ca32ec6928cad17fa260c7438bc1165e302c81289e119ee40441e78c7d190216446688cc505720fc463d8c77098e165c5958c891e662c547dc85d30c0e39c26e5ccc109ca32ec6928cad1306)))) (q (q (q (ReplayFast.packedGroup 6 0x2bf41e785431909393625f88991c99327656b8ff49c8308f45ff4a7f805229fc61f82fb171e3ce2624c77f18912a5e6608b6f165e1aac3cc8a9694ff131c53f49cfa1523e8459a89e1139e2ddc4df8a470932451c37e8e41227222d464e8f1317bd44a68548b49168e33825aac68f1a2532e66938c1e98af3f746604e479c8e28d2666ccc113c20e1c5988e64946b346c51a8bd1199a315c65c8b55142e3d648948c1f1e36308c11e877f0026388a78dd1091fda30cc62f512994da28d465c9129197635c2894cc55066a44a251acccd18ae32e45aa8a35153a3c6c6a88c1f1196354a6a8d0dd21e63fb46198c5e9e37260c65c8c55199a315c5aa8a35153a27cc78d8d5114da1dfc890890118761bd47e48e209e37346c50b8b551ec63c6c7ac5089973630a25aacb552112315251accb918ae28d468f8a3519722e4425f8e1b1a8a307a5c8cb91199a32e451a877f144628e48848fdb06ee2b448954a399a8a307a511ca2314723c8c6668c35172232e451a877f18da307c8848e1b196a3f6c1bb832918ce3b0c7678aa9006e168268fd0dd1fda30cc62f4c6d9976315c50b88cb1eb92e4665d8c5719722f2c2dd8c1f14363d725c4cb89172128e651c899118b528e668d8cbb146a315c7fd90dd197228e45fb8ccd0efe315c6368d1b14da333411e877f1972315c5458c331b86317c7dd81d717521adc1bb8cb31ac2359c7478c670d6a2a842d084371a3e3fb47f990bc98db38a452980271b863eec35b837718ce31b42d04a399ae2307a714ce291449351665d8d70946b260c65c8c5713e635445368d1b1976285c62a80af224230cc62f8f1b1ec63fb47f18fc7183d354668d8a6d197230cc62f8c57142e3d6462a8ccd0efe35447f686f51f92388a6f2cebf0d1a37927c6ccbb19822ce473f8e811f1a39e451a8d45145e079451c8e74946b28d45174f1b9982043450b8b3916d2277c73a8b31020629647408f8d1cf228e478d4a239a3633044c18cb91672315c5b489f3142e43d462a908921ee040c0868b3113be407c11f8a231cea39ac7b18a6123023a0479f8f8d147239e2844ca6d16be2d7461d8c1f1fc6386a87bcd1b21ed315e5368ccd130632e462b908922513bf648d89eaa113330465d8a6d0efe3e4c0b98c1f2112002c35389bd1a6a3bf46c78c79162e2ffc61d8a9d1542279453b8a7516c635c42d0917b22b231545ea8bed1732384c6cc8acf170e36d474e5089997642246b88c54999b32e46669173183d33365368e25197633044c18ccd1f72286486189d9227a385c38e878f1eba43fc7b68fc7168a2fb462b8a1320a236941768da2a2e729b48618cb9227a45cc62a90dd18ae340c894517394da44f47f19128a18729b46668cb9227a430c62b9173197629b489e8983199a32e47dc90c318ae2e8c6b88c5522c21be419f865d1b22422400586a71e06351c5f68f2d225145ce60f8d0322513c0e5368c4b14623c0c48d8ac913d5351e65d915916ca401c6c482f515fd2c3e8458da2a1870fb47dc513d997230cc62f913d14da33047128d1b130632e461d8ccd1f7230cc62f8607198a2f5459790c3183e16ec4ec840322a639ac8688a1917ce284c51d8e171172427c62b81731d762c3c85e8d011a8e1994353917321063a7a587caff1b862c3c63f8c5c9d7741c46608a1922de2cbc4ec8b3916ce3aec6ed82b916223d0263fcba118fe002c353836b19be32cc7a58f97157e29d476784911fae3a7a861ccbb1c4a29b46668cb91f7230ec4ec8a1d2186181c38e8e16a2a738946608b3113be399459c8a270df239ac50c8dc522a6385a6e1caff14494446888850b1b8533568548a6d19d2320413787e9130608f46238c5105da335481f9011192a361c16f918699ab45c46be4a7f988e29fc6d94ab19982276449d8b311561331e6608cc71e512c367f78cc09c53300467d4adb95862b14560908315b601e47144c019fee3002846cc330b222e845cd8d27211a310a72ec43715b2397471c4c6b94da31aa72ec7010ee23972646d007144a1ad4646907114da33048038a2517ca234c36582f5161a335465c8c3b13062cbc60f8d1516c645ec4fd8dda991b323455a8ba91e56397255acab5130536563c38d949e572edc1228de0956b1ad46468ab5048a397255acab50d6a323479590bb079e31f463b8a6d198232042c886b51cba2edc56f8de11e52410c6688aaea17727cc593511d93c20e1c37e4f2b9982353c63b8c7d079e27cc5934ab593e632e46c18c1f079e31f453686b5191a2ad46608d4f1a2a45ec4f08f2b0faa2b6456f902d1cb92ad672e8ab51875335655b8e4719aa260c6608a6d070e447485d8b13190231dc79985911a9e33446444cd5930632bc85d8f2919aa42a46608b3516ee33845f3917715b2157c7478c2117621af44f28e6499ab36841e789f3164d44766608387208642ec63b4b0d97523ff462882ed11a610dc71d50ad98fa0f3c4f98b26a177325459a90ba998b29b46608fa918762ca47dc50bba15231f464a83cf16ee2c9c5148ce09b5f2a1c3bf8daea1930de4660502591d63302854c29f19813e862238cc0a22303646604d1b92aa330265dc143198141c61108cc09c4b1b746604c1794da3ccc58a8b171f71369666f8da4a25b2a1c86750938b76424a7a3ca611e8d3d065138a190dba371470b8e6b0f1e) (ReplayFast.packedGroup 6 0x3b1c6098c971b422f6c1e7502b9f7a3f244c18f33162a3f747dc902b1fde31da815ca8708de3ccc4f985971c4e390c35789c300263b1c6098b21192e464c5898fed209640ac6d083cf18c222745418d609fbb3f744c14fc993063ca47e48fef18ed3ebe4c1901f190a0f3c0968da11f5e33027e4cf291f9233347998b151e52260c7e48b1322de3ee42cb8bff0026327c67b8c071ef23fb48484ccd9e662c4c8228983199a362267bcb3113be2d8c50a8cf7079243f26b4cf331626260c59889df16be3fb450b8a811b3638a27e4cfbd1f92464c3ec8f01150a056425f8403114a44046cf8d35202e35a462d8f33162a3ee479489f3164e0f3c4ee8cd69ad3047c6b44fc982b23ca47de8c811e662c547e48f2913062ac46668d889f933ee47e48159097e100c4c1901f1e462ffc357910118b53f266938c1f17fe3f248908c549443288450e8ddc9c5b38b45554ae78d0e2b9c0ca8e9d17032e0456e8aa2a143336481090a09bbb3de46034fb19e662c547dc89831902164425f83b7162645bc7228d93180d32e65b28b61197127ae59f8fff0d6e314417689eaa28f32148a38c949853345c8754f9394d629a45d08f93185232947284b7d93062cc44ef8e650d562f6a7becf33162a3ee45438c16a05b2b643ea8cd9205a34c480c851108b2421266cc41d1ee9446638087712031339e4c18ab1190935be5dd812d1ade3dd27a8c12d1b4137f64c19153190935ce6c28c13190235f44e7843720fa291c1c38a2d192a3b4488e8c6116f621d45f38bbf1ae637f42758e0495071c947ba4a4fa116059404a8a4f1b05437e1c390de972f2d9465d82e117b52bee1a58ad521d61adc6598c5114fe002c1768f571c722bec5cb8e9e9a8709bc7ba4a7f82ca025474f4c3b93e6360c6748a1916c23bc41f68f62a11b2c4c799908d18bd342e0c28f7493db27b463e89831902276426385bb14322f147bc8d2718be342c2018fa9187633148688d4917aa284c51d8e171d761e7c66b811314fe0ddc6288ecd086a2f1c6f88be51a8529fe8a48a7f1752370c62e4fa98806260c2638ba7221212fc1bb8cb322a62b0c3ec8cf31f5527564c189d9144e2ce450c8e170f1e39d451d8bda9e8f2cc47328a2714322ce463b8f790d5644341f68f411cd6385c6bf838f0f1e3d1c73a49d793063b244eb89d5098e361c2c88c7718fa0f3c6688c691e6a08f44e88fe71f723ea44f98d27164e285c5af8a811202366c7144ec99306277c4c18b311cc92b0e26391009deb2eec77a4adb8e4a45c2778cce91a1f33ac0138ff695bf3dd456f854520313d2e1378f4aa09f3cd461c8901209d448e1768c512246290c8684dad83ee36b26d2c2891746369468782ed15b238ec3928d8c95830b845b28cba998f16446038c1f188630bc6934a35998e28d2562cac515822e045528ba51ad61a9c4de8cdf1de22c8c6f18de10eea2b6c5d28ac1158a35ac4de8b231bc2378c3ba8aa5158629ac1b58ec917021a9c541800b1b3e2adc17a812d16ea3a5c2018d1115ee3d4474f8ce7210629e400d87d11c621a1c74c4ce7975635ac0b98ce71b4a26f45c2806d1b1e446466c80071bc52b6e56d8e9f176a3df42c38b7c951f330459a8a8f1f613d067a08cc0a21b44346605025a04a37727e0ca3521523f027d0cfa1227133de67b8e469a37346c6485045a08a330265dccbb22b1298e8648a62a25f29b48974ffb9a363fea76eca6d1db94196832906893d332ec4f44a2ba15228aa50fccbb143d2a2e68d8a8aa03f407c6604f279e4e330285cd0b9146945ee8bd8cc0a28f42a48a34d4f9a9e330286fd0df19812bc65788cc0a1c343846604fef9fde33028bfca6d22fd279e65d89e6a33b29b48ce514b94da452a68acd1519813f767ee8cc09aff38946bf4ae395c6330261dca6d18753ea65368fa89a2f29b468b50f59a3643d26b8ccbb1ae1297e65d8a5ea27f41c489f4d4994da352277bca6d1ded31ce6398a34a01f403c66050e79c4a439a4eece2513b928365068cc09f6f29b47db4b2996523302889d113198145be8b78cc0a0c341846604db79b6e3302710ccbb1ae1427e68d909ea1fb43f466050bf997642fa863ccbb218d2d165a28cc0a1b3436466050c5a18a3302821d043198138768548e1ca05f40bc51a50279a36409a801d003198141f683e8cc0a097412c660504f9a36413a815d02b19813f1e65d8fc6a24332ec6b84e659cca33026a9cfaf19812b867d88cc09ef73dec6604e6b9cd63302657ccaf146936866d08e469f873f0c6604c3d9a3630f26cdcd1b1b353ca67948a349b1b363451a4d0b94da342a72cca6d1cb13a765368e9c957b29b455e4cd799ae391a63bcc7714693cce5368f329e6b29b479a4fcfa0e23f3a73cce7919813a167428cc09ceb39d46604b0b9a362c2a7b5ccbb1ed53d8e68d8f629ec3346c7b04e179c4a385a7afccbb1ebd3d7665d8f5c9c2341c47084e0fa192383a7adcd1b1eb53d6668d8f5897f743245fd4ce1a15233826a1d0711a85376e8388dda9ba343246e84dcfa192373a6e2ce251b8944767d083ee94df29b453787de945b3e845168a2922393bd64608b3f17521b2c77a502999822fd46758ff7004e40a26a8cbf51aa227cc5704d51a0523302570cc611b062b846754f1b9982260c5988e6497bf29b456a8e9c9cc30a247304f1398fa)) (q (ReplayFast.packedGroup 6 0x27b27e7cfc91e663f3c7d48a3f1f523f3c7e48b7f1902260c5e48b2f1b5e2f247d48fc91e662c544c18d491ad23ee43038b2913aa0f3c4f64daf98ee410c6b48d27198a08f45438daf0efe359c3578013037e3ef45a88ba91846277c6e18a431cca0fc45ea8e1114fa2f1c56e8acd157928fe5898a3f0f5632d47de4a3f93063ccc58a8c0f1f72276444c8ba718ee44348848cb30fb22cc488f8e651b4232bc5ed83ce998b260c8218b2f17922ce47998b151f7233144ec8607221a35fc3558e6b1e82434451f81c29f533f3c7e48f33162a260c2dd8fa91f7208f44e88f33162a3ea47dc823d2212308c0098bfe93a32c4c51a917f17fd3ea679489831e6645bc5898cf3161a31da679d10919661f6444c8ba71f7a12fc679516fa2de260a7e7cfc91e662c547e78fa91e5227445588fb91c37131c799904516264424611801317fd2ac6558898293a3260c7948f33162a31dc51a8b1313a2442462882ed0d6e3a546528c231132260c285840913c216ec3bf8e1b097e43cc65a8e4d12763f7c5508be517ae44745bd9111148e29246d58bed1c5235945ed83cf19ae3f043b18dc3204a42145fb8e6093a3454c7dc4e619cc238e27d4cfcf1f923ccc58a89831f52303c8a98fb89f533f247998b1513062c4c7d48d4922a63ee27d4c08f13062cc47998b1518ee240c8a98ddb1f722d445438d669a9308f42dd917f22593f3e7e48c811f9e349c7de8f331a923ea44c18b3113be39942dd846f047a260c5ea89d10b7611bc11e8983233a2adc62d519d9a020e1c54b919c93a3370c4e890bd1a020e1c355919c9f532c4c11e91091846004c5ff4d499e662c544c18fb91a92260c59889df1cca3ea463b86ab1b1135265898d49198a43445ea8a131476340475d90bd1b8527465d48aa11acd46767948c77150e46727e7cfc91f9e27447e78f33162a41845f28fcf190a0f3c7f684bf17ca260c6078fdf1e522dec7e08faf1b8541867dc8d6907da260c4ef8c85079e41847d48b6118ee370c8868f5093a332d46b44fcf9c3635a27f6cf331626260c5978fed1f9d3f26640859113063ef44ef8b311f9227448898be51fba343c8898be513a2260c59889df1e66399468a8e3d13063ef44ef8b311cca3f744e88fc919023e6450a9121164a31546938fc716ba377271ecb1316c6376c0478d889a1f301c7bc8e651a1e260c5988f33047e3f3c86e8e3d1625343e6428f23079e32042c889831ad23e646218ffb144a343c096863f1b420dbc63b4e3d9f32310a687cd0f1b8527d66708b771b11377605790f69fbb3ccc58a8fb913a2260c59889df1cca454c5928c071ef23f747998f7907da27444c191531e463774589911313be32047a3863f1b6e32e46e14b259a2a3622889c9d113062cc44ef8f33162a444c63b8b251f923ef48898c7713a232044c18b3113be27d47998ca11c7a2c4c7228d271cca307c3558d89011e2832592cfb91cca454c3558d88a22727447e489831f7a277c6408a271e66444c5928b131e1e3ef47e4911313a2165c23789831662277c7998e6517aa389c0098b21193e357469c8df116262b2c8228faa9e1f3c3c0df8c751b663ccc5898a171fda35a45af8f631e463e7456d8c8e9b67349c60f8db322f52c962cb846f1aba2c9471351139e662c547dc8ddd1626056488989831f7a3ccc58a8fb91f62274459889df1cca454c5ea8fab05be01bc6f8843508063b52889cf33162a3ee44e889831662277c64085911b26301c73291531a2a36226eecfc91306444c6ee49d19f923ef420189d1097e403c0ac87ab23260cc44528f071e1244045108b9d066a0cfc7678e1313e212447b78c4f157928867998b151f7a27447e4900f0f5638f47dc8a2123261f64649815913062cc44ef8c810b22364c6038d7121fa31545ae8d26a01f3ef44e884bf201e100c7e4898313be320451385911e662c5463b90bf1a4e40f46038f7d19023ef4513898313be403c63b8fc913a242fc693903d180e3ccc58a8f991e8e3ee27becc431b263fec7dc8bf7150e1bd471e8f7d05ea0ca410286af1386004c0df8d351d8a3a3c6108b2117123dc455b899117623b340588aab197e30940198dfb1fe93dc67658e9d1ee22b745de8b811fea2b9c27484911cc537ee0308ecea07b285c4c18d4f207a3f1c5ae8419015e436475f8f3f14b23d6a85fc9831662277c60f8a151a9e42fc732912106de31545ed9007079e2bfc6d082f520ee2dec2948dfb18c6352a4e8d00f13062cc44ef8c81144e2ce44e88f331626431c7998b15201e2c4c6ee8fb91f92165c6718f33162a403c5898ddd1f72260c4ef917b1306270c7e48bd91e662c4c8078fbd1662277c51389f31b66301c7bc8a171fda35a45af909f1bb62c9c5e88c9b18e5431e63b8e650d5639146938c1f16c6388486390d91cfa3afc7c58f3f14ba39e2722cf331626260c89f8a171fda0ea484f4ddd93062b8c7228ddc9b672a1c2cb8bd50026327c4e18c210d5e3b1450a8b631ebe43645f68a131b6621b40898aaaa01f3f244c18fbd1662277c7998b15201e31dc72189831f7a2cc4640902b1a4e307c8078c771f92277c7998b1502b21eac8c987d902da34d46498e931826405c64b8fb91442354c73290fd1b422f5465c83cf1be6302c6744e439626444c8bd8fb91aa60e1c2378597150e389c72186af1386) (ReplayFast.packedGroup 6 0x303c2cb8a351b4631f466c83ce96533ee43038b29143245bc73591531b8a385c8688a3b0f3e29847a2864f038615f48868f4097d727cc59383cf18fa3ef47998b131306303c5f5859714692a5e7de846f13a63ccc589898313e62a5c7998b1316ce024c6db4a97981e165c53a8a97183e28d40b98c7d079e2df46428a4f1b1a41946a986a706d62c5c64a8ecf154235d48804beb952e307e5438b16952f274c0df8d69183605cc5824c0f9f7a274c5ff81bf183635a40b98b049ad3270c53f89d29f9313441f98e9ea0cb274c4f98d8320ca3ef2880c4911559274e4e9910113e63f2463e83cf164e260c6b48c0f1b0e349c54b8c1f152e3f2463e83cf17d632144f98d83164e29346e190772202260c5ed8f751dea32ba60fcc1f1a2a2f6a526ca971f9231f41e78bdb1e66274c5898a4d057232545f289f3164e35a48808c0f1b0e349c5f58c8513062f541c38d151b1a307c2dd8a3b150e14a411e8e411b0234a2526cf3313a62c4c5b39101181e361c4c18b2f13e63f2463e83cf164e277c7328bdb1eea0e1c5b78a371c1e298c7148a53149a2ab41448a59004e2fdc81788b104de3ffc6938c3318be260c8918e3aa05f36145608a53149a2ab41448999190a009c5fb8c1f1a4e136c8178a53149a2ab40138b6d14b216446688d851582307c69384db19123ccc4c1828917ee36946c28a53149a2ab41448999190a29645fb8b6d0f0a11d41668f7b1a56337c7ba8b6f1ba2383c3998027198e065413790411ffe349c62a4cc7998e28547b54d2b85da34ac71d87251b1a1aac4c14da59b4a2fb471d82ed19be3d526d2cf7b0d5636945898b6703a23742817cf3700160dac625902f1c7631f45648dad190d2a5e4e989831e662c4c59789df1cc9303e7e48c7d079e27cc59389d313063ccc5898c0f1b862a5c5ed4c0f9f9231f41e789d3181e3f2463e83cf17d6321479989d31626260c5e28fc918fa0f3c4f98d8320ee2cbc5ed8f750d5639944f28cd9086e305c6af8e3a981f28ec5ed4beb93e63f2463e83cf164e274c6b48cdd1e662c4c8808d83162a2fac6fe8fb9181e1dfc5bd8d271b0e35f44818a4b15b236dc5ac8b671b8633648108d6114f22d8c6d18f75180e21bc77c878718852dee7e48c7d079e2dec7998b151f9231f41e78beb1bfa3ee4607877f13a62c4c88089f3164e360c4c18e2116c6316c5ed8c55197626446a782e117da36346e19021086e45c43c38d6103fe29e47684b7b983e2dec5ed4db793062cbc0478dda94973f2463e83cf17b62dee6078f33162a3f2463e83cf17d637f47dc898313a62c4c597910113e62c9c5bd8fc918fa0f3c4f98d8314963ccc58a8beb1bfa31247dc4b7b9b1a2a5c3558dc31cca2ea44f28d66981f3f2463e83cf13a63ccc589898313c245ec1c38bda9d333a643438e3893a73f2463e83cf17b6274c4c1838713c22cc4732511f966239924e9d1011f923ccc58a898313a636346be911f181e3ee44ec8b7b1a9e1aac60f8e651a4e2d1c1f68db696f73f2463e8bdb079d303e6078fbd16f608146ae87d91a6a29025bdc9831f9244044e98d8d1662277c64a836f1cc9303e7de89f31f9231f41e7910113a6363464286f5223e35f45938d83097e303c4c18b3113be0dbc7324c0f992a303c5bd8bab204231c46b74c0f9b862c2c6938a5f183d447e7998b15174e22648848cb30fb2447c7dc8c2300262ffa88fcc7d079e260c8868dfd223e32524e9d1011f9231f41e78f33162a260c4e99109174e303c44c8cb31f721f644ec8dfd1662447c7328caf17b5274e8808fc913a6361c4f98c7d079e2c9c6c18f33162a3ef47cc89831662277c8808fc918fa0f3c7328df9040a32bc5ed4df99f923ef420184bf18fa0f3c4c189f31bf23ef44c18b3113be12fc8808fc918fa0f3c4f98b211dde32dc5448e6517aa367c2488559155a328c22c8c6f1c31367e7e4898313be2cc47328bd514f2100c8808c7d079e367c5ed8529195d37e605f8503043237e422c8aad00c234826fccdf9224e047c55551279662277c8938e649f3332146fe8fb90dea3e648508b0b1a4e307c4f38c54a14342846e149e793ce2f6a70cccaf17b5367e6fc857509563bec7808d9f1c3232fc3b68e2c93a731f41e7898313be2cc473286ab17b544067e48c7d079e3ccc58a8bdb1eea0b7c8808fb9132237f451d81590f563ef425f840313a6426251dcf33162a3ee44c18b13165228ec86851019f7a11bc7e48c7d079e3dd42cb89f31b06388c3578013037e3b2c8808c75076e07bc7e78f72a28f31f41e78be5093615948a34fcf8b86408421b8e3a9ee70b7c54184371df238ec5768f729f933ccc58a8fc91f9e27b47948fdf18ee131c6798b1322de3ee45ff84c70b7645fa558cb6f21bd33ce7998b1519e63c8c5588e1b1f713f7e586898293db3f247e78c8113063ccc4f68f231fbe2c4c5978fed1e663f247e789ed1fbe35245894fed98ee240c7f68d27198a277c73286ab184e31727efcf2313063ccc58a8c0f22a63ee24f6cfc913e63f3c59383cf1e662c544c189ed18ee3ef47ef89831f9227b463b8b3113be3ef47e78b7f19022f248218e451cca349c5ea86ab198a29f456e8c5c9fbf2c4c60784bf1f723f7c8868b7b1b4127b67e48f331f7a352458987ab196935267998b151f9235247dc89f31f9e2c9c1e7898315c6))) (q (q (ReplayFast.packedGroup 6 0x3ffe7f18a8d994a39426a1cc5f1b2a350c84b917705da31445be8a8d1b0e3ffc6198d270b763efc6238c3b13ad2a365468d0b21252a3662882ed1b2a425c8594fff9eea350c7ff4d319eea34c46f08545176e40626cacd9513053ffe84b8fff174240645468ffc9b2b3dd46ca8ab1086e425c5be8d8d17b60e1c7644d8d9b1a38ec1768c51212536566fe8d9515623dd421b8bdb1b0a33a484b8b7d1912358c66885911902361c6be8a4720fa260c6fe8f75086e2ac484b8d95191233442c88e3b05da337c5ed8d7d148e2cec6c289e1145a360c7e68ff91e6e37f46ca8c8919a216446be8f75086e2ac484b8e3b0abe320480c8ad71aea354c64a507d990a41f44c189cf13c20e1c5168c9518c22efc56b8e390abe3a447bf8a8517ce3e8488e8afd115e217c60e4fcd99d22da450b8ef11cea043468d4d959b0a2e5c6744ab197b63dd46c28ce916fa2fb43928d8d1562260a6c2cb7d1b0a361c2c88c7718fa36346ca8c8519b22fd484b8f7517b63f34176855f10de312c7698c511646323459f8b1d1632321c8428dfd176a415a842d01915ae42146ba8be7192a2ddc4df8c930fda2ccc70e4fcd9eea10dc66c90971c75324e67089829b0b336484b8d851b2a321424d8c9319b2425c7e64c939bfa3654642849b212e21bc5918c9314622f6a649cf7519263eb42c890569b0b38ec21b8f749b2b3dd462f8d9519b2425c6198b7d1b0a10dc5968f0518be361455b8d9518662df48018d271ef2361c8a38c929e0b36347948d7d1a4e43d462187871e0a2f942b28c95206e260a782cfad1e0a1ad2801d01f1305451e8a38982965b10dc6c28ab71b2a2df42c88cdd1902361c6be8c93142e2f942b28c9516ee2cb44df9003225236d48564d9596fa36545ed89eb0b2232046c38d7d19262f942b28c9516ee26fc51549eb9bfa317c84b8cd91eea27ac5d28cd1206632226caca3117b540ce8909057188a1a0c8198c09137a2e1c6c78d9498132e943c390331812378a81bcce1165b336484b8be714521ea46308ad7176e2cb2649cb7d1b0e35f460590971eea10dc6498f75206e10dc57a8c0b212e2b5c5db8e390abe21bc7479085193e2c8c6f08d311f5a2d445d28ad31bfa37ac5d7883920ae321466e8dab142e32246ee8f5c992740642a28d310d6a312c71d50379eea302c84b8ad91f0240645db90370d6a14446258c931b7238ec5688deaa06f34c45698acf1c76157c4378db9206d2bd660590971f9b3dd45d48fcd1ffa2b5c65990190d6a2bd26d5cdab1ff1425e4f98c5f1bfa425c6428a4f16fa30cc6c1902119d243946a88b0b1ff2349c6c38d7d15060aac5568c5f1bfa2df45278c3317ee425c6428d83204243946a88b0b1a4e361c6be82ab15063fe46748aef15da3fdc7578b6d0abe07fc7488c2117b63dd45228ac11d0a32245f388b1197e3b4442f8aaa955b2ab45748aeb17b63dd48b882ed189631447068b8d1ffa32245b282e119752c2e5858ce89aa337f45fb8a4f212e32146c1902121ca35446748b2716fa3dac6408d87192a2a0c5b88b0b19d12dc67fc8b7116ca2b14644900918a20bb456d8f7496e337f44218b711506383c5ed8c5b05c245c464482ed18a2424a7b5cc5f18662c2c6934d5198be33a46198d7d1616349a872cc5f1b0640846748b27212e32145278c3321ca31847148d511ed632845458ff91a4e31a45be8d871a8633a464289832126131c2dd89e10d6e0ddc65987d91eea411467382df174e35ca7b5cd83204233a484b8c8521ca2c9c7148a4f1bfa2a2c7b58ff91911339e79a8c851872339c66a8fb8a08b41146424f6b96ca28545ed82e11ed5354656b902119d2425c6428a4f17ee150c6a88ce919423c4a6a8cd511fd6317c6fe8b7d18662fb46a18a831b0e16446938cb919a2409c64484f514362fec53390f69aa3317c6748afd1aa23de2789cc5f0abe3a4464288af16fa30cc5428a8b1ff23de46938c691e26361c2ec8113183b07fc60e8e331c62029c54c8cdaa12f425c8398d829f9b350c7ba91191f9936ae87a8b1a976b1a0c5da8b9f0cea2e1c6ca4ac598be2d845ad8cdd188530f63f88c3c9b6b43dc0818e2899c32cd40dd8b7719c13a562d18ba502e63d5c4de8b230d4e420c74a8bb71bc236d403c8ac509362e4c6d54ac58b462b12780c5bb08063c0477d84db12622be45558c59153a2a7c4364e5194d229ac7284e359c6a3cd26cdcb5f1202366a7b1cf631ec22d245a381031c52030c7358a0f1d0938d671a8c689e6722f47144c5f98be37f271ace3519a137f64c18dfd1e662c5458991531f712c4e58986f517fe2c4c4e98ba3037e306c6018fbd02e6274a6fecb1313a637f40df8d6918363b926fecdfd16261bd45ff4dfd9e662c547dc8fbd1bfa2c4c4e98d111306276488f8b7d21ce1aac1e78cd7023e36226fecdfd1626274c6d389bd1642002c4c189d9223e2f5425f910d0376464c4c189d9223e06ec5ed5193879e31f463b8159232634246808ad50fee36d26fecb1313a634444f98dfd21a6294c88083ce9bfb2c4c4e98da7137a2c8435389f321a60f3c6fe8c611f92464c56b8d75165144068808dfc9653325463b50d39626274c63e8da118ee05648694b1397e2260c59c8f33162a2c4c59789df16523ccc58989d313062a5c8288beb1b862e946b5800b1a6a312c60f8b171542) (ReplayFast.packedGroup 6 0x3144176837718ce226457f8c8f159a2b4471c508d9b063de4640859119a231a457f89831e6a3ee46478ae318ae3ca2571cf790b76260c640859119422b8c7a3908d1f6e45246c9840306ee0edc5614f35942e32042c88cd118d23cd45988c391b36277c5408f9e95c332042c88cd1191140c64c18899221232cc3ec84bf0d6a40c463b86ab0b760ddc2018ecd18a20bb435b90b71a2e3ca435a8bab14622eec5be8ae1148a301472e8c8e980b301474e8bb715a6378a80fd01f1306289c7bc8c7d142e437c4c18f270b762ea48a48c5105da42ca793cc770d562cc465a50df9e52278486f8c571e4e2d247dc810d1eb2240461c4e399c722a7c6768c9c996b277c732501f990216446688c88a16f12fc5d58cd11ef2322444c910919661f6435a9031216e260c63b850b166a1cec80f8cb517ca0bd44fa50b796fa04b485b5031975618fc425903098d7393c635912f22da32cc7dc8ba90b76452462b8f4696bf278459c8d83144e3de463e8a1718ae3ee45988c3915022d7c6cd89011d063a0486e904b1f163cf45a74f4793b23d1a56ecbb915ba454479c8b7d17aa2cd44ef8e649a2716ec5d4884b22921adc6288d131cb237be2dd8ba92292314421a884b0d6e344c1bb84c708060b7c5618def076e126c62190f51a01360e4f98d8298fb31f471a4f4798fa3d1c62f4d9398be31f46c94dfd9bfa31f46ea5057a0ae37f28b6cc5f18fa45b27bccc7d1ef2317a7f3c9ef1fcd3e2e4f78f8a96fb2df46d04f2998fa3ca2640cc7d190132266448dfc98ef31f463b4c439886317a622cc4518bd43ae63e8dfd190216446688c889e4728947914d839b0643ac63e905117da260c64085911d2a394474a8c7d160a002c69a89831b0e31f44c18b05001634d45d28d4f202e31da5d2cc7d1bfa2c145d289bd1b1e05cc5e68e5e9b0f361c6a7901718ed39467288c1b1dca45ec7288c1b174a35aa8bdccd118d23edc6c38d4f1a2a45ec4f090b89d2b3a547288c1b18fa317c640859120a227a25ddcbbb21993a564c18e9513c2414474c898313c23d5c68a8f1a9eaf31f46fe8173174a3d5c4de8d8f179a397a74ccd871a2a3c6a72fce5f1ba92de600586a718962de474c4e9598fa317c640859120a23a5463e8bcd130632042c890fb174a2e645d18d871466350287dc1731eae002c63e8c4b1e522fb487d4e959ca2306c4f4cc2f13d1397e19f83b71cbe384a875cd8317da43ac6fe8c7d1b062fb4640859102e633446448ba1187e32cc0058c02a1d731f464085911c9e44bc65990ea96a31e1c0378e129b07360c8288b511d2a394460d8d6a9d2b28545e6898302e63d5c74a9163141e436c6604b5196a232ea74ac173179a260c7ab91631a2a3c6a8b1cc7d1bfa26f46c78173190216448b1833f076e384c6c38e5f99be0dac0058787021629bc72f8c9d09de3a526c3caff200d360e6c18dfd18fa32042c88d871f2633446444d879942414463e8bd3190216446c3914b174205cc7ab800b185232cc57f8ea721d5452e7278cb32212452c6688c689b0731f47948d8320a23fba674c00b20b1360e63e8dfd190216446688c889fdf3fbc7288c1b20b1361e63e8dfd190216446688c889fdf31f42dd8ba1130605cc7ab800b196645247f78c7695f72e8457d4f759c9e44bc6599108a29731f45be8c810b2231ac8a58fb69853002c3538cb3185131f663e8b7d879e37f45be8f751b0e16446688d8319d2350c5cb8c88960b05cc5824f759eea365456d886f193e321454189831a72277c5988bd51cc932166428a3117b52efe5df9190990b2f945418c851bfa2f6c7ba8be51b06425c6748d431b2a2b6c1768cdf1e66360c6748bdb16de2d941708e0f14c6266471489f3164d3cce64489f3164e3ccc5b08b5b19b13cce7998be51b0633a45b78e0f1b9e28cc7428d83212e33a4545893719b13a1671480c31d09321664284d3079230cc4f98b269867365456c9097144a30cc64a8d8319d22f6c5b782e114c6383c7148a591ef634544c14c95992a002c6258da2992b37f45128d8319d22f6c5b78d43191233442c88c8118fa325464390051ff233ac7788ff7148a09f47425005944a30cc8028d8319d22f6c5b78d95212e2c6c84b8b991ad52c6e58d87331b9e324c52d8c611dba2e3c6b54c339bfa365456c8d83212e33a46a18b5116c22d946448ff9161e0bb466f8d6a99b33fe46178b1a9e67360c67489991e65360e84b8c5f1b0633645ed8f7516fa30cc6938d871ef242bc6428d951816159464a8ce117ce28a43d48c6115ae420c2af8ada9817317c7ba8b7d1b0630cc66c8d271b0e302c66e8d9515b621bc5918b9f1a6133865f28ce1130533666fe8d9515b2425c5d28cd91a1a350c5be902d1b0e16447ba9019176e302482b502d9b2a3dd484b8ba515b60bb466f8d6aa15f317c8578d831b2a30cc5be902d1b0e349c5d28f7515b233647c08ff1203140b660590af1b2a3dd484b8ad920592e7e6fe8d43173e415a857cdfd18be234c24d8d8318662df46c38d27174a350c2c88cd1191236548908c4519b22b648574d839bfa350c5be8d8315be2f9424d8b291b0e16446688c8917b62d7450b8acf130627f46704acf9eb202bc7e34adf9b0633646ca8ad9212e3dd4816d02d15be2b3c6258e3896531b2c24d8b289b0732144f98d831f3a2c9c50b823f1ec5)) (q (ReplayFast.packedGroup 6 0x30bc82b4cbba1d63f0c5b28cbaa1d743ac5fa8fc316ba2d8450b8bf708ca33ec7918c8f1d4e438250bd0eb17ea2d747e18a171ffe43ac5ae8a871ff5285e7948a171f1d3ffe8758bf51f862d745b08fff17ee119467d8f23191e3a9c870c43721c210dc3f4898316de28c48bb8c5117f2157c0ff8f4b188e3f6463b8b8f14f21e643558edd151e3b4474f8b7d17e6187c6e88be51c11438679490e118ee424c6188e3a9f1f438463b4fff97ea3f0c7ff90e118ee43ac50b8b5c9fff43ac5ae8f8f1ffd2fd65ae8bf5190216446688c8899f7009c0c08cfa97eb2fd48148a8a9ff708f464085911ff6310c5cd817b1a663d3c2378a8c951708f47e18a8b1e5216ec3bf8a872212009c67d8c49191d442664085911ff6310c5cd8d3297eb40a44c18bf51e523ffc5fb8c51221231f463b8bd31f863d1c7dc8c3912022cba628cad90d6e314417690cb22ee38fc5638e9c9fff260c5e98c810b223fec6688c4318d23ffa5facf8f20533f0c81490069f1f3ca42dd8a1715b214d45fb8f8e942f16ec2638a6b14d2285c7e18bf51902164468d8ffb17a2310c5cd90a30d6e0ddc6118e9719fe3b2c20183b71c262b0c7668e5315ee1e5c7b74b5d96ba43ac77b8f789c47002c69a8e229def3f0c5b789831dee31dc3cc86ab1ef6283c88f898299f7300467d4ba1a116401a5aecf7916ba32042c88cd119122e845358a6922921adc6598e97001605cc6014f4b91623d2a597cb2f1bb545265d0914896bb3de45ae8bf7190216446688c7d20b231a46448ce919663e945988c7696bb2d74640859119a23de46448afb18ba422c5124b319306277c5988a2716723f0c7358ddb1f26443450c8d7f22a639d27c9cf931f72336c6818c389bb72d9c6ed4ef794d629a47d286b71d2e05cc77b4b5d96ba41664c18a6b14d232042c88cd11ef2322482c8ce90b761a9c1b58c1b19663a5c7d28f9702e6100c63b8a751caa27ec7948bd506de3c045be8bbf1fe927ee4fd89f91cc93036794912d181a2c125aec9831f8632042c88cd11ef231f46448ce90b7632cc7cb8fa518ee2d744c18d7f218a3f9a5aecb5d14323f9c5988b671bb52d764c18fc316ba2d1c5b38fe713b244348a98e171cd645543c78b4496bb3f0c4c18b39144e2cc44ef8e651cd60dbc6ed8fe722a639d670b91550f1e39d26edc3f11bb5286e50d8b5d1f8e02bc75f8f5a9f873f0c4c190c11b06286c79f89e116ba2c3461e8de51a2a2cc47324c3d96ba30f40e98a1f145e41fc73f4fc39b063f0c8604de59bca3d7a79fd0c11b062f345138f3f13e637f44c189df179e3e3486c8d151e353cfe8608d8314362d747ad80af1f8d43665ae8ebf9d7e436452c8f3e9f1b2cc44ef8a1b16ba30f40e98f8c9b07360c7bc50c1a1822e9c68b8e590efe16ec11e8d8317523de457f8a6b14d22fdc640859119423fec6218b9b21121adc1bb8c131d2e33fc7658335076e2bcc70991051d9a333c64e8ad31ede2e1c5c28ea715d63a743cb8923117638145ba4ba7a1822fdc6c18c810b223ca45d38fbf150e3de47fd8c431736359a7dfcfbf15fe3a9c7df8c810b222fdc6c18f791ff6310c5cd85bb1e52260c5358a69187e1adc1bb8e9719fe0cd41db8e1315da333c7f18b551e6a2e4c7d14ba7990216446688c889cb316ec6c18ba91ef2260c5358a6917ee32042c88ffb1cb2310c5d388992212197435b837719663a5c67f8ecb0fb2100c19a8fdb21aa384c5768ad314a12bce5768af31c252ea65d48fbb15c21ada5d4cf7914d229ac5d491490d6e3a5c65987d906ee33fc2dd8bf7190216448278899097e315c7fd8c42a09f260c5fb904e98af0cd4709888521a9413e640859119a231a462b904e95c31c043b88e9ea29316ec4c19149161a31da68bcc810b2233446444fbf93062fdc6408d830b223de47df884b19a2345c63486b722122b827dfcbf71b0632047bc8ffb1e5229ac53485911f7e1adc74b8fbf06ee33fc62886b71752260c6218335076e2d4456e8e9c9fff2b847ff910895c33d1c827d04f1f7143068608a3715c13cd66c18f79190216446688c6913063cd45718fb8946f28dc4c18b3119692b865708def194a3eec6118013047a2ffa570caff200d37be6f78d8321822b845408f2914d229ac5f68fbf0d6e3a5c83f89831902164485b8b5e9bdf2bfc8034e599b063de479a8c571f712d566c18f791e6a3d1c7dc4a8194d229ac5f68fbf0d6e3a5c65986b518a2260c640859119422a045aa8f791bde3962540cc7715022eec5be8b3506de277c7324a819ef2285c63e8add1e8e31747dc8b311872277c5408d9b1c51430686089f3190216448468a6b14d232046c1859118d6407c7ba91090d6e40c474b4f75990216446688c8898d732042c88c6b1eea32046c185911c9a360c25f8403190216446688f79191216ec8848fdb1a261adc6598c511cba442462882ed19661ad41bb8ec317562adc5dc899d1bc201547f48aa89cbb345c1768e5d1cb1393685b8f2898d7260c6c18c810b2231ac4c18d831c9a32844c18c810b2233447bc8c7d1912344c63b8f471f7230e489f890121b939365af8f28a11b33448468c88a1831dfc6408591218232947dd8c23002608f45ff50c195fe3344644823d191e3a9c21b90c0994b32042c88cd1191142362dd8a6914d6423488486b71d2e32942018e4d097e) (ReplayFast.packedGroup 3 0x98321d629ac7e18bf115e240a25f8c98317e243ac5358b691f86329c17089df143529ae5358c811f8643ac5b28ad9142a0b847af4a6b930643ac7e18a6b15e2297c63b8f7914de2e843bf85971c9e388c5824e4f9c9e34d462590cf1542368a535ca6b14d243ac7e18f2914be31dc89686af152a3de4794912d138629fc6064c819ef232042c890eb1f862854552898314be31dc5788a6b14d22f346509007211643fc89090e320ae2f2c6228b99185e002c35389bd18963a5c6c783b71c26441477e8b8317be2de2537c7250fee29ba56ccf2921d62b645e68c810b223de4803908b19762fb458782ed19be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6040000010000040180011000008000040440000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6040000010000040180011000008000040440000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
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
  exact peel_all [8,29,34,47,58,66,102,106,114,135,156,160,175,176,186,208,234,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b51,b53,b57,b67,b78,b80,b87,b88,b93,b104,b117,b120,b121]) rfl
