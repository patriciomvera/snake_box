import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 86322064891931)) (leaf 448073278175)) (.fork (leaf 4587981) (leaf 4227453))) (.fork (.fork (leaf 54696447) (leaf 55827081)) (.fork (leaf 85214231748619) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 106115288703129)) (leaf 85218258313243)) (.fork (leaf 4432411) (leaf 54155709))) (.fork (.fork (leaf 4407791) (leaf 110512261177481)) (.fork (leaf 4407731) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4374849)) (leaf 70927023743073)) (.fork (leaf 911196409186092210184164016208) (leaf 4505987))) (.fork (.fork (leaf 128108608430249) (leaf 1010224360840251973481186525208)) (.fork (leaf 72019286728707) (leaf 140204444672215)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4301323)) (.fork (leaf 85214097530891) (leaf 92919001391241))) (.fork (.fork (leaf 58384665) (leaf 442032743119)) (.fork (leaf 4260193) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 66524279119897)) (leaf 822024830477183337389646970892)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456911))) (.fork (.fork (leaf 122606218076303) (leaf 4571563)) (.fork (leaf 4342093) (leaf 139103322218709)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 841863304062557166928214392852)) (leaf 470758843163)) (.fork (leaf 118208171548823) (leaf 4424137))) (.fork (.fork (leaf 53565813) (leaf 54483429)) (.fork (leaf 4489643) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 51129505521691)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4235779) (leaf 452637237995))) (.fork (.fork (leaf 4374827) (leaf 68725987057741)) (.fork (leaf 54303183) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 35737416605713)) (.fork (leaf 935920755438411884356153589818) (leaf 85214097530899))) (.fork (.fork (leaf 4473321) (leaf 70925010083873)) (.fork (leaf 35737953542169) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 443777786579)) (leaf 4358525)) (.fork (leaf 64328477483107) (leaf 57252663))) (.fork (.fork (leaf 4325757) (leaf 52228882915351)) (.fork (leaf 69827243729007) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 112705378295877)) (leaf 4440493)) (.fork (leaf 448207512287) (leaf 43433863553039))) (.fork (.fork (leaf 4440533) (leaf 136903762043081)) (.fork (leaf 46732801122309) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1158785629363652716749034913876)) (leaf 52231030431771)) (.fork (leaf 68727060930605) (leaf 58384719))) (.fork (.fork (leaf 4571523) (leaf 693292364427729395758477246472)) (.fork (leaf 114912724033613) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 41877512257)) (.fork (leaf 99517816021045) (leaf 140200686117023))) (.fork (.fork (leaf 53330676293661) (leaf 1193447346517305449837751713954)) (.fork (leaf 61026049810447) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4465183)) (leaf 1188499817268446144018875940960)) (.fork (leaf 51132995575877) (leaf 4538829))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 18143888220177)) (.fork (leaf 1104319288879598739917588643902) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 87421577486363)) (.fork (leaf 18143888236565) (leaf 72019286777859))) (.fork (.fork (leaf 56548065) (leaf 70926889590897)) (.fork (leaf 52822711) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 732911281978543932467369508872)) (leaf 4571537)) (.fork (leaf 25840603750407) (leaf 112706183602245))) (.fork (.fork (leaf 4571585) (leaf 47245819920)) (.fork (leaf 54494462076) (leaf 4211019)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 62128917192781)) (.fork (leaf 4555201) (leaf 39058595863))) (.fork (.fork (leaf 58203051) (leaf 463107498759)) (.fork (leaf 955748349207967563039883952259) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4366867)) (leaf 58384685)) (.fork (leaf 4530727) (leaf 53188935))) (.fork (.fork (leaf 97318390046765) (leaf 136905641074869)) (.fork (leaf 35738356211759) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53975463)) (leaf 671)) (.fork (leaf 464449839883) (leaf 4465183))) (.fork (.fork (leaf 66526426882073) (leaf 4243789)) (.fork (leaf 52229017165851) (leaf 114912724066501))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 137997098901595)) (leaf 653)) (.fork (leaf 66526426865689) (leaf 54893079))) (.fork (.fork (leaf 53926305) (leaf 62128917192783)) (.fork (leaf 615) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4407803)) (.fork (leaf 655) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 42334217707533) (leaf 134702322065461)) (.fork (leaf 1143928535060736335292688089166) (leaf 99509359386645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 69827109511223)) (leaf 141304224555201)) (.fork (leaf 140204578660475) (leaf 4473271))) (.fork (.fork (leaf 4325659) (leaf 14844413698051)) (.fork (leaf 69826572574767) (leaf 112705378295821)))) (.fork (.fork (.fork (leaf 154) (leaf 136903762026697)) (.fork (leaf 437334549187) (leaf 4292929))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 478410187567)) (.fork (leaf 98416693764227) (leaf 140200686117047))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4260113)) (leaf 4325755)) (.fork (leaf 693292364427837485998026178580) (leaf 432904823479))) (.fork (.fork (leaf 4571561) (leaf 18144022454295)) (.fork (leaf 58186665) (leaf 4374835)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 673482905652448238364382052360)) (.fork (leaf 130) (leaf 43891023967))) (.fork (.fork (leaf 124802288099427) (leaf 136904298930389)) (.fork (leaf 4530727) (leaf 68727732084829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4555261)) (leaf 629)) (.fork (leaf 4292907) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 42145980485) (leaf 990414902064898750246649135120)) (.fork (leaf 123710025162959) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 49259331630)) (leaf 455590388467)) (.fork (leaf 130303739076653) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 55614063) (leaf 4227345)) (.fork (leaf 48934106603603) (leaf 105014032031887))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 112713163448397)) (leaf 990414901474535384244131266576)) (.fork (leaf 443643552467) (leaf 4473299))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 66524279119913)) (.fork (leaf 68726792233005) (leaf 43431850270727)))) (.fork (.fork (.fork (leaf 4538837) (leaf 4391281)) (.fork (leaf 56908557) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 139105066262651)) (.fork (leaf 127008023060679) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 464584073995)) (leaf 127005875314855)) (.fork (leaf 53332689936415) (leaf 4440499))) (.fork (.fork (leaf 476933612333) (leaf 4456919)) (.fork (leaf 54532587) (leaf 56154801)))) (.fork (.fork (.fork (leaf 601) (leaf 792339655980340863884071403552)) (.fork (leaf 1188499817268455153417153937504) (leaf 135805324288227))) (.fork (.fork (leaf 4489697) (leaf 871577492225609515379708264480)) (.fork (leaf 57088803) (leaf 4342041))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53332287348761)) (leaf 911196409186092209084383756336)) (.fork (leaf 128106594902153) (leaf 85218258280459))) (.fork (.fork (leaf 4538769) (leaf 1158778375661147563935220793428)) (.fork (leaf 29140078370853) (leaf 4538849)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 70927023808625)) (.fork (leaf 138003407855771) (leaf 466060649233))) (.fork (.fork (leaf 4473239) (leaf 4505999)) (.fork (leaf 45631544647683) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1010224360840251973481320742936)) (leaf 114912724066449)) (.fork (leaf 57662313) (leaf 24740957921293))) (.fork (.fork (leaf 4358521) (leaf 85221614641283)) (.fork (leaf 871577492225609516479488393248) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 657)) (leaf 136901614280857)) (.fork (leaf 4456905) (leaf 136905775440055))) (.fork (.fork (leaf 57056031) (leaf 130305886822477)) (.fork (leaf 99509627953173) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 54843921)) (leaf 55958169)) (.fork (leaf 57105189) (leaf 4407707))) (.fork (.fork (leaf 43756789853) (leaf 4342113)) (.fork (leaf 24740152582149) (leaf 4489645)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 72018749874179)) (.fork (leaf 16079734143533146123) (leaf 67627683438643))) (.fork (.fork (leaf 4243837) (leaf 134702322573365)) (.fork (leaf 69823350956063) (leaf 4571571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53762445)) (leaf 469282267927)) (.fork (leaf 44) (leaf 54628696190))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 117110136316053)) (.fork (leaf 80823433846787) (leaf 35736342749209)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4473257)) (leaf 67626341195803)) (.fork (leaf 631) (leaf 29139004497941))) (.fork (.fork (leaf 123709622493337) (leaf 931005867666333557036501631032)) (.fork (leaf 70926889607285) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 87421711769627)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4489725) (leaf 69825498701903))) (.fork (.fork (leaf 58384741) (leaf 136903761928345)) (.fork (leaf 135805189939383) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4506089)) (.fork (leaf 4424105) (leaf 55974555))) (.fork (.fork (leaf 461496689413) (leaf 470624609051)) (.fork (leaf 114912455172233) (leaf 4342101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 58039191)) (leaf 51944013910)) (.fork (leaf 127008828317795) (leaf 26941055115281))) (.fork (.fork (leaf 55450203) (leaf 57731139264581)) (.fork (leaf 635) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4489665)) (leaf 4473301)) (.fork (leaf 123709085556881) (leaf 42951385169))) (.fork (.fork (leaf 53017886822) (leaf 4571545)) (.fork (leaf 4210987) (leaf 130306155323469))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 110512261243017)) (leaf 56892171)) (.fork (leaf 4325729) (leaf 4506027))) (.fork (.fork (leaf 4538779) (leaf 55777923)) (.fork (leaf 141304358772929) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 35736342700049)) (.fork (leaf 101716972740661) (leaf 985452865374135659451705769998))) (.fork (.fork (leaf 469013799703) (leaf 451160662759)) (.fork (leaf 69827243532351) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4506057)) (leaf 114912858317001)) (.fork (leaf 14844279480323) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4587983) (leaf 141304358969537)) (.fork (leaf 792339658304644129070137081888) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 125909315919971)) (.fork (leaf 53331750035473) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 7194383321030331514884) (leaf 55990941)) (.fork (leaf 911196408632676376074215096368) (leaf 140204578889967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 931005867666333557036501762104)) (leaf 123709890928845)) (.fork (leaf 31339638497305) (leaf 26941189365801))) (.fork (.fork (leaf 49796268086) (leaf 4374825)) (.fork (leaf 4505993) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 141304358985919)) (.fork (leaf 4506001) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4391295) (leaf 792339658304644129070137147424)) (.fork (leaf 136904835801289) (leaf 121510330736797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 69823216607263)) (leaf 4522491)) (.fork (leaf 464852542219) (leaf 4334095))) (.fork (.fork (leaf 4374829) (leaf 38655893521)) (.fork (leaf 1059748007188411278803332268172) (leaf 4407723)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 585)) (leaf 140204444672231)) (.fork (leaf 4325697) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 136901614280873) (leaf 141303956119745)) (.fork (leaf 1015176725534081272640691126410) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 58384705)) (leaf 99513654485013)) (.fork (leaf 35737416622125) (leaf 4211027))) (.fork (.fork (leaf 139104664330421) (leaf 4522493)) (.fork (leaf 434515632827) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4268551)) (.fork (leaf 53959077) (leaf 4522393))) (.fork (.fork (leaf 623) (leaf 4456897)) (.fork (leaf 4555181) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53332555702301)) (leaf 4473241)) (.fork (leaf 117111747322053) (leaf 440556167885))) (.fork (.fork (leaf 4456857) (leaf 5021748)) (.fork (leaf 56531679) (leaf 57072417)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 1129071441495734758279361364040)) (.fork (leaf 68727597867061) (leaf 4309289))) (.fork (.fork (leaf 130307497500845) (leaf 140204578693311)) (.fork (leaf 134702322458677) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4407695)) (leaf 4596271)) (.fork (leaf 53823291506) (leaf 130305886871629))) (.fork (.fork (leaf 95111044505613) (leaf 56711925)) (.fork (leaf 4325759) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 53598585) (leaf 54335955)) (.fork (leaf 140204713140347) (leaf 441898509007))) (.fork (.fork (leaf 444985893593) (leaf 62129856700463)) (.fork (leaf 53332555767885) (leaf 117110136348821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 43433863536647)) (leaf 53330676293649)) (.fork (leaf 4243795) (leaf 5014111))) (.fork (.fork (leaf 53330676293657) (leaf 1247920940039705221737177612408)) (.fork (leaf 121509793341517) (leaf 40266702889)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4456849)) (leaf 31339772813337)) (.fork (leaf 1158785629363652716749034520660) (leaf 4407683))) (.fork (.fork (leaf 31339772813353) (leaf 70922862583841)) (.fork (leaf 58384717) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4276569)) (leaf 95111044505643)) (.fork (leaf 136905775308983) (leaf 50467438656))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424141)) (.fork (leaf 139100905971885) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 57269049)) (.fork (leaf 48856629288) (leaf 48934106603545))) (.fork (.fork (leaf 62125695672361) (leaf 4456873)) (.fork (leaf 4407783) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4571583)) (leaf 4399639)) (.fork (leaf 53008689) (leaf 38521659407))) (.fork (.fork (leaf 70927023808577) (leaf 62129722466349)) (.fork (leaf 1044890913106887354177939357734) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 52828443) (leaf 54680061)) (.fork (leaf 747768376060085868192602570766) (leaf 100617327796375))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 35738221977645)) (.fork (leaf 123710025179351) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 70926889590881)) (leaf 4210991)) (.fork (leaf 123709890896077) (leaf 460154348287))) (.fork (.fork (leaf 40132468775) (leaf 47834057990151)) (.fork (leaf 827006209981051255601953816590) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 4227393) (leaf 15976151900248694787)) (.fork (leaf 4432411) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 53795217) (leaf 58384657)) (.fork (leaf 4260161) (leaf 112707257475149))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 5 (by decide)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 68726792429613)) (leaf 4276521)) (.fork (leaf 136905641205941) (leaf 55417431))) (.fork (.fork (leaf 4260137) (leaf 43488321625)) (.fork (leaf 101716973658265) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 871577492225609516479219892256)) (leaf 56138415)) (.fork (leaf 4374813) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53401953)) (.fork (leaf 68725718556749) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 125909316690019)) (leaf 85214231765019)) (.fork (leaf 4571549) (leaf 112705109844037))) (.fork (.fork (leaf 106115288719541) (leaf 460288582399)) (.fork (leaf 940910596906454227163330347068) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4489629) (leaf 58384669)) (.fork (leaf 70926621089897) (leaf 53385567))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 57826173)) (.fork (leaf 45501833335) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 140202699514015)) (leaf 122608365592731)) (.fork (leaf 58384725) (leaf 4260121))) (.fork (.fork (leaf 57285435) (leaf 742796666782183246296282071052)) (.fork (leaf 123709622493385) (leaf 52642485)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4555257)) (leaf 106114751766697)) (.fork (leaf 95117218521101) (leaf 56695539))) (.fork (.fork (leaf 67626206978075) (leaf 114912858316945)) (.fork (leaf 4440531) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1129071441495734758279226654792)) (leaf 250)) (.fork (leaf 53332690018391) (leaf 134702322327605))) (.fork (.fork (leaf 4424185) (leaf 4555265)) (.fork (leaf 4407759) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4243739)) (.fork (leaf 4497955) (leaf 16084238292916330507))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 64328208916533)) (.fork (leaf 140202833862815) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66528440164409)) (leaf 121510330736837)) (.fork (leaf 48051224604) (leaf 12645390409731))) (.fork (.fork (leaf 51809779796) (leaf 1109271653573446052925511303232)) (.fork (leaf 131407143526567) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 56924943)) (leaf 34637770743823)) (.fork (leaf 4358441) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 69827243728991) (leaf 18143888236557)) (.fork (leaf 54876693) (leaf 53328528744465))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 135802505322663)) (leaf 4571547)) (.fork (leaf 56187573) (leaf 226))) (.fork (.fork (leaf 52228882915343) (leaf 4211015)) (.fork (leaf 4309361) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 435857973953)) (.fork (leaf 583) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 4358513) (leaf 4424081)) (.fork (leaf 4587989) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 18144022454287)) (leaf 445254361817)) (.fork (leaf 99516339658901) (leaf 66528440148023))) (.fork (.fork (leaf 54352341) (leaf 4227441)) (.fork (leaf 80814775779332) (leaf 1163730740281207899548793618518)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 463241732871)) (.fork (leaf 4538777) (leaf 4555259))) (.fork (.fork (leaf 4374801) (leaf 136904835899593)) (.fork (leaf 35736342749201) (leaf 58219437))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 123709085573321)) (leaf 599)) (.fork (leaf 641) (leaf 4538781))) (.fork (.fork (leaf 4391269) (leaf 4358465)) (.fork (leaf 645) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 4424193) (leaf 476799378221)) (.fork (leaf 55530505150469) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 141304358985951) (leaf 4342033)) (.fork (leaf 4325661) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 46173003905)) (leaf 130304007577645)) (.fork (leaf 4440475) (leaf 53328528777233))) (.fork (.fork (leaf 4489723) (leaf 68725718491165)) (.fork (leaf 473846227747) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 473711993635)) (leaf 727958917284696619459446849542)) (.fork (leaf 29138736029701) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 70926889525313) (leaf 4456863)) (.fork (leaf 4587977) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 836910939368709853920291733522)) (leaf 53942691)) (.fork (leaf 141304358969569) (leaf 4243755))) (.fork (.fork (leaf 25841275035655) (leaf 475322802985)) (.fork (leaf 139103053652125) (leaf 4522453)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4309293)) (.fork (leaf 112711552868493) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4571573) (leaf 466194883345)) (.fork (leaf 58006419) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 57629541)) (leaf 123709622509769)) (.fork (leaf 70926889607261) (leaf 43354087511))) (.fork (.fork (leaf 16079800114231795843) (leaf 69825498701855)) (.fork (leaf 86322065793051) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4440491) (leaf 4227357)) (.fork (leaf 121509793800269) (leaf 54712833))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66526963769431)) (.fork (leaf 55253571) (leaf 4260159))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1188490447982663666200514658400)) (leaf 47832446984199)) (.fork (leaf 66527500738601) (leaf 53328528793617))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4473289)) (.fork (leaf 61026049777679) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 106115691372703)) (.fork (leaf 4555177) (leaf 95118293082253))) (.fork (.fork (leaf 70927023349823) (leaf 1129071441200555326253214793800)) (.fork (leaf 106114751766673) (leaf 48934106112023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 693292363247137775041065943048)) (leaf 436126442177)) (.fork (leaf 137997233119323) (leaf 56335047))) (.fork (.fork (leaf 435992208065) (leaf 4309291)) (.fork (leaf 437603017411) (leaf 134702859460661)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 55531042086981)) (leaf 25839664226311)) (.fork (leaf 4588027) (leaf 123709622395033))) (.fork (.fork (leaf 17043571204103) (leaf 133)) (.fork (leaf 1247920940039705215139034103928) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66528305913909)) (leaf 55056939)) (.fork (leaf 1143928535577249675705230868558) (leaf 124808731320451))) (.fork (.fork (leaf 48453926946) (leaf 53746059)) (.fork (leaf 1010224360840251973481320841240) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 122606218076311)) (.fork (leaf 4424129) (leaf 478275953455))) (.fork (.fork (leaf 141304224751841) (leaf 4522489)) (.fork (leaf 62129454227497) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 29139004465157)) (leaf 58383297)) (.fork (leaf 139103322218653) (leaf 51132995575837))) (.fork (.fork (leaf 140204578889951) (leaf 698225385127853240133640929290)) (.fork (leaf 114912858284177) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4522465)) (.fork (leaf 58399683) (leaf 100615985504407))) (.fork (.fork (leaf 54663675) (leaf 44025258081)) (.fork (leaf 4309253) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1262776220732490710621275799678)) (leaf 4424093)) (.fork (leaf 439213826761) (leaf 62129722662957))) (.fork (.fork (leaf 134702591025205) (leaf 48932092846103)) (.fork (leaf 4506061) (leaf 4227369)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4325657)) (.fork (leaf 121506572230797) (leaf 47830836387863))) (.fork (.fork (leaf 647) (leaf 732911281978507899821858521096)) (.fork (leaf 46843117578) (leaf 4260209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 106115557138605)) (leaf 4407719)) (.fork (leaf 575) (leaf 41743278143))) (.fork (.fork (leaf 58384681) (leaf 440690401997)) (.fork (leaf 665) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 33538661785629)) (leaf 871577492225609516479488393296)) (.fork (leaf 120406926319643) (leaf 4571565))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 66528306044981)) (.fork (leaf 4497955) (leaf 4292989))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 737863646672391243276268879882)) (leaf 101717107974313)) (.fork (leaf 4374789) (leaf 47782756376))) (.fork (.fork (leaf 94018647187587) (leaf 681)) (.fork (leaf 69825364418591) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 65426915254343)) (.fork (leaf 136901614297269) (leaf 53332555735117))) (.fork (.fork (leaf 51407077454) (leaf 39192829977)) (.fork (leaf 443509318355) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4440525)) (leaf 39035280089091)) (.fork (leaf 4555179) (leaf 55810695))) (.fork (.fork (leaf 62125695672337) (leaf 452771472107)) (.fork (leaf 1129071441495703231432567619656) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1267728283084220674327277207680)) (.fork (leaf 110511187435657) (leaf 4456895))) (.fork (.fork (leaf 107211712913411) (leaf 62128917192721)) (.fork (leaf 124808194449539) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 56515293)) (leaf 95115071070253)) (.fork (leaf 4211071) (leaf 123709890863261))) (.fork (.fork (leaf 122) (leaf 4440451)) (.fork (leaf 99517413531813) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 56351433)) (.fork (leaf 58384761) (leaf 101717107974297))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 1267728283084220669928156954752)) (.fork (leaf 439079592649) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4268551)) (leaf 454248047345)) (.fork (leaf 990414902064898750246514917392) (leaf 120406925860891))) (.fork (.fork (leaf 42334217805837) (leaf 48185458718)) (.fork (leaf 35737953558581) (leaf 4588003)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4276581)) (leaf 69827243728959)) (.fork (leaf 137997098901619) (leaf 66524816023605))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 56498907)) (.fork (leaf 137997233119347) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 437468783299)) (leaf 1109271653573455062324326301760)) (.fork (leaf 45636067449) (leaf 4243797))) (.fork (.fork (leaf 17044108140551) (leaf 43085619283)) (.fork (leaf 35737416605737) (leaf 55630449)))) (.fork (.fork (.fork (leaf 4506029) (leaf 121510062301261)) (.fork (leaf 4210975) (leaf 123709085573325))) (.fork (.fork (leaf 21441483431939) (leaf 95110776053773)) (.fork (leaf 693292364427837485998026178568) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 120406926254107)) (leaf 931005867666333555936184696888)) (.fork (leaf 1079557465668652625655670014100) (leaf 139104933028021))) (.fork (.fork (leaf 62127843418129) (leaf 26941189365777)) (.fork (leaf 4424161) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 46440415236)) (.fork (leaf 35738356228129) (leaf 4391293))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 106115288703145)) (.fork (leaf 4522397) (leaf 70927023808609))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 7129)) (leaf 18144022437905)) (.fork (leaf 122609976598687) (leaf 70926084087873))) (.fork (.fork (leaf 4506083) (leaf 141303956185305)) (.fork (leaf 53778831) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 4243787) (leaf 61027123585039)) (.fork (leaf 101716973494325) (leaf 51132727140421))) (.fork (.fork (leaf 4276505) (leaf 4456929)) (.fork (leaf 120407194820635) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 113810124972175)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99515801968661) (leaf 87421577519247))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4538755)) (.fork (leaf 4424149) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 138003542139035)) (leaf 473980461859)) (.fork (leaf 114908697059465) (leaf 455858856691))) (.fork (.fork (leaf 44964896879) (leaf 757673105447744466510940487698)) (.fork (leaf 464718308107) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 141304224768237)) (leaf 4596271)) (.fork (leaf 4407767) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 99513654485029) (leaf 4235779)) (.fork (leaf 35736342732817) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 55433817)) (.fork (leaf 4211023) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 53205321) (leaf 4243813)) (.fork (leaf 4440573) (leaf 70926084202601))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 99509896421429)) (leaf 461765157637)) (.fork (leaf 50601672770) (leaf 29140078338053))) (.fork (.fork (leaf 56367819) (leaf 139103053717709)) (.fork (leaf 4309265) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4391291) (leaf 139104127393965)) (.fork (leaf 4227417) (leaf 137997233135739))) (.fork (.fork (leaf 120407060602907) (leaf 747768376060085868192602603534)) (.fork (leaf 139103322218701) (leaf 445120127705))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 54499815)) (leaf 4555235)) (.fork (leaf 1005271995260933923337441165334) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 46732801155093)) (.fork (leaf 4227353) (leaf 4243741)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4506063)) (.fork (leaf 4243835) (leaf 62129856716879))) (.fork (.fork (leaf 4489679) (leaf 817101480593356630685620125706)) (.fork (leaf 136904298930377) (leaf 23641312026627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 643)) (leaf 67627683438675)) (.fork (leaf 1247920940039705221736103870584) (leaf 54319569))) (.fork (.fork (leaf 114912723574861) (leaf 172)) (.fork (leaf 68727329169461) (leaf 4374837)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140204577906811)) (leaf 53582199)) (.fork (leaf 52212482138) (leaf 4342045))) (.fork (.fork (leaf 140202833862871) (leaf 1188499817268455153417690808416)) (.fork (leaf 98) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 99517815234611)) (leaf 4456953)) (.fork (leaf 58022805) (leaf 116008879808643))) (.fork (.fork (leaf 450892194535) (leaf 69827109511255)) (.fork (leaf 5014110) (leaf 970595771292620742025836265480)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 141304224751809)) (.fork (leaf 55073325) (leaf 70927023743041))) (.fork (.fork (leaf 4210971) (leaf 58384765)) (.fork (leaf 639) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 47380054034)) (leaf 66526426882133)) (.fork (leaf 53330676293663) (leaf 99513654517813))) (.fork (.fork (leaf 4374809) (leaf 1208304440598833875863278518376)) (.fork (leaf 58384647) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 732911280207620468745741565960)) (.fork (leaf 70927023611969) (leaf 42280214599))) (.fork (.fork (leaf 4276601) (leaf 112711552966797)) (.fork (leaf 56171187) (leaf 649))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 85218258296859)) (leaf 70926889394241)) (.fork (leaf 136904298930329) (leaf 679))) (.fork (.fork (leaf 112706183635021) (leaf 128108608643239)) (.fork (leaf 57645927) (leaf 4325753)))) (.fork (.fork (.fork (leaf 4563499) (leaf 136904835915977)) (.fork (leaf 70926889525345) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 55528894341157) (leaf 4243757)) (.fork (leaf 4588001) (leaf 62125695688749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x281a543c85b140d2a162c38a0695070ab45034a81940e00ac11249299252281a53fca070b7a089253ec821140d29ee2ac8a0694f309d45034a778d2e281a53ac3e1140d29ce0748a0694e31d6c5034a6f893a281a536c19d140d29ae18b8a0694d328142e48a0694cf281416a8a0694cb1bcc5034a63940e11345024a61940e053c5024a5f940e1f245024a5d940e18fc5024a5b940a0e145034a59940e024c5024a57940e20bc5024a55940e217c5024a53940e07fc1124a51940e18bc11249039206281a527ca07041e2812526c391140d292e04e8a06949320ec5034a478ade281a522c28b140d290e3528a069483166c0c34a3f8aaa111424181e50ed6044a51ec68f045d28ee1a18370946f0044513c2e3085927ee4fd89f710ee00bc247825f04da07c409c85a913fd2896166897712ea2894316883f093e22c450b8583144e0fea51cc7530ada115451884a106fe28e44fb887713f6273c0f88139145e16a414f89ff071e09b416c848f077208140778a369473097c185893304d928de212819494631cb44e78a30946b07ec31589c1138a1cca519c72d14631e6c0ca4a2f93ee21dc4aa895103e204e42d489fc945b2094515c49f10ad28a64fa872311c6238402783330eee0fec41f86690636289e3c8834c944b2854166808f0c5a170424f851710ae265c0e78a0894471374250837f12660c2c1364a218f8e143410b4a098fee282445388a90eee0fec03083b0941327d439180bd0cd201843bb88ad07f5287e50d8a15143e112c412849f0dda023c5018857039e018450483fb11a626441094a098ab6112c412849f011e1bb45044a1f942a286c376844b011e235c46e8a1d8426263428b4a1b8ab628560d08a198d86073c3fb8a17143222a44568a149433286411e86090d860aa40e7883f00c225cc1fd4a19817a0ec439189f5114e1dda50bc8ab115e28564fa8777142719a43914a1184be0c2c1bf4a0f86ee26644c98889005a141c506c51711a6084a505c34d07f5282628b8a03132e215c1fd81cf00c128163f98a04940f14b4502c61d06bd280e50188d311b6084c4c7883e9407145c4c689950426235441f4a0186e2253431249ff929e254c4fec37113be18924fdc81513f31ecc4fbc877057527d62cd84b693e716b423149f18276118a4f7c7b508c527b627a846293d707cc23149e98062118a4f3c84f08c527960e1846293c7118c114816693c3118c387816693bf118c176816693bb12bc28f49db835a147a4ecc7550ca5275e189865293ab15fc32949d38d72194a4e8c5d10ca5273e3298215073d27363298843073d272e23182f90151272623180150151271e231888f01512716329865b05d1270e32983a705d1270632980b105d126fe329871305d126f6403851e93770fac28f49b98ec6147a4dbc4a30a3d26d6186851e9367147c14c82249363147c2058224935f147c0848224935b108c05449ab824202a24d4c7990151269e26d80a8934b183c05449a385f602a24d0c0190151267e1c680a8933b02a441b870a933702a4143870a933302a41fb870a932f02a43b9870a932b02a4258870a932702a40d7870a932302a4195870a931f02a4024870a931b02a4432870a931702a432f82e8931302a41d482e8930f02a405982e8930b02a438c82e8930716fc28f49818596147a4bfc6eb0a3d25f61748147015125ee17487c1015125e61748505015125de174876d000125d617481a7000125ce1748325000125c61ea816692df036c0b3496d8e9a059a4b5c49702cd25a60c9816692cf0c440b3496580ba059a4b1c7e902cd2586115816692bf0e940b3495d82ce227c231495b82ce1764231495985c2059a4abc1670fb6118a4aac1670436118a4a9c167072e118a4a8c1671092118a4a7c167052e118a4a6c1670d5e118a4a5c1670d8a0e7a4a4c167083e0e7a4a3c1670f2e0e7a4a2c3590449250e03682249283200c112493f8a7a089249ec251044924ee33d8224927314541cf493784220e7a49ac39f096a194a499c39f03d2194a498c16701e21c2a497c1670eca1c2a496c167094a1c2a495c16703461c2a494c8870449249e0938224924b1e74112492389c20892490c1dd0449247e30a8224923b0d5c112491b8ffe089248cc5370449245e1268224922b19d41124913844a1f9c28f49118a460892487c225015a147a486c22508ce147a485c22502da147a484c2250bae147a483c22508ba147a482c2250146147a481c37904492406228870a91ff054c38548fd8f9a1c2a47dc5110e1523e61c4870a91ef025c38548f590661c2a479c5690e1523c6430870a91df164c38548ed85621c2a475c70b0c2e02a2474c70b00d602a2473c70b100202a2472c53b0e15238e38586790151238638580cb0151237e38584810151237638583010151236e385802101512366385887f0151235e38582c10151235638586e10151234e38584430151234638583f90001233e38580f90001233638587750001232e11282a30a3d232608b8224918f1e3411248c583920892461c605044923061a28224917f00043f7870a917b0004294870a9177000411a870a9173109c00048b783ae000245ac613000122ce000874305d122c600086b105d122be000878105d122b600084c505d122ae000834105d122a6000805b05d1229e00087e305d1) (q (ReplayFast.packedGroup 6 0x84c505862d145620fa606c05714ba1b62500c9e313c227de0f889f715fa28025aec0b516b92c76493866b1639302e1f482f498130e6c55087dc980f2b5c53f872514ea12e2602ca990e0e300e5898a2098032fcc58a8a20965f0bc45978a2097ff2b944e289bf16ce21ac5c6cb8d03212ff6567833c97f72b2448c849b02612fe63c5865c97ef07c42a54bf5937a144c07d86fc97e726fc4e081aa97e31df45de4bef957e0ebc4ee874697db26f41aa86d102b12fae099881096df0b8c3824a3d853e2dd40d8812f04a6008c2808757147a189c51c8b6e9423277c1b88a1104d92fa6306828c97cf24cc1364be5872610025f1c3c715f6145a5d2c14117492ef656b89bd08520ebc5de4b898ea612845c4837e96f70e4c5bd82dc9713278c5c44be1952a1dac2a04b89971225344a7862504da2bf45afc30b03e2097a5c4cb8916bd2f7e54588a097b710ec5ed4bdd87960da45edc4f30db628025ebc753139e2f5c0c24bd98d3620125ebc93304da222c0ca882b17ab17940ea4bd38c3603325e8c261001225625e7c72d08a92f365628b38979726fc4e085ea97932b944504bc7889e05c25e2c4170cb92f0e518845497831b5c5dfc4e70cfa071a5c2cb850ea52ef62188a170a252eee38a866108b52ee6042837113ee152a5dbc3cb0c4a1b6c1b44bb5887607c412f830b04d92e7658084dd07720b642b6838f08aa0a7c3968b9d0c21251e572894696ab057c5aa49fb93f6006a50dc1ed14352dd65ba820c96b32d642124bb38ad60b8c0dc49fd887627f25d8c82b111609b25d0cba110c52ebe1178bad8932180a5d5cabf13ba28143a38b3904ca2ea61718494974f0fa40014ba58e9e01125d1c30b17092e861c58b4f0fbd2e7e57c84a6973b27841b8826d0ea613cc2f283cb111620aa4a3c947129200125cdc099173303fc175498b95c6262a5cbc2e30ad52e264a989e113c60dc43128b890ea527fe21d836909e61b6c4ff4b95879627f61b484f30db627f25c9c2090a992b7656e85ee96032c041364b9184b217025afcb5f04d92e3e21783be971b1a242fb4b8b841220d25c4cafd094213cc1bf83cb0b852e1e2f28610970b0dfc2504b3b96761f625c1cabf0e8d2e0617e824e96ff09640808b7d80aa13b25bdc10116f301543d74b779072219a5bac89313f709140918b5996b227ec1024b6b81121b945b5873896e716d43134b7186ee0b3412c8b6396c613b25b7c5b5065a2db627383be946728cc37c803493f30c2c4fc808496d71e94089822d16cd2da6227859496cf2144503857896cb19243554b6380aa1c54080866108b60e4a5b0c393020201525afc9e106e228463a989f7142212824c5c98b138a272c0b74b5d8fb22d6e30f80a1097a21ba5acc0ef0ea52d5e28b8b530e292d5642281bb0b420d8450d4b5395f60f1c30f886f097a02843ec80b50c06066424c84cf0756198416f845b0c920e4c35581010672015409984ed1022096401685c106ee2094076849f14061e44505883f10ae073c598822e96a31ce43724b4f889e05a25a6c691038d2d2e38a81750cc21c0a5a1cb43114e1ddc1d88a1f078e187c43784bd01421f6405a87149693256c1a14b478e4e24341204b45826223d40f34b4393ea1c8c05e8a1f078e187c43784bd01421f6405a871496832c2441f4b3f8c3e1c5443780b5097a1f640504b3d893e18b41094b3b816a1c52589cb1311492ce6572822d0ed62a540874b3785d62cbc0ae4b358f9618c250bc2f101fe1de2505c8b11416285a599ca7f047e19dc19a4a03859a160c18d849f104a18b42e08a02966325d45044b2f8f9605e2596c98113ba0ebc14a869896570b8c4524b298d12209a593c1830e5620c42fb8430964b174c591c2fd06c52c863e582f0963f113c2384b1d8b4e079a58dc28516331a240c84b178bee1de441887cb0e560bc40c18a9f0a252c562b58b1385c60042588c2f507d2002a587c8a505c62252512c97712ea20fc45888db142e0fec512834d14061e442e08b0d0b0528b646988d50a2e20fc2e08a2c961b209424f4b0b942a112c1e3815a9613215c0e74a1b82b61cf40a48a1a960f0dc413689f7160b097c1854b0395fa1892580c1f104be0c2c1bf84a10ea52bfe1e584f306e12bf643b85a893ef27dc09c49f993f201f257dc6ed143528560478a1494331d8450c4af980ee202a57bc54704ad2bd633f83c295e712240c74af1860e00a2577c8850b752bb616486e895d711240a24ae98f7e140a573c1fb0c552b961b9808c95c7207c2ab4ae184e61a5256fc3df01cd2b7618a803a95b70a9435f4ad98832046256bc78f09a12b560e6860695a70d2402f4ad181721c72567c47302f92b3644685c695970b4c3784ac98f8e1432563c2070c7928160a68a04958b14245024ac384062812560c63714092afe502835d0a3d2af650280730a3d26f64de8a04957712145024ab9831a281255bc30314092ad60128a04956722045024ab18b6e2812557c2c714092ab63738a049557111c5024aa982862812553c2371409281e5028663140d2a9650283ad140d2a8e502871b140d2a86502817b140d2a7e50282f7140d2a7650285c5140d2a6e50282d1140d2a6650283670a3d2a5e3f68a04952b14945024a9384662812548c59b0ebd2a3e2cd83f105d12a362f18a0695170c7c5034a898082) (ReplayFast.packedGroup 6 0xf2c57e84f306e229fc4e289bf031624f46258c4f0706044c1918b6698a7189438a866108b60e4c080815b00aa0f1c5b88b5309da03b428b8259183a0f14512885707ce314c515878b0dbe1972629cc5314ce30cc53a8a770c8e0214549827f0a8224943608335076615c2629c3c514fe239c2fa87251846191a4d1c8a7143e0f1c0ad4a3b950e092421b4c5591ce31542c6808514fa308c3234c5594ce2af44738c4d136e0b7453c8c230c8d312e57580bb16922a2c0894c479456180c01c8555088a120c03885971326311414f82890fa62f5c1e58bdb0bbe21343a989f704be2f9c22a883910ce186c39c86e5011206643c586f9131a25dc4ba8035188e2bac6258c5513261d4c515860300721554222848300e2165c622829f05121f4c5eb83cb13ee097c5f384551072219c30d87390dca02240cc8bdb099e2cc44bb8975147630740768b7102b528ee55e899313ca132414082db0ea628ac30180390aaa111424180710b2e311414f82890fa62f5c1e589f70a96097c5f384551072219c30d87390dca022437c80351476311c62589a303ca26344bb8975109a1f842ef8c5306e213cc57e862502b62d5c4538a1f078e2bac0448199099e2cc40e7897711b620fc38a88570a562dc462b83e70cd631444dd857098af2bac278802698ab197453f8c55145606643c5865d12ee25d438a892502b62d4c28b83c5166531563128afd09e60dc438a893d124a056c5a48b5314ba145c11f805097b72f6c1b44c5395d62a0449e8b4915161fd40894c49847e248c19a8901189131462958c51189a2acc55a8647010a02fc034830498a314ac515808903321e2c32e8a7f047e0f1419a8305004e17d44918ae915c230cc2b885811801313656b8512988f28ac30180390aaa111424180710b2e264c622829f05121d4c4fb825f17ce1be401a87d317ae0f2c6238c4b8882189457e84f305fe0dc2623ca2b0c0600e42aa8445090601c42cb8993188a0a7c144875313ee097c5f386f9006a115441c88670c361ce4372808903ca1f4c5eb83cb13ca1324140830f08f6311c6278c4b0c49313e57e8c4f09e624f41b84a3b95f228ec5758c4694772be4515860300721554222848300e2165c4c98c45053e0a243e98bd707960da451d8c4d1342264c4f284c9050203cc57c85e70ece2ad4515860300721554222848300e2165c622829f05121d4c4fb825f17ce1be401a84551072219c30d87390dca02240cc84cf0fa62f5c1e587a3131a2cc40e7897712ea25341b8871509e6198421d845b0fc20e4c080815b00aa2dc45a984ed01da145c12c8c1d0a56289442b83e709e2312424380270ae22ba40408647054e150251dc62515fa1b6c27985df06e22a0449e8a891691313657c8a2b0c0600e42aa8445090601c42cb8993188a0a7c144875313ee097c5f386f9006a115441c88670c361ce4372808903ca1f4c5eb83cb06d227942648281061e11ec4e289bf1896189457e86db09e6177c1b88a81128a313451d4c4f86d227144df8afd0db613cc2ef837115022d24626ca691516044c54b840e989706642678bd707962af44c688e71662073c4bb8975129a0dc438a84f30cc210ec22d87e1072613c4080815b00aa2dc45a984ed01da145c12c8c1d0a5628946248487004e215c2b8808107ce25fc0c18a930c8d312633587b1004d311e515860300721554222848300e2165c4c98c45053e0a243a989f704be2f9c37c803508aa20e4433861b0e721b940448199099e07943e98bd7079627942648281061e11ec55e898d11ce2cc44e289bf12ee25d42b086c707da0dc408984f316ce2a5c21d8afd15d21f84312871502b62dc45a980ed0a2e307429588830cd6060c4bf8570988b26344a883711456180c01c8555088a120c038859712aa1c543128c4515fa1f4c27983cb17ad31164c98991131e1a8c1448867053e186c46f815b0e72145c372808916a5310e57289c5137e03d456286b494470ee451187529883149c16f4b0192ae25544a88b00942b28541094a0d959a078a617c93514a229746174afb94fe033c48b81b69617056c4cc8993078e2c2c57d8a0c987f0ca41da4c3d922e29fc36f83290cde06dc5f4cbe906a52d5605a8b5498772bdc5318a5b10e930e647381a8986f186454f8804986b24f42d8875108f130ce30f886f097a02843ec80b5099e1e2c330865d08b629cc5bd4c3190ae134a617c6ff14b605cc520843d048d30b640b85ff122130ae260840298531a8c4334c278c361ce2612c903037927e64fc826c98472af454989830cce060a5a8c0890c362d42610cadf1382270c12d4c1f87ae296c2a84c1d807a106c08d8a0b063620fa59ac9b50d322cd41e64a3189ba0ee416c809b036204bc12980230a021d5c3478627045e16d451883bf08aa139c2b6832c914f02f41d887230eee229c4fa4c1b92662c065808bb594222c0a4ffc9ff17693066306832e982f21bc30f49fd926a2b4452888710206205c39785cf1482298c37f4a2f879624ac497895112aa28bc4fe854b04460214543816a9747116c5b0cb6109d9287616688250c5a170450e4be797ce2e8c5184c15927a0bfc0604c13937a2b5c37e4c11938626fc4ee852f0d312c164ab8a2f160a09b2607c199099d28ae5a1815a945b26f456b87d4940726744cd899913260b345018a2d0f22))) (q (ReplayFast.packedGroup 6 0x15d26a2c09f027d350e04f81b292b3202438889589a8320243c28910969320242088b489a7f20240e94d3d9012041269dc8090ae534e64048292954f11b40e58aa69a6f11b434389b4933f11b4229899e9a6b11b40a88a8e9a6711b441e4c4b85fa00746254d3185fa13244f24d2f85fa0f7406f4d2d85fa19144cf4d2b85fa0602694c2fd080d349e17e886c96af153c1338b5698b3153c16b8c5891cb153c0ef88e49a4b153c1674d238a9e1dc2690c54f0aa5347e2a7864c9a3b153c23e4d1b899a0bbc4ac4d19899a004c5324d17899a138c4724d15899a07145a44d13899a1dbc61c4d11899a1cbc5204d0f899a195a686c4cd0439342e26685889a13133407b4d078c8e07f413d4d058c8e0ddc1f34d038c8e209450c48a7907e15c418d811a986320fc2b88c31114d3406344878313c933fe344800f13a133f634487f1154d33ee3448491136933e6344820b133d33de3448567151d33d634483a299e707d45ab4cf186da2d5a677c6b7169133b63c38b4899d704445a44ce98c022d22673c5df16913396057895899c711a44ac4ce18812244266fc3f31871337634f8c3899b712ac61c4cd9898630e266bc12911c9335619f86ca99a701645204cd182162792667c29b13c9333620689e49997021c06f4cc98e2e2742663c745136933160aa899e99871f444cf4cc18a1e2a3a65fc1850fa532f6372808899770ddc0764cb98c920a4250dc86f143527d620d89f4996f1e444fac34d13e927f6564856b070e004422c4c2f985e27f25f8caef17e12ef65778bbc96ff2b445bf4bff95de2ffa5eccacd17b128ee57b8a3a968b2b245a24ae595de21aa5f0cacd17c12f7e5728bde996b2b940024cb395de014a658caef05712b7e56f825a995f2b7c1e44cad95be1a0a655cacd103532a65648458994f2b243eb4ca595921462651cac90e013286578853e993f2ba40ec4c9d95d20492569cad301c9326e47486c899332b243674c97959a1a3264acaf7086d324e572840e99232af40c14c8f95ee193a646cae50d69322e572810e99132b9414e4c8795de167a642caef0da5320e566835a99032b340374c7f95de10c263ecaef10d52b9e57380c698f72b342a04c7995ee21d263bcaf70a3931d657b80a698e72bbc4414c71959a0372637cacd04d131b6577848698d72bbc1824c6995ee1692633cadf06f9319657c876698c72bbc2dc4c6195de009a62fcac903cd317649a86fe98b72b243d34c5991d21bd2628cac909d1315e564813096af25743454c3395be18d2627cac902b9312e4ae887a941f29fc5074b5392f62b1c36a4c4d937a313257dcad715f528b64dd8a2c987324a461c4a2f95ca28ba612cad118492fd656b8bf496cf2b945b34c0995ee302261bcacd186d29065288a4096932a045a44c0d95ee303260fcacd183d2e764998b9c97af2f5c1994ba3937a2acc6264aa5966a2a945f74b7f920629e44384b35957e25d44e189bf13ba2cb414a8981075e080459a846d120a14842324b9382261e9439c4bef92b6270c4df8b2d17de2e4c1bd4a0387d213ba507cad700a207ac25c4c43952a310a50eca0b093e287412c815a975b2b4c3494b5d96ba180c38a81990932133c5d68a0f0cc2073c076845b14060e4c5bf815a941f1c54507866117461a02611c2e30c51301e39d8917180d2bf60ed824b13ed2d3620a87390be2186a4d7c98f1322288460085d3183b2a3c17e869c98ab174c44e82fd0d121c3424889b512fa24142324c4792fa1192453c23d114d2fae32486ab06722faa500c12f144706c45bacb7501360b64511825f14020ee462384dc96170b641c74b5d8e2a2d745854b718b2e28960388c53890628f62228555142528c608a88b3916628c45808a3c988f2c0414f48b3971228c2509c0390c0628aa5a1cb430c0612644bb822e943f287c0ad4b439686056a4ffc5c313fe0f2a5d6cb31045d2c265848bad14252c264ba822e943f229c1e38a1e94272d0c0ad49f5942627d25edcbdb161222cc5044bdb916220fc5ebcbd717b602a43d082e897b72f6c38586e301512f6e00087bb05d12f5e5eb8bdb000213f41744bdb8e160b140544bd7815204ac1744c45922a2b4448187c314da12fa5f3caf7043d282e59881cf12ee25d42c188570f22282c41f49f78ea627dc12f8be708aa28ac30180390aaa111424180710b2e2cc40e7899313ca13241408c45053e0a243e98bd70796152c41c88670c36079439c80cd0dca02240cc84cf17b6311c62987150cc2116c1c9810100aa13b40ad8259144a215c5b883e7038217f438a8199099e268c598897712ea198462a845b183a0e4c076810106ee015416684ed04b2056a62ac199099e198422d83930aba0b6c55e89c3137e187c437840118aa2ad42c68c4d122626bc4d889bb0ae2226446286670d322b8436b8b4d0261315623d82db0332133c330845b0726040402a87af18aa0c3c0428afd08f6239c6114afd8c8e26344bb897515fa0924523868d01ba23cc28b8b5302b52bf64e289bf022602ec1918b6698a7311c515860300721554222848300e2165c4c98c45053e0a243e98bd707962f6c2ef884d0ea627dc12f8be708aa20e4433861b0e721b9404481990f16133c0f2854b13ca1324140830f08f61e8c4c688a7143e2cc40e7897712ea197453f8c53145606643c5865d17ae) (q (ReplayFast.packedGroup 6 0x282c5bb8c27197a06642678bbb16c235f450e8cbb1a0a21e40348a2517022cc446d8977114e396c65f8bb117ee10ec2fe88c51639303e6e680c51bea34145bb8d7d184e2d8465e8c0f1775373651c832d1456314c5c98e079c0e2dda5c0cac5170136ce48c80e318a12b9e48c80e318b52e061878b8101b2358c5d483d3157a25dc55a8ae704ba1d044fb84df1b6626cc6e64ae7956a2b9c5f389eb1cbb137c4fb48b39cb6273c6ba88b29cb728ac6148b71184e381a5eac9c5137e28146494dcd954e29546e64cbf997e273c5ea4ae7938a27045734e5988ea1b5c6594e57932e265467b4e559bda222447088df11b2377c6bc8997132a26345048bd31681394e58084dc9ca324844928e4116f5393e1558351196538ae560852f0f3e37047154e4d8ac211fc6734e4b95722342724cc911c5d391e4c8898f151d377e6828ddf1431391646c88df17222852721c3091b2539065e28bba93db27cc4f68cb09c7f26646984e3d950e31a271dc6df03162ed264fcbc9196a327c1cc82af1a3e2b8a64fcbc9196a0e6464f4a139722285251fca3f142538e65d88b869c172a2c7054c6b8a5631aa71bca7518e138d65398d949c67052c6ca4e319b8e019c6164e2f9afa2cf2716c93f19c138ae22f8be69c530ecc1a78e249c4f00345c94e259af22cf2710cd7d1c41388e5f18d7b11a62852710ca191c36340a70fccbb111235e44698b8e9c3b22ac4578cb89c37234c5c84b7198522dc46138e19997a2d7270bc7511b6d38562858b489c272a346db4e11918e29346694c4b98960cdc6424e0f85fe339a5eec43b17b938365ac8d729c1732d45ef839915c5382659d8b5a9c0f32f46fe4e05909a10ec6a48aff17ee007c5418cee92af2e1c6f1cde312ae2ec2701cd0517a626346bc4e01926224ac49f84209bff237c5f188d9131a35ec50a4dfd83322ebc2678dfb96c6379a6fcca9318f537be6f78b069bef236450a8ded11be35e459e8a0b16e62e442678b629beb37b446f8d791a0634145c88a0b1bd72d845b98dea941b26144c38a0c9be725544a88df197ee2ee46f7c9df160525ce5e28bbb16c2237c46c8b0d1bcb37945c84c31986225cc2b88583023525ce4b98a089bdb31045f54deb899e2eea6f4cab11b01379e46f88d9143937966be898d1679378e4aa895108762e526f0cde111c2237c46c8d7d1722265c4ca898d14122cf45a04de191c223645868a151bbf26444c78b41141137764c085a31441376e4db8b7b143d2e8654c8ba0964f239c55e8b2698932b5c5778c48962f2b5c4de8b16980b26e45688c04996f013c1fd8777107e0c6c65b49f5809e0fec3bb8571007a27d26ecca7f15ae0c2425c4dd7920a183428d884698bb294c260889718b92e0e4ad80ff10322e0a6eac3e90caa311a6e9ca55013e1da42c74dd1920a027c0b088469b9f11b43e280909923239c23682431921373617e83810121372e17e870d188d372652a854f0086163a6e3c9050a9e0e544234dc594a613342e78c5c9b872414266864b108d37064ad8689079e2e0a6dfc6890c7202426dec6890156311a6ddc8e70d121cac6484db994a605cc62e4db794a6059462e4db5920a08644234db392b609945c14db192b601fc5c14daf92b615345c14dad8742311a6d5c8e708f632426d4c8e70ce632426d3c8e7018632426d2c8e7076e324251dca7d14752cde4dc8ad11572260454c8ac90b02101439b8b3704412fb656b8bec9757256c2978baa9597261c565826e9b47240c56885fa9b43240c56888709667249456b8b3295bb24c456e4adb95b6065a6cfcad500f1367653f8ad70be9366e53f8ad700a1366653f8ad70669365e4818ad110e136564818ad1097d364e53f8ad7036d364653f8ad70971363e57980169b1b2b3c2454d8b95ae26f422b4d8995ae26f43ea4d8795aa0cc26c2cad7137a05626c1cac712f61eb26c0ca9915a21c1a6bfca9915a21f7a5f2cad115320882468cad115321182571cae311a2212a65cc04f07f61ddc2c18cb694631c540ba8a310a4e17525aac71516aa05d2620c715146231025bcc89905ba32e45bc4b7d913232e45be4c1791322f9460b4b6585ba2d9419c843294370b7450d80a109792e460ad8b910a2d2f8e5f1815a97d72fac0ad4d7d82b609641664d7b82b60f1c2254bd38426191c28383e69433084c323862d14312e3e109850701d92d7e5af826c944b0a7c20a8a251072012a4fdc29f006a27ec1c74b0b853e0ee45854b7796ee0a7a5b8cb7105120a7a629cc5303ca044a511c11314462e3a500ca010a86071a51ec1c717a628f25b9c22f16e603826bcc02d0a2d2fde5fb808496eb2dd425984149aef17c420a4bd58ea62f540ca4b87970e1d4a6bac79b03292d665ac81949ae700d41dc85ca916700d439686f8978b22cc5e249118c1a132c4884a418c1a0eec5204d718c1a0d4a6b7c60d0d5935b626081be9ad7130442e4d69898201ea6b3c4c103ed279607f86b313c9274607f846f13a126d607f83cd1369359607f85629ac703fc4514d6187d205dc4e84d5f87d2035c4da4a8f87d219045474d5d87d213926adc3e90bf135661f483749aaf0fa41bd4d5585c602545474d5385c607826a8c2e30cb1353e17181f894cb027c38f8a649a9b027c08689109873027c1418c389a97027c1238a409a93027c4204d47813e) (ReplayFast.packedGroup 6 0x2e144ff85fd1d8e2314493813718bd3be65c78e5f118a2f0c5c289ff0bfa249c09b8c5e9e1b3aac4448f0d1bea3bbc5e18b8513fe21344998b5f1df22bf44fc8ef51dfe390277ccbc3170a37d47778ef913fe17f4787893f130624cc5e18b85171228e41968bbb099e066465e8efb131a27fc4268b5f1d56222465d8d071af22a4c6dd8da5192217346ab83d31dfa270c4df8ba313621df434c4efd9c8224947618d9b1b3227e452e83c518862c0c77e8b929e1f397c4628927026e317a786cb8f1cbe23145e18b8513fe17f4493813718bd3c267848b5e9e172f1c6488a9f18993c261aa84291d093c1e53e8c709d8f26345668bc312662eec2678199197a309c5c48a39065a2e144ff81c11d56397c65d8d790cce1df47638f05963a12ec63f4eb1924a3ac2763cae91d8d3c0e27c85b117692f063488bc09d5f3abc63d4f0181d632b277fc9251d853bf6508838319cd3bee4ff8aeb047602ec5838b93128a3a7277ccbc31bea3bbc5c289ff0bfa3be44628927026e317a77ccaf9178624cc5c28b5f1d5622244e189bf1cbe341c5498e3b1c82260c3338da51b76355c2e68ba313621df434c4ef79aae3692777cbc316c235f465d8eef1cbd3bd61aa842913ed3bbe5b08a0b1dde38ba779cab118993bc66228b7a9ddf2d845058b0d131a2e445c289ff0bfa268c4628c1712323bb60718c989dd72f1c6264ee98abe3032773cbbb099e066465e8c2716ee27844f18e7a92e32eec2678199197a309c5bb89e113c6307a486c44105fe2ed2758ca751d6138667038bbf1c3136764268e6714c6296c6cd8d9d121a25c471bce4d17693b2e2858a10983f110417f8e7a9da7237446d8ed3183e29147654e8f9d1e3afa50ec8dd11b628740da8a451c6d3b966be8d049c0f15b41968a2b147a2efc7034ee381fa34ec2a28c7318c614ac770c56117a13b7e48b8a751b353b166398c630a563b124acca431c6e1ee4311893312b13b76525863b19b13b6e56280d91ac631d276ac9931da93a2e5058de71c5e264c5bb49739456282c5e28bf912e6066465e8c2716ee264c7454ed99d5a3af45dd4ed79d56222465d8b8f1afa264c4c68b611af23b5646f8ebe9da729e46384ed19486399a767c32317253b366288bca943b055c60f4db39b662872765c15703693b267208b609d8f0c8c2158c6f87de2e4c6bb89f9148e1bec53e8c6e9d8b2c0c2b08a109d8729dc5078d9b1606007c5084ec193323afe5bb8bbb1d7b309c2678cbd0331314e575847519b2292c6294e6199762eec7304eb5934627044df81ab095a21545788eb49d23213449188c31d22366a75dcaeb08ea33645258b929d731b7c75bc18b1cf53ad65bd8a731b2d3ace3ae89f692b334ec46c8a4314ea344c6cd8a0f12c22562758ce3b1b353abe5038c749d5b2c045c48b769d5731045f54ea988820bfc39a8df09d4f17b40604ea59cb632fc4ff8de3170a2eec5e184cf033232f46138b7713c2278c5ee4ea39186317a750c50b1d353a7e1c18e9d9516339a74cce5b197e3a645d84e9b9486232466c4e999b36283c581818b15fd3a5e4a28ce69d2b29e408389151b2a052c0da8e93948a231c1798cd29d23296c66c4e8f93c62784746cb5f1d0b3a145834dfb94163a245864e8b9d1626646fd8b769d17282c5868bbb16c23a265c888d31c5d3a1e5dc8bf71d0b25345814e8391122f4c6828e8191a635e273fc91516fd399e464882d19b139f648b873b1b3139ee5818afe9cf319dc599890118c139ce49f84789cef28ac5058de71afa28746828e771bce2ba406280691ce6396c65f8a2b134627144df8e79134628ac5c289ff109a39ec5c289ff020e28e419689a3138227144df8cbd184e2e4c5bb8b670e962e2c73e83e50b0212b45788b7f16f6399c7204e7d880a2fca73dc199099e2fe45dd8c07182d39e65e1893316ee37345d88c2716ce32f43a581991716133c5fc8bbb14ea39bc7388af116fe2dec39b8bf70cee10ec4268d9a9cef37d45bb8c27197a06645fc8a751ceb22cc5c289ff109a24945078d9b0316306a739ca39065a28ac4e289bf1ce62f0c5c2893313f239d4738828516322d9c5c98cbd033224945fc4e739bce28ac4d189c1138a26fc5bb8dcd184e2d9c65e874b03322e2c2678bf9177624745bd84051ce539d64d187371ca139ce2c081aa9ce327044df832707ca12b2737c107185639ac3548d9a9c6324fc2f683b49cdb23145a24c4991ba23144918a7f1892237446d88c5124629fc47e88ff033636640da80fd051a34ec5288dc7122215147364c4998b616642f988691a8634ec03a8d9b189229643fe8e309cdb1ff46304c19925a24ac6304c5197362f92734ce5b197e2ec449188e7143a39a4071873b1cd636641468c1918a139ae21d847f057e2e52734c5fd1246038c6284e679cca2f0c3f0884d1b320f144808c610ac2306a732cbc308fe0afc60d4e63932627fc5c28bbb17862d462678b7716a20662730cb611af9397e4bb8b3113eb229c45588af116227d24d9c00d1c212c763be8b1c970335f45dd8b609beb273c7064b1d971635644e089bf17e612b413c8a90981f264c51c832d16da26345058bc3116624cc6078e5b197e2ec44c98a39065a2db44c68ae9145627144df8b67163a37f46fa8cbd10f201a46138df3170235da58ecae9137e27145b388e71326)))) (q (q (ReplayFast.packedGroup 6 0x2e4c5d58d049b3b1f844168d9d18c13c864bf8a0b15d201a43988f21172632f40cc8405099e30045dd82a7146d3c8e2028c009e1f32f44bf8ae9154a2e4c2028f0e9bf3289c6fc4f21930627144df87f51e160f4c5b34bb590fa1edc5da4f1f9d8e3312608ca05182214bc6ab8dae9e3712a42564cc39582370278eca0318412a9654b87f5145632441e94f0f92fe282c0628f0f1a093b1e5e18b8513fe1c244998b5f09e2243448d893f018211e41948b03142224dc758c56119cd3bf65d58b929d7733145e18b8513fe21347328d989e1b35e465d4ec38ac2251443e8ec2945727144df8a97158a3232633c23918cd33165e18b8513fe21344998b5f134637d46628f0914563c5c4fc8eff1c82305a78bcf1716bd3b0e5418ce6945724cc5e18b851bea33147848a2b1d862fe40cc8cbd1e1a2e2451c832d13fe27144df88c91dba3c0c75d8efd172627e45b3824b03b6279406c4cc59e1a37d45e18b8914720cb45c289ff134633147588edd1d8e2a945e18b8513fe24cc2f489f9171a2c1c5028bee954b2e4c65e8199099e2eec60b4ec797863c345c289ff0bfa3b1c5e18b8513fe3c347588edd198a2ba46fa81c1171228e4196893318822e4c2f481a513f23c1c5be8d7c971b24fc2858e9395063a4a758ccc517863c346fa8b8914720cb44998b8516be27fc50589c3137e3b747588ecb1dfa26ec78189f9156a17a413f8c4d1726002c65e8d5703322cb42678b0717763a8451bcb611dc93c0e4998bc3170a2d7c7818c1a998b268c6628df5146e0a545e18f0d11ce24cc5c28b5f13fe28ac5058b8d197a06642678bbb16c235f46fd8ecb17f226ec5528b07129a3a845818d0507c63c72662cb8d197a06642678bbb182d3b2e464891b109a38ec6cd8d9914b6033c66c8ecb160528de5e18f0d170a27fc2fe8b8d1d8f32f40cc84cf1cc23a8e72f8927026e3a8a5c6cbc3170a27fc7868edd1192239c6fa8b8914720cb44bb89c512ea26fc5c68ebb17261e545b383d301b22c644cf85f7190e0f8c4f28f15940a2e0a758cbc3170a27fc7868edd1bea17f45c48a39065a282c75883231be93ac65c98cbd0332133c7308bbb1e322d840bf869b1afa3a6c6824f07941634145218f069e3b3c745d14b8d970a27fc76e88c9171228e419689c5137e3aec5c68b929e2f092c0ed8e849dfb2ba47868df517862e2451c832d170a27fc0e089331456282c7208bf916c206646be8cbd172617a40d289f91a0a29f45218c70971b31fc5c68b669de33bc45a54edd91923b7278cce5f12323a8c72f4f0d9bea24cc5e18c41170a282c7868f191e1a37d45e18b8513fe21344998b5f1dfa2bf477a89f91dfe390477a8a2b178624cc5c28b5f13fe213457e89f91dfe2fe40cc8cbd0cce0a545c48a39065a070450589c3137e2d846be8f1704022cb44fb8b071d623c4c1918b929d632f0c5c48a39065a2e144ff8933142227ac7898bff17253bf6786897f131a37d44e189bf1dfa0a543338eb11e2a39044dd8b171e1632c41008b2d13ee27b43ae8d890016302c6ad8d83194d3ac66fa8667052a24fc5e189331776133c0cc8cbd12fe2e2451c832d170a2d7c4ff89c3137e2c9c63f8a07152e12ec5f78b931aae2c1c34c8a8b070626c46738c6f1c76390278cce2f16c23c647848e411d862df278ccbc31266282c7178b611776133c0cc8cbd170a27fc5c48a39065a31045af8981052a2df448d8f1912362f0c4998a0b1c5e2d8459e8b8513fe21346208b5f1d56222471d8eb11e2a3b1c6cd8bd31af229ac5398a31146e2d9278cce4113763c645748cc5154a2c1c4a68b030da20f8c6c48bc707fe32c423a8b931e260fbc4fc4cc594162cf47178bc3170a27fc0e08c4117123aac444897712ea33146bc8b21174631345e98ab11da62d9278cc9bb052a24cc5e18b8516be3c645e18b8912ee25d46618b8b1e353b0e57c8bc3170a27fc426893316be245c7618d9913f2033c1258b029e3b285c6424a378d7626e43608c37146e288278dca0b1c5e2f0c5c289ff020e3104755888917e639c42c082a715e22d945e98a791b2d3c665528b07129a2c0c1f186d1190a285c6c44f1792fe32445278a9715262e4c68282491e0d306e49f8bc3170a27fc384891b0ea22a146db84790cde1bdc1948ce718353c565e18b8513fe21344998b5f124a3b0c1f789f89e272a1c49f83831d2716c46734f11964e31fc50381b916de2f9a77ec9a3182e37d43338f0d052a2f0c4998b8513fe21345af8a0b16c235f477e8d051d6226344bf8a2b1346270c4df8f1116f626e4749819917f23c2c58b8ab1040232c46268b2d001627dc6058d5b0eba360c6534f1197862e144ff810707b639fa77ecbc3127e25fc6fa8b8513fe1c2449989a3138626fc54982950cce2c9c6dd8c9104fe22742e6820113f22cb434c8b07136216c45418a211746339c360817f16f6394404184789df727c46424f0f854e26ba763ce3b1cf931be58b8c7e9d2726345058b0d16c22e4446e88db12fe37d45e18b8914720cb45c289ff038224cc65e8c271d263004637897f085602944d74c6f95d20c8c6374e9397862e144ff8107134616045bd8a79122a36540a58e9303693bbe54b80bb164d3be634d82a718013c366fa8eab11123c3477c8eef17862e144ff884d12662d7c7638ef51d623902763cbc31dde) (q (ReplayFast.packedGroup 6 0x26642fe8f1f12e624947348a0b16c2379c6be8e2f1d46232476e8dcd18a6334457481a512b23412668c295133227144e189bf16ce2ffc3a58ba907c6355c5968cd09b3b1c244268f1f12e6249449f8e6914fe15b41968b6d1d56282c6fb8dfb16c23c8c73e8d991b3603046bc8a590e922cf44648ce09e47062c36f8ee69dc718ec5258d1299cb379c75f4e6391b23afa662c9c1137e3312624c8e11d7d2d467558889171e398446c8b5091fb282c6be8e2f19763c62629c9c716ee314a5cac43b03161b7c5ca4e699e3e25cc7348af911fa24cc2788925127e3c7c4738ed7131a396c65f8a0b161a268c6248e5f12fe39346f18e6319ca2d841468b911ae23b8c23c8ae907b62dec4dc85811e4523f67348f1f12e6268c47e897f126636745708e751e3e25cc73488fd124a24cc6ce8e5b197e2ec449f8af9131a282c5868afd13ca05fc4f5843b1bc6398c6728bf716c2381453b8b9113be1cec5db8751187939d64598e751e5a3b6477f8a73054e15945bd89b9135d27ae4268d9b1b32297453b80cf19ce37c26cecaf9131a3c7c5058b0d1b3a396c65f8bb1124a24fc57c899315fa0a5433389eb087633945fb828d1ae21d4423c4d9d91662e1476c89ff16c221346ce8b9093d7249449f8af91e3e21343848d9b1b32030452e8a7712de37c45fb8b0319ce27ac1c18dcd1e1f0c8c5ff4eff970a27fc5af89f9109a3bfa47ecf1f12e639a4492893f15f2239c76b8e5b197e397c462813711fa10ec4ff8b85126622cc5d88afd17ee3c3c53b85f31a763caa734c9331e3e239c76b898d12e6396c65f8a0b161a268c5d8893f124a39a4577867709e2312472f8e4d0876378c7318b61172233941468ee31ae239dc23c8af10ea20f6c5fb8b7b157626e46e84e699e3e25cc49f8e5b197e2ec44c98a0b1cd2287439f817f1122381c5528a931d8a22cc73a8a3f17092a967968aa51d8a10ec6f18e63140e2a5c5b08bef1b9a35f457f8d051516062c68a8a7507fa3caa50ec925127e396c65f8bb1131a282c5868a1d1e3e282c794884d131a3c7c5058b0d1cca22cc5c28ed916be2d8471d8d9d17213ca65528f28943b10ec4ff8de31cc62e145b088b31afa2e4450e89ff170a22cc14a86670876260c492893f13263c7c4e189bf15263aec6d28b2717ee355c0d28a7701922cb46e68d9b1c0a0e0c57f4a1d9a0a29d479580fd051a1aa47928d711ace11e43a88a1d17ed39a678f8973124a24fc4738ed7131a29fc72d8cbf14162c3472f88c51e1e17f42cc85f310d2378c7318d3b16c22e4446e8f251cfa366c6e38a59185937463608e79880a3b32672cf1f1cb632fc6f1898d14162c347318b61172239f44f24e4d89e219dc492893f1cb632fc5d88f1f109a1f843848d9b1b32030452e896f1c9a33945b08c191dcd339649f89250cee21346cd8a5d1c9a13c438480c11b3225bc52c87e114fe282c5868de71722339446e8e7d1cf237440338ce0989313c433b893f131a396c65f8a0b161a231447e8de31cc62d845c88e69189123f64928a7f0bfa21343848c5b1b36366406088bd14b229ac47e896f09ee33846cf8dc30f553cb678f8f2914153cae21d89251b36283c0c58b949e5322cc73a8ed914ea28da552ce5b197e2ec478f89e5052a21344c189251882263478f8eab14162a945b08ed51af2341453a8edf141e062c0648ee71be223844718e9516ca26e41f78f218b023002762c2950cce260c4e189bf1b7636942fb8d571d6732c45968eb29b3b39f44f24e659526260c33382950d362c9a792c18b0dbe2f42787c137118a317a71bc9c1137e1df4662c69b03552796620898d14162c344d18c1716fa3c4676a8b909cef282c6be8d0511ce264c78f8e77018a1fd46e64e35829638d2552ca0b161a35f45c88c071a0928fe566898313263c7c5828b7713fe088c52e8a5b14ee327c4fc8dcd147e2a926f7cb5f057e11fc6f74a1d8cce0a544bf89931e3e282c75d8d0514ea28745528b2718fe373454f8a07149e1de47888c7117de27943a086dd144928765748a1c9d772a4c13f8b269e3f2f0c5c289331e3e3aec74289f915f233144ff87090fc22d7c49f84f11d8628445818751150a385c5a3867112da3182742cb5f0a6a137c7424e5d8a6a397275dccc509e233147638eba9e3f33142788f1f18822df44998bc3170a3c7c71b89f91e1e268c7928199099e2eec60b4e379c6e39944dd8f0f1e3e310455a8c4d0b9a2c645be8cc517862e144ff8b8914720cb450589a31afa38bc4168edd1d3634146218b93197a06642678bbb182d399678f8c4116fa3c3c78f8cc512662f0c5c28b5f13fe282c4d18e2f182e39047328d9c9e1f3c3c6208f1f16f93c3e71b8f1f1d7626ec4c68cc517862e144ff87e1171228e4196893316be282c58689a31afa2e447878e371e3e3aec4dd8cc517862e144ff87e1171228e4196893316be2ed47908ec49e1f27e44868ec51e1e06642678bbb182d3aee4d18ebb1c82305a71bcf1f17862e144ff85fd188238dc5be8ea3941635f47178cbb1d4538de78f8c4116fa26345e18b8513fe17f45058b0d1afa2e4465d8e5f124e39b275dc93f178624cc6628b8516be24344ff8709109a249475d8d9b018229744b78e369e4f2e3c72f4f2597862e1449989ff198a3b0c5838cbd171228e41968a0b1afa38bc7338edd1486) (ReplayFast.packedGroup 6 0x39b478f8e811cbe231472d8cbf17623c6478f8e811dc6397a78ccdfb1e3231045be4e6d887627fc6f18ea5170a2d846fd8b911326249c49f8e6d0b3217cc0268d431a7e359c03a8f0708f22bc43a883db17ee2dec55a89b71e1a3c7c57484a918c60fb46e64f0d9cba3134786893f1306264c5778e691e3e135c3ca8f0b181e281c54b8db11b9a2bfc1f682ff1e293c3678684ac9e0f11047834f1595162d22783c2ff17a139b64938e6c981f2d846be8e691416268c6dd85cd189a2e8c5588d05181e3b4c5bd4e198ada0cb470c4ee3918a17f478f89e51232317a78ccf1f1d02397c7558a0b1bf62d8475285fd1e322b9c7124db3888234ee19480c09893264c6244c199e3e306469d8999131a2d4409b8e5e9a773c7c7408e5f026e306251ac9c1139e26fc4e68b8b1aba12b45f982791941306660c8e5b197e2ec47348a351a76306251ac9ff170a22cc51a8e4d86aa10a45ee4b1b95e23b3260ccf1f1d02397c60c8b1b1e3e3a0472f8e5b197e2ec47348a0b161a268c726843b1d4a2d846fd8b9111ce3bd44c186671b6617cc493893f1a7e11e43be875107b62fdc5bd83ef136e31ba58dc8b3118a2e144ff85fd124e317a60ccf1f183226644c68b511cbe04dc60c8af91cb632fc5d88b1b13fe2e1451a88b2949723647604a359e3e26644c68b511cbe282c7528b611c5e230c6be843b138a26fc51a8869009a292c7718d671b9a3c1c5b380d9163217dc63f8c870f2a0f8c78a8bdc946b26347528b61134623f460b4f0795d217a40d28f0717ed2c6e60c8d3b9e3e26644c68b511cbe23142fe8d3b19ca2c6c62f4d3b931a17f44d18b6111fa305a58dcc4112322df275ac8e31d81398e3ac81b498333c7c7408e5f026e3c7c7408e5f14162c3460c8f1f15f2396c65f8bb11cd2282c58689a316b6270c4df8e4d0876378c7528b611bf62e444c989830cce36cc5bb85f3184e34e465e8199099e1df47318e67136226dc34c8b7b040218c46228bc719222d2c54f8a071b0a2e0c3d489f6983322cc5c28ed913fe2d842fe8b91124e39b2775cab11dd5399e333898311ce2be473489c3137e3c2c637820107de1a645fb89dd0b622bfa726c5fd1e3e3a0472f8927118a317a6d9c8e71e3e3a0472f8ed516c236cc731cf1f13c93a067558cbb1d023b5a786cb8b00153c3e7878b9294af296452b8ce09e333aac4698f0d1e313a764ff8e9d160d292e78f8aeb08ea344c5258dcc98a7271c4e48cb09cd324cc7348f1f12e6396c65f8a0b13462ec46298e6318a639a478f8973141621343f089250cee13c46cd8e4d14b6399c7178b6118323b02731c43b1bc63a947358b611c5e37ec41689991cc62b8460b88c916c235f472d8cbf17623c7c50589c5137e245c751828d07fa35246b78d1314c6293c5258a43195237346828aff140a1dac75a8b1b1919398e4168e5b197e2ec47528b611afa39ac6f1843b1346398c4cc882d11923c7c50589c5137e0ff469d8d491a2615145318a4f1496290c6308c631b9a3414576826315d228941508ca9146a2bfc29c8a0516323232731cc171d47232448b8d9b1b32297452d80cf1872336c5e88ca9928a33ba703c8c518bd38164708ec098a7396c65f8bb11cd23c7c4b98a0b1382270c6298ae11c0a27fc7528b8516c222cc6be8e2f1bf632ec4cc873f026e381c72f880f01d632b409a8621163e2ca47528b611afa32ec09b8e5f172a24fc464843b15c2282c4e189bf02fe26045968ca915fe0a9c70a8d051e56290c69d8cdc9c0b381478f8c53026e1cfc4b98925127e21345708e5b197e2ec47518b611db222cc73188d91e46366c6cc8e15019e3b9a731cb61109a39a478f8eab1112282c4e089c3167a2e3c72f8e631332381c620880f01d632b409a8b1f1d8223844718981194e32a44dc82a712b13a8e78f8c530e7e25cc49285fd15c239a45058d7d1c5e37ec751899919ca381c4078ecb1dba3c7c4cc8dcd020e282c4e089c301d60c8c6568bff03de2bac5cb8e9b1d6a3412765c8b3170a3b2c5af4e059c0a31045be495997a63a545b24e639cd23c7c4b9856d065a2db47558df71af23c8c73e4e059cd23c7c4d18dfb19ca305a629ce5b197e2ec47348f1f12e6282c4d18c531e3e3814731895919ca31045be49599cd237ec6208b7c9cc7381460b89a298a73a945b08e2f182e232472d8cbf17622e546f18925127e367462980fd051a0ff46b880c108f20ca45e889370a163452629c8c9172a10ec4928f2b1b32296c0678cdd176e142c4ef8afe9c2b142c4648a5d14b6385466e4d9d972a249453f8d3b1a7e3cac6cc80c114b21d246a04e059cd23c7c4b98a0b1c0a396c65f8bb11b3a266478f8c531cc63c7c72d8cbf176236746298ce5188239a44cc8b510e1221344b98925127e3aac4448a0b12b2397c0528e991e3e26640528ce5073a2eec2678199197a309c5bb8a291882041c49289eb0d8238d45b249eb93d626e45b28a731ce927ae4c08a2100222e5c71b4a299452231c700869b001a27ac6e64e9997a629d476f8d911bb2283c57c818b01922b545188ee71be223844718e9516ca2a644dc8b351d320f8c06a83ef190a312c0dc8af316de0ed45788c089c0b22cc5c28ed916be2d847658e2e93d711d46684e7587b636824accf1f0bfa25cc49288c518bd33964cc8ce498a7396c65f8bb11b3a))) (q (ReplayFast.packedGroup 6 0x2dec5058e8b131a2d847178bcb1afa341452188c9182e246c6f3893f16fe1dec0818d471a261364285817f1b1d306660c898118ca3a2c4cc8e69137626f454c8ab10b0234ac5104d8f987e2f42695c89d02f2315459089dd17ea34025e5cc651d1639a460c89bb139e27345598981054e300451085650ba600440bc8d29172e354c5908bcb182632842758bfd180939b66af8dd5920a3752632c405183134e63608be49c27250c7094e8b9e3e3a2c69c8dfb16c23b6463284f11165319672d8cbf176234e46fd8b611d4a041c6208e8b15c239a460c89bb1d56282c6328e831cda3c7c745873f1c3239a460c89bb0b0234ac0058c0b1bb934ae60c8981183239a44dd8e8b15c23c7c39f8e19139e2ac42c08c4d17ea288460085d301a22c8c6958d8f184139b65b2892107b62dfa632c2a70d3626046004d399d1613c460c897f1d162b8473489bb1cb632fc5d88f1f14162c344e189bf1a72310460c897f1d162b8473489bb1e3e3aac505810718ca2d8476c8ed5189222cc6bc8ef51cce341475f8e6d0016302c510858116ca3a544f24e6d98823c7c73689e498cb30647458ae114162c346be8b9118ca34144d788fd001526be78f8ed5038230644bf8e69137626f44d189af15d23b4c5bd8a99156216046268bf5144227dc4f38c54935f39a460c89bb1e3e3b5446e88db12fe268c4d7858116f63a544f24d39887627fc7528b8516c222cc6be8b911dea399c682873f1a723864626800b178e199c6ab83ff1d653afe4c988e31d7d31964bf8e6913762a4c55982a71cce288477a8e5d113a05e46dd8b211aca3192733c9bb17460a9c5974e8b9cd230644dd8e5b197e2ec478f8a0b161a268c745843b1bc63a945b08d7d1bf62e444bf8e671dde101460c4eef9dde341449f8d3d001617346058b19144216045bd892114563b4c1b78d451a7e3c1c03a8c7318c625b47704a2b95d228ac51a4d3f86de1ee47838d3f018134f660c8e691376396c65f8bb11e3e34f45fb806913ca25fc73489bb137a268c73f8b7b15322ac42c08bf51c0e288273fc0831da639fc6b784fa9ddf2bbc60c897f1cd226ec5498ab3054e26bc5108565113a05e46dd8b211aca2e8c632cbf513d23192515c99315d203145154d3d9cd22ad472e8c4c98df30344b38b4698b3203462c4e679832396c65f8bb11d163a945b08dfb12fe239c4c98a0b161a2e446be89ff170a10ec73489bb1e3e268c4598ef51cce0a5460c4e679cce39a45c288b31dea30644bf89bb15262e8c2e686671b75399e6828d39189a002c6058a210b022dec3338e6718de2ba41f783231da62fdc6e687b9010634f451d4efb946a3bec5f34d399cd23bd44c98f1f13462ac455a8b7b17ee24840418b7f1a721ee47698ae904923bba745cf1f1cb632fc5d88e8b148215b41968b6d1bee37ec5b08ee718822df2773c93f0e12246c6d98ee70ac22a247074a419cd230644dd8e5b197e2ec478f8eab14162c344bf8c4113ca290477b800b1816355c5108b5113ee257478c8ed5189235e45c8893f12362a041538c18950334142c08b6512063a5445f88e311762a047734f199dee002c60c897f148239a44dd8c0b14422e2c78f89e5020e07045058b0d13462d846be8b910b022dec78c8e711a092a065408ce09e330a9c60c4ef794823c7c4f28c411d161c240838e69183226ec72d8cbf1762282c5868ef71daa2e4449f891b1cda36cc57c8e5d08f21d4449b8eb11be13bde7348c19137625fc77b8f1f13ca282c58689a316c235f45c88d0511b6237478c8e9516f53c664bf8e69137626f454c8ab10b022fd45108e0793ee277462a4a41880a30625a8c9c3137e0d2c4ee86989def39a45d18e69138626fc5498ab317ea27dc4f389e91dee1a62745c709020e39a460c89bb1cb632fc5d88f1f12ee25d47458dfb18822d8476c88b316fa0a5449f8e651cda17345e383ff18a633e2736c91b16c239a46268a6715622aa45188b650f860f6c6124a639242020c6cb4a6f8b022f2a732c91b15f216341aa842908f21d447434e8b98323c7c7458b611db222cc7348ef51d563c7c76a8d7912fe239c0e089bb1416270c4df82950cce39946378f0b162e32c46828ae904020ef459689f713da27c46c485cd112a36ec6a78c23153e293c54d8acb18e22b4e5698a6f14613a2e4738f1f14162c346be8b911d163b546138cbd0332133c4f28a63001617346058c1912fe39a44dd8a0b11fa34145498dbb09ae0a9c5104a63983225fc4738e691376298c38481071cd230644dd89a316b62d447364a63970a22cc14a8ef50cce36246268b1713da298a47ecc0b1e3e3b5460c897f020e39a44dd89a3080a28842c088fd16f5298e5508bef13ed23f649083db16fd39c67698e7f15d22bc47384b5195f239744fc893f12361d4423c4e6d989a2ac45548b7b188a2d2a777ceef1b9928ae5158dcc98333c7c7408c191cda1ec472f4e8199763b5c7408d7d11b23b045b04e6d9e3e39b44cc898d16a2397c60c8e5b197e2ec450589a3118a23f42fe85990be621a46f18ea51a7e2d84717882d1a26298c60b8919127e3c1c6d98a4091fb3c7c73688fd19ca26644c68c4116fa3c7c5a88e5f1232381a47ece6d131a268c5b088fd182d290668a8bd099bf290466f4e6d9e3e3a0472f8c191cb632fc5d88e6914162c344d189c1137e) (q (ReplayFast.packedGroup 6 0x33625f0ca1719612fc64db8bf099b333646694bf195662fc442a8ba70d9a2f826ffca6b1bfd382e1c18e0a9def38445c94c55957e277462a4c1389d6304a520c5b318e93c1e4c089bd18aa328a793cf27184e32f45848b4314123c1c70e4cdf92863382695c9171a55304e4dd8aa9182628826c8c91514e61cec6c84eed92323bb466f8a129c0f2d2c5ad4ea7927e246c7534e7f867632b2588ce1d1411304e5888c129b532a644dc8da89a2338745044dad8ac232a2602c93f09e203026f4cab1153226ec6f48c0516561e546d68cc699bf29244648cdf18be21a468886711a25337e52488c902fe224466f4dcf956e2a645a78b69154e35fc64086bd1b9d3b8634d8c7c922303f41468dc71221256648c80d312b13c1e5d78e089a7f2ebc7044d4599f636b64828dac99b317f44648cd90dee317a515ca93137634f45598bf49a7b260c00585cd181636ec777c4d71441375677a884d160638ec57d4da993062af41a58da91baa3692573c3b315cd3ace4dc8ab117e9279e335860b1c4923f653688fc9da70ebc66148fd8f8630924d7c1d1047e284a74ac66b0c16345a5f5cc4117d5308605f80631c4937666bc87f9167931c663887eb195537fe1848dff1bb132264c58c889d772c845fa4df9952637e46d34f278ada0cb45b68e8b16ee266c4ce8a091c3a3c9c5b984ce9c3b38744588b409d1737845b08bbb16e6133a793cb0d1e4e23644698bbb16ee2d844cc8b90978324546cb4f279e4e2ddc46f8bbb1c932d846f24f2793262d8c7174b179cc639144cb8995162d398e4c8898f162f38745044e2793ba331a6f2cde516193bb648c88c11dd93b3e5588ece9deb27fc5c24c49922a29e47194ecf9d9e37a24d9cd811d9f09e446848b5880a2ac42c08c0493cb260c54b87f51b7523364c0829514413aae0058c129daf2bfc00f8bf69b7f10145104da993060d2c4ee89b51b51295652a8dbe95df260c333877d15dd38265868e091af52fc642a8de898cb04f45db4d2b94d63762643cc8504fa321a701cd7b142937fe2f08d929c3b38745a04c319c3a30c259fcb3f1bfd37b66f6888911be23647014e5b9e3e396c65f8d2b159a31945b0893317623a942fe8bf11326239c4c18ed71a5631945b0893317862eec2678199197a2e2451c832d170a396c65f8bb11d4a17f45668f1f1d5623345b08bc31e3e1c9447980bf1c8227946fa48cd9af232ec72f879309aa23146fa8e411e12199c4f288cd124e04dc62b88bd116a1df40da8f0513663b3a76bced71db23afc6248e5f0f26135446288b312e6199c77a893f124e04dc62b8e27162e3c2c100877d1e0a32c45a8832313ee37343ae89b31cc638625f8cf1f1d56282c5f88f1f1d56222446984771e4d2fc66bc8cbb167a2c9e2988e5e93cb2d844998b851e12199c5dd84cf033232f45c48a39065a396c65f8bb11d4a0704566877d1e0a2ba419183ef172627e45238a7d192d34ae78f8eab14162c346958e811cbe23144f28d2b1d02397c4628f1f1d56282c5868b271a563a0472f88c51cb632fc5f88e811cbe3c7c1d9897311a6282c4e189bf1daa260c3338ef516c235f46828ab3152639246dd82010b9a31344d8877d0d312fc66fd8b6112662ec47528927026e17f45a24b279af22e44682893f026e2bf459e8c41069e25cc34d877d15662d8472d8cbf12662ec475287090bfa249c62b8b2717e22f0457c83550b1a11e43a88e8697831a6c5598b611cb632fc4998bb11d4a1c2408389c1137e31340058b8b17e612b442a8af116ca0ed46d1836b16f927964f288c51e3e19ac4598b8513fe17f44938137168927966bc8b911a0a2d8476c88b3056a10743058973167a264c4c18a93188224fc4938e27133e36ec3fa8dcd118a3c7c15a8b6118923afc72d8cbf12662ec475285fd13ca2fec0da8e11801a3842713c92718822d8472d8cbf12662ec475285fd164e315a4cfc5cd0bba2acc5b08e5b197e24cc5d88ea50e122e8c57c847915e20f6c5b2885517c92c9e5b08e5b197e24cc5d88ea50e12041c4db8b7d16ca0f6c6d1836b07692bf63338983152636943be869b15de2bf451a4d2b9e3e282c5868c411a562c9c69588c517862e144ff85fd171228e4196893318823c7c7558a0b161a25dc4ba893f026e267c6958bc3026e249c4628b8513fe17f45a2499f9af22e446828b611776133c0cc8cbd133e2f0c4998b611776133c0cc8cbd124e2e2451c832d170a27fc2fe8c4116be270c4df89830cce2a4c6dd8c910b9a0a141008e2715f238ec7208ba318ae26c434c8bc116f9389e5e18b8513fe1c244e089bf08f22bc43be869b0959267e59e899f11aa235c47683d316fa3c0c5fd89f9036a310c7138cd2964f37d43358b911d8e2df2577caef0d362a4c5934d2b98823aac4448e5f1976341c6be8d2b178624cc72f8cbb1afa2d845dd84cf033232f475588891af2234c5c7898315262e2451c832d170a27fc57786671b4e32445d482011d162e4c3be8b51160e3c4c4fc8f171d7534ae6fa8ec716f939a662b86911c31319678f8a0b161a35f45c88cbb08ee397a4acc69118ad363e53d89f8983321547664bcb928636da745c9c5137e02ec0d28b669e3f24cc78f8eab1112396c65f8a0b17623a2c4c68c41179630646c78ea519ca381475a8a4b12b22df26c7cc1913462dec1ed89a31832) (ReplayFast.packedGroup 6 0x38da5bfce8312422dfa709c89b1c25285e65f8c41185239dc4e78b89142e28cc4cc89931bf638945b28b6112662ec45e18a290e1223ac490893f07b625c423c4a17997e31044cc89931cee37ec7128b65171224cc5d88bc31cb628a438489e313c227244e38a17197e31044cc89931cee37ec7128b65123a24cc5d88a290e1224fc1ed8eb908f1285e4b989bb124224fc1ed829508f22be44e98cb1142e3a1a712cb891cee266472d8e25197e31045c48e77126626644c98dfb16c22ec45e18a2911d63b9c5be4e2591660a5465f8c41127e266473b8e5b13722e244998bb1132637ec5e18a290e1227244e38b7d1c4a25cc7328eeb1961389665f8c4117d639dc5c48a0b1e3e264c4cc8e2511662b5c72d89b912662ec46fd8a2913c627844e489c716fa260420289b51d062adc3608a21002205e46058b2b1aca12ec69c8f2d196215dc5cf4e779cee3a6459f4ba9974e2ea2633c08b18cd3a6674c89eb17123c9c26e8d7317d628a446285a70bfa26744cd89991326317c4f388b1168228224f5cc4113d624645be4e99924e26744cd8d55197e06e44998e991762278c4f089c9138e04dc3be8cb307de3a1c3a88cbf12662ec44f189e11392271c6e889d31d0e0fbc60f8cb293a7278c4f089d29d3331044f58b7d197e24cc4938af91d3227ac5b08bb114521c2442689e313c238a43a88e870b1a390475b8d99019e2c0c57f893d118a04dc52b8749018138a64938af9026e374274ccbeb197e27ac5b08e9912662ec44f189e1133a266c4cc8993141233dc70e85cd1c5239044db8edd1de63a1c57c89270ea204dc6e8ca290e1224fc23c4eeb9dd60ffa4f5c99d13d622c44cd8b411411285e50b8edc9d33310474c8b65133a27ac458899b16822822749c93d1d253a6665f8e7712662ec44f189e11d322fac6e88e771452041c4ce899b1332264c5048b3f1c3a247c5208c41133626745048e1d13d62d8455d8f271cee2cfc73989d1146228a40838c4516f929067418a7907b6365a74cce87167e247c74c4e35950a09ac1798db691fb245447e4c1f997e2e247938933176228a438484dd13c62784570893b08f2307c3be8d729ce732fc5f58af913d62d8448f8b8912662ec426e899913260f6c7398d730b1a39047148e349ce728a438485a71ce527464ce899b19ee117c6608a8d13a22b0c5204a8d8d0a13fc6044dd1997e24cc5d889e313c237447438a8d154a2fac4cc899314f231c42b28e8298e326744cd88b116822822552cc4116ca26744f588b113362d045044a8d997e278c4f08b891e4e24cc5d88dd11d0e137454683ef1ae52a3673b8b3f151a32fc4f189e112662ec46e88e87133a266c5b08bbb099e2dcc5b684a90aca16445118b75154a2fac51481c11332264c4f38e83148e31c2552c8b11682282259fcb3f133a266c4fa8a089ba3310473b8b3f133a266c5048e1d13ea27ac5b2891f1d3329ec514810704d6365a546c99d13d622c44cd8b41141129165228cd29cef267473b8b6113d622c44cd8b41141139de65f8b891776133c5b98e7714463c9c4998bb1179e28a44f189e112762a346ba889b1c2e36dc74c8e8707b631044ce899b19ee28242ee8e1d1ba227aa73bcb891e4e39dc26e8aa5197e24cc73b8ae9176228a4173870913c6278460f8c6f095239da637ce8709e23b0c57f875118de2c0a552c3231ae5274e2d889d2949b0bcc52683ed151a2f2250ec011165634e24e5cab717c939de6208b891e4e2f3c6ba893b1cee272c514899d133613fc67b8a090bba38744f58b611776133c5b98a23151a226c6db83db1ba32d944dc8ab90b022f9275cc9e313c23ae273bccbf13c627844998bb11d0e272c514899d1336282470e89eb16c22eec2678b731446226c70b4eff89f20ca433749d395fe13e45814be797ce274c63a4f2d9392271c14a8c7c989724841ed8d969ceb24846cb4e35945221344f189e114e63ada4e5c9cb138e26744cd8a8f0e9608b45b349eb961a26644c98e88945332fc4f189e117ba24cc5d84e1792762a1470b4e9993c6278457884ff1d0e2a1449d8db69d4f1cfc7534e9b922a09ac47e4edd956a16346264ba98bb631d26a8cd511752262c5b34c3197b630c2765cb0d1dc62d6c6bd4e619cc2397a791cb0b170a137278acdf511663b645b08e8115c237f46fd8ae1116a04dc72f48b5939e26dc2c08981116a304e5108c130ba634a45fe4dfd936e2ac454c898d1cb616044bf8a2102f22c845fa8c5513ed2e1e4db8ab11b7617345fa4cbf985232fc7938b87179d2cfe4cc8beb1326387a5b8cbeb111130a66148c27197a2dc46fe8b3e916322bc45588b11971303e5848b43162138e64998e389e1b235c46e8deb9bd63792771cb3b16e62fe2738c3270f1201124d2c9a5186d2a061f18c869dc327244e38ee09c4b08fc0e88e249d3f251474f4f1984fe31fa632c94512be371276bc43b1dae2fdc4ef8c64945b2c3c4684d3793020a5465348b5930222d275bc925141e3adc6cd49b594ea213448b8c071af22cf43fc8ea1141e39ea6ecc7251bb129ae4c089bb137a26645358d5f136a34dc0058179194e26a451683550852333a535c9dd007e2f74368835507c62f845164e4394d6390a4a3c85919f5327e4a38c9e99b329dc5078d9b003e2f4262cc52b18b129260cf898a9247248c4638a49069e))))) (q (q (q (ReplayFast.packedGroup 6 0x6642678bba9823354c4cc8ce515ae30445b04bf39af22cf24ccca0b1aa627845b28f111afa341456b89991bea285c4e089bf13022fcc57885eb15fa1a6c6004bf39346354c4f08b7b1776133c0cc8a0b16ca3c446be8d0515ae26646fa8a17197a2f0c77a8a39065a25dc4ba8e130d362e4c5f98afd08ea334469686a093c32f0c4998b8516be38ec4928ef50e1229cc1ed89e1142224f423c817f1512339a4f0c9251dea213471d8d930e122c0c4b789e0917f22fc45d8ce09c6b250c71a4d539346354c5bd8e41137633945e18b85134624cc50b8b7913023c0c7638a2113f237d40bc8b211db930061c589fd1bf626965b489a49aa728e41968a0b1aa63bd45c28e09180226ec71e897313c639045fc89331bea2d840cc8d8f1e2e310465e8b9307b6384a6a9cbc312e626ec600ca171382273c4df89cd130236fc6008011172e354c2f583f51941278e4d18973178a2eec7638c169333268c5bd8b651a0e390250bc2a7142d341e78f8b891415310613f8abb152a310c1e98b1916d217dc6418c8518fe269c05d8dfa9db72aec76d8c4298532484278893f121a11e2746ca291cba06d2791cacf1b4539de73b89331d1a3c8a610ce771e452fae5f58c209c3f2fac70f4a33946630a24cfcc41133d27ee73b88df047e27ea6e6ce771b993a0e5f58e82997f39dc2b689fb1ca635ca6f1cde3197d2dc65b88d069a5b39dc6964d7997d635e25b2cc4116c9333673b8ccc999f39dc6674d319cee34c2680ce771a012e3e5b88b8e99f339dc67c4b0b9cee2c2a5e9cb7117a52de66208b7896fb31045be4bb1976232fa5bbce7716ed28e673b8a389cbb282c46a88db1bc928a650588d711ba3792512ca73123a365a5c4c1d1047e3792531ca7b14c5285e65f8beb16e2282c71e89bb142e2e246728a2516c224cc5d88ed91d4a041c5148e751cba29e44cc4a25997e2e246728e3d141635f46828a79132628944f189331d0928965c289331cea22cc5d881071c99285e65f8e771416285c6268a251266041c59087790016302c51a8d4f12422cb473b8a0b14f237b451b8a791df60fbc6428c7f13e226ac69b49f197d6282c3338e829df737d46208a0b1a0a35f47638b7c946f2ddc6138cbd0332133c51b4b2d87b6365a6a7cc4103822c843bc889516de353c611800b1346282c5bd8b6519ca35f46828bbb1326133c6fa819907de32f46428b2d1df60f8c4f989f1033e23cc54e8acb15a523ce73b8c271e3e0fbc6428a39065a282c5868efb07c6067c5628b911aee2e4c47986dd148e325a596ce770016355c2e689c3137e2cb46804a359cee31040838d5714720cb450589a3138626fc51a8a2916f62d946728d7d178634145c28bbb132627e42678df503320c8c65e8b93165a3c4c5834a2588763bd46f1893317862ec46728ea507b62d846be8d0514f2264c73a88b30ef635bc3bf8a2507de0c8c5fb8dcd147613e47474a25997e3bd44998bb11d4a2d844c988b3189a2c843bc800b1816321463f8a25197e3bd44998bb11d4a2d844c988b3135634da512c6671bf52e266208e3d141624cc5e18ef5170a041c7848e851bea28a45b28ee49c7b31044d18a0b1c7a32fc5058921171234146be8b6112662ec475281071c8229cc1ed8d969c7b2dec5b28d7d1a0a3c447204c11997e24cc5d88ea5020e25cc76c8a731ce92e264908a791712041c1ed8d96971332fc77a893317862ec44b98ea516c23c42747c5b117a13b964c98ee4946f282c5c08d04945332fc5d88a0b1b1e2e1473a8a2914f228da6c7cd8f13c528a673b8bc31cea29ec6f98b77184e32f40cc84cf1775285e6208cbf1416299c55a8a17197e39dc55a8a671542268c5148cbf18822aa455a8a6715423c7c505893317623a940838e75170a2eec4fc84cf033232f44c08a6316ca28c46be8e8f142216c449e8a83171239dc49e85b11506339c5758aa1153e28e419689c5137e3c2c1e98c931e262e4a747ce77197e24cc5d88ea505ce28e41968f1f160a3a3c5af89f917762c0c27c84cf129a20a40cc8b07197a26045f789dd1bea30440408e3d172528a65b08b7b1bce264c49089e3170a24cc5e18e7507b622cc5d88b77020e040c6158d6f087601943bf8bf7145216c449e8a831476325423c866f1a2a373457481890dde2bac5ff8a25063228f2514ccbf17622fbc57f4a179a0a35f45b08b651266278c5d88b851d4a041c73a49e1927e19ba4f1c5c313fe041c53189f9129e254c6f84b8999ce23c459e4e75978633941ed8e7493273c7c5058063017e3792788cf1f14161fe43928de49c93282c78f811d00c602fc7208e4899cb31045058b0d13462dec5b28ce51e2237ea4ccce8314962f4a73bcc411cee26644c98dfb1712396c4e089bf13c6278450b8ae114522bc427883db11662d942c085eb13723b3404c8b8b15722ac46b284bb173e314a514cc4117d626644c98e77141628a47418e5b1bf62dfc5b289b9142e2b845c484f11166260477c4a29997e31045f589991cee396c4c98dfb16fe2d944dc8a1715c22e245e1856d065a24cc5d88f1f141628a41738b5d197a278c4f089c9138e30844598dd912e62ac42c08ecd0e6e3a1c4e98a3b1e1d37665f58e771e3e282c4cc89931bb12dfe5f58e77141628a4083899913262dfc50b8ae1171239dc4cc8e5b09e222cc1538ee11766) (q (ReplayFast.packedGroup 6 0x37d470c4a6188f21ca40bf8ce714ba29846c9874919c137560608c050cde2b840bf889115e2375477a884d170a27f451c832d13be284474e8ce714ba29a45418d9313f20c2455c8c0316c23b645dd8a311bea133c06a8f17033231dc65e8d63177e2e4c1f787791d7d37565818dd5129a29745338a5b14ea29dc5838c03193e27e45608b611db22eec6fa84cf1e2e2fbc0cc8e5f197a3bf45b8499996fa305c6838f231e22266457e89b913023be46fa4ebf8eba3962601c9fd1e463c444dc89811a721b046014e3793fa215471b4d5391ae354c4c68b8f1d7e397c09b88d71aa626345c78ebf1cbe28a45b0892712662ec475285fd117a22ec62b4cdf94a6337a75fc40513fa26e45148b611266282c75f8bc3170a2d7c5d88ea511ba160475a89f9194a2c0c5088a831d5a28a45b0893314163afc5e18b8516be32945818a111d6a16c44fc4ead9d5a2ba46a9898d14522d844998a0b1776133c0cc8cbd184e2ec475282e711ae27f451c832d0d360c8c2158bd3172635dc53e8a3b18d22bc43198ecd155628c2756cec31be9329651c832d14522d844998a0b1d7e2f0c5dd84cf033232f46528bbf170a237475a89f913fa160457489b9153225345838ead14522d844998a0b1d7e2f0c5c28b5f17623a94173870913fa2ed47748ecd15e230344b38f129d5b2cd46fa4f138a922d1a774cd53131a282c46b89fd15622adc7248bd2994b28a45b0893314163afc5e18b8511ba28e45dd84cf03323ad44fc89fd0b022ba44dc8d53197a309c5af8bb11d4a0b9c4e089c3137e203c65285d300222c8c5cb8cad0bd603ac411827715e237d45818d77176a3ba246ec9811e4327f44dc8f209aa7396c4fe8a39065a28a45b0893314163afc5e18bbb099e06642c08b851aa627e446b88dd1af22cf44bf89b9197a2ec475284051b7e227459489e516a22e4c7898b06962b2c542f54d539cb63ad64fe8ab91372160439b84051d993afe46e88d71d7e3ad45f94ebd9be62eec5bb8ebc99cb384c6e649fd93fa2f0c6728d531d02397c48f893f026e0f6c75685fd1d1a23bc73a8da318ae29b452b88bd116e00cc6c68d691b693ab674689fd178633941ed8ead1aa63a0472f891f12662ec472d89a316b610ec6f18ea517ee2ddc5b08c27175a3c8c5938cbd116625cc55d8565033216342678e7514da2d2c2758c229d1b354c4fe8bc31d02397c09b893f19ca0f6c48f890312662ec44778e5b131a282c083877b020630ac7528065009a2d841da8a291c5e24a46168c5707a2371a756c9fd1aa624cc5d88ead020e3a945b08e5b131a282c7178929145230ac02681030ef62f0c672826b1d02397c48f890311de250c5428dc505e63a346168dc711222fea756c9fd178633941358a7b1aa63a0472f891f1b2d27f66a98e5b13462d6c5808ef5170a041c4fe8ead1aa6379c6fa8bad13fa24cc5c28b5f18522d92756ce8119ca3ab47608e5f184e2d8448f8cbd1e462c9c0cc8973099e365c53d8a6d169624cc2758ab313f23a142b28c23984622546c24c119cb6263478f897718222cc2614cef50e1230a26f3c93313fa3bd43848b851aa6268c6f38af91e122784730893f1ca22c726f3cb8512662d7c4fe8ef50e12354c72d8a39065a268c6f389fd1dea28e41968a9b1776133c0cc8cbd139a0c8c7098b92939b27346a98f049bcf2dec5b28bbb1afa3c8c59384cf197639040cc8e5f1566379c65e8919127e04dc61f83b516062bcc2f683e317da2efc00588731e392c7609b84789e0b396c3be8f05163a0ebc25d8a81199927364998a9b0d362e145af89fd1dea041c6a98e5b139a1a6c3be8c01178e28947208ab317d92736581894d139a2c1a611caad18452a6e4fe8d531cb626344d18b611536305a4e6c77d1382273c4df89cd13ba0ebc63f84bb0bee2e2c6ae8cc3194212b2600c3ff190a31fc1f183af199d27f64fe8ef511de282c6a98e5b131a3c7c6008cbd0332133c5dd8b611c5e3a34476893919a530065808d53184e2ddc6008f25177627846fa8bad07b62d92600cc011602309c5bb8d5319a22c046138b77126627f45788b851dea28e4196869b07b62d946f38e8d1e0627e476d8ef699a337d45d683db16c930066a98b2707b62d924f0c933170a354c7848bc51e4627845b24f2593460f6c5bd49a59db62e4a608c0630f263042662ce5b131a3c7c4bb8b31083a074460849fd9dea17f44778d5307b62d946be8cbb1cbe04dc5fd8de796f2268a477cd531cb6263478f8977166223144778c11971e27d2593ce5b131a3c7c5058d7d1c5e32ec5938d049e47396c4c68f1f141635f47178cbb069e397a5dec3ff15661df434d8bbd1e452a6e78f8a0b1c5e23b44778bc31dea041c48a8da302963a341798cd29847308c5138a9a975b396c4c68f1f141635f47178cbb17592a6e35d8a9a942f396c4c68f1f14162f4c5b88bad8c16397a791ca81199d2a6e54d8c829cd327044df84ad15c210d47344a9b95363c8c5d64d53880a354a4cccd0715fa0a546fa4f11941635f47888d049aa7354c4cc8a17141626046088d7d1a0e3c446828de71bf627f40838ef5198a22ca4fec99919ca0f6c6a9899919ca24745398d96998b331434d89fd134a0e2a6f3ca0b1bce339448e8a731e3e239c6f288f707b6365c3bd8c2b0d5224cc7928d9295fb379c5bb8c27197a) (ReplayFast.packedGroup 6 0x2df42fe8ef51c0b1b5c56fc0eb15bd3c8621483551c7d3be64c082951df130664fe8ab718313af64cc8ee511660a544c08bc317623a9438483b501820b0c75e83ef1e4129be4fe8af114dd397650588d511b6397459e8d791c0a2d825d6cf1112e53b965d88ee5175a2d84752870913fa26645e18cc512e62ac44db89bd1e3e3a0472f82b5124e304450b893f133e2c6462189fd15322bc442a8ecd1396047c3ca8b2b1a893b9672d899917863b9472d89fd1cf22fac764840511693b965b08dfb1dca341c6f489729e0f09546364de9937a27f43608ab713722a644c08de90f2a3aac7834de9937a27f46f489b9139e304a755ce6d13523aaa73cc9991cf227f43608ab713022ec475282e71372396c5e1897712ea10146df8ecd1e42227439b8ae90ed63aa475e8dcd150e325453b8973116a33e273cc9fd0d822adc4dc8af11cf1310e23c8ea91886339272dc9fd131a396c4dc8b1b133227044e789bf119a28cc2788da915e210142c08b151b7d36a64cc8bc3139e2334519898d1cb62ec44fe8da913322f0c4e788cd1466263472d89fd0e1227141a589a113ee3c2c4fe898d1cb626e47248ab117ea27f44c68e5b1372160469e4f0b9e161b04515893f12e6249433b8478938b0b9c3848999178627146e689cf119a28cc4fe898d1cb626e458d8bb114162f545588b87140e2a4c7728b611daa35e46828d5713ba36c457c84df14763af26abc9f717ea002c6ab8c910f2a37f2648c98d1cb62c6c4e189bf080a1a625eac973124a19dc49f84789b533a945b08ee51a0e2a4c3608973170e0d2c51589f69e1726345058ee51a0a2d8476a8d789b633c2c6d84b8793fa263472d8b1b170e36a44fb49c5939e26644668a3316362f0c5d889c5137e1fd454b8bd5192225cc1e98d070cee2d9c6498b6115d229a45628ea51d7a0b9c53b8c94919b263472d89fd0b0223344c68e5b052a199c4fe89b9163626645e18bb1144222740088179165227946dd8b2b16422d446e68a9f17ca27dc5788bf512e63c445b08e131d49233633389fd131a396c4dc8b1b152636ec360889d11992fae78f8a0b17d63a0a5eacb1b13fa1fd454b8c91170e0f4c5ea89f69dcb3b945054ec994163c7c7248d0517a635f40e88ec89e0729dc6c94ed990aa272a58dc98d12fe396a4cccb8513fa2a644cc8b1b16c22df476c8e411e063b1c4de89b71e123bcc4fc800b0b9a0b6c5908779196227f44cc8b1b16c239044db8b7d1db23b1c5c28f091de62c843bc8f0313f21e5401f83ef18fd32c67368981063a047c72d8cc319620f8c71f4b1b96361df471d4ef5918a256470c4e3b9c762c6c3ca811f15c2266449f8b8516be3bd438489fd1532268c69d8b1b15fa37d42028bac9a77305c7638973137a26dc5588e6d00162fd47798b0315f234ea71dcb1b1afa32ec4bb8b31124e10144fa4b1b9afa32ec4cc8a0b13fa2a644d1897716622c6c4898927123627d460b898115fa39045588e3b1bea264c68286c11442174c0bc8c551d7634c258dc999170a2d7c4fe8a39065a268c58d8c171e2a287478189f91e2e3c64583894d1606269439f8b01177e1cdc59249a5970a2d7c78a89a31636305c50e8f0313f23c5c78c8b07129a2c0c4cc893f1dea1c2451c832d134a2e145af8f1513462c6c60b8a1d1e0627e478b8f19160e253458189991dea28e41968b0117fe2bc43e78aed170a3c5c5af8b251606253458389dd15820ebc5c18bef0ef227bc72d4aed977e258457689c1137e12ec5c583ef09592bb657686671bf60f8c1f78c8695db35f4111865114720cb478f8a0b161a32c463f8aed07c62ba413f85e9172234145c988f5148e30cc3218bde97ff24fc3848a39065a0ed461f85ed1606384c5df8b930eba11d42f48bfe934b3a9c23c8b01177e2bc45924cad8ef200fc6584f1993ba2b041d78b8317de1de478c8b2693df03ac6584b2593fa27044e1875d164a12ec0dc8a0316de28444f783ef18112c966588c870cce0c7413f8dfb164e26e44078ca7164a32b2580ca0b1c1232f40cc8b0117f128464e089c31219287678a8999170a25cc7848b00921b1d7456f4f1593462c6c60b8d7d133224fc5c28b5f1dea1c244fe8a0b1d8e25cc4db8ab11e2a2eb44c9890d09e2260468284790d822bc450e8a209e2b26644d18b1b182e3b1c4b989fd1e2a27f455889b713462c6c60b8d7d127e2e145af8ef50e12282c6fe8dfb167a22d459388551d9a2bc439b8c3f13f22c0c5c68a109d8f3b1c6fa4b1b9afa266449f8b8516be282c77a870913fa2bf472089b7156238ec6fa8bad132624342788d0508f21b0458d4e3b970a3c24580c9fd136e3bcc5e38dfd1bf622d45de8b26933327f44d1899916022e145af8e3b124a24fc77a870914720cb478f8a0b159204dc20e834f09aa396c79180c108f226345b08b7d06522bc45e98ed917763c0c5818df5099e27e450881991e2e09fc74f89a519792c065c28b5f1c76249449f8ef50e12088c5808a39065a3a9c6ea8b8516be38ec4928a7f127e3bd4384884d06522c0c5088a61170a2d7c71d8ef50e123a9c4fe8af11bba2e145af8e3b1dea0ca45818a111d3e1c24753893f14720cb476c8bbb18363b1c26789f91bea24dc0cc8ce7197a2bac5df8b9310e60fbc3ae8bfe9bbb2d846838f231e2226e455b86c11a722cac00888cd1bba))) (q (ReplayFast.packedGroup 6 0x2ec45db8b611afa2f4c0328d4711a61cec73e8b33076635cc4878a3904962dcc267827f12822bc423c86f71b71243e6828e63143124f62858d5092832504618895f1cc6380a4afcbbb16b62dec5a58d3901aa2e9c2ed8c08928328e45dd8b61161a38bc6bd8b5b169603546048e470bb535be5c48917020e24cc6f1877b17a22ec461586a91ade25046a8873b12be2e5449e8cea9283041c4998de30ef62f444a0810712662ec44878b9519dd25060838933176230ac3548d47172a24f44a08f2a9c0f381c6bd4cef98561aa408389331bc61dec5e88b89122e257c6a38ca892bf29744af8d92921f041c49988ed1bc62e243bd8bd114fe167415b83091b922a246a3890f020533665c48917020e24cc6f1877b17a22ec461586a90876351c0818a7f1dae2fdc7218a77150633646e48d9311ee354447688f1121f34644878cee9aa328e408389ff1bc630841968b6d16e6133c5dd8b611ba61dec47188e4972f2e5c6a883d909592e2651c810713fe378c610832d16da2dcc2678bbb17122c3460b8d7a971328e408389ff1bc630841968b6d16e6133c5dd8c171cdd250652e8cee9cdf2c447318e229bd72aec55c8d0316f635ea458ccd7020e30ac3548a7512663cac5d84cd79472041c6e989ff1bc630841968b6d1ade1c943fc8cd71bd622c2471c8db11c5233e0838933176230ac3548a731e56041c4998bb1119e041c4998e6f11e22ec421d8d6f13be2bfc4a08a89172a33aa467cbb7020e24cc539891d176230ac03286a9172a24ec1ed8d9312de19ba737ce6f020e374c4998de3116229cc48e8bb118561aa43bd88e511ee2e546c94e6f94723c9c08389ff1266378c610832d16da2dcc2678bbb16c229cc48e8bd3176239bc51c8b0d020e27fc4998d751bc630841968b6d16e6133c5dd8b611afa29cc48e8bb11ade1dfc61586a90876233c4698b911cae117c5c4895d141e2f743fc8d0517ce3b5c5fb8d93150a09ac4b58c78971328e408389ff161a24cc6f18c21065a2db45b984cf17762d8446788d31722395c2fb8d7d176235bc3bd8bb717a20f8c4a08a89171223c43fc8ceb1a0a2be460e8ed69713041c5398933176230ac3548f2a9cdf35cc5c48e6e97cf076c5608abb04fe2f9a60ec27f190d233e51c810713fe2c346bd8de318420cb45b68c2b0d5235f47178de516e6133c5dd88cf147226444c78c1d1412236c65d87250766377c4538a9312fe199c6d548cf9b22305a6e9ca3913fe378c610832d16da3c345ed4b11932e265458848e39bca22c2705c9df176e2ec24a8c9511d8627fc6104931925624c421049559cee39ee4a889551cf537ce51c898519ed38e6496892b18d9396e72d8e39126627e46f98c209e3708b478d4bf391b2237c5f94c3d95ae30f24a7c94f12a2382a61fc91b187d37fe48b8dfe9a732adc4dc8d38996f2f5c65b4b1791c62c5a4a5c94b1ba536f64828dbc9b93233c6e44a5593122952497c92f12922b8a6bace5b170a35d25e9cb8509b938ae4ee8e2a9b7f26046df4db3923636ca4a2c9bb189938564a28e149d230d3c7484e0f927a383a721c9171c853bce4db8ef29d9f26dc7674ddf9bbe2f4c4584cb997b632e2731cbdb1cc5263665d898d171d3a267448b0c9dcb2c2c26e8b071709309e21d8de317392dde6fd8e0317762dea6fdc8d317762dec5f149a3865a2e4a72dcbcf1e4f28e47934bc3912a2dbc63a499994ee04f457d4bd39a0a235446d8bd3131b26346bc4a39926628e41968b6d13322f0c72d89a31bf637dc5b08b77184e32f40cc84cf1775268e4cc8bc31346246c49f8ee511662ec44fe8a991382174c16d86a11c6e26e44c08295166a29bc69b8a21101e1b0470c873f0bda3af41da8b610e123c445ee8eb312e538de4e086a113323b944598e371d01268e4d18b7d15fa305a740c99917863a0472f813713820b6c49f8ee51166396c5d889fd1e3e282c72e8b2716c22df47528a4b0e122f4c26a89731cca3bca4e0c9991dca22cc72d8bc31d022ec44e089c3164634a472e8dcb0efa2c7c72f8b27124e231409b8b6116fa3a942fe8c5712b22b1c7808e189b97372c4cc8bc31cb634a472e8b231dca22cc7408bb113fa2a644bb8b311c7e34a4591893f13322f0c77288b3176227044e18ac9124e04dc5938b6116fa3a9438483b515e617b470c877d15bd38fe4fa8981052a2cd471f83e314d626645e189c113861cfc70c880f1cfd29ae53587091e4224fc4928f11076a2df44cc8ee511662f0c57985ed14223862790c973137a3c84779800b164232b46af4b1f93323b94459877d13fa2604537858107162c7c6df4a6b852a27f454c8ea514d62d845d64dcb920a372a72ece8113fa3c7c50589b9136e397c4b984d5069e2f4a694cb231a5224fc4cc8ee511662f0c7408bb113fa27044e18e5d122626e44db8e5f12e604dc7918b6116fa3a942fe87091c0a23144fe8ab713323b944598bc315a2273c4df8af10efa1a6c42a8e6917420e2c5fe8b690d762f62702c3b515e617b47028e189cbb2c8c4cc8bc31cb6397477288b31df23bd47408ef91cbe23a46a989fd1e3e1c246b88de319ae0d3c4b98f211de62f1c5de4ef59dea2bc43be8c189deb26645e18e811cbe04dc493893f1dca22cc5d889c113860ed423c8af31dea2be44cc8ee5116627f47798bc717793bd64b98f23172a) (q (ReplayFast.packedGroup 6 0x2ec44c48bf716ae24fc19484f90cde01946b68d6b0ff614cc4b28929118525964b28e1b065a2db45b984cf177624f44998e0b1ba624fc194843b176226245fb84f90cde14cc70d832d16da2dcc2678bbb16c2238c6f188e5101a2d5c61e8d511ace20a45168ab115562d52516c8e913fe2f4c7938e1b065a2db45b984cf105235d46618b5b1dc62d2c72689b7087228b462649299252294c499855f150a371464a8d191136290c64e4b5597f22d526b3c9331c1613e449f866f00ca35b46b58d671ae2303463c8c3b19e22a1c1a388fb11f232ac64e4b57927e27fc4998e0b065210ec5d8898917ee13e433780651ada1fec2998965157e386c1968b6d16e6133c5dd8b611ba6378c5ab84f11266382c21d8bb113122fdc27c893f065219bc0328d6d14a635c412a87fb0a6624a44168969150a34625abc8e311ca20342958b571052157c6e48d75150a371470e8c9515b2226c5748e091bbe24f465e8ab710aa35445a68b9307b2281454a8327154e0e2a4b4cc3b11da25a463049899266382c49f8c3d1c360cb45b6898919e63b8c7658b5b1cdd26264b289331c1624fc61e8961158224cc70589df13122ae46998c751e0e32f470449899c360cb45b68b73099e2eec49e4e039cc6380a50fcdd31bc602fc50f4d739c360cb45b68ab515723b8c50d4a1f80c62392699cab91c360cb45b689ff0bb6001c5d38bc71a66235c50f8b5b1dc626dc7678d8b1b0e10e46ba4a39800e2f1c7794f07927e386c19689ff17a62ba41f784a90b223c9c5c98b4d088213c46d983ed016e35c4783496193fe258261ec0cf18793c3651c8f0c9d9728e47654ee394723b8a69fca391a7d3a2e51c8e8a9caf28e472b4e479472391a6aaca391aa93c9e6b98f2696e728e45b94cc99472332267fca3919fd330651c8cc0951f28e45474cf7947233da5d7ca39175d2a9e54c8aa71312373a4b2c9331c162ec421d896517ee33f40328c2b1b2d33f67938ac113fe24cc7058329127e2f4c1da866f15c213c457c8d73075e33f42fb83ef18fd258e5ad8dc719852596194893f09f219bc0328c2b1b2d33f64ee8dc09c9b24cc7268bb094ab295467e496189fe35d25f4c93317622e5453b87511b262fa43374e079c0e340a68ccd1918f220a46e44b3d9b8e388a70ec0690f6e2a1464a4d6f94f224546cb4cf392662ec429a84df17b9351e4ff87bd1ae937ae4c2898919f9332e5a78cca918724ec542866f18f235b40324d439472335c48b8e1b065a2db45b984cf17762d846a18d4918b639f44618a14998735ec7118b0d1cc5335e51c8e1b065a2db45b984cf17762d841d9834f142934d651c88d71c360cb45b68b73099e2eec5b08c31184e303c4c88d349aa327fc795c1411ae9233e24d8cb69b6b28e470d832d16da2dcc2678bbb16c235f465d8c31184e303c66ec99713ea28226a6c23f1cf9350651c8b09168634fc6884a59927611e246bca39132e265469a4a2597a2289270dc9ff1bc63082588c6d11b1124f65bd8d7b161a24f47318e029bbf35f46828d031bbe2c4470d4a19943234147314d1391aa236c50a4daf9b5e17da52fc933176136be51c8e569ac32be44ef84ff0b6635d44998b5f160611047068a39158227741d78d611b5d38367068f26922328e45b94c279d1230c266dcb59160a2c2a607c995131e2d8e5b18e889c1328e45d78e09181d254e4a9895d17ba2ec24a6cd99147225bc1e2894d14fe336c426828d07fa374c6138d71065a24fc0608b6d02fe1ca45b98911099e297c5dd8d1316c2284a66dc96f078a29fc5078cdb11ae296266dcb7d142524f65bd8dfb1af6265c4ca8b0d1a2128566f28e63142a2e446e3c997132a3442509cde51622398c5094a59927e296c4648a591b8e14cc49e8cda94b3232449f8a5b14b235046a68cdd09b224f60bf80c097a329fc083810318561aa44998bb11ba62f4449e8db5119e24945ca893f1e56366452c83c5185a23246a848cf919e2bc461581071ba624f46da8933176201940818a7f124a2e5449f84790e52335a467c8cf119230ac0838dd3127a36d40818a7f124a24fc66bca531859233e7938a39020e10ec4ff89331762233c6f18c21065a2db45b984cf17762f444ae8bdd127a335c5e98cc31ae637ac5fb8a771dae30ac3548d5111ee24946c94cc3847e07446a84deb9bd62b044ee81db075e330c22f8c7504fe340c60b8d7a927b041c4998bb1172a041c21d893317622f4461586a913322fdc067891700ca2bec6cc8a6714ea24f451c8f27122e2f440678c2b0d52366457d8a7514ce041c4ff8933176225745ee843b13322fdc5608de318420cb45b68b73099e2eec4678bd300ca351c46988e9047e23e41d98d7303b60ca46798af51ade2bc449d866e927b24f45788329127e19ba49eca391e4e041c4ff893317622f444ae8bdd17a635440e88d7303b60d3c5608de318420cb45b68b73099e2eec5b08d7d119e2ea44cb8995127a341470e8a08927b28e44ca899704fe31d454785da9753239c6fd8e891c4230c413f8ba91a7135be5b08d7d18ee176c5d38d6f127a2cf45bb8b899a7230c249eca391c8d35be5b08d7d1a0a398c50c4bd1820e24cc6f1877b17a235bc49e8a391e4e2e2461586a9020e27fc4998de30ef62f446b789611c8625944b188cf116230841968b6d16e6133c5dd8cd9122e) (ReplayFast.packedGroup 6 0x2d347158cf31dc63b2c5ad8e0291d332f46a04d1d961e20b470d832d16da2dcc2678bbb16c235f46a08cbd143210ec4ff893317622c3c2b08aff1236277c6f18d1b1ba6238c4168d170a5613c449f8db31ae20ca44068cf115ea0fb470d832d17262814478896315661dac68e8d6d11d2330c5ad8b6d16e6133c5dd8bf119e62eaa5f8cbf7105229ec6ba8b4b127a10e45f84d1d91e2258c4998e1b065a2db45b984cf17762ec421d8af107b61d4449e8bf719e634cc6474b0f89e2246c49f88e31266374c6f18b0f1a3636cc19485331a3a30e474a89091192345c40688f50b5d3a564718de31ba630e474a84f1127e24cc5878d1b1b6614cc50f843b17622bfc48d88f11c360cb45b68b73099e2eec5b08d251ada29745338dc515b2226c7048ddf12c632f45c98a050ed62a546da8d25127e10ec4998bb1161e2bfc48d8d6d14ba371444d8e1b065a382465e8b9316da23c44b18b73099e2eec5b084f11bc6346c6d9853311c630e450f8ddf1ae20954194880d18c614ac678881317ee33cc5d54db59a2e239c6da89bb054e31ec09682b316322c8464589e9174534964718de31ba630e474a84f1127e24cc5878d1b1b6614cc50f8d7104aa34946908d1d0652342c684891b11e22ec421d83db0ea224e45fb842115ba19946368c6711ce351a633cd17101a319c47c8cf1098e22e456d4c3989e224fc6f18933161e346c6d98d7104aa136421d8bb115fe342c684891b11c6374c630852b0cca345c56e88c9084230e449c8a5b1ad92c3e49f8a891a29351e70d832d16da2dcc2678bbb16c2377c4b1893d1b6a33cc6a38ef3161e34e247cc8f918c2240447f82bc91f323d447b82bc98c7318c47c8c6c972b26ec62648f192662ec46f1891711e22e547358d4d051a35246b8893f09e236cc23c8d1b126e36b26a6c93317622e5473588f111c6374c6f18d4d12ca345a5cac9ff17a63c9c4998bb1172a3672471ce1b065a2db45b984cf17762d8446a88e29a1b34346878bc9087e24bc65a4d9d91e2245c4998e1b065a2db45b984cf17762d845d88dd31bc610ec49f8d9d09b235c46a48ed7122e2f4470d832d16da2dcc2678bbb1a262bbc49e4ed797ee3b5c4cc873b1a362a0c675850b11c6345a689cd9d09b2352449f88f1122e29fc6898a51118e30b456a813719ae36646a14ad59a8232f46a38ad49a27350465e8d47127e23c46898ad49b33124c6cc4d9d927e23c448b89331c360cb45b68b73099e2eec5d8843b1b3a24fc48b89331c360cb45b68b73099e2eec5d8843b1ace254c067832917d219bc0608bf715e20f6c09b8ac11a6a24f26b3c2f311e2378c4998d1b1ace27fc4998bb11bc6346c5db893f1aea24dc68a8aeb070610ec4998bb10ea22fdc2468af111da386c19683ef0efa302422f8d6319ea2c643bc8d4116d629246594d9d9c1232f46898d9d127a354449f88f1122e24cc6f1875114b23bfc68d8a891a2a1bdc6b34d519aa22fdc56acad51a6936765e88aef94e60f6c6d04d139ba624cc70d832d16da2dcc2678bbb16c235f465d8d13196e245c5d888c5026e335c24d8aef127e3672577c5f318b52b5670d832d12662ec421d8a69158a2b045c98aff0706345269acab911da0fbc63a85db000e2e9c69a858113722f9270ace1b065a2db45b984cf177624f26b3c93f11e22a246e248f193fe2f4c4788d6712662ec45ca8e1b065a2db45b984cf17762d8470a83fd1a9a284a6b3cf2711da25841fe89ff12662ec45ca8e15122e2f4c6b388e9180e1cec6a68e7d0766364c7938a731c360cb45b68b73099e2eec5b08ad515de2ddc61389b910aa34e45898dbe95ab386c1968b6d16e6133c5dd8b611afa28626b3ce1b065a2db45b984cf17762d8470a8a1491db24cc5d8824b03b62f72478ce1b065a2db45b984cf17762d8470a83fd122e3b5c39d8a129c0f386c1968b6d16e6133c55d8aaf1c0d3b5e4998bb108762fdc76b8f029c2b24cc5d88b9511ce23543fd83fd122e29fc4ff89331c360cb45b68b73099e2eec5b08bd3176210ec72189651e4e38543fc834f11e223b46b38d9315f62b547058bb715fe388c6b388ed11e2235453f8933176210ec64d8bf7150632a44a58a5314c9388e7118c271c4237ec46a8a831952252c5298a649bf72fdc125827f1bf6386c1968b6d16e6133c5688d4712bd37ee6fd8903151232a44a58a649937386c1968b6d16e6133c64d8b5b1b5e2d2a64dcd7b161a371a6d7c24b07c60d3c3fc88e71c360cb45b68b73099e2eec5b08d7d1b5e09fc35d8c9b1b6936be6828c3107de02946d78c849937235c72b83ff025a326c642828f186d326e2c58c9a9acf0d3c3fc88e711a624cc5d8843b14ee29cc5fb8d67087624cc5d88a7717ee29cc533834f0ff2245c70d832d16da2dcc2678bbb16c2382c56081db127e3a9c194866f01822bc45708ba911862d6c59d8baf197a2efc78380eb18ea24a46424d6797ba359c6bd8be3161a371a6b3c24b1c360cb45b68b73099e2eec5b08b5b16f62d2c6a380d51ace176c5d38c3d184e34e47104d6787de302261ec995132e2a3c2ed49299ac61de2461cd7b161a371a70ac91712662ec421d8d9b1b3238540678e0b15fd25964998de3105a07447514c8999ea2c646444eff92363bfa4b1ce1b065a2db47718ecb12c535ae50287211b8135b64998e0b0876)))) (q (q (ReplayFast.packedGroup 6 0x33dc2ee4dbf8b0236fa559cab317292c76493893f1639369e4c18da69947328c4c28c7a9947302c547897992f225ec6514999961e21345af89f913322c0a498cb73099d3b964ef8b069c632c3c3848e309763288c5b94e7b9cf62ec24aac95517612f3e4998bcf1dca0e744984bcf8ada2f3c21d8957173937be4998dee9d0f3a1c5d84f1792663c5a754cea917613a164998e849e1324cc7844b0792662c1a5dccbb917612d7e4998b5e99c724cc6714df19be22ec24fcc93313f13b460318ed098e727cc6434c6b8a5631ac3638c729d2f142c5418e9696232c441f18be09a7f2a644db8cc6934732fc64f89a29a2324cc7724bb192662ec2719c9191c652d0e3fa8da496132c245a18d3f1a21262e5a7838b10c523de47b8d9a95772aec07a8c7491ef23dc6c94c89914e282267acb1919ea32244c58413191935ee6bd8b0d1cc62cf2733c4051ccd28be246824b1811301e587884d180d2d665ac8b0a9de32d6c587810717763bc26cacb0f020e245453d8d94955f2abc06a8c7699f7265c4ca8a8e92fb25f44bc8cfa99b7336c6ba4a5f9266386c52f8a2f184227e444d8e16945f28bc5238e5495ff13fc66d8d749a572c3c4268d2a961f24cc5d8843b127e2c3c3fd8aff1c162fdc4ff893315fe382c1948b0f0ff6246c49f8bd3158226244718c3f0cde13c457c8f271ac20fbc63a88f11da6258a5fbcbf70ea23bfa471caff13122b044ff89331c162f4c47184411e4e23b44ae48e395fe262456089ff1266382c1948b0f0ff6246c5e98c051e4e2574476c8ed15fe23c4769896295ff2c3c3fd891b127e23c44ff89331c360cb45b68b73099e2eec5b08bd3176210ec57f88e307062a2c60a85b10ea233b260acbf7182a38243be8e1b065a2db44b083ef197a23b44998bb117ba2c3c3fd891b127e23c45b984cf1ae625841f788ed13fe24cc5d88bdd18ba27fc4998bb117ba1d744b083ef11da176c6b18b8b0ef2393c6ba874f09593176604848d1ae935ce5df873f0bda0ed41ed8d7318ba001c6b18963178e1de45f68a3916ee199c4f68d84982b3c9c2788c1505fe17b46768ce9169235d457883db1a3e1f9449c8d73129e291c7048ddf12c624f465e88551bb62efc2b2843518a22e9262ec8ed13fe317460448e3887627fc4998bb115fe2f745e988e315f20bfc2d88f2717ee2edc57c89ff15e20fbc59c8e1b065a23c41ed8b6d16e6133c5dd8963147224f25dbcb0f0ff6246c49f8bb7076a04dc70a891b161e1fec49f8bb7076a1cfc70d832d07de040c6b788fd1c0e350465e8b93177e2584562875d18ea358c3bc8e589c2b258470a8d411c360cb465e8b93158a34d2471c43b12662ec457f8ced161e1fec753843b13fe24cc5d88aff17ba0f0449f88f111c6386c1968bd31ba6378c578875117ee348c1ed843b12662ec43a88bf71ae60fbc21d893317621d445fb88ed1c360cb46a08cbd17262efc562875d12ba358c3bc8e589a473c9c27885611aea2a2449c848d19d22d24691832115ba108446488e51c12318c4b18cbd15d214d45c98bbf086a30243a78f1b0bb52ede70d832d07de27fc2f68d75091a2edc6b187791a8232f45c98bbf0eba39625dbc96118112ce66048c5d891a35d2676cb0f0ff6246c49f84791512254c676889118b93c6e5c58f1a961f23c44ff893317a62ec421d8b0f1e4e2ce45db8af107b61d445fb8ecf1c9a3562767cbdd087624cc5d8875117ee0f6c5788e4d1d9d2ede21d89ff12662ec45db8aff1bc6346c6998bf717a62c3c7938b391c9a3b4c6324bb795122edc49f8d150ce23712699c9ff17a62c3c7938b391c9a2edc48d893f1c360cb44998bb1087634cc4ff8bd3161e3c9c59c891b1266386c1968b6d16e6133c5dd8bb1087635b4541893f0ce237126b6caff1ada297453d893d1c9a24fc70d832d1de6173450d89dd1ad62e4c1188dc49a6734cc57f8d6d14ba296c5488ef30b9a286c4ee8d6b1726226c6864a919c360cb45b68b73099e2eec53d893c9a672a0c68a4a1b997a350259cc8f112c5254e48d893f02fe11e24aec8ed15e20fbc63a4989923623c45338d7307b626225dbc9ff17a62c3c79388f11c360cb45b68933176210ec57c8bb712ba254c27c8bf715822ce457883db1ae635647718a1b07de34cc63a4b39976e254c21d89ff12662ec427c8bf715f22f4c5878f2711e2319476989629ab323c46b98ac11da60fbc63a4c6592c2254c48d8d6d14ce2b041f78c749da7001c22f8bc71dba26c64d88ed2976f2be44ff8bd3161e3c9c4788e1b065a24cc5d88de308762edc68d85b117ee35d42468c6515e20f6c7674c6598ca2b6444d8e0907de258c65e8ab5172625845628c090bb6001c22f8d5917162f1c58c8ecf0efa11d4431894515a22ce45484ecf9ae627fc6ba848d1c360cb45b68b73099e2eec1f7877d1812176c0038d63174e2e2c5e3877912c624f476789b713b2362c25689f31c9d2c3e4998de3161e110417f8d1a961f246c2788b0f1bc624cc2b08d1b1ba6238c4168d17065224fc6d9852b1ae220346788af504aa10ec5d88aff07da23c470d832d16da347405f8c7300d221e45fb8b571ba6238c6f1882d1a2e02fc27889330ac2346c49f8db30a66019c26c8e1b065a2db45b984cf17762d846be8cbb14b615ec62c8271196e19c46a54b5796ae0f6c6b988e91726) (q (ReplayFast.packedGroup 6 0x22ac547498d960626325c7cb03171d3c367868bda93ab27547458d7b161627545b984cf1776396c73d8c1693ab35ec72d875115f227545858f0313aa2c2c73d8e5a9e073c0c70f8d7b127e2c2c6108b6d0ea22be45fb8f0916b219c44488cbf1d262d1c74b8a851c162bcc023896d122624844b38a0118da31e43a785ab14ce29c45ba8c4514620d945bc84391686332c4d94c45982e35ea70fce41182d3c0e49f89251e06340c758817f12de3a4c7054e7b8ea22be449f8eff1c16254c74949d59cb6275465f8e7b0ea237845b08e411a062c164488e1693ab396c3a88af9172224844ea892b15f224b42788c6d00d21d445c8891316da16ac5ba8ae916862c146ba83d9173639524eacb65162d2e4649f84f11d2d37b66f68a191b8e35e2469cbf31861340e49f892501923a5a682cd7d1432341468188d31b8e2e426ffcdff146124360a58da2994f1b7c57d4c0b9406356c60582951302329c7368d830cda24326c0cbe513aa3602517c3ef145d2c0e65d8b03065a2db47384b0391b22c0c6108b0711ce387c6228def197635f45b08e4117da2e3472d4b0391b2239c70f8c451bde32ec6be8b611c822eec2678bed1cb630847848b5f13be2c0c5868d8915522dcc57489dd1e1235ac511869b14bd2aa62e68ef3189a2d945548b7d1d3628c26c4ccbb1afa37bc5b08e4111b2239c70f8c4517da396c6108b5f13be2c0c58689dd1e1236245508cbb1afa37bc5b08e4111b2239c70f8c4517da396c6108b5f13be2c0c5868f09189a17344738e571c3d2a8655083af1b8136262e685f71b1226b46434b0d922626dc5b28b7d127e13e419483db1d612fb66108f09156a2bfc1f78bed1cee2b045868bc31362117a5f6cab517da22545e38b6f18ea28bc5618cc89bdf37bc5b6832d11b230844648b071d422dc4622869b0efa239c70f8e7707c6142c67d84bb190a3a4c78b8e5a9d431fe475048c9919237bc5b6832d11b230845af89df160631141d78cbb1afa239c70f890712662dc467d86cd09761df434d8c7d18fe269c78b8c371cb621545318b649193294c4648e2c926729d43fc8a0e9bdf32ec6f78b611af937be5dd8b73099d39c65b984cf17762d846be4c45997631146be8e71065a32fc46c8c211bde0744416893316f939c665d8d7d16c22eec2678b6d16e5311665d8c451ce239045dd84cf16e62db41968cbf1776133c5b98b6d065a336c46c8b0b184232ec6be88e71c3e386c5b88cfb151a396c4a88db31c1531165b08d7c951b176c00585651d0a3bcc5468b65188a28c2738ccbb16fa35f2768ced116c126164c28cc093171e542c2898a9737215476c8b9b1ce1262e4c58be496b72d6c6bd4ed192622eea5dcc9ff177210a47934b9d88822e726d9c93f09e236ca6d3c6671b4d2b9e27f8565008932264a18a890ac2339a526cb6d065a2ba41f784a91499265e2788ea9127e3a5a718c73f1c61293665f8a4d1445309e6138997132a3222613cc271c6726444c78c889cf710a41aa8e7a91ef391c67d8bf2973b0bfc70549a38a6a137c73d4c6b9c26288a777c9811ddd32362678bbb16c12e565d385db169e2c346678a2f19b52f0e26f8bc31729383e2b08e0e99730bcc5e54b438282336a5ebc8911d2d2a3e0278bd7151d249e6ef8c27124e231409b8b431dca14c45094e8996c2305c7448c271972231409b8c8c963b062c36f8e0a9bcb37946184be197c22c72541ca8318d532f665e8b9d1345320664088f6930f261c719495397c2254a587cb0f15cd3c0e6408f029c373b4470d4bc1930e2f0277fcbe11dfd390e6408e429d273a4c70d4c4b930e312a4a6cc81129938e65418e3899bf337c70d48bf917e386a74fce9f1c3529165228e1a949b2e745264bcb9796386a71ace351c35384e7098e1a9c2f385c70d4c0597c23012531c98714c53a6e4c38e9a9d4f2f847534dff990237fa776cb0f1dd936466408d909893261c6244933990224cc7514db397c236ca5c6cb8d1c35327e5ce8c9e9cfb320473e4ec39d86386a748ce911c35317e5878c5e9dbf320476f4ea19d42386a482c90501fe089c6234bfb961e2fea622c9871889334e6698e1a9c23384470d4db79b6e386a66accd51c35383e7078e1a97272e4c65e4afb99022bea507cc81141d2efe5df8cbc92af255c7004ce799ce386a646cb0f17f52d165878b44986b2f8461a4c25930e30926d1c9871b4536864c38da0966732045994d9b9902366a64ccb0f1931365e4c38d969b2732046c94c79991a31e2636ca8318d92c265f080c09d2f2f8423c4c6195063182772cb0f18bd2d1e5f08b469d632f843374c5b961e316a62bcb0f18ad2c5e7588b169333386c57b89991dca007c74b49479b7a251a5e6c4751799248e4918e1a997b32f45844e2d9c3629fc4928e2c9c17382c5e949ff93f22f4a758c8d911be37925e7ce1b12862be44aa824b197e13c45e78a891d612fde70b8e1a96872c3c493813716892a5e4c18a971685382e5af8a479dca2c0a722cb0b17762d847224b3d9322263c67b4b0d9582076c63a4c8d85ce386a5f0c7091c352a0e3f08e1a973b088c70d4957873a386a640c84d1c35261e0838e1a961f17f470dce1b065a2db45b984cf17762c3c60b8d7a930b26144c38c80972b2ad426f8c4c965f26ec4a28981052a2cba4bdc9b915721cdc59b8be512f6) (ReplayFast.packedGroup 6 0x35f42b28ae91a0a2c5c70d8b0b142a2e745414aff95fe268c55a8c090bb63a4c5e38b6516fa245449d83db121a2a3a5e3cc21156a268c57f8c09000e2f1c6bd89a3197e3a4c62689131b0e2de41ed8de118ea2e426c3cd87197d30866bd8cdb1d260fbc6108b7b1c82268c55a8aff1812001c22f8d63178e1de461789b112aa31cc6c24c2f9af6336c7498c2116f6390455a89a307de2bfc6048007178e3132610cc2112770bcc49083db1276231c6174c2196b60fbc66d8c21156a268c1f78aff1812176c5478c8716fa24540a583db1b45321e4d183ef156a2bfc6048d630ef2001c5e3845f1bc23b746c28c87136227cc73b4c219c823b8c5b08aff1bc2308478b8a671812117c58c83db189629e46828bcd18d5299e5338c4a95af301c4ea8ede96df0ecc5b74cdb95fe3a4c66d8b1d15ae2d941ed8a2495af37845854cdb9af6336c7498ad714e62dec5dd84cf16f23a9c5b98a010e9e10d45b28a7514ce242c6f08ddf161615944708c09197e176c6b18b8b0ef212b41558c7e95af35ec56b8e931ca2364c5848d7b15ae3a4c7288d9314fe24fc52988bf0e5222440bf8cdf1d620f6c49b8b6516f2339c57d8e0b162e2c2a758c93f1d622f2c3a4896f15122df46eb8b1719c52c266bd8a53127e2b5c7498e511d2e2c241ed893712de2d945bc8de10e922c2c7168e0b00ce339a5b7c34f14293a4e7498b6f1cb61d4468188911c2d3a4e6bd8e93150a390460b4b6f9af63a4c4858b6f0efa2d0c5428ab907de2e546048cdb0bb6305c5be8b8b1c8235fc49288550b02236a749cb6f0efa2d0c542890b1d262ae41f78b951812336c2ed8d631286246c5c587791afe21542c08c7f075e34447238cfb11b2237c72988f71af239145e28a191862231409b84d518bd34465758d1116162a246738b1d1c822d8446dc8db1a0935fe6bf89d900893a4e7498e5b12a62c2a6dfc4771429254e49f87511dfe254c7054e939cb62a1458b8b611c821d4470b88911a052e565a18b6f15722e52541ce0b017e2a0a5b7ca8516de390465f8e931b7e2dbc33b89251afa253433b8925180a2bcc5428e9319b62eec2678b731d522ae4278890b11c237fc7538b0b08721a145008e390e9e2ba46978163181125365be8de11616382c4a689fb03a210746f24b6f9af632fc5b08c171b0f2c5c4708b0a9d272a147498ea89b7f36fc4dc8a851d522ae42c08be49d5335ec2788ea89b7f2cac00889b91b7d3aa649f8e5b1d521d4474b8d031236390460b4a85934626dc5588a85174e002c62648e19b662382542ca851d262ac44db89a31b0e313444a8b6f07de30226c3cd87161632fc4d189b715622a1474989d71bda23444de8a991b162a144db8ab11346361c65f89d71bda26f454c8cf914d22b047078d109b1717346c589df173a322468848e1973a32247054d87997e268c4db8ab1150a3a4c4eb8d8717ca238476c8581131a13c465f498d9236237c4c688d91af2286471988c50f26317a719cc311c662fca4ebce570b9a31326f6ca851d262ac44db89dd1bda361c48d8ab1150a3a4c4db88d119b6275c4ec89dd12aa1e5401f89a3137a2a644a28ab1150a3a4c4db88d119b6275c21c89d90b0a1e543368d8717ca2b3c4d18bbb1462133c5b9858118162db46ad8b8b140622bc45688a9151d22be4578e4719f62d4c2568b8f195e16445268a0116ea32dc2be881d08d63352605c00b189925165b08b1711b634445448e0f197e25145888c0a9bdb37b44d18c4d19b627744aa889516de28ba6f6ccbf1afa344446c88df1db237b26beca891c1d302e605800a91b7236c6be8cbb1dc9361e5428e93136e2df476c8ab117ca16046c3800b1c8e33ec4934d87934631324efc9df158233e4353845f1b0e214c63b4cf9967a25f46f58cf89d271ef466d4a85968635ec72d8a850ea232e47098e9313ba2ac44db89bd153229542ee8b2b1b7a25f472b8cf7167a331c6f58981140a288c5b984cf17763a2252acd7b1cb62a143a88cb91c263a4c4ee8cdb156226dc4de8a9911a210e452a800b0b9a39b47238cfb1be5295655889b7134631326f9c97d1be6260452a8e89140a24c2749c94312aa336c72d87511c2e384c56c867111223a4c6888b171d162df4511891b1c623a5c5008ea9086a1d3c5a18cbf08ea1d741918ae5176612b25cac3ef17293b966138137118a3b945a28b3298eb2e745854c0999b6302463a848d158225524a9ce930b62254a4eac7f91429316e24d8c5a9bff37fc72049319776288c4984e9f83163a7a599c5311429242e4858cbf1af62be449f84f116663a5c492891b13aa305c5be8e41162e3a14610490b93aa076c12589549347275474289a318412cce6bd89d512722ccc485891b124a2f3c26f8e41182d2cce6bd893907b62bc457c8c8909e224fc4ea8b09166624b46108b0b1d0a382c7208329182d2cce57c893907b62bc46448af909e224fc584892d1616382c194896f129a2ccc0e88b7d142524b62788cdb13aa2be4496892b1d16378471c895718c22d9457480811196231455c8e5510aa31ec42a89d51572336c57c89e91bf22e2442a874f086a2b9c5cd838b1372235c4694b8994023a9c5be4c7b92aa123463d8ba711ee2e2263dc6cd0bb631ec5038c8e96772cec5ad48d591aa2dcc26748d591b62eec5b048db91b6235450948af915e))) (q (q (ReplayFast.packedGroup 6 0x2a4c4c18da50cce2bac54b8acd14122af44fa88c51d1623547238a971c22336a745ce8b1e1a052c4c38bfb1b2a297452d87b1112232f2660ccc116da32ea660ccc1182e2af47868c491d25330646a8e471c222a5c66d4abd91aa2af44c789911c8e33046aa800b16f6398c55889b7120a260c69f89dd17ea3332731c8d51d96398a473c8e711a9263e4c788d4957b2af446a49919322235660b88d51dc62e3c48a8be114f638d47864be19dc609ac46a4ee391aa3b8c0648be116f63b8c48b8c1697c33b8c46a80c917c1245e46a891714ee2dcc2678c8117762d8450a89991c853b8e7718c1697c323543a88be118613b8e5bd8ee3137a2be446a89430ea2385c48d8bd6937b235455889b7137a275c48c8581165e2d3c7068af70ea22cda48ccc31156226dc4eb8b73099e24645dd8dbf1d2623544a18af70ea2385c09b8eff1c2638c44cb8ad9186a2d7c66d8bbf17a63bcc6ba8f2b0ed610d423a8b9711292d7e5238b5e969f05045a748d596e6235476e8b3b17f2247453983db1b41235676e88d516f62dbc5b98b3b17f22be44fc8b73099e2eec5b08b3b17f2305c55c89b915f22b5c74986c1174e1cdc4e549f993f2390c60b4b6f971e2dcc76e8b3b17f2235457c8c3116e6133c5dd8b61182e2dbc73e8923142a05fc7484e4396e6133c5dd8b611372390c56b8b4b1d262aac3608ba71b0235d25d3cba716562e64366801112f1235676e8b7316762dec5fc88d5124a1cdc60b8b731a563b7459d8bf916e6133c5dd8b6113722a644c08d3916be29d45b18edf194e395a69cce931a7217745d38b2b1b7a176c72d8cdb1d3e2c1c55f8e26924b27e47958b7b16e6133c5dd8b61137224947498ab70d8234e45d38b2b17321b340088978924b249453a89d5141e37c46cd49d58e4a27524bcc979141a330272bc18b148d34ae69587bd1ae934ae60b8d2b16c22dcc2678bba9a572dcc76e8b3b17f234ac55c8b631d261b0469c85dd174e395c36685db135e3abc5e94d2b96e6133c6958b4b157226e454c8e4b0bba2e9c72b85db158633fc3428c77154639c2725cb73099e34ac5a589b91c9610e46ba4eaf84fe3aba5b1cc0713a923565b984cf17763b7446a8c1698632e3c5b984cf18622d8c6078cdc91ab2e3c5b98b3b17f22d8446a81371247231448b8b0f142a248c1a78c5b1e192b0e72b8ac313b62abc67c8abf1a0137c60c58df09dbb3b746fb88d91c5e371a76ecedd144e2f041ed89ff1242265a5e0cb73099e2eec5b08edd182e0f6c5c78bc11d26247c4c08e66923f250c46a891f118a368c6cb8a5d1b6e32e44488c56944f3b7460b8a2707b616347428b90944f2e3c60b8edd144e3a4c48689bb156524365c78edd182e289c749890d0aca24e449b8af1156a2b445b984cf177635ec5b088d5118a327c2b28af1118238445278cdb158a2aea64fcf0d130e2fec52d87b102fe327c66d8ac5152a2aee55d800708be2da467a8037190524365c789151b2e243452e8cb91e19289e5228a26982f2dcc2678bbb182d29164638a44944f3124786490d922a2432522c2f314892ace55a8ab3054e15940058895144e328a5e0ca791781230646082f319a5315e78688b718ad3b765b984cf1dba2eec60b8d8313fe36cc6be8df09b072e3c5b984cf1dba2eec5b089f916f62ac44db89bd13ae360c578898b15e22ac44db89d716e6133c5dd8dbf1d263b645d3800b1de5262e46a8b4f1ae9360e5c78b73099e3b745dd8b6116f6360c55889b713ae2dcc2678bbb13f22a644de8dbf1d2621547098d7519b605046c0876b0bba2e9c5cc898b12fa1b344c24d839b0623525a7c981153216042028d810bba0b945a78b2b128e349a6c1c981156226dc4eb89f90b0210147098d7519b605046c0822d05ca2d3c5958d279a4e0e2c00885eb1b06313a59bc91b132d3b765c78b7b136e26f45b984cf156a3b745dd85350b1a3a1426f8b61182e2cdc76888d7199d2cde46a8b9115e22cdc2c0899512f53b7676e89bd136e2ad44eb8e709dbb2dcc2678ab5136e275c5b18c311dba3a4c5dd8dbe9723246c57c8b9117a53b465b984cf136e2eec6df8edd1d2539c639b8b3696db2db47384e2f96da3b4471748d591aa309a6bdcef11af524465b689109d972db47654ee396da3b8c5ad4e8b96da3a2a66dccdb1725229e46a88a696e72db45b94df796da37da5dfccdb177d3c3678688d5196d2d2e5a58b5a982f305c6bd4dbf96c236fc6bd88d51e1a305c48c8b61118a2e3c64c8eed119d2cde54c8581080a2cdc5f285dd05ca2d3c4a389351a4e0e2c2f58cff1b071d3c6c14b7b96da35ec5b984cf17762dea6dfc5311b7d27fe4ff8bb91e4e256c1aa8e8697a72f4c7934e9396da2dcc2678e931a093b7639b8a99156a26f476c856510aa17745d38b990d9a002c4c28edd12fa277476189db10aa2adc67f814113153b0e2ee8ed902821cdc7068d75160e3b0c4fc4e9397762d8272dcac51575251e2c2894691ab2db446a4f0d9e1a2db65b68cdb865a336c72d8e9316162c5c5318b64961735ec66d8e5b1d262c2c4a98e0b16f224fc66d8e5b0ea224845828e9694f729ec0a58c249c17336c72d85b109f2382a66dccdb184232fc57f8e411af63a4c5bd892107b62d845c88b9d1bc22c2a57fcaff09523a4c5748b6116ca2eec1ed84cf1c262ec2574cc21197e) (ReplayFast.packedGroup 2 0x305c5bd8e471306239c6038e93152628244dc86c11dde3692504c9911cc6305c4738a091222231409b8b0e91cf239c5b98c8d142924464c78911114e133c5c08cba9b4f23545498da69cc723547238b3d1cc622746608a931306369460b8aeb13760a9c7774aeb95d62db465d4aeb932223544c78e471982)) (q (ReplayFast.packedGroup 1 0x29ce7318a73123a320246ac8d51b22398a603cc071cc526462f08e62931f263c4c88d54923b235448e8e6294e723545398e6291ab398c46a8b3d113a) (ReplayFast.packedGroup 0 0x305c4738a73180e23547498991131e398c793498f931e369a731cb1d1cc5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002200040040050000004000020460000021040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002200040040050000004000020460000021040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j18.mpr trivial)
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j19.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b100 : plus l z d 100 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j17.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  exact peel_all [8,34,58,66,72,77,101,102,106,113,134,160,162,174,186,201,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b38,b50,b51,b53,b56,b67,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
