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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53332287348761)) (leaf 53942691)) (.fork (leaf 1049843277800734667185862017064) (leaf 59930430972003))) (.fork (.fork (leaf 58384681) (leaf 1010224360840251973481186525208)) (.fork (leaf 792339658304644129070137081888) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 65426915254343)) (.fork (leaf 18143888236565) (leaf 4522393))) (.fork (.fork (leaf 35738356211743) (leaf 1223161534459014884901141201006)) (.fork (leaf 87420906365063) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 871577492225609516479488393296)) (.fork (leaf 66527500738601) (leaf 136905775440055))) (.fork (.fork (leaf 4538779) (leaf 66528306044981)) (.fork (leaf 68725718556749) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 4489629) (leaf 136905641074869)) (.fork (leaf 4506001) (leaf 119311441764563))) (.fork (.fork (leaf 469013799703) (leaf 55417431)) (.fork (leaf 130304007577645) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 56924943)) (leaf 4555235)) (.fork (leaf 57105189) (leaf 452637237995))) (.fork (.fork (leaf 4456857) (leaf 4555265)) (.fork (leaf 35737416605737) (leaf 4358445)))) (.fork (.fork (.fork (leaf 54860307) (leaf 119311441764553)) (.fork (leaf 101716972740661) (leaf 39058595863))) (.fork (.fork (leaf 4489697) (leaf 470624609051)) (.fork (leaf 106114751766673) (leaf 4260135))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 106114751766697)) (.fork (leaf 4358441) (leaf 56695539))) (.fork (.fork (leaf 55531042021381) (leaf 478410187567)) (.fork (leaf 95111849811981) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 125907840344261)) (.fork (leaf 61026049810471) (leaf 136904835670185))) (.fork (.fork (leaf 55528894341157) (leaf 125906229502117)) (.fork (leaf 141304224555201) (leaf 4489631))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53975463)) (leaf 990414901474535384244131266576)) (.fork (leaf 99516339658901) (leaf 4243797))) (.fork (.fork (leaf 42145980485) (leaf 4235779)) (.fork (leaf 24740152582149) (leaf 4243741)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 435857973953)) (.fork (leaf 70926621089897) (leaf 48934106603545))) (.fork (.fork (leaf 4325683) (leaf 139105066262651)) (.fork (leaf 69827243532351) (leaf 86322064891931))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 34637770743823)) (.fork (leaf 136904298930329) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 58384741) (leaf 4227345)) (.fork (leaf 54876693) (leaf 4342041)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 55024167)) (.fork (leaf 70926889525345) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 124802288099427) (leaf 26941055115281)) (.fork (leaf 629) (leaf 34637770743847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 140204577906811)) (leaf 911196409186092209084383756336)) (.fork (leaf 113809185431687) (leaf 4538781))) (.fork (.fork (leaf 128108608430249) (leaf 4374825)) (.fork (leaf 58186665) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 4391291) (leaf 61027123585039)) (.fork (leaf 58384761) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4276503) (leaf 4342033)) (.fork (leaf 4407743) (leaf 4440525))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 125909315919971)) (.fork (leaf 631) (leaf 135805324288227))) (.fork (.fork (leaf 112706183635021) (leaf 44025258081)) (.fork (leaf 911196408632676376074215096368) (leaf 58384737)))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 53002939)) (.fork (leaf 1267728283084202655529647472768) (leaf 61027123585067))) (.fork (.fork (leaf 64328477483107) (leaf 29140078338053)) (.fork (leaf 127005875314855) (leaf 140200551833759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 106115288703129)) (leaf 52231030431771)) (.fork (leaf 4522451) (leaf 4211027))) (.fork (.fork (leaf 4325757) (leaf 123709890961617)) (.fork (leaf 4227373) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 55794309) (leaf 55433817)) (.fork (leaf 931005867408065628105368862776) (leaf 123709085573325))) (.fork (.fork (leaf 135805190037703) (leaf 1193447346517305449837751713954)) (.fork (leaf 58006419) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140204444672231)) (.fork (leaf 128106594902153) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 450892194535) (leaf 136903762043081)) (.fork (leaf 4587977) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 52228882915351)) (.fork (leaf 91818818592899) (leaf 40266702889))) (.fork (.fork (leaf 4210971) (leaf 53188935)) (.fork (leaf 51944013910) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 55531042086981)) (leaf 599)) (.fork (leaf 68727060930605) (leaf 4407687))) (.fork (.fork (leaf 62127843418129) (leaf 4391243)) (.fork (leaf 5014110) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 154) (leaf 54335955)) (.fork (leaf 55073325) (leaf 466060649233))) (.fork (.fork (leaf 58384665) (leaf 1129071441200555326253214793800)) (.fork (leaf 4325661) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4227357)) (.fork (leaf 4588027) (leaf 4309289))) (.fork (.fork (leaf 40132468775) (leaf 136904835899593)) (.fork (leaf 139103322218701) (leaf 4358443)))) (.fork (.fork (.fork (leaf 470893077275) (leaf 69825498701855)) (.fork (leaf 635) (leaf 62127843434573))) (.fork (.fork (leaf 4530727) (leaf 55810695)) (.fork (leaf 1188499817268446144018875940960) (leaf 1129071441495734758279226654792))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4227381)) (leaf 250)) (.fork (leaf 53330676293663) (leaf 124808731320451))) (.fork (.fork (leaf 851768032564776548909739212824) (leaf 66524279119913)) (.fork (leaf 35736342732817) (leaf 447939044063)))) (.fork (.fork (.fork (leaf 4260207) (leaf 57269049)) (.fork (leaf 4211023) (leaf 55974555))) (.fork (.fork (leaf 120407060602907) (leaf 70925010083873)) (.fork (leaf 35737953542169) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 31339772813337)) (.fork (leaf 464449839883) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 54483429)) (.fork (leaf 1247920940039705215139034103928) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4571563)) (.fork (leaf 665) (leaf 4243717))) (.fork (.fork (leaf 141304358985951) (leaf 56335047)) (.fork (leaf 822024830477183337389646970892) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 85218258313243)) (.fork (leaf 4489725) (leaf 62129722662957))) (.fork (.fork (leaf 53926305) (leaf 70927023825007)) (.fork (leaf 53778831) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 601) (leaf 55827081)) (.fork (leaf 4243835) (leaf 58384753))) (.fork (.fork (leaf 623) (leaf 58384657)) (.fork (leaf 448073278175) (leaf 4465183))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 732911280207620468745741565960)) (.fork (leaf 68727597867061) (leaf 67627683438643))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 57826173)) (.fork (leaf 4309253) (leaf 68727732084829)))) (.fork (.fork (.fork (leaf 4227393) (leaf 141304358969537)) (.fork (leaf 69826572574767) (leaf 53286355050))) (.fork (.fork (leaf 4292907) (leaf 51132995575837)) (.fork (leaf 85214231765019) (leaf 732911281978543932467369508872))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 85218258296859)) (leaf 99513654485013)) (.fork (leaf 44) (leaf 54893079))) (.fork (.fork (leaf 4374829) (leaf 4342113)) (.fork (leaf 54532587) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 4309293)) (.fork (leaf 35738356228129) (leaf 140200686117023))) (.fork (.fork (leaf 53017886822) (leaf 4456897)) (.fork (leaf 1143928535060736335292688089166) (leaf 4505991))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 727958917284696619459446849542)) (.fork (leaf 641) (leaf 4465183))) (.fork (.fork (leaf 48453926946) (leaf 141303956119745)) (.fork (leaf 4497955) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 38655893521)) (.fork (leaf 4276533) (leaf 50064736314))) (.fork (.fork (leaf 141304224751841) (leaf 767577834835439091427274178582)) (.fork (leaf 1158785629363639204299945443412) (leaf 4374849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4276581)) (leaf 452368769771)) (.fork (leaf 141304358969569) (leaf 69825498701903))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 18144022454295)) (.fork (leaf 1010224360840251973481320841240) (leaf 4342039)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 56351433)) (.fork (leaf 56908557) (leaf 78624276406403))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276531)) (.fork (leaf 4456961) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4358451)) (.fork (leaf 137997098901619) (leaf 4292929))) (.fork (.fork (leaf 4538769) (leaf 747768376060085868192602603534)) (.fork (leaf 134702322458677) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 452771472107)) (.fork (leaf 100615985488007) (leaf 35738356146207))) (.fork (.fork (leaf 575) (leaf 4260121)) (.fork (leaf 4473241) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 103916265447477)) (leaf 4456953)) (.fork (leaf 53332689936415) (leaf 4473299))) (.fork (.fork (leaf 53330676293657) (leaf 55777923)) (.fork (leaf 767577834835439090877182820374) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 121510062301261)) (.fork (leaf 112711552868493) (leaf 70927023743041))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4456873)) (.fork (leaf 4407783) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 455590388467)) (.fork (leaf 4374813) (leaf 66524816023605))) (.fork (.fork (leaf 4571561) (leaf 70922862583841)) (.fork (leaf 137997233119347) (leaf 4571575)))) (.fork (.fork (.fork (leaf 4506029) (leaf 1247920940039705221737177612408)) (.fork (leaf 101716973658265) (leaf 4440477))) (.fork (.fork (leaf 444985893593) (leaf 120406925860891)) (.fork (leaf 53330676293649) (leaf 118207768879239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4555257)) (leaf 4210991)) (.fork (leaf 58022805) (leaf 26941189365801))) (.fork (.fork (leaf 43756789853) (leaf 141304224768245)) (.fork (leaf 54494462076) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4325657)) (.fork (leaf 4555177) (leaf 4473337))) (.fork (.fork (leaf 453979579121) (leaf 732911281978507899821858521096)) (.fork (leaf 4260161) (leaf 53332555702301))))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4522465)) (.fork (leaf 437334549187) (leaf 42280214599))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 112711552966797)) (.fork (leaf 4522397) (leaf 4342101)))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4227441)) (.fork (leaf 123709622493385) (leaf 127007486189767))) (.fork (.fork (leaf 127008828317795) (leaf 827006209981051255601953849358)) (.fork (leaf 4399639) (leaf 1188490447982663666200514658400))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 657)) (leaf 56892171)) (.fork (leaf 117111747322053) (leaf 226))) (.fork (.fork (leaf 55450203) (leaf 66528440164439)) (.fork (leaf 4210967) (leaf 4374835)))) (.fork (.fork (.fork (leaf 4407735) (leaf 41877512257)) (.fork (leaf 747768376060085868192602570766) (leaf 127004935774343))) (.fork (.fork (leaf 53565813) (leaf 451160662759)) (.fork (leaf 4440573) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 74225826193411)) (.fork (leaf 57613155) (leaf 455858856691))) (.fork (.fork (leaf 4424185) (leaf 4571545)) (.fork (leaf 464718308107) (leaf 53332287348821)))) (.fork (.fork (.fork (leaf 4227425) (leaf 57731139264581)) (.fork (leaf 4432411) (leaf 109411541508227))) (.fork (.fork (leaf 461496689413) (leaf 4334095)) (.fork (leaf 87421443301511) (leaf 836910939368709853920291733522))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4456849)) (leaf 91819355463811)) (.fork (leaf 4325729) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 476933612333) (leaf 47245819920)) (.fork (leaf 4407759) (leaf 625)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 476799378221)) (.fork (leaf 4497955) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4292909) (leaf 817101480593356630685620125706)) (.fork (leaf 120407194820635) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 139104127393965)) (.fork (leaf 70927023825015) (leaf 95118829920301))) (.fork (.fork (leaf 138003407790235) (leaf 106115288703145)) (.fork (leaf 35736342749201) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 139103053717709)) (.fork (leaf 68727329169461) (leaf 4489645))) (.fork (.fork (leaf 464852542219) (leaf 43354087511)) (.fork (leaf 114912858317001) (leaf 56515293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 109410601984131)) (leaf 95115071070253)) (.fork (leaf 112707257344069) (leaf 128108474425541))) (.fork (.fork (leaf 119311441764505) (leaf 69827109511255)) (.fork (leaf 4309361) (leaf 123709085556937)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 141304224751809)) (.fork (leaf 99517816021045) (leaf 95118293082253))) (.fork (.fork (leaf 4374801) (leaf 4391245)) (.fork (leaf 439079592649) (leaf 69823216607263))))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4260129)) (.fork (leaf 4325697) (leaf 4342045))) (.fork (.fork (leaf 4391269) (leaf 931005867666333557036501631032)) (.fork (leaf 98) (leaf 4563499)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 742796666782183246296282071052)) (.fork (leaf 473846227747) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 4276505) (leaf 113810124955783)) (.fork (leaf 469282267927) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 56138415)) (.fork (leaf 693292364427837485998026178580) (leaf 679))) (.fork (.fork (leaf 52228882915343) (leaf 110512261177481)) (.fork (leaf 827006209981051255601953816590) (leaf 4292891)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 440690401997)) (.fork (leaf 55530505150469) (leaf 4407723))) (.fork (.fork (leaf 53330676293661) (leaf 4227453)) (.fork (leaf 114912724066449) (leaf 4506057))))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 58384669)) (.fork (leaf 4227417) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 136901614280873) (leaf 134702322065461)) (.fork (leaf 45501833335) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 54696447) (leaf 698225385127853240133640929290)) (.fork (leaf 4309265) (leaf 55630449))) (.fork (.fork (leaf 4243795) (leaf 99513654517813)) (.fork (leaf 101717107974313) (leaf 931005867666333557036501762104))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 70926889590881)) (leaf 134705544077493)) (.fork (leaf 58384725) (leaf 47782756376))) (.fork (.fork (leaf 97318390046765) (leaf 460288582399)) (.fork (leaf 4424161) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 4588029) (leaf 4407803)) (.fork (leaf 4538777) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 4440533) (leaf 466194883345)) (.fork (leaf 443509318355) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 671)) (.fork (leaf 53823291506) (leaf 4571565))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4243789)) (.fork (leaf 99509627953173) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4276485) (leaf 68725718491165)) (.fork (leaf 101716973494325) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 41743278143)) (.fork (leaf 4522491) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4489665)) (leaf 4571537)) (.fork (leaf 4374789) (leaf 134702322327605))) (.fork (.fork (leaf 56367819) (leaf 136903761928345)) (.fork (leaf 68726792233005) (leaf 4292989)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4243739)) (.fork (leaf 83022322917507) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 54663675) (leaf 1267728283084220669928156954752)) (.fork (leaf 53332555767885) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 67626341195803)) (.fork (leaf 123709085556881) (leaf 29139004497941))) (.fork (.fork (leaf 4506083) (leaf 140204578693311)) (.fork (leaf 70926889607285) (leaf 56875785)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 117110136316053)) (.fork (leaf 69827243729007) (leaf 56154801))) (.fork (.fork (leaf 57662313) (leaf 476665144109)) (.fork (leaf 4342043) (leaf 4276569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 473711993635)) (leaf 55056939)) (.fork (leaf 14844279480323) (leaf 95115071168557))) (.fork (.fork (leaf 110511187370119) (leaf 4211015)) (.fork (leaf 615) (leaf 4211019)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 35736342700049)) (.fork (leaf 136901614297269) (leaf 140204578824415))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4522489)) (.fork (leaf 62129454227497) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473301)) (.fork (leaf 4432411) (leaf 42951385169))) (.fork (.fork (leaf 122) (leaf 133)) (.fork (leaf 4210987) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4309291)) (.fork (leaf 101715094462601) (leaf 112705378295821))) (.fork (.fork (leaf 70927023349823) (leaf 4587991)) (.fork (leaf 110512261111943) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 841863304062557166928214392852)) (leaf 112707257376845)) (.fork (leaf 443643552467) (leaf 4342021))) (.fork (.fork (leaf 106115288719541) (leaf 58384695)) (.fork (leaf 4325759) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 70927023808625)) (.fork (leaf 130) (leaf 451026428647))) (.fork (.fork (leaf 51407077454) (leaf 4456929)) (.fork (leaf 46843117578) (leaf 57629541))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 792339655980340863884071403552)) (.fork (leaf 110511187435657) (leaf 100615985504407))) (.fork (.fork (leaf 4407791) (leaf 35738221977645)) (.fork (leaf 4555247) (leaf 72018481422339)))) (.fork (.fork (.fork (leaf 4243787) (leaf 18143888220177)) (.fork (leaf 4243763) (leaf 4522453))) (.fork (.fork (leaf 48051224604) (leaf 66528440148023)) (.fork (leaf 58383297) (leaf 1105924))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 871577492225609516479219892256)) (leaf 4571547)) (.fork (leaf 70926889607261) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 51809779796) (leaf 475322802985)) (.fork (leaf 940910596906454227163330347068) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 24740957888517)) (.fork (leaf 58399683) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 31339772813353) (leaf 4424081)) (.fork (leaf 4555181) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 473980461859)) (.fork (leaf 123709890896077) (leaf 118210990497927))) (.fork (.fork (leaf 4374827) (leaf 80823165411331)) (.fork (leaf 1015176725534081272640691126410) (leaf 58219437)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1109271653573446052925511303232)) (.fork (leaf 70926084153425) (leaf 4374837))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 53328528777233)) (.fork (leaf 131407277777123) (leaf 137997098901595))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4407779)) (leaf 123709890928845)) (.fork (leaf 56187573) (leaf 53328528793617))) (.fork (.fork (leaf 100616656707719) (leaf 56711925)) (.fork (leaf 54303183) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 4440491) (leaf 62128917192781)) (.fork (leaf 935920755438411884356153589818) (leaf 47830836387863))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 62129856700463)) (.fork (leaf 906244044492244896076461097006) (leaf 643))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 1129071441495734758279361364040)) (.fork (leaf 1158785629363652716749034520660) (leaf 137997233135739))) (.fork (.fork (leaf 4325685) (leaf 55990941)) (.fork (leaf 965653078595662189055595044870) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 5021748)) (.fork (leaf 35737953558581) (leaf 57990033))) (.fork (.fork (leaf 4440475) (leaf 4473271)) (.fork (leaf 445254361817) (leaf 87421711769627))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 138003542139035)) (leaf 1054795642494563965795006758954)) (.fork (leaf 911196409186092210184164016208) (leaf 50467438656))) (.fork (.fork (leaf 62125695672337) (leaf 53746059)) (.fork (leaf 114912724033613) (leaf 4227369)))) (.fork (.fork (.fork (leaf 56728311) (leaf 851768033450220264447797690392)) (.fork (leaf 473577759523) (leaf 101717107974297))) (.fork (.fork (leaf 56548065) (leaf 64328208916533)) (.fork (leaf 140202833862815) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 53582199)) (.fork (leaf 29138736029701) (leaf 123709622395033))) (.fork (.fork (leaf 4571585) (leaf 114912858316945)) (.fork (leaf 58384717) (leaf 577)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4325717)) (.fork (leaf 35738356211759) (leaf 66526963769429))) (.fork (.fork (leaf 4391295) (leaf 5014111)) (.fork (leaf 122608365592731) (leaf 112713163448397))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 119309428007063)) (.fork (leaf 4211071) (leaf 460154348287))) (.fork (.fork (leaf 139104664330421) (leaf 100615582834823)) (.fork (leaf 29140078370853) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 43488321625)) (.fork (leaf 4555201) (leaf 26))) (.fork (.fork (leaf 92918464454791) (leaf 4243757)) (.fork (leaf 4276521) (leaf 18144022454287))))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4301323)) (.fork (leaf 4407711) (leaf 53332555735117))) (.fork (.fork (leaf 70926889525313) (leaf 39192829977)) (.fork (leaf 56171187) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 4563499) (leaf 26941189365777)) (.fork (leaf 56531679) (leaf 118209782145159))) (.fork (.fork (leaf 137997233119323) (leaf 38521659407)) (.fork (leaf 55958169) (leaf 123709085573321))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136904835899561)) (leaf 4596271)) (.fork (leaf 140204578660475) (leaf 4243755))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 681)) (.fork (leaf 72019286728707) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 4268551)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4243813)) (.fork (leaf 136905775440087) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 53331750412365)) (.fork (leaf 31339638497305) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 757673105447744466510940487698)) (.fork (leaf 52229017165851) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 99513654550581)) (.fork (leaf 138003407855771) (leaf 4588003))) (.fork (.fork (leaf 62125695672361) (leaf 84122371432583)) (.fork (leaf 4358525) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 49259331630)) (leaf 103915996749877)) (.fork (leaf 35737416622125) (leaf 123709890863261))) (.fork (.fork (leaf 54352341) (leaf 4473289)) (.fork (leaf 139100905971885) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 106115691372703)) (.fork (leaf 48856629288) (leaf 51132727140421))) (.fork (.fork (leaf 4276601) (leaf 136904298930389)) (.fork (leaf 136904298930377) (leaf 4555261))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 136903762026697)) (.fork (leaf 58384693) (leaf 54712833))) (.fork (.fork (leaf 134702591025205) (leaf 70926889590897)) (.fork (leaf 53332690001951) (leaf 55040553)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 14844413698051)) (.fork (leaf 455456154355) (leaf 443375084243))) (.fork (.fork (leaf 99509896388629) (leaf 54628696190)) (.fork (leaf 461765157637) (leaf 51129505521691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 585)) (leaf 1049843277800734667185996464168)) (.fork (leaf 139103322218653) (leaf 70926889607277))) (.fork (.fork (leaf 57285435) (leaf 43085619283)) (.fork (leaf 139103053652125) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4538825) (leaf 4391281)) (.fork (leaf 53959077) (leaf 85214097530899))) (.fork (.fork (leaf 130307497500845) (leaf 58384765)) (.fork (leaf 639) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1084509830362490931463398277174)) (.fork (leaf 4456905) (leaf 140202699579599))) (.fork (.fork (leaf 95111044505613) (leaf 1188499817268455153417690808416)) (.fork (leaf 48934106603603) (leaf 649)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 172)) (.fork (leaf 871577492225609516479488393248) (leaf 57072417))) (.fork (.fork (leaf 58203051) (leaf 1010224359954776731096469012504)) (.fork (leaf 67627683438675) (leaf 110512261243017))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4473257)) (leaf 70926889394241)) (.fork (leaf 4235779) (leaf 70926084087873))) (.fork (.fork (leaf 94018647187587) (leaf 1158778375661147563935220793428)) (.fork (leaf 645) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 136904835915977)) (.fork (leaf 140204713140347) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 42334217707533) (leaf 4260217)) (.fork (leaf 4588001) (leaf 99509896421429))))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54680061)) (.fork (leaf 121509793800269) (leaf 92919001391241))) (.fork (.fork (leaf 57056031) (leaf 442032743119)) (.fork (leaf 57088803) (leaf 97318389293101)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 112705109794829)) (.fork (leaf 1129071441495703231432567619656) (leaf 66528037642341))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 139104933028021)) (.fork (leaf 70927023743073) (leaf 54499815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 33538661785629)) (leaf 30238650343447)) (.fork (leaf 50601672770) (leaf 4506027))) (.fork (.fork (leaf 42334217805837) (leaf 4522493)) (.fork (leaf 55401045) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 110510650499207)) (.fork (leaf 70927023611969) (leaf 478275953455))) (.fork (.fork (leaf 67626206978075) (leaf 95110776053773)) (.fork (leaf 4587989) (leaf 4473303))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4440493)) (.fork (leaf 4522497) (leaf 43433863553039))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 56498907)) (.fork (leaf 46732801122309) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 48185458718)) (.fork (leaf 1163737994057491022556762914902) (leaf 35736342749209))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 57252663)) (.fork (leaf 454248047345) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 95115071037483)) (leaf 18144022437905)) (.fork (leaf 45636067449) (leaf 112706183602245))) (.fork (.fork (leaf 70927023808577) (leaf 4358465)) (.fork (leaf 99517413531813) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 4407763) (leaf 141304358985919)) (.fork (leaf 4424105) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4243837) (leaf 463107498759)) (.fork (leaf 45631544647683) (leaf 53762445))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 463241732871)) (.fork (leaf 52212482138) (leaf 4391293))) (.fork (.fork (leaf 109411004637315) (leaf 871577492225609515379708264480)) (.fork (leaf 121509793849421) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 4292893) (leaf 4473223)) (.fork (leaf 4342093) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 99515801968661) (leaf 440556167885)) (.fork (leaf 931005867666333555936184696888) (leaf 4260113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 112705378295877)) (leaf 4596271)) (.fork (leaf 4571549) (leaf 116008879808643))) (.fork (.fork (leaf 4325659) (leaf 68725987057741)) (.fork (leaf 141304358772929) (leaf 4440571)))) (.fork (.fork (.fork (leaf 4399639) (leaf 35737416605713)) (.fork (leaf 583) (leaf 441898509007))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4571551)) (.fork (leaf 4530727) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 470758843163)) (.fork (leaf 448207512287) (leaf 4424137))) (.fork (.fork (leaf 49796268086) (leaf 62128917192721)) (.fork (leaf 4489643) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 18144022437911)) (.fork (leaf 1059748007188411278803332268172) (leaf 70926621089889))) (.fork (.fork (leaf 647) (leaf 54319569)) (.fork (leaf 39035280089091) (leaf 4292941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 136901614280857)) (.fork (leaf 127007083520135) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62129856913489) (leaf 130305886822477)) (.fork (leaf 57645927) (leaf 4424089)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 827006209390692394298373619726)) (.fork (leaf 4473315) (leaf 139105067032699))) (.fork (.fork (leaf 4358513) (leaf 4260119)) (.fork (leaf 58384685) (leaf 464584073995))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 97318390243373)) (.fork (leaf 76425118900227) (leaf 4374811))) (.fork (.fork (leaf 44964896879) (leaf 91818415939715)) (.fork (leaf 69823350956063) (leaf 23641312026627)))) (.fork (.fork (.fork (leaf 4260137) (leaf 62129722466349)) (.fork (leaf 1104319288879598739917588643902) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 112705109844037)) (.fork (leaf 653) (leaf 7129))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260252ec335048625a452dc23505b9296652985e694af075c11a82dd067e117c37c4a55871212b419a4a538ffe15824b4c969025925ae4b5808094a31a7c4c0497f812225fa4bec70512f9293e03e879a949b141c1174a4b8c7a0df2524c44302fd291e16c8028948b20342b84a4387fe04d2520c757097528fe0ef85ec947b0cdc0474a3b8f56145a51cc2450ca528de1cb80e2946b0ba401b4a3384e219d2518c3d1022128be396848c945b06e42e14a2b8626018a514c0b90d91289e2148168944b205c2bd4a23853e1a82510c75b0989287e0f285fa943b100c4ba4a1b827625d250cc4c112e9285e2fb8974942b25d419384d6942725d403c84d6927324e44ba4a11887e25d2507c17d12e9283616a8974941700944ba4a09901225d2503c56d12e92816149897494071a6c4ba4a0187fa25d24ffc13312e927f64ba862312ed27ee4ba836512ed27e64ba80b512ed27de4ba842712ed27d64ba816712ed27ce4ba82c312ed27c64ba801312ed27be4ba881512ed27b64ba829d12ed27ae4ba85e109ad27a64ba832f09ad279e3be897493cb138c4ba49e3842225d24f0c59b12ed277e176897693bb00f44bb49db8fba25da4ecc54112ed275e13c897693ab25dc0158204915722ac4bb49d392ee15cc10249d18f5a25da4e7c51912ed27361238976939719544bb49c9873225da4e3c0e512ed27163808976938711644bb49c1831625da4dfc2eb12ed26f64ba857d12ed26ee4ba82a112ed26e63518976936f25dc2028974936b25dc2638974936725dc0f38974936325dc2fe8974935f25d41a18976935b25dc0498974935725dc3db8974935325dc3f28974934f25dc0f08204934b25dc2f8820490ff21fc4bb49a392ee07bc4ba49a1869e25da4cfc09d12ed26763e089769337096c4bb49998cc625da4cbc55302f1265628a83fb087a0734387810a9327193410749918022263615683e492db25b44b487ff005e112c11a824303ae04b42b08970931f1be4295840d1312117c19f898f12d21ffc4b6894503ae04b44c3856104de25c41a68243054a112c1bb81e301d226324c7c23505ba22d4121498d87ba06124c4c6d7128a26224c5c6d713131cdc0c2498792d21ffc46c88d503ae04b42b0896e930b126422f833f116a0b7412149838eb613140fb49818a3625fe0c6897d92fa25fc41d87f292ff23dc47c83b30f8613c413a85c892fb20f43f9497b846a0b7419f4979899e21640f949758f0225d24bbc4eb12eb176c1944973866a23442f3497191a6235c4b7c33512aa179a4b6c7a312d71d2c4b4c7ff0515259e2b1841892cb1a4c20c4963895e10624b0c1d90831257e019841892bb14d420c495b835610624acc419040e054a4abc4190d7e054a4aac419056e054a4a9c46d09ad25460cb84d6929f0624306494d8ce218324a5c3cb0c19252630e860c928f162430649458c1a07d41ae4943883205b4054494188320b1c054493f8832005c054493d8832206c054493b8c1a186415949398f2e135a49bc3a109ad24d638384d69267118426b493185be135a497c4d700620812496c4d70cda0812495c4d707820812494c4d702060812493c4d708fe0812492c4d700b60812491c3db015124861a580a8923f02a41d686ba923b02a40cc86ba923702a43f586ba923302a430f82b2922f15d426b4915852a135a489c69d09ad244615981370151243e05d82b2921b1b34159490b885a0aca484c16f0565241e16482b2920b00641594903903a0aca480c57f056523fe15182b291fb1a9415948fb8566010c00048f98566152c00048f7856609fc00048f58722054a479c0d702a523c6171815291df14e40a948ed84da054a475c06102a523a63bc815291cf082c0a948e58c2e054a471c36302a523860a988310831237e0a9859108312376155815291b7054c3b5841891b3054c0fd841891af054c1aa841891ab054c3e5841891a7054c132841891a3054c3358418919f054c33c835c919b054c1eb835c9197054c39a835c91930c8c10248c780e60812462c7930409230e27f8204918308a410248bf8c72081245ec4cd06b922ee0f8835c917318041ae48b786ba11c430648b586ba074430648b382a603ac35d48b182a61c2435d48af82a6118c35d48ad82a6063c35d48ab901e0812454c11b0409229e39c8204914b127c10248a3838e0812450c5d10409227e1908204913b1e34102489b89f6081244cc2270409225e31a8204912b081402f84d6912708143bb84d691231374102488f840a184c26b488d840a0d8426b488b840a02b426b4889840a107426b4887840a055c26b4885840a20bc26b4883840a163c26b4881840a028c26b487f8676081243ec4090d7521ee09e86ba90f31d7c35d487789921aea43ac3470d7521ce04a86ba90e31eec35d486f8a4a1aea436c7e70d7521ae14086ba90d31aec2ea80a890cf1aec03880a890cb1aec3c880a890c713f435d48618d760324054485f8d7610e4054485d8d762014054485b8d761a5c05448598d760fe405448578d760ebc00048558d7603d400048538d761c540004851821e0812427c72b040921362458204909706dc102484986220812423c0010efe1aea422c00109ce1aea421c00104261aea420c3df000120fe000844d056520f60008307056520ee0008059056520e600087730565) (ReplayFast.packedGroup 6 0x1d043714b8b945e01340e98472971328ac3284b75955a170422a8b74970f0ab42f54b858dca226459d4b8387921b8c2d785d89223162c41682cd0c8a1af422789311222220420d4b7b9222106a548c4f1152220ec3f94abd8c0a199c1828abc92d3048c4c2c19b15872b0c04d82a5130a08d44b4837716f61262553caa70d892e06152834c955b1b145568a5e96ff153c5bec077132710f45a4c3fb0a2a2dde5bb830f169126260868b7996f2262452b899296f7295c1374b7995a226225bbc2e711f6083a4b8c57912e20e225bac8fb041d2dce41d87f296e3225c514887f0eb2270423c4b6f949a07fa5b6ca2f099526161bb89850df12d1651489e914422d143584b6b89ca0aa252bc8db11b2235452b4a51907a20ec2a882370392218a4bfc97f03e525e651281ca96bf22dc4d289b116bd2a564e980cf1132067a545c8fb041e11542e08a25028a2a2c54a872f054d297e0a2891f123a0e0c52f8a5112f12da617c837096cf22644e9869505f218b40cf8b2996520c72552c0b31549246651d86c112312d96432819296c7175c4f9879496c31f642484b5f8d5e26bc0ae899707ea088a5aec7a50b7622425adc47b07752d661dd847b0cc92d5e33087ec96ab17643714b5390fe06924b5c96b04852d0e5148b42931312641bb82a50136066c091822b004612e437e864d0bd2083c2b5898906f61034252852b05f5295e52b8af792f629624b8c97115ed2d462e682fc969f11540da4b4d8fee177a4b9c8b7145226943fc80ff0f4a1b642c38997136e1aba557caaf0951240e3f4890308d5296e49c8a2f0d59261e46d898714b6090a529c05313621a2a4b4c95912ae075c4b48a5312e52d2e51080e10c561a0a556c0b315592d2655386c494db22a43158a6c968f0e7c1604b4594ce1ada5a1c67715012d061ac89f50ed92cfe514867716712cee51789d316752cf632484df01b12cee36789c908e52ce64f486b714ce260a53ec2bb14fa260a546ca8d03052cde394861a966b075c2854b3382621a343b74b319272132c07b86ac965f094c4158946965b24e418f868502852af6093879e931f0ab435a499384de2b0c0cd81230456008c25c86fd132617a44c78abc92f7255419a897b04852cae17e8b298b9a0972593c20d16361fa4592cad30d012c8e1a883b896430e0c52884ce963f008427087e8950728bc49c83e106d22a0a57dc13115f52b4637c845f15a20cfa563c351158e0a9a58ec2cd01192b464ac8ad096372794387850095a32b4446888d30bce090c529893b85ba075c11a4ad195a224ea58cc70f15712c5e4ef8832962b0e2419884ad0d1e25ca589c65b0f292c462d081c0961f17640654b0d846e002446e4b0b8dae1032584c939145e1ab2583ca3d10652c16203815a96070f3c30d4ac19582083a580c4a50c7606ca566cacd0df12a0e1f48a8309952bfe362862108252bf6043833512d2142a57dc23f00892be61c485e70d1e0cc257bc3f303ae08d416e824295cf295c24c8377054a14ac1a6840d04de1b5c57385ce919b28f44664aa7884a2a9a552c14915492a8e38c8aa292db25b400e498183aa2602561cac303d92aa655483dc95eb149c15681a095c72b8c3754af38f66204c1214a8b9516170422a88fb041d2bc610784550b812bbe50a895314361bbc543823915db0ab42294aeb873e000a574c32d059a0c0a573c957066a090c37c84ad0b420e2440987b295830bec5604ae587ce18ea571c5e70d1e178a466c8cb119a0012570c09715bf03ec15a4add94762462545ca8b13012b6e156852695a3235c4ab8959066a179c56886f892e30fcc19884ad0d1e25c24b7c389066212b4347896e946b28d42d64ad9855a1e3a52bca5704852b5e1198576927724ec1214ad587ce0dea546c6450b652a564c08a9512fa2a343014ad383d21ef2568ca5308be12b419f83890af12b3e2d085ce959b0cfc22f4a8995121d9a565ca150ddd2a365408a8d054d2a064f48a80959301442544ac781fa2b16028874692ef28ac4bb49758f7e1fb24bbc3150b8a25dc0768974958720844b6c221022e2aa6554896d03c52ae6044869915721b8a560c4a501be0dec55fc56b0bd12ac655884a8957b15ac17d8abb894a0dea4c5c98b0d5200d24b5c2dd12d6021a55cc7410216083455a4ab7880e153255ac7d313fa14da559c6050ccd2ac602886c501fa18842098350955f0d4407e80509277255c19a897b8df225a44bd845e95172a2c0ea4919923224ec4a08158955b1d9c555c5df014211dc3fb4aa981d21be2553c4d1154b1f1c0d18aa38ab20cac4c04aa1880e055254fc9e9029d2a76362815f0c421aca54dc8df06152a6636888890435240620b890104012a5e0928871039d2a563d7840107062a4e2ef86c50fee02cc23b876701412a4647b83b2951f116c2f781f2951b0754545c7f708ee02843b38a8981661b12533ca67106d2a1e51e820d0e1e27940834a85856a29f40a34a83857603ec38b4a81941a1ada53fc9d3043218dc1804a7d8eba0592538ca710cb129ee156883694f319143d84a7782ea1b543dc85b307d129d6166832c94e71d7415d4a718f6219144164a6f880e108a536c55f039d29ae12b8a698c8a060a533c2ad00212996160839f0015298e41b82ad104529863d7845a94bf25fc2008383028926060a286e70272)) (q (ReplayFast.packedGroup 6 0x1f225cfc9a708f620945cf49a9935211ec2d285469597237c07d87a7159534061cf860f16f533fe4d4809f0e1a151a67ec881013e052c3e44cfb93521e64232854699f322043cc87690f912f6e432841f043e2f6a67bc2cd0d7a2dea67ac9a90a2201042a34cf3910214441a987c899e3269c2438587173d33be4d4848705e6151a676c881090e181c3e44ceb91be19141c68aca99d319140558b7a99cf219432286d517b533964d3815d173d338e4d38151173d33864d481910a8d337e44081f90f91337646f80831595336e46f850f159533661af8b7a99af21943188bda99ab21940608bda99a721941ba8bda96c728942e383cd16c52a1649a8a29141e24544f48a210a7a0ef43708a8504012cce4f48a2907a62cca596ca2f16592bbe46f84ed15dd334652483aa999f21fc51485b4999b21fc51487f894ff229c5178a7e946b22cc51a4ccb9466061a429ca2310a61b0a664c9d3145e0132663c9d3145e0c02662c87f14521fe2661c87f145211e2660c9d3145e067a65fc9d3145e11ca65eca49003532ee5138444997328b417f4cb7945e24e40a14cb593d228a435b4a9f94522a7a4c0c9e914521dba480ca2913d22402562ca2913d2080242bca2913d2105a51dca3b10ae1f324c4c6c502be2624272858c954b1b14552815e96d71b144c48b6a97f7209c1538bfb15892c8e41382a716462602564c82717f62b225a6c82716462d32551c82701422a8a559c2a715660c141f54cb3854e2604050847695af051456b84ce96432c840a24abd957a0512658c14504660a5a5a7c14507061002587c1f30c0612f41ce497d83e6180c2f7897c927724ec1214ae584860a6c1264b7d84de0f245be87bf009125b6137803512da0d325c0c26f06ee2e024bac97504dd2dfe5bf825904dd261608581b3130a2b924c9c993039a042a56ac10b130a2b524b4c9690a0606ca5a4c1b3161e2d22553c20f0c362d3c5534abf841e2afc06f4caf805a133a571cae306692cd659a808695872b0c23783c8995b16bc1e44b118df22c440c24acf959e1be2655c6f9007e01b2654c73703092aa65548184994f00d41bb858296f300d436b86a896072de458148918b9a121444849978b9a0de44cb4ca58b9a0c72651c5cd0cd126e623d82c51371328623d80c3132d327e23d81a6993b11ec3f14c9b88f6077264cc47b0361251e07d8421128d24c607d838b1261325e07d8520992b03ec41a4c93873e058c4a34c91873e03544984bc3873e1e145e14c8f855a0afc4a34c8d855a13bc5e14c8b855a1852644c09f0d9626e2643c09f020a2242431c09f0cfe218a5b2c09f04aa2d92642c09f0446265a641c09f0f89320604f853098ff027c0ce4c7d8f321c844484a9b8f320f1c54d4c7b8f3206fa63cc7990a5d31de3cc826098eb107c321893097c7107c2cf8be29243107c205892098e7107c3aa495b859a120c4ad4c71859a0e5406e4c6f859a09ec5f14c6d859a18a45e14c6b859a05ca634c2cd015d319e16683b09733144411d8b9898cb14440e4886298c7144414c4c618a221c4a62fc5110a253176288830c98b714443044c598a2210d246ec4870572237262bc487002a26e262ac4870946218a629c487035e2a6a628c4870e222d92627c4870db2265a626c4870c21312e24381fc9893121c2a14c47890e03ca622c60306720e725b0c6030f5e25f2548c7c30a5a2d845484c438c8a1c7c4ad4c418c8a003c4a34c3f8c8a113c4984c3d8c8a07ac4904c3b83b62e6261cc333173130de3378a9a986b1c8c54d4c3382122a6a618c5bd153530be2cb8a9a985b02c446e4c2b82d626e2614c8191371309e13389b8984b06b44484c2386122242610c3bf1121307e0778b64983b0ea45b24c1b8cba2d9260cc46916c9305e23e8b64982b1cf44314c13823e218a608c3e310c5303e3198996981b015c4cb4c0b84d2256a604c3c312b5301e3638946980b1bb44984c038fc22f8a600c14112412ffe0bb876297fb1a640444bfb8c0a097a4c0c7f7130125ce5108527068a00442084b5f96be25ca541ca4515052c4e5128b12967b289459e4a9794422a5a58bca450fe92c6e5128b1a947b28f458b4bf9947a00125fbca45009d2fd65228286946f28dc1c24bf3946e18fa5f8ca250f512fbe510841097db28843b24beb94421ac25f4ca4109352f9e52081c297cb290408c4be390ce19f25f0ca210d0528ae51586fe97bf28ac22b4a4d949a0fba5eeca3d07892f6e509817497b329343054bd7947a041a5eaca3d04d52f4e522855697a329143434bcf944a0c925e6ca2500e92f2e52283e8979329143fa4a3f947e1b725e3ca3f059d2f165128500978720fc1b54bc1949a1ff25dfca4d09a92ef652680a6977729144054bb9944a03625dbca2504792ed652284409767291416b4bb1949a0a225d7ca4d0ab92eb651b833c9757293c1784ba9949e1c2a5d3ca4f0b452e96522856e974729140134ba19442073a5cfc8b70d5d2e765108742973728840924b9991c2191a5cbca37097d2e5651b85f4972728840a34b8b93a62e2a5b6c93916d92a565178a9496cb22ac5b24b5394522d4a584ca0916112cc65178b30950328a45404ab5947a2ad25a0ca4d16812e465128b62932f26944cb4a9b93aa2a6a529ca4d14a52d0e49a8b4295cf22d45734b8f927228245b64b8d8216) (q (ReplayFast.packedGroup 6 0x397663f807a9cb728e43448e069a133424530488d939a225c4cd89a5107a20e40d4810117e22ee46628b710ef6214c39285bf19f6392445e8c57111a303272cce0d12ea2a4c52f4e5791362124070842f17c136de44d88491b6d232e46588cf18ad377e48a83bd0a7a377c5c94857940e215a72accef18ad394e4b88acc9ca3189c6ec485790ae342a727ccb510af092442b4dd993062ce46ec882c9c9b0ef4503853d1671358e17a8d629c97370c5e44e4991763312723cbb917e21dec4294e45940e2d1245cc9cd117233124e1c9c3081e2fc259dc0e10dca2cea721c91713ce1e0c6734e41939a2dc42078c770ea22fc26bec6cf081e27246be8cbe9c7f33145f88bb9148e1aac5208e3d808a192c5be4e379c6e2faa5acc9c7112e2dc45ac8d049c77245413189829c7324547198e37968e28240058a5a9c6b295400f8b349c670ef44c14e318e1e0834481490d887624340224e2f95e2388e7118b609c5b23fc5e74e2b90b22bc47104e29922e0c5c4a989319262335a704c9170c4e1c747044d2f9a5e3852713ca931c2938965308e239a5e2d3a710ca931641387e5448cb29c3b04bc57c4e1b937e341270cc101181a33145188a470fd12f4e5e8824b17a5385e4b88203119a2c1c4ed896a98db225c6ac8a27195208fc6364c279196233c6134e15969e25fa6f6ca0d1bd9384e65f8e118b323302707c5c716c626445f54d4795e22a445308a8915562d3a548cd47152138365498d229c172bc45444d3b801a34ea704ca450cb6278c53b4e07960238163278b9a9c07231c6714e0194d22ad2648cc911a0322046804a998cee2b1269ec8c71a7929f655b8b1a971f24dc5c7827314f9294e52988f1153137fe4e68cc29bfb228c0428cc49bf72d1c66d4df9932e30726fbc3f705a22c326fac3f705f202fa6f9c3e1188537c618f83e1162937be67382569b3b25c46ce8a5c9bdb19dc5a24deb927a24fc5fa4de98c9e16ac5ca4de790a222646648cc7136226bc0678b6518322c346f2c8c9186d378e63c8c1a9a7f130c42889b1135e34fc60d4de1939232fa6efca67196925be1f9817b0d2a25ba6eec6771501376e1f988a719922e2c0bd896e9a2b24ec14784371a2937664f98ce691a324ec27c849d11a1375e10a8ba29bab263468f4dd388ce11aa6e8ca1719d5373e4fa8b6c9b9b2f6c1c74dcb8a3e30ba6e4c64f1739371e28f88c91006371a5d6c215175937066e0893a9b8f275c6174dc59186130c6dfc9d71b7d370e53783b69b8308940e288d0951b2a3455a4db190a236c26dfc567185d36f656981949b772bd45e54db9940e2db26dbc0e117c136d61fb82d11b1936ce44c89c9199136c64cf85f9182d36be1d18b069b5b1c3c5c64999933236426d5cae10b5136a64d78c0c9b4f0fdc16886df1a2d36962d580be9b47230c1b84da18986366a6cfc3411b3b277c6174d9b9332214460b4d99927623464688a5c9b2f2b5c42c8d529b2b2bf459a88d191a229626c9c811161e311442c8cae9b2321443da8c169b1f22643728cc69b1b296452a4d8b918610c26c4c8c30b560dc26c3ca6b032936164258a969b070fcc21b828f12dd36060068d3a9aff32c457f8aae9623226c5bdc0e1173931d663a8881083e13645bd494597fe25145884d7d97e2326c3324d7b88561a245fb4d79916a25ec24c4d7794ae12626bac8a3114e2c0c5634d7384ee0c6c5fb4d4f942e13b439d8ceb1a9d35c642e885f15ae25fa6b7c2db19812c0e5818afe92c7259c4b18bf49adb247c4ad4949969e2c845b0891b0f0e25fa57bc69502f62bda538c1bb126a098c48a88fb1672260c3468907105a00446208a7b14e225245624a719442250c49e8951122a098c53886b09ad706ec3978c45152128ee424881f152d2f9e5838bf917ce0d5c13e8c5b14752f9e5838bf906ae2f9a6b4c9791acf263466a4d6595ae25fa6b1c42b0e3a08340ca8ab50c962b726b0cb4f1642265648d897e96ef26545bb4d279962349a6afcaf3159d357606d8b489a63277c6984bb389d22eca6adc9c9177135664e38cc29aaf33cc0358b5c9aab245c6734d5399622a3a6a8c8c31841353e20a8b6e9a9b32bc5474d45996235126a5ca0f120135265908b4f10b225fa6a2c97d1a8a2d826a3c83d0fe5351642c8ad696ff2d5c5bf8b5517fa2dd26a1c6f719c535063e788c90a3e0f5461789b1199134fe2618a9a9a7b27846714d3b909e34e64d08c0c9a6f0b4461749778eb225da58ac3f3162934d652a88d714b134ce5548ca69a632fe451e8357147534be5448aaa947f192c51f4d2d959e34ae68388db15e534a6658885f10ba349e5b0897d12362b5a692c8b3115a230c1ec4d2390be2c8442e891b169e25fa690c8fb15e1347e4f18bc49a3b23ec6204d159a2a297268dc85d12fe217c47d8abf15ae12245584d1390be2d8456b88fb155e2afc6894d1991b2235468bcb3515fa34564aa8a589a13342456b4a9191f22a42689c48915fd34464a889109a1f0e041e68b3f97d626444bc4a8193c624d448b8a81167e165424a8ce69a1b245c50989511222241c5f54d0b940e32d2684ccb112362a3a683c8d911aa0fcc4b74b278e1e2c9a53bc865142629da59dc4931442229459d8b2b0d052ce649a8a2916712cfe49a8a0d167d34164e98a2f05b611ca57dc3d315f5340e44085cd09a6) (ReplayFast.packedGroup 6 0x3a4e1b68e1a9d2f295c568897516aa2ff474a8af115122aac5a78e2b12fe3a1c5308e971512394c7498aa29d2f2a442e38d3515462d545fe8af115122aac5a787f31ca60404715897f0b8e237c5538a8915561fcc4d28e53112e274c59089c70f9e1b946608e8b12aa309c74c4d3593c624dc57b8e2891bf278c4d0899316e2390c55281211d1f280c7474e2994122cc257bc917001616145a38ce7092a260a74aca5715a225d45aa8bfd15e22a2474a8aa29c2f2f8443c8cbe9d2b295c568897516aa2ff45788a8915562d3c53087f3134a394c7438e9512360f3470a88ab133a3a6c5488e17126a24dc6598aa7138e309c57b4e179d2a3a1c52b8ad112ea2d545fe8af115122aac5a78a611ca60f3448d8e151d362a441c085c7122a1fcc4ce8beb1c1e0044520898d1c2e295c568897516aa2ff45788a8915562d3c5308e951d0e394c1e6891b1c2a3a6c54883810b8e24545f5816514e600444c68e0f14821fcc4ce889710de38a4520899d14ae2b444ba8a0911be25e2714caa71d1638a472987cf13de27c45018aa512220b6c4a98d35198138a646f89789c2f32cc506897913ca264c56685f9001a2a1470b4af7959a24ec72987cf14b22bdc54a48df93ca264c56685f9001a148c70b486f95e227044e38aa5154e129c5844e9b94ae2b444ba87f3133a213c2dc889b1a7630345bb8a31103e2e6c089864f17222d246ae8dbd8d020fb46de4e9594ae2b444ba8b5517fa2bc45448aab169e29847438e2b12fe3a5454885c71d363a1c52b8ad112ea2d545fe8af115122aac5a78e2b12fe298474a8a911d16278c5908e530f9e225c437892b126e2a9c37289c71982237c69a486f912e3a1c52b8ad112ea2d545fe8af115122aac5a78e2b12fe298474a8a911d16278c5908e530f9e21bc52b8ad112ea171c4f187f31ca604045048d3b16e2264c5528e430a7604844bc486f954e1b944e38cbf198221bc5278e291d2e245c4f18a5715a2171c72985331c6600444c68979178a1f5429d852316fa2a946ca85f312ed3a6e70f89e9141a24d46804d359d32234c69a4e9982f62bdc52a4acb8b8e278c6698ce7168e04845f78cd7920a25e246fca4f122e237c18b8cd7018e1a545658a171a2d3a5e5088d95025e007c6c649fb8f063752714c91712a60c5c7148cd713f62b2a74ace8714ae2b444ba8b5517fa2bc45448aab1642394c3f9884f0b723a4c70f8e9512662a9c1b6812916213a567438a5715a225d45aa8bfd15e22a245558b4f1ca63a4c70f872f141a27a4715897f1a03245c4f18a131c522a2c01d8c7518152a2e4f18cd719ce2b7c0908a8b121625e2498c91713c612543998cd31a0224c2714c91714260c5c7148d0119a53a4e5448aab164216e452b8ad112ea1fcc44d8a3b109e04045128d3b181a2a5c5b88993135e28e45528cc51406291c0898b269d2328242e38e391c66162c0088c67131a32e4747c53b12f13a361b68b109d0f3a1c52b8ad112ea2d545fe8af115122a8a48cc82d14d2162c6348bdd12322f5a6cdc99b109e13cc606862f182d3a264508a3a9d0f295c568897516aa2ff47438af115122aac5a78a6116c21fcc4d2899b159a25c44ca8a91122a123c1de8e891236219c1c08e151b3622ac6598935172605945398e8d1d1d3a2652b8ad112ea2d545fe8af115122aac5668e8912e13a1e52b8ad112ea2d545fe8e871d222c545788a8915562d3c5308b610fe626545488915091e0ef4749891b070238546cd8cb3126a2a145c98d950022274453d8b150d721f3c461889d1b8a295452c82f9096618b454a8a471bf62a9a749cb5517fa2d3c53087f3132a2a4424789150f9e38ac590897f170a2a9c49b8e33105a390c69d89929d2315e45664e8f954e27244a48da1184e25ea746c935140e2cc2745c579159937ee50389009b372bc45448aab1236385448a899b109e04045b88c0d154a18bc6cd878717de2a9c0b2893713fe129c5398a5a9d132d545fe8b4f14c21fcc4ca8a91091e24543e78e2b164225fc5c28aa7126e38cc4168e431a76264a4cac99b0b72212c44d89949d0f295c568897516aa2ff45788a8915562d3c7438b60932b303472b881f16422e8448d84f31c293a1e52b8ad112ea2d545fe8af115122aac5a78a610fe6254c50a8e87113a213c5a781291ca616e472b8ba1164213cc4ca4e879522245472987cf091e0ef4743891b0702385474489a51186213c44e88ab18421ae408089151336254c4e68cc31a7630341708993103e13b450d80bf149e37ea744ccb313d224d44888b929bf737ec5f74e87969e123c48a8953142a38ac590897f170a0c5c55389371c663a16416891113f2339a740c9c11d0124c650989e3122e24c2741c3691ba13a063ac8b529cff320c03d494f929e28aa73ec1bd0432359273dc36d0632359273cc62b0b96315255ecb6b157939de0b08c4e9c0f226c51c83ed1c0d39d64d98c4e9ce718ac2e58d649a9b02f40338d4c9ce32744737cbb90ef62fc2736c95912ae2c54735cb5716f22b3c45a8af29c230b6c7088d049cd327845fc4e6795ba2f52732c9170c4e37526f4cb010aa2318c6f44dd593c6375466a4e6394c2398442e885915fe25d4557891f15ad3986730897510be2bfc5578d089cc324745588d529cbf22642a885b118ba31e46828852963f0f4c58f8afb1a39)))) (q (q (ReplayFast.packedGroup 6 0x38cc0958add8b1605946338a731972296a759c7f31d6614ac17d8abb157e2b745958bfd16aa14ac17d8abb157e12247318a911c8e226c42e8bfd16aa25d429582fb15762afc2448aff155e250c4a0893f127a39644ce885110ca044c74d8e7b0b962cdc7368a090252196c61387ef1c0a2e6c5808a1f01b61fec5f98ae917913a6e44d8df89657122457f8859169a2c8256ece2b1d65309e63a8c27171a29f653e838e9d77036c5f94c2798ea313c5c68a310e1e2ad2723cb550a560bec55d8abf0912398c5488aff155e21946a2889b09e637e274ac1130cb62e426fcc99d10a237e45d087ef189e18bc6284eb9989e03fa6fcc99d10a205c440f8df89d671fcc7598bfd16aa14ac17d8abb157e12247318a911d72348c57f8b4d10be14ac17d8abb157e122457f8aaf15ae346c74a8b611c8e0bec6138bfc9d733acc5fe8b550a560bec55d8abf091225d448e897f15fe2abc56b8eb917fa2d544ba852b05f62aec55f848915fe297c5a68bfd16aa14ac17d8abb157e12247318a91109e226c75d8bfd16aa14ac17d8abb157e12247318a9112ea2bfc52f8aab128224f44278e590b621fbc63c8c75171a2b743f78c750b6231dc2448b2b16e22cdc74d8a9c95bb2b1c56e8b371b3a26bc15e8c4e9d7704a454b4eb997fa2d544ba891d12fe122457f8aaf15ae297c6a28b4d17fa2d542448e631522266c4278e570fde0af46274eb7909e268465087df118e0f625ebcbdb071e2f5a613c84f1c0a2c0406d811313c622b445889171c0e0af44478b8d0e1e08343c1819517b60d22447c84f1342265c26d89e117f127ee38789fa910b213c4d08ca10fbe0f64442888f184d391e5fe852b05f62aec55f848915fe348c3f78e47158e31d45fe8b8d117328340898b1b1c860482723c7ef0b6231dc08989e30912348c5558b7118ea2a745c68a030a761c3c5e68e4302413a5629582fb15762afc2448aff1a462d345fe852b05f62aec55f848915fe34b469188db11b2235445988ad10be3a5429582fb16aa2aec55f8e5916ae2ffc723889b1336213c15e8c4f194203fc3ef88b902520f62723cac71c8e124c3988b371d6e2de2723c52b05f6213c44d899b16aa2aec55f88391cb22d5c5ff8ba10e922de440f8c4f076a17942df8eb7166e272470d8e469d6f3ad45718ae519553ad64998a0707c23aac0058b6c90df2dc47234e959336213c3f782bd189d340638e865b17913a6632d8bc896332ff458c8b8c95bb24cc3978a0d1d561a0458d4e9b8a7628245fe8b8d13ca044c3878bcd024229a455c4eb39d663a6c3f98add15221fcc5788d2f16ea38344ba8e991a022a245554d0194122dd44ba87f3164234046f68a09122e226c4278e95152e28e40b880d10226357474589a110dd340670f89e90e5e24cc6804e99954e3a2470f8e991d253ace5788e9e9d630d240228afb1d5f00846034ead8e922e72755caeb166624040108c929d5331d407f8b709d4f296c752c00b10462bac59989010042323a751caf11d3d373648b89e30f0637345434ea181f2097467988909d3f2a245514e9d922e21ba4bbc7ef18ea2c6c4c94c75909e00344d08c4e9c0b226c0688e049a1b2c6c592cb2503292946599898a9d273834749884f0b621fbc63c8c4f135e36745284e939b6e2c845448aaa964f196c7324db786da36da6cec89b0dca37161b68cbe9d331cbc5068917001a2ddc4c987831ba93a265958b2115122aaa595c9c711361b941b68cbf165636da4bdc97b138e226c372836d1d122cac65f497b96422a245554c27909e269460788c718f921be4c98b7713f53a2e089891713c6213c607899718ee136c5b88aa50a7625e4340812115a6390c673899304ee06542d48a41148e2c1c4d88cc49d2b16c43f78c77189e044c46f4ded9412245c006899316ee044c4fd4e9b95e2389256ecadd1d0e2bc47118a9115e23a6c5448aaa9d372c844cd884f1cae1fbc15e8c4e9ca7213c4d2883b043a28ec2d88cf918f92b765788a8915452f765eb8bdd09422b72743caf11c4933664408cd89d2f16e44288c170d4e2e8252bca5715a225d45aa8bfd15e22a245518e971d0e295c568897516aa2ff45788a8915562d3c5308e531d362a441c085c7122a37b474b8e8714ae2b444ba8b5517fa3a545788a8915562d3c5308e531d362a442e387f3123638544ce88ab0d721f3c080884f134a3a2c4aa8a25112e2b344378937154e271c4618c27184225ec74c84c31b8a33046ce896b0fa21bc44c98a1116a602fc5238a39164d21be5aa8bfd15e22a2455583810b8e24543f9891b1c2a26744558e53040626945f58e0f02ca2904539886f184e25ec2618e93159a28446e2896a9d27343c4f28993001a28f26f6ccb313d2283449a8ded1a1e2fac34689f71503162c6888b2e9d372aac48d8e15079a3a6c5514e9794ae2b444ba8b5517fa2bc45448aab169e29847438e2b12fe284c48b8e971c3e27a4506872f1502295c568897516aa2ff45788a891546295c568897516aa2ff45788e971c3e2a245558b211ca616e43f9884f1d2624cc553836d02522c42749c89b1d0e295c568897516aa2ff474a8af115122aac5a78e971c3e1cbc50689e91c5625fc48b89e314262c8472987cf151600ec6488681001625e4714853b154e3a4c5524a81952224d45408a8b0d1a343401d8c75180d) (ReplayFast.packedGroup 6 0x33764bf8aff155e351472b8ad69cab2d545fe8af11d3e39545aa8bfd19ba38bc7158af11a5e21bc4bd8d2f0b8e040446f8e1a92f724c470f4e1b909e0af46064e218dca388272acb5517fa2bc474f8b5517fa38ac7438a9115e234bc66e8e2f1c1a2dfc4378a571caa2a9c4f187cf0b72044c70d884f0202237c4bd8c0c9c37387c5068b271c360db45908a891555386e50681131136213c70d8dc9154a357429d8e8f02561a045758bc31666287c5ce87491315372644d80d11b9139566978a09022634ec74e4cdd96aa2ff45788e9f16aa2ff47438af110de337454887cf1caa38ac5788e0d1a5e2dd46138b2b1c3d395672a8aa699bb2d545fe8af11d3e2d545fe8af10b72395c5908a89155521be3f988b510de337442c8b210a560bec55d8abf09122bfc5a6486f90de337442e8eb31c562ff45aa8975127a24fc48a8e6d04c638e2736ceb3109e14ac17d8abb157e33744ce886f10b22c845558a891c562ff45aa885d12ea2dfc5ff8cab15ca255c2448aff155e219473687b51d2239f271fc937127238fa73ecb371cfa3afc62883b51bcd21be66e852b05f62aec55f848910ca21645908eb310de2bfc5578d45169a21744ba8b7f17fe32ac57289570a560bec55d8abf09122bfc72c899d109e269441e848f1d92267442780670f6a3b1c60e4ec99cda3b241318915128624f442789371c7a20b47628a79158e225c44a8659118628c47614ec9966e1e1c7648ec704b921be66e8b5517fa38aa64ccb5b1936326441c89cd10dd3a165328a5a97b724dc48a848f1d4e38cc563882d02ca225c539889514b627c461f4ec9913227244558b8b1b66386c57184c311c6307c4d489b89d3724242d44cdd8a560bec55d8abf091222d466e8e9b1a462bfc5a64e9b9d362ff45aa88b519ba14ac17d8abb157e12244ba8a5f15fe2d3266eceb31d362ff45aa852b05f62aec66e85c716ae2ffc76488d511b2346c655891313c62b94571831719a6339c5ed8b47074a0ef47428bef120a359a742c31712a6244c74283bd159627d45088baa9d93337474d8bfd16aa3acc4ba893d127e3b2448a82631c713b2674d8bfd16aa25d448e897f0a560bec55d8abf09122bfc5578ad716ae2ffc6558ae512ae250c4a0893f127a3acc66e85c71cb239b47648eb31d362ff45aa89751d223372764cb37113239f475f8d8f01f2097463c8c63194a141448a8ec9172a2fbc2c5882d14ea29a45fe8b190746375c75d4e398b8e196c5e48475076e2d1c55b8bef120a3a5271fc9151c7d3a4648a8937141224e44ab85c71d2238e41de8e33171e27e44f6858b02ca29bc6888b1d18ce325c6038cb900aa2ea429d864114553ae675c8b7099bb3a6c5fe8b550a560bec55d8abf091239647598cdd1d362ff45aa852b05f62aec5ab8bff1d6622c445688d511b2236c6838d1b1a2632ac4898ae515c62f5c29582fb15762afc5fe8b551cb212247428b371226284c57f8d23091e254c7658ac713d224d44888e3297af2ba44478b8d042e279c50d820d05ea2f5a66ec975123a25fc57f8aaf15ae351466e852b05f62aec5fe8b5512ea297c55f848915fe123c49f893d14e224dc49c852b05f62aec5fe8b5512ea297c55f848915fe123c48a8dc3017a14ac5fe8b5512ea297c247899b1556250449f89cd147e39041de8b3d153a38f456c8cac9b8738fc5634a719cda29c449b899b139a28fc59e80a51482370a538cac7140e29c266ecb37170a3b1c12e4dc39c7a370c58b4e3f9c7e3b144838bea95b32b64008488f801a223a765c1151d953a1624789371226284c719831712a63a125d5cbab19b93b3e28f8de49d9b2e4c757c01114de29ec54f81311d5d232e12e8ca316e2232a51fc99b109e12d415e8996995b29044008cad0df628fa765c8991392274c5ac88cb0c6e36ca764ca390ab62c044618da49d8f266c42782bd132d3b16503893913d2162c0088d1114f62cbc3468cb49d773aec5804b95943e08c45808447042a375c3b0851f172a03c45714895909e225415e8ec387262d7a74dce9b15e23a7a661c9c9113e330a574cd5f16f13a6e74d8af11a5e3acc5ba8e0d12ea24c45748e1e9d8309dc0ca4ebf851e10dc5714ea9918612ac05f4dd7888e375a498c9131426171c4f48935141a24c45658e3300762442574c9130b8e2bc45ba8ae9077a2fbc4848ebd13ea280c6e68aa51d52264a75ec3bd112e244c2e38acb1d3a290c00689a11d15359e4f18e950c4e359a574c9e30b1620b40088ce7131a3a3c5528b7101fe31d44c9806512b53a9e5038ea695bb24d45508a7b1d6200444848b92984f244c7264e9b9c5e3a6c5ba8af11d66309c6978913142624dc56e8d2f1c1a2caa56ece1f0376281c56e8e3e984f2a9c367894915122aaa71ec9151305393e0958a011c9d2b76095890715ba2faa595cb2b112e24dc24789cd1226266c4ba83bd1c6620b40088e4315b6264c63a80ff0bca331459e8a4714821a4471e4e9b9d363aca71fca0713d224dc6858b3914f61ccc66c8c049d372bc4697899b16ea38344278e9b1226393471f8e1e9d372a9c72a825d057a265a72acb8515262c82465c99b134a20f412e83b51946232c7248e549c7f225c5958937091e244c4cd8975139a0ef4719882d0022390c56d899318ea03fc2f28e3e96572c845448aaa9c9b24dc2478a071c9a)) (q (ReplayFast.packedGroup 6 0x391c48f8cdd17fa2d544ba8d230a560bec55d8abf09122bfc72c8d0d158e213c5a6889b16ae302415e8df29813281c49988ad115e34ac755800b181204a45b68eb5149e25743988e5d17412a0e69383cd164a2a0c75587490d0237a44bc8ec1134629426f0c42b05ea039c0ca8af51791397672e8ba29a1b213c45788b309122bfc6918b4d1466226c557885d115a22c44338d0d1136213c4d28867133627346de8de31bc22d545ab889b1336391442788db1bc6381458080e71c0e236446a88b3115a2ffc6e7899b109e0af46064dcf9b9e32ac4958ae515c604a41f0836917ea16cc6758a1b1d6d373e46d88d911aa2ffc6558ae5112a2b8c1f0836917ea0edc6e785b29bc32cdc4e9849311962e845f08de1193210cc2288c249a1b349c1e681131a1a044c42788af116628cc4568a0902522212686cb37138e223c5c6870f041a2e443408ad3032a0bdc7038a470b6231dc66248859136213c6f48ec1110a2e34387820d1a1928ce51980db172e2c02760ca31001a2e343878d0c94a3213c642859d1a4937a670383ed1bd12c96089884f0b7234ec7028e07171a2c04387820d1636036c5924a839412236c46c88d517fe34ac4ae8cab15ca1c7432d8a8315c5373e5828dcf19d5378e42787ef057a313a628c74907aa2e8275bcb8d001a3ada722c84f12ba34ac15e8c0c972f03443278e05172e318c2a84e5f9392012c64d8e6f1cbe2fc270dc95d1c3634aa6dec99b109e1cc43a48c9900962e8266ecaf11d3e391c5788a8919ba36f444c8897154e39146594dbd99ba391c5788dbd1512396452b8c51109e231c15e839316bd314665981bb126a27a448a8af115122aac4ce83811c1a2dfc4278867077a2e4c2c5882d002234046348a69131a29ec56d8e4f154a3b1455389bf05b631446b189930bf2378c4a483cd141a2c4a722c1bb126a27a448a83811c8a248c5f5868d12a2323c0084de39bc632fa628cc51129206f45068a5098a332fc3e783b5162a31443da8ae89d8b0e0449a81bb122a0ef47628b929a0328544a98910981f27c44fc8d0e983f271c4ce88ab109e26943c388cb193232fc60f878b0c5e309460787d118ee330a742c4a71d0925765678b789b7b391c578891b1c2a2a245554923922a24e44888bea9a8f27646724cdd95e2337474f4ae9916a2ba266eccdd0b72391c6a3889b15e23964427891b124626745448c0d1a7638145558e9714fa0c645538a091b79248e7238af1123638545448aaa96131a040908b1f95a62c7a6decb4913262ddc6ae8113163608346de4df39336303266ecd471c8e2bc466e891b1c2a2a245554ce1879a039c34481130cb63a5406d8681156e2b4c1db819504ee2f2266ece4719ba2bc472c8a57113637e418c8aa71412172c5788a89079a38345bf891f02263384089889b1bf20c645538a090b96267445583cd07e62bc47068b7f109e30ac090828314e637cc55282bd1d713386659893319c22c24491895d0e3a196c74a8681156e2bac56983b710ae34044878ec092bb24cc5048b6d14a225742ca4ce182260f34005882315d626345898a509be7282448f84a7196e37cc4aeca4f14d2226c45a8ae918862be44ae895f118604a417c8a87017e264c63a87889857213c4d2883d16262c6c5c888b51326148c574800d166a3ae44cb89cf13b633846154cdd9136391c578891b163229f45448aaa94fb2d3c70a84f316c12c6648d8df91c2a382c5554e479c8e1fca734c8c71841346e3e88b52917324cc7534e85926e27fc74289829cab390c09081131b9a27d458d4e479c8e395429582fb15762afc45c4ecd877a3b3245cc489117225d452f8aff169922e62448d2315fe2d32437c8070ea63102723c52b05f62aec55f84891caa391c72c8af110de044c45c8d1b12ea24f44a08a5f15562bfc7348ac7141a34ec58c4ab192fe2ac456b4b1997fa2e3453e8b189a0b37e46b24e6982262ff40808b711a762a745c68b19140614ec4f2870f13f70e3c55b8bcc9173044c72c8af117fa14ac17d8abb157e1224101891d12ea22c44568d2315fe2aac45c891702022dc469d8a9d171a280c4fd48b9958e22e45c6800d134239a274dca9d1555391e72a8e5915e22ff429582fb15762afc244886f1c8e3a6c4378e551c8e39645788bfd0a560bec55d8abf09121f3c48e895714be2bfc5578d451a0a33741de8915091e266c57f8aab109e040449b8e4d1c662b1c0088165112e27345b88adb14e6325c69d8a9d1c322e344ff82f508ce2ea45b64d058a560bec55d8e551cb22bc443783bd122a2afc244848f13362bfc5578a5f1556255c4a0893d123a2ff43e78d051336213c0d48897139a34ec5dc8a41157229ac70c4d05958e336449a8b37139222645c28d0517162b5c54e8a5912fe393c6c88da11b622b7452a8b8d05ea39aa74dc9751a46346c6898aff091e244c74d8ac7126a38cc4168e431a762e3274dc3bd1336244c4278101112e27346628d3b181a291c5c68a311c8620b412b8e9b17dd33664f483bd122a123c49c89371d8a2e4c48489071a160abc5508a7b0692336460289510a7e2cbc6e4c1310b51237e11f82f69b4b230c44e8da492f7119c50c8bd499bb2cdc3c38b851ac9391e72c8af117fa14ac17d8abb157e122473185b91522391c66e852b05f62aec427891d12ea344c4cd82bd1819) (q (ReplayFast.packedGroup 6 0x44c5198b251a5622143a480d112ba33845804bf9915a22bc0948ba10b7231fc695807b12ba18dc5d14e11937e3842540c93515012ac6714852b05f62aec723895912ea2afc2448aff1a462ac45a64997939a266c427800d18ea265c07f84db198a22ec5fc4ab19c5214ac17d8abb1c8e25644ba87f3157e122442f885d1562294472c8af11a2614ac17d8abb1c8e38a472c895912ea1fcc5788abf09122bfc691848f1226284c5fe8b57107e2d6429582fb1576391c714895912ea1fcc55f848915fe348c2478913142624dc71f8e33158e059444b8a73166222544f8891096b32cdc5ac899b11b622b4430885f1162223c51f8b8d022a279c3c18e431c36335412b8c8b15da358a5accac7126a2a02689cd130a560bec45888ad17fa39544478b8c95032a0471989071d5d28fe4e4889913a6266c4d28a3f16b22fc473788530e4a317463b8cfb1c9230a2528ce290a560bec55d8e4712b225d455f848910be21745588a511a26391c714852b05f625644ba87f31cb22bc45fe88ad1162223c72a8b8c94a314ac17d8abb1c8e2564714897510ba2afc2448e611522391c4ac8e2912ea1fcc4cd8129057a2942714c7f316aa2ff45788e9f16aa2ff47238e871c52387c5488af11d0a2a4c2e38381126e1a1471b892f125a248a549caa71a1e24c4549899d138e22642e38381109e24541de8bef002226345b18a4116ee00342fc8c75190a03fc02e8cc511762c1a742cb5517fa3a1c7148e1f15220e0457888671236388c7428aa715122aac70a8c1f1d9a24c2549c91b15263852687c5c7070227a449a8a0d122a2d145f58d0f0d1a20b44fb8d111a393b3649a848f122a0ef47668b930d1a20b445b8d1c983f226460f4e859c8e2d547148bfd1d0e387c548868515e222e4498848f1336213c48a83bd1d0a2a9415e8eb89c3f38a45aa8bfd1136246c70f8e4716aa2ff45788a7d126238a434288b89c3f2a9c70f8e151c162aaa53ecb5517fa38a444d8a7d165638a45aa8bfd1c8e2bc458c8e2314121a141e6889b16aa2ff45788e0d16fe213c64788ab133a37e42e58c2b050626345398cb712c2300c2ee8b491bc63812615ca09172230ac5bb8d3b07e5323e5aa8bfd123638547058aaa94fb2a9c70f8b5517fa29f2465c98d18052cae7148b5517fa2bc458c81131c45387e18c8df892632a246594a7d923638547058aaa9633226c5aa8bfd1236289458c8a7d1c162aaa52bc98d1d1d34c61a08d3095030ef449a89e91d9a2e4c3468a809c532d545fe8af11d3e391c5aa8bfd0fe63a1c7148a9115e238345bf8e2b1a5e213c52b848f12620ef42478e2b15e234bc4898a131c3e391c3f98e2b15e234bc7068959112e27345448aab16422cac55389d311962e1270fce1f13d224d471980111222344401d8c8f0d1a3762498ce2f13c624c469a8e1f1caa2a9c44b89931c42271c00689a118ea3a7475c80ff076a2a946608a030a763a3c2cc8ebd164e1cfc4848c6d16f13a764e3889716b232fc55283b5140631d474e4e2996aa2ff45788e291c8e2d545fe8e2b167638bc75187f315e234bc0898ea516aa2ff47158b3b1c5e3a8c44d87f302262bc4697884f1d122a9c6f68a091d3a268463a87ef1c0a2a5c6ae8a3902e23a2a752ce1f141a3a945538e931b6e00344bb89930d02048439f878315d629a45998a87143a2cba714cb2115122aaa752ca0d12663a947144b3b96aa2ff45788b3b15122aaa59dc7f313362d545fe8e4715e23834427883f164210bc5448aa31676395c55385510b621fbc0258c5f18ee313c64d85ff13862a943a289ff1d4e226c2178959139a37fc7378bf11772289c5be8ccb144621dc520807f0c962e5c5ef8b4918e6195c2e98bc69d4f387c4998ea69c8f1fcc29582fb14ae391c55d8abf19ba2ff45aa8e59123e25d42448e631a1a2a445ff8d2311b2296446d88d510ba2d5c69d8b8d122a0e042448aff155e219c24783bd19560ef424787cf122a0e042448aff169a2aac4468ac7126a3b145418b93166e29542c5882d002222644e48c6914d229ec56d8d631c9e2ba47088a9c9957349c3878bef13222d8a446c3bd091e040448a83810912219c4468b71153a2fbc1728e850b1620b40088b3718d229a456d8c6d022a358c5bc4bff91b6236446a8bfd16aa2d5c5ff8cab15ca2b8c48a838109122bfc55788ad10ba22c45fe8867091e0ef46d68d2309122bfc1c0848f077a2a0c5638953142a34ac48a8b4d115a22c45fe8b5516ae2fbc2c5882d002231a45348adb111e2e3410684ed1436358c48c895d13f23b2c62889109b5b349c5f78011131a223c6d68b6298a324dc59b4a8392a6285448a89e9126a24445c94b099d2a1c7432d8b089a1b391c29582fb15762afc244891f19ba2ff45aa897515fe348c5a6889b155e217445988af1cb22d5c4278867146634345638a83166e397c69383cd141a2c946958eb118a22bbe1ea895c9d630f4c74a871d0cb62adc7584c5191b6236446a88ad115e2d545ab8bff109e34ac4ae8cab15ca1d246288ae30fde31fc63a807b171a2e8c5278aee9cbf274c44d884f134a20e44cd89c90926397c5f08ba1103e10cc6508665184a114465f4a839c8e14ac17d8abb157e122466e8bfd16aa247c4ba8d2315fe39646868ac707a6213c45788b3169a28cc557885d16ae219c4998a071506) (ReplayFast.packedGroup 6 0x119c56a4e6f96ae25644ab88b515e623b46ca8e6f11ca2fdc3f98a531d9a2abc57f8489157e20fc69d846715a923965ab895912ae22d457988ed1b2a20fc52f8ac715fe122455f87f308ce2392529c83f02022a444508cc49cdf2d5c4ac895715a2391c45a8af311da365424c8e6f074e329a737cb57157a25644ab88b515e623b46ca8bf7107e06a448f891d1cde294c5ab895912ae22d457988ed1b2a20fc5578aff09122afc45e846715aa1fcc4248d389cdf2a447668aaf15fe122455f8abb0fe6119c291854915aa364c56189a11a9a39ba529cb5712b2255c45a8af311da365445e8a5291db1fcc5b58a411c8e20fc1018ad10932247c48e88ed15fe122455f88b1139e27445598d450cb6329c6d7870f15a922c65b58a4111da2bfc24488b116ae290445a8bb115e522c655989d916ae2fdc7668a9110922b4455f8abb1482391c45a8af3107e0ac4101849912b2255c48f891d1162329c6d78dc7147e2b5452a8a4d175e296445e851d1be62b0c08e8d44974f25644ab874f10063632706c89b109220fc2dc8ba091632afc41f82f511cb360456a48ed96ae22d45798a5f158e2ec64e7883f056225644ab89d9048229345d888ed14b2295447282bd19c52ee63f98a41107e06a45688499123e24741d38523194e35144cd89cd17722cf44584a538fe6213c41f891f123a21842918d4490c3266c6064bf796ae391c568849917ee329c3f98861116a2bcc41f895912ae0af46a183a71b292fde5ab8bf714a622d45798a5f12b2255c6da84ab169a227441f86b9117e10c2529cbf715a2391c24c8a5316ae25644ab88b515e61bdc6ca83a710c1294e6538b57116a2bcc41f86b914be25644ab8b4d118612ac44e8df514b222ec52a851f1a6d2fde5ab8ad115fe122455f8bf715aa391c45a886114822bcc41f8203093225644ab88291a8636541d38ca714de1fca5fbcad11c8e218424c8bf716ae22d44308a4115e620fc15886b912b2255c6da8a5308ce2182529cd950956371c52a86f714a629625fbc2f5194d25362b3894c94df0af44d083a313c22c1a694ca0d158936be4d0800d1b5d28fe41f895912ae1d3c6e38d8c9b5f276c36d8dae90c32b447238b0b19520ef443084b7147e11d4694886115a2391c5858ca9096e123c1de823f008a0d245508e450cbe025c53780fb06e529be53787f3147e11d45fb824f0b262454706849912b2255c6538ba715a2391c5858ca9117e20fc35c8a5f070e392c1018abb15aa2b0c4f0816113421d341d18b069c972afc2448aff158e228c1c984ab08612e9e5a08ba7126e2e4c118890718e229242c04e45941e2cca5fbcb5715a222d4579849912b2255c49f893d149e36d45fb4a3f95a6123c11f804490c32d5c4ac8957116a2bcc6ca87f3107e0af46a148db89660be43164bf797ee329a4a6ca550966296247ecac7126a24025f6cbed11fa260a5b7cb6f129a2ef2694c93f127a098c5e4488f91463312458c0671ac9396608a8db29c7f171c71e4e0d877a123c1068e0c9d9b298448f891d1b2d20fe5ab895912ae2c5445a8af29a8722fc4ec8d429a4325644ab8a47096e36544ec88bf19c538367238b0b15a2361c11f8ca89b4b1ba46d24d87928224f46c38ab496ff282c2a28b6c959f164c5de494597022b3424c4e2b9c562bc46974b5796ae25147238acf16152d5655e881096af2d5c5aa8bfd16fe34847064885907a1fca42bc23f07a6215c0988daa9cef245c7218ce7171a268c73b4d5f916a357a730ca89157e2cda558c2f70e4e01124fbc9f712f13a6649f893d1d31367e4648d9e9c3b23244718cf09c6b0fcc71a8b3512aa38724bac913142638cc4168ce7007630fa714c9151c65394648989351ca135be4df8d6e97cf1f6c61f48cd919a2f9a6d4c9cb1716332400f8b0c9d2f2294427899d06323a5a729c7cf0b7222944e9884f1ca636a470bc8a506da385a74bce971819391e29582fb1576391c4ac8e2912ea348c55f848915fe2d3429582fb1576391c4ac8e2912ea2afc2448aff1562217473088851522348c41f8ac707023b3241fce47107e256471489750a560bec55d87f3157e122457f8aaf156221747308885152238fc72c8af117fa2d5c45688b1111e2e34694838111b6218442f899b091e28fc08a8e450736029417a8e4a9a5334a42e383810e1e2d8c3408b47112b24541de8bee9c9724542158e4b17dd38fe7148e470a560bec55d895912ea217455f84891cc222145488aff1a46396459b8e3f1c52391c29582fb157625644ba87f310ba2afc2448e61110a2a4472c8b3715621a1457f848f112e24dc49c83811a4622545ed8925124538fe56381bb1c7d221672389591c5225d429582fb15762afc2448aff1a462d3472389591c5225d4691852b05f62aec3f98abf09122bfc72c8af1155e2ac44428ac710be22e459b8e5f1a5228341e6889b17fa213c5ab88b3115e28cc7588b2517f234ac57748b99562391c34288b8910b122457f8aaf17fa213c456885f11620bec4428e5f111e34a45c683cd116622bc0898a330e1e08345c8868115a6065451c8de8910b122457f8aaf17fa2d5c17d8b37110a1a1444d8bfd109e22cc456885f116222bc4cd8dbd132e39146f18b8d0736396c21582f51c0a28cc1068b1716020edc2ee8de111fe2f8a442cd291412213c45988ad115e))))) (q (q (q (ReplayFast.packedGroup 6 0x378610683ed1bc12d9e5178b6691a7234c46a8d3090af1a3449988569a2327ac6884b69913a2da2607c5c7124e303a6a0c8a5086e3502708c8991c212a665068935153133fe4678cfe9103220467449a990aa26a2677c8cf19dd33d642a8cf4959b25145668ca8948b2b3424c4a77948a29da486c2d31219353e4a98d4e968b24d45a24e5184c639426b3c9171acd377e49a8dde9597244c5654e0f8702383a71bc9371c6d35f60c08d7c9c6724547194df5913a37d25a5c89b16952fde49b8b6c97ab124c5ea4d3f919234fa69bc8c11a6d35be44c8d6e9b7324cc6dc4df3909237ca6acc89f1ab1342e4998d0a907f172c60b4d979b2e29826aac9e3062e355248fcb81093229745664b5596d6385457f8ac696d7216457f8ac71641366617d8b8c928b2c2c723c8fb1c8d210e4e5812f152933de4408cf6971308b45da4a2793963302734c9a71cd12f3e0948430970f280c5c3898d0ce62f3c4f68a271711211e42388431841289e5138cce923b247445a8d99128934ae48e894492db247442f821912d935de48e852b12da35dc6534b579a562d5a490c91d12412ace5b58ab298172474605495b923a256a621c91d1885300648e8c00987b247461e4b81923a2e02587cb55161d2fee5b58bfa95932dac5644af395e62d5a55ec9c7113e33126fec9cf1bf9247647d891c9a7b20a469e491d923a2af42448aff155e247c41f8bf71d9a2a443f98aad14be2cdc73d88a5109216e45d08d05135e207c6064d0597ee2af42448aff155e3b345488aad14be2cdc452891f123a39ec3f98849107e1f3c2dc8e171a092f5645288490b7237cc40f8ba094bf297c51c8bd512662af42448aff155e3b345fb8a9115a2391c24c891f123a37ac6b28e731a8a329c397895900161614575894d1a5137ae52f8abd09122bfc5578ecd0fe62fdc5488a39109220fc2dc88a91741297e5fb8abd09122bfc5578ecd15221fcc424883f123e247452f8d45057a37ca52fcbd5157a122457f8aaf1d9a1cbc4998bf715222b44723849914be2af42448aff155e3b345fb81291521297e52f8e73194e22a44ac800b14e62bac38b8d291bd6291c5278d2094bf2af42448aff155e3b343f98bf71522297c7068b4c92b32d5c5fb8abd09122bfc5578ecd152222a45ea8933116a2bcc4ac895716fe36e46ca8a4f0dee34824a6cb5717ee2af42448aff155e3b345488bd5116a2bcc41f86b912b2255c523886f1b2a25344548d8a957b2d5c55e895912ae2b4472388b515e62f246ca8abf107e2fdc56b87f31a762b545488abb0352126448f891d12820bd438784a1194e364c5618d4d133639c24a0cabd17aa2fdc56b87f3157e20fc69d8ad5109e2a444a0893d123e247455a82bd0fe52ad6606899b1b26283455a8bd515d62ccc45b8c92956b1bcc1068ab497932af455f883f17ee2b5c3f98d3b15aa213c5488bd5123e24745e486e108ce0f4c5078941127a27944fd897b121624fc3794bc99b26266c15e8c0c927f2bac4c04acf95d62b3a5d6c08b17592b5e55f8ad7127e2f245ab8b6b1c8e2b4424c8ca70abe255c4ac88b515e636d45578bd5107e1ae43e785b910963aa4546893315922c0c1ea8cc709622e72546cb5715a2391c45a8499194e255c4ac8af31b6a2f545468b57157a22d44ab895915e636d4472883f117a212c37b8d950abe2f545fb85b910d2247c48e8a6d17422e6c65787310b9621144be88850a4630543f98ca11d562ee437989a2951b20fc3e789bb140e2c0c1ea8cc897932dac56b889b159125364ac8957129924fe3f9871d157e20fc4a0893f127a34ec56a82f5041a2a345e44d21907e1ae446184309ce7247c48e8e7295af2b5c7238ad10932247c48e8d210e3a247448f8d651a8a2f5432d8e9908ea2c7c2d94ad7825222a43f98849107e16e45d04d219ce6329a6b2c91f123a10bc2798d6497ab2dac5fb8e4717aa2acc7668a911152348451c87f3109220fc2dc8ad10932247c48e8ba1152e2b5c4bf85cb0e3a329a690cb6b16ae25644ab8e47116a2bcc6908d9514be2f545638aff09122afc5598ecd17ee2a444768b570fe621245dc8ad1116a2bcc5858941127a32a425b8d81146205844818ad51c02095a6c0c7f3109220fc6068d8114d6268a6dfc8c11b7d34865b58b5717ee2f545598ecd15222b4472388b515e61264690871d194e1bdc4548ba711c934865b58b5715a2391c5858ca917aa2acc766823f0fe62fdc548884914be2b1c57f8489157e23b445a8af3107e080c24c893f127a247c48e82bd1a4237cc6a28113008a2b4c23a8d87041a2b546d78bc9194d361e11f804515a611d43f9883f04062b4424c893f127a361c56a8daf1792329a6c0c23f0fe6212441f891f123a34846f98045022635125eac7f3057a2f524fdca11128224f44f289fb12f52f5641f810107262f544d88d81020230344db89af19c622246624d81910e3312740c8971d012f56701883e9347250449e89a313422f5456a4bb9907e286456a89a102c23032472c83f0d72157c6c54e6f8c8212dc5a048ed96ae22d4579895912ae23b46ca8e6f11ca2af44d7891f123a27345dc8aaf15fe12246c085231b25360655f8bf7107e2a443f98849181a05842338ad497732ee472348e596ae25644ab88b515e623b46ca8a5f158e2bfc2448abf11ca1fcc6c0883e91cb) (ReplayFast.packedGroup 6 0x44c46f4b67819e2d9a467c2bd0fe53abe47d8eae9c5723ec7154a8191f62a02653c8fb1cc121be47d886e9d0f23ec7434cd991f63362755c8fb1d5538be47d8e2e9c8f329c7234abf91f62afa603c8fb180d2cbe47d8b2e988323ec6204c9391f6324a4a3c8fb128d2bc647d8af0954f23ec553488b916a257c17c88c3149e18b403484970fe6213c15e8b9f136e32124f5c8b512be2bcc1f989eb166a222c0348b5b1989222e7238a1712e222d44af82f9118629141b8862d147212ac5278ca706d223042d983a7179527ae17c88c3096618b40348b5b198923064a98cea94ff2a245558d609be322d46f88af29b5312dc56648c5874e044c5088e6491d30d2438e8971074e2bec5664b29916a2bcc4b789cb0dee3304594862c968b033c5a248eb91f6249c17d8abb157e12244e489bf1d373a6c5b04d31879a3a526eac9cd112e3312651c8b515e613e424e8b14925f25c43a98acc968b22fc5b34bbf92e204c45664c3b88922c5268cc2191b1d374667885b6957b2c3455e492792e22d5c6954ddb969e35845308b611b362a426afc71b01fe33cc5ae4ac181ce2f426b8cd7116aa34ac5608488925311d45a3892894ef244c10b8a77179627f423a85b319d62d1c49589829253123c1c08bef125238f266fca4f12aa12dc2b48acd116a24ec52c83f71a6623ec50b895306d2324c66d4d339a66391a6cbcd971521238655489871701235e46b88e111b32c5457949ad998e23cc4e989ad04ba2dcc65288c3017e1b4c75089a50fe526b6479837f13a62e2c4d688d916e6230c66f888510c6304c60884971a0602fc3698c7c951f20f441d88d9043206f46084cdf918626bc4288cdf19e613d45478c1899bf214446189af135a31f46438c1b092e2a3e0b880be961b274c08080ff16b6199445a8af316e62c345478cdf1abe229c4b788c31bb6331c4d6837f16ba21444934d8d8f6a306a6afcd5f148e2d6c0808b73151e337c45a8af300d203fc4e988a712de230c21886d31b19357e6af885116b62dcc5478cdf01fe274c45388c31b1b269c5ae4d5f9c8e23ec08083f312e222d45798d5f16ae34ac17d8abb157e122457f8b0d11c22c545478d8d148a37446538d19166a272c71a8b5b0cca249c43988a71981374610c81bd124d346668c8a1712a607141b48dd1082a2ef41288b61169a2d3a547c101116a2bcc4b7810107e622d45798b0d16b619944218b35019e22640348a951ade331c4dd89c9151e23ec7238899161a033c5ad8665198e2a544e489bb020225c445a8af311c22c541f98843166a285c5ab8d2b05f62aec55f848915fe357c522806919022164433821910ea0db465381c505f230ec5258bbf148e22fc3164a8f951e291c17c88c30c592a3e47d8e47020225c445a8af3161a238458a8a45124e06f465381c50632216c50b8b571a560bec55d8abf09122bfc5578cb11abe2b3c5478c4512922a445558ac7126a2a746b58901070204ac2ca8aeb14f62d142c98011125e2ef471e850919d52a3e1288bbd000e2adc1e68e94959f21945b58d971a8a2a441288acf15312efe5578cb1177e164c0038aeb156e23f41288e2d151e2d5454c8a909c5b278c7168d1e91fb2abc6588c4516c22a4447e8b4e961b040445a8b570e362c346518dd511f6391c6988b5b0cca04044b888b516ae1c6c5868ca311ce35bc47588e91abe231469582fb15762afc2448aff1b52346444c8af315f22abc6588a4500d2320442c86e51b1e29fc1b68ca7118223ec1128a43157e122412889eb148e10c43538ce4918331145b0897d15222d3c5558ac7153a06ec0958e509bab130c49349eb93d62a444718e151226171c6ea48e395fe2aac5638a9d1532034c5758593168127ae57f8aaf14c2354c5a78aab158e2a740698b41000e2adc3978d1e994734c444c8101116a2d5c38d8b0d15e62d6c3328ca313d6249c37288e312de230461949eb820222d45ab871b161a27ac08088b515e6222c4b788ce93d7040445a8af316b61994640896f118227ac6ed4e9b9d362d3a467cb5b0cca040445a8b570e362c34698889911c632046f248e39362238c660488b820222d44358b571a621c6c58689d30aaa0a1416d8cf513ba320444580fe9b5334c444c8101116a2d5c38d8b0d15e62d6c33283f3190203fc4e98e35166a35bc4e589d71b5233d46608873124e21ac436888b98ae222c61b492782022d5c5b9871b110a3192698cd31109e1fca4f5c9b1186d34c608088b516ae1c6c58688c916b62dcc66f80ff13a6229c4d38b5c9a3328445078b61158e2d3a462cd8d02022d6c33289c9116a376c5794d8d82022dcc5ab8ca30d9e1e1c4428c129abf040445a8af316b619944e38ddb020222d45798d5f020222d46c6886d15e60fcc651895514aa23144ee896f1865357e57c8101116a271c44f8af316b601a4332896f117e0e4c66088f30c5936360808b73116a2d5c44289c7113e2bcc5ad86650e363194439896f1981256e0e28a17142209445b7495f92aa2be45794b8f91f6245c0898e55171a0ef45fe8aa7126e34d45c78a0913062b2c2c5895f12b522ce5a58a90915b22b445983d8923b247446ac8d511b236325eec6f304122f72457c8af115a2ed24a2c9451abe22d44b58d191a55267e2fc899f160d374e1068dd29ccf2d045de838713e6399a724c9b11c91)) (q (ReplayFast.packedGroup 6 0x2e146608d6b04a2256c0038ab71c5a24826b5c92705f62aec55f848915fe2abc65887f3107a35ac6a28c4511d62a440958e5099eb31544ce8cf5116a249c17d8abb157e122457f8aaf19621fcc41e8b7316ae31543c38d6b10da24bc5078a2918222bcc1f989b118a6295450b8acf1d9a2aac54e812b130223042ca4cf58f0e304427a88b5092e320c6b78cf51c6a22644e9892705f62aec55f848915fe2abc5798cc1152a315c5168af9137a232c5674d8f9b1e34fc62a48c186d223025cec8991c6a269446189d3109e2d7441e8b7316ae04a45ce831906da31525cecc8318fe22645ce8451198d39663f98da5118622644b888b5124e0bec55d8abf09122bfc57983f31cb2235c06782f9165218b405f8b35148e0e4c51c81291822285c42d8ac719662d3c5448a6115e22a445fe848f16020e9c53b8d49158223ec55989291ae1396615e8e3516ae22d446e8da51cb225c445a8af316ae237457c88c3159a22ec629834107e622d457986f7166a11241c98a4715ea30441d38ce916812bd6608892705f624c45788bfd16022e341d3871d047e1c0c6bd8af51ba5218e58689c70726333242dca0f18220e9c6748bbc97a3304449382fb15762afc2448aff158e32cc5a78a8914c22bc45488bfd091e2c041d380db0e06011457a8bd09cb3230c71a89dd19e138d64b88a451c6a39643c488b515e625bc6d288c310b622141da889916e62d5c68c84ab1bea1fcc4318431185a213c2ce8529117a147c51a83d89cb3391c6088da9076a25c445a8af312de35bc71a8899148a39644338b850dca34646c7836d1d36330472389c7124e0bec55d8abf09122bfc55788fd1c122d546cb89350fae2a645338e3291fb249c17d8abb157e122457f8b6111fa2d3c55088e9158d39661da8971116a2bcc4b78d6f0f12369471a892705f62aec55f848915fe2abc42d8a451a1235845558a89153a2bc45fe8b0101b639643c4892705f62aec45a885b1ac22aac5448af1157e1224579896f1b4a2ff458080db076a35bc54e8e350226148c60a4e599a4e39646d98e4709260e9c548848f1829304645a8af3044a071458a495b92e2256c5664c1592e20fb40228acd012e32547374e35916a216c442845d0fde0ed444c89d315e62dcc5ab83f3166a38d461d89cb108635bc66486e512be1fcc4318c15182229544d2884f135223244eb8de518fa26e428f8451133605c45cd80389d37249c17d8abb157e12245088a051d3530ee45a8af307e62cd471a8a2690b722d4579896f10b5256e12888b515e6256c61d8b4090b7219442d8789076a22644e98971116a249c17d8abb157e122457f8aaf148a2bcc1f98d6f1bce391c69f8787063221b44358bdf19822a54516895f15f229545b58bdf10d621b442d89d3116a2bcc1f988cb166a275c6f28cff134e32225b5cd491b2e35145b5885b13ae379467f89a719112dae59a822504a22dac49382fb15762afc2448a29125e238a5b5cb6b10fe27746f28cff1911232e1cd831910b2249c17d8abb157e12244658aab17122a72465cb4f129229841288a91079a232a5c4c22507360c643c3892705f62aec55f848915fe2abc65880d3171209446d48d311b1a2d025c4cc4515220e9c052892917a1232e1c088cb16c52f7e18c878710ca216449382fb15762afc24488b515e60fcc4dd89cb138e2cd45ef83f3116a2bcc4e58b35138e26ec18c878710b2226449382fb15762afc2448aff155e257c50b81c51186369417c862d017e291c51c8acf1d9a2aac5448af117fa2c045c480e7177a2ab45e84bdf962a2f7c5a78b21129229841cd825115220e045b18d0f079a1cfc6598c6f0fe22a725efc225124e0bec55d8abf09122bfc5578aab158e2a7449780d317be164c5758c731b2e2a646a24bdf874e2d02639c7f1000e31cc09582e517bd2ab664a87169d9b0fcc45a8af313962cd44dd8b4f129229841288a91177a2d8c6c6cab7000d34fe44c88b515e60fcc6648cc71a7e033c4af8a549bcf22d45ab87b5037a379a46dc89d11b5215645a895f07e62bcc5b38b3511860be4259862d0f121fcc675c9d911170af467849eb918622d44af82f907e62bcc5b38b35096618b43c489d919e20af43f94b6792e222d44af88c316ce27ac17c892705f62aec55f8a45142e222c6548ceb149e328c0e2862d154e329c59b8e4709ea31ec5fe8aab1966388c44287f31336213c5c488551b1a2e62675c9eb116a257c4618b67111633ac15e87f299d736a450b88c312e222d44af8a4519d6283c6748bbd074e2e247238bfd095637d457887f30f12388c427899b189d33ae50b88b512be249c17d8abb157e122457f8ac719662d3c6538b6112e232cc5448af117fa249c17d87f305f2230c5228acd047e33ac52083a708ce391c5c684ab1bea29bc6268788973324bc6b0879d09d233a45cc8a4b17b121565b98b57017a2152654c92705f62aec5058a0f194e32ca42ac06718c933a62c98aeb12e2391456648df800e2c146dc4b899186249c17d8971148a29041d384670a92391c5c68b8307ee12ac6fa83a3016e32945c44ceb924e0bec55d8abf09122bfc3f9899b14162b1c5a78a61109e36a44618bbd0b262b4c642849706e228e40948045091e2a426d4c9711b51222e4b88da91116254c5088a170a462ef42c98ad3082a33ac4b88acd04ee) (q (ReplayFast.packedGroup 6 0x314c3178cf0949b2be444e88c3116a2d5c5268971148a2fc47238ce91be22be444e88c3116a2bcc1f984971906327c4b88a4517e2391c6748df1113a22d449382fb15762afc2448aff15e60fcc521885513ae230c3178cf090ab295442a89bb13a2273c4e28e951be224cc6dc8eab00153a565638cb3169e2a745b0853b1d2a196c55b83b70e3a2f2a64fcc9f14aa21544dd88fb126636e4755800a91f737c445a892705f62aec55f848915fe2d5c4d889bb13a2273c4e28c53158e32cc46e8b4f153a2d8429d8e950226196c1418a73196e129c47d8cb3108639845048e6516a9293621888db11ba277467886a7193f275c6294ce995f22fc444e88c31c6a249c17d8abb116a2bcc1f98ca719d22cd437b8c9f07e622d45798ce9166a1bdc3f9889d118629344dd885514aa275c4454a4d9c6a249c17d8abb07e625c445a8af319d22cd437b8abf166e29145f88e47113a230c5268bbf07a627444e28e23154a14ec095898115d61a045894a4d90aa29543f989d71115327e65989cf10aa29544eb8c530682312c0348b5b193a327c6ea8bc1149a14345f24c4b913a230c0b8843099d322d45798ce91c6a312c61c8c4b000e2adc5b38971148a2fc47238e35124e0bec55d8ca715562afc59b889d10aa0e9c62a89cd1a62388a674cb1519d225c471a892705f62aec6538aab157e2cdc5228bf11c8e164c0038ad318720e9c6d48c5514961fcc4278af9113a230c6ea899b16b6313c0348a31086228e44814a4b9c46284455b8d3099d325c45228bf11c8e30441d38da9168211245664c3987263152698cd311c5a3522625cb6712e238d43f98aa717fa312c5228bf11c8e30441d38da91779235e6088a47074e2ef25b3c89d1c6a26ec654839316cd2be64b88a4517e2391c71a892705f62aec45a8af307e6293c57c88d709662cd450b8c39148e0e4c6548ca5194e32cc1d38ce9177930e657c88d7113a21541f98971116a2bcc2598b35149e29145f88e471c6a387473b8b7f18a9329671a8ca9142e2dfc1d38bbc9cef36a446b889d10aa26ec50b83a717792dfe0038415160a24ac5bf4e1d937627044e68e83942e293c49382fb15762afc66f83a7177a001c55b8e83166e2a94711853b02262e42741c007160a10545b6892b92563a0a57cca4f12e229145f88e471c6a22d45798b5707e62be446e8567166a38744b88acd0892291c1c9892119522bc45538931126624045758593074e2d0270ece1d057a1fca490cca912e22b342248bfd074e2d042c98007082a2b4c5828c55165a1c7449382fb11ee23e43f989031242213c13b8e7698ab249c17d8abb194e33a46594bf1916a2d5c5f883f705a223725f8c89d09562fc45ab88b50a3e23745b988850f6a315417c88c31bea13d42748ca50f3a30e4525822d07e62bcc52a83a31c6a249c17d8abb1c5e02f45dd8a4100de200459a8a1713d62d5c25588b50a3e23744618df500d6125c4d787f30c5e32124f5c9eb148e0e4c6548bd916f62e345c18d4f1946329c5558b9919652dee5fe8af119d224c2717c89d09562dcc4428b5717e21ed462a88c3116a147c46e8df5092e31fc0358e2f110a2dcc5ab8e7916f538be43383f315e629541d18a431c6a249c17d8e2f17fa2e3450d8d2e9c5f38bc3178b73110a2d5c3da8c550956230c45a851f11ba37d424b8c7f113a01ac3f98e8718b238d45538a0910ce38ac1f98af314aa290c5a58c4f152226bc489893713d60e4c5454d2f924e0bec55d8abf09122bfc5578cb11a5e365c5488dcd188934be49382fb15762afc697848f11f223dc49382fb15762afc2448aff155e32c45f4897d187a28240908b1a9a5f2cdc6978b8f1c452fa649b848f13ce244c673882d1c6531662e388b297e312ac44e88c3110a22d45b98b5717e223746fa82f909ea31645f48c631106214462a879d10e21592631c8c3116a2fc41f98af314aa22746318855136233c415e87f298c722145ab8b7317d212ac46188b517e223746fa84f5194a08b46318c5f18b2125c17c8c49188e227445e83d9146a18945da8bad10d632143f94bad98aa1e745d68875187212044208cca97d312ac4618b57116a2fc446e8df5194a08b424b83f315e629546248c47113a22145b98ba309d2189462a8a3510a20f645b288bd135e21525f8c8c313ba314a43bcba517460d9c43b8bf117d121d643a8ba310fa21ec146487590e221cc1464ba5974a21d45da4e59926e2db271ac8b515e62d5c44c8e351cb2360c6f3825d1906329446184ab1bea10c446e88bb1d9d379e45a8af31cb2360c71a888516e62d5c68c8de718a939664b88a451c8e22d4579896f1cb134c655b8d309897312c626892705f622d457983f31432285c5c68a55001a26844694e599c6a226445a8af316e62d5c1f988c31cb2125c6528c8318761fcc6c78e59092e320c6b788c31c6a22644e9892705f62aec55f848915fe26944278b9d16ba233c44c8b0d138e0e4c68d8cc0919f2b1c65988cf169e2a7442c8b8514c225fc5b08a05074e2a442e38e64919f396424b8e3516e620f45ab8c55133a213c4678c8498772cd461d88430dca23744eb8c330986221462a4d8f9cb2125c6418e3516e62d5c3f9883d1b1e396424b87f3173a269441e892f141e28a46418d6f118638d45b98b5719ea23e447b892f141e304444c88670dca) (ReplayFast.packedGroup 6 0x275e64387f29bfb0fcc4af8a551bfa275c4ea8c870fe5275e6fe83f312be29544eb8cf30dee230c24b8c3702e210c2643c84f134a230c5f88b7319fa321a6fecdfd124e0bec55d8abf09122bfc5f88b4d1aaf229c454892705f62aec55f8bf119b22cdc74f4cd9969e298466c8a909bfb0fcc4af8a551bfa249c17d8abb157e122457f8bf1164537f64eb8cf31bfa228c43f89d511862fc45b9871b1aae03fa679c3f30966159c6794c7b87e60fdc1688cf392be29525a8c92f1a962bac0058db898a72d3c5308bed1521355e6ab8c529ceb2fc4219881f109e26945b980ff1cea357a5abc8a911861d24315884f134a2fc45b98b57152e15442d887ef00962d446798c7b116a37da63dcc7b18ea326c64e822d16ba10c44d989ab0dee313c3178876910b0864427888516e62d5c6c18ea10f1610cc5e9899d16ca306c03d8c7911e92f4e5e98c6509d20dfc5d18e7f198d3a866c189d3109e26945f88b731d42331c664837f135e308c3da8c19183a33cc4484bd381f2033447acba311ea331a611c84f134a2fc44428b7316ae31946098d0318452b9e505849d16d927464e8806f017a2eda696c53d1c65243648481949b8b22946e24d859b0a2a426f7c113122e278c5938d670c4e37bc486491f941239625e7c8a911862f3a579c91719a9297655f848892ab255452e4d8997e21ae46c44aad955a2d02616c8b50f9e274c46188a717163324610817b19fa30b246ac8d515e5247648e8af2961722d4585891f06b622b2585c52b16160fcc6968ae692bf22d44af4d15916a34526e0c8b51b81369e6d38af291a322d44684d839b062bca52ec8b514b92bf657e8af294ab2954579493b916a24ea66dc8b51859345e68b8af2966b2cd4579496b916a25aa4ccc0671331254e50b895306d2336a4b3c96717a52eee4e588a519912ece2748bb30cf62eea72bcbf10b721fcc5a78b2114c2395c5b04d99891e24dc71948cd9aee23346cc4cc3916a247a586cbf1109e0af44304af3916a2bca65dc84f11b20af443048d9916a236241cc84f107232ec3d082bd189d27364e6899b134a20f441c89d3161a2e1444f8cc319761e846778e4918ad298e5318db89307098c4c14e358f06334a46dc72f0d1a2602439ccc910e63302756c7f312022a8c49a8e579cae2a426c2c8a10e923612425c84b0c563ab2473c449044a2d02602c9e9126e24e46858b390b2a29ec39988811809335e2e389e3122624dc5b6800b10462d1c4c68cd717d52e165f887cf1709305e5f887cf113227243c38c1711ce3322470c8e1159935e65c08ae71af22962630c4b711c22b326e2c9bf030237125f8c8b515e60fcc4618bf10f1231844af88db12e222d4630895f05f22fc43c480ff113a230c71a8a45142e2d9c4ef8b690c5a12ac5278e4719be0e9c5de8b7f1baa3a047414b7f9c6a2dfc62a48db966a1bdc46d49df98c22d9c50b8971116a257c52289df07ee391c61c88d693bf31845b38a1712e222d44af82f917e21e2444e8a451d52391c46b8c399822318471a8b7f187131864618971116a291457983f314aa31841a089df1862159c37b8ce898632cd461888b515e62c545f887ef01fe227471a8c1117ee1c7449382fb157636a41d38bfd182222d45798b1517e21e2444e88c31c6a2afc2448ca91b520e9c6088971116a2bcc58a88dd12e222d45798b150e0636a41d38c110b26325456987171ae62b3437a846a91bb2d042248acc99532c0437485ab06e20e4c65488dd000e325461c8b050e2e2cb446f8b550c4e258c65b4bf795e22a9c5058bf71046263467883931baa3a047118aa504a21d145c38e2d1c5533c65058c111b5233c25fbcaf115122aac3f9884f1d0e2cb45fb8b21152204a454b4c319c8e0b446748c311536316c3ba88bd11a626843f948dd982225c46f88b4098c30fcc4b888b515e6295458a8a4518c2293c16885671c8e2cd446e8a4f12e2291c1d38af9124e0bec1d38e35072632a4523859318722b4c6788bfd171a1c74106890291bb2fc43c4889d118638d446e8371147204a43748bd1113a2fc43c488c311ba0dc437481291472249c17d83a701fe38d46ea8e811d3629945fe8b8d160236a450c8703177a325438b8d7a97a336a46548bd11c7e249c17d8bfd171a286442d4e3f99e22a9a630c3f3116a2bcc52a8ce917e21e246d283f312e222d45798a55162a230c71a8a4516e631841c983f3116a2bcc37b8b351952249c17d83a71c7e0fcc45a8af30dee2cd46088393148e249c17d8cf117fa2e345808a190e06235c64a87171af538fe5538c3917fa235c50c8b8c98c3391c255851f13ba22f46188a9b18c20bbc51a83d9109e1fca532caf1154e3a1c7118a91126e2fdc5328e3e91bb249c17d83a7113a230c71a89710b562b3422488dd192a1c5c6d48ca517fa2e3458087031af532965538a0b19e21fcc42782bd16bd23766d48b4095f32d046f8c449159933a65f88789113a230c21889dd189630d440f8b9e99e32bc46784bf19c6a25c445a8a4515e60fcc5f88e4719d237c457c8a4707261bdc59a8a0b11ba37c465248dd962a23741f988b515e61bdc59a8393148e37c449048dd95e233c257cc3f312e222d45798af914aa2d5c46e8a4d166a29145f88e4719d237c473b4cf1926224cc4808aeb001636e273bcb7f1ced2be64ee8af91186)))) (q (q (ReplayFast.packedGroup 6 0x351c4d7899d10e6349a6d9ccb1188a2e146d987871a11351e4248c0c92e3342454849d1960635bc4c44b35966a27426e2c9711b8936166a38d84979f37c45e74bb392a62eca5d2c95317492eee4b88bba97fb2ff449788cc985b30b463d487392e221ca5cfcdf113ba230c15e8b9f189630d2746cd471d19289e4b88a269d5b351c7564999933231ea6b7c9711add376e6ed8c7a97072e0c5fe499f925e267a459cd47116536fe6df8c7a935b25c44d648af92a622ba68cc9711a3139a67348c7a908f211c63d4d9f9b3e31ea430c86118f529be4978a6e9b5f24bc6d74e039c0631ea69ecd3d18f5350e6a18c7a9d5337c47544e1792e2351c70b4e979d2e31ea5eacbd518f5394e7298c7a9b4b37c46d24e1192e238426cec9711b3936de6a38db6932b265463d4df39be631ea6cdcd9b18f52c965fe8b2518f537d66f88df49477351c51d4b119a8e2c426d8cdb118f536ce4b88db299d733ac6ac4b7199d62dc2606cc0d18f534ee69d8c7a9a83350463d4d379a6e31ea4c2c98517f92e365c68bfc952b25c454a4b8b92e22e2a580cb0117f930466088d249ab72cd46ad4b3d966a2cf2617cc2f18f530866108c7a952f351c54b4b5399d62d4a51ec92f147933366758ccc998f25c46634cc599d63312660c97119812c1e4978b06976f2cd45db4aa79be202fa69acdf10861388e6f8862c955b37c405f862d1472291c5568bca96df37c444e82f90d2a18b24fec6810b262f144fe8b6e9ad30af442788ac97cf22045f34b0f933626745874af1966e24c2743ce9718f538f625b8569128d212e6a3884a97fb2ff471e8e8715e235a454889151c46171c69a8aa717d625c469a8aa715e238f444b89c714fe38846608e13163a38f45788a7f1c4638ac7438d691522098c3138acb1406319c5524b1d9c8e0e4c5a28b1c97d72264498893517d6162c0088cf7131a29ec5a1868d0256242c55289f7137e260c6644b1d82f633f253fcceb1c7a2bc453f88b7163929fe5b88aa4963b3a1c6b48a911c46171c1c083cd163a2252664c971159a34cc68a8a7f19912c76501858b00222c74597898d00aa3a3c64689ed129d2fae7438d691522388c2e3891517da2fac24a8733070224147158a1313c6339c6698121192227c44bc4d359d0e35a45488e230b8e245449b8a09181e38ac4f18d3515ed303e49b85c7122a0e046078e3717d61a142c58d011ad9388e63d87f315e2213c71182bd10c1301649b89150376281c602868d120e2fac2c58d11165d35a66b48af1197224c44f48e27122e284c4f1812919b62a9c4998d0b1102339c01d8c3e9a1728343978d0a99b7351c48d8e3d0fe62bc44278e8d16422a245554d0b824216544bc890b1a1532e671e889b0fe6213c46382bd07262d7a713c7f315e231ec42782bd181a26747134d6998f638f43f98af11c4626545448aaa9307171c13189e9126a28344c18b390b1620b43468c3f12a22cba71ecaf11d3d354663d89d3114e354253fc8991c2606f453f49f793de27da67eccfd1489319e6758b709c2725c47094e378b8e38da53fc6e514fd32fe4b88cbf198e272c42f8e47051e10dc68b4dcb9c8e217e4b58a4490bb217442f8d08961731ec4638a4f123a08946bb84ab161627746e5483f98f621243da899d107d296e608884f057a349257bcaf714b6319c71e8beb092a24146b44c678b160044633898d1d1e32e2454cd47115204a454b4e35922e279c71a4cfd927625564aa8a58936b31ec46384ab115a269c70189b513ba31ec6f884ab184210c467e83f719b522b660888ac91b3285c0e28bbc9c4b31ec7128e231be62a426f8c6b918f5254e3b88c7a925f080c63d4c1186b631ea4b8c7cf18f533ae0808c7a966b06a463d4d478b7231ee63d83f31a8e2cd46758971074e30445758e45159930461f98d47166a31ec6088ceb125e25c42c98953168237c446c4c7b92e229147238c7b0956230c49382fb15762fc45b983f31aae1fcc42789d514aa257c51a8971148a391c5f887f3109e355c255892705f62aec63f8c8713a622ac4eb8a9719b2329c5514a358b3a125c29480bf008e28d415e83d90f6a275c5ab888519b2329c55149d58fe6355c63d89d5190e30da66ccceb124e0bec55d8abf09122bfc5f88b4d19b1355e1f98d47166a33ac4498d5719462d426abc8a719d6249c17d8abb194e2aac6ab49d7924e0bec55d8abf09122bfc5f88b4d1ac133ae4b888c3148a33ac451839313ae1fcc6758393114621fc4618bf116e60fcc4278dfd1abe257c47783931146223c43183f31a8e387459a488f911e2d6c73a80691b45357e52a89d51abe331466789af138220e26fecceb072637f44da89ab19ca32044474ce58726228c46184970862207c6724dfd99d60e4c45188c3190e125c218881f109e33ac1c988a311862d7a4ebce47095631ec2188069092e2d6c4eb89ab111d275e4518c870fe5218e451886299a31ba44798cd099d7249c17d8abb157e122457f8bf1164530de461851f13ba30da6ddc20d0e3a10ac6dd890292a70fcc6a38b351822254a6a3c92705f62aec55f848915fe2fc46a388a31646351c49382fb15762afc2448aff17e22d346ab4d478dee230c6a3878919d61fca6a3cd4713ae26ac4da8dfd19e61bdc46184310c5a207c4788dd11781351e67986f71186125c218881f1a8d) (q (ReplayFast.packedGroup 6 0x291c69e4d0f9c121fcc5a78ddd16c20f4c4cd8d231d1a2e0455f848914c2343c5908d49017a284c48b89f50fe6233474f49f595220ef45c989f313ea26ec5008bb705f6290440080c517062e34325820d0f0606545698bdc976f2edc2078aa5153a2cdc5c28aa29d3f2f5459b8e9e9bbb3a347048b4f14c237745a78a611c1238ec548872f141a348c7468b8105f61fcc5938e15164a3a5c6534ddd9c8e343c5908d491bba2a44466862b1546329c452884b10f218dc6634e8d9c122d3c7468b090fe62afc5a78a61132a38241e98e8d0e3a288449a8c531d5e1a345544eaf926a3aba4caca91132a2f5459b8e9e96132d84506872f164e35241e68b089c771cbc5068263126a245471d8b390b1600444858cf7131a27dc4c14a8187a62a02466c7f3109e20fc3a488cd1ac13a367468e091a1e352459087f3109e2afc2448b4f14c22c447048d0f1a92245c5098b21157e12245a787f31bba2d844cd8b931402283c42f8b35081e2a745528aa316462cda588ca910c561d245888aa3194e2f546a08b6113c6371467e8a41051e2eca5c9c3bd126a06ec4f48b931212241c65a8595055e2a844408349187e254429f8dc9165d2e4e1de893503762e4c6ef81651a221a344a34ddd926a06ec48b8a0d13c637744858907167d343e3f98b4f14c2246c70a883f13322a446878b609d1b38247468ca710ce356c3f98b4f14c22a4442488a91641356e6a48b21169e356c5b08913126a06ec6bb82fb0fe60ef46ed8909120e08c458089491546284c4f48b4f14c2220461f889d139614fc6e58a47141e36ac75649498b2a2a7c0988d329bb72a1442f82bd1a85219e4338935037638a4757868d1a65219e4338b4f14c21fcc5488ddb1aee0bec592caa30fe628345924e8d9c122d3c53087f31d1a382455f8489169e29844a48e09148235dc17d8b4f14c21fcc59e870f171a003451e8db11522356c70a89e1133d2cf65208b3c929325245e68e09169e29843f9891b1c2a383c7438a90979b2c846a489e31b8a356c5484e8d9d1a246c70a8bcd1d1a219c5a78a610fe630b45208e8d1a1e2cf2616ca911bb636c451e4bcd9292383c7438a909d1b35245908b4f14c225246ad8a910fe6212455181291d1937163978a0d1b8a2a7429d812b179a1a045758981148e351c5e74e0f926a24547074949969e1fcc4d2883b1a462d844a489c91646213c6164b23969e2d845918b85164136c618c836d1ac128f652087f31aee0bec3878b8d001a28f45a78a611b62358470a8d5b1522229467e852306fe32fa6adcddd0d1a34ca4a4cb4f16c21b3c4a44b3d969e2d844e487f313362cf44a48d5a96c7123c1c08b6313222252704c7f31c12246c70a899d109a0af46064b23969e2d843f9891b1c2a267442688671392252444c8c17171633f2704ce09169e29845918a9111421fcc42489cd1a922c8455f8e5312622c845a78a6116462a444508e5301c2212c4e687f3022628ec7048849144a352455f8d231b3a3a344d889bb135e273c51c8171164e347c5fe868115a638c2498cb3712622dc454b8aa51472280c5928def11360bea729cb21169e29845918a910fe62afc7298b371d3d38264e68b4f14c22c845918a911142291c3f98a3b1c1232cc55f8489194e371454e8a031a92044c5788b4f14c22c8c54889cd1a922c8425b88c51a6636143158cb3194e229431b88b310952bc65938af11c8e331442f4e098fe62d3c5308a911092231c5af48a1914a22847044cc5939e2d3c5308a91198a0db45dd8b8b003e33f2578cb4f14c22c8c5488b211b0a18ac6598ca7114a32fc43c884a916721e46634d1f96422d3c5308b2315221fcc4248d49139a044c5938d1f0a46217c4598e46998b2cdc662893096472c8c4e68d490b8e244c4f187f31a462bc44f88a11077a395471982fb128a2d1c44e8dcb0dd236245238dee968f2d1c4c28bef105a35546738cc3148636fa719c5c7122638cc1de85c71226278c4408ce712ea189c1b782771126372c58080db04622fbc2c5801114ea31ac56d8a3717e616a44a58965197938ce41688951c662fbc48288931602359c6e54b47801a350a6e5c6e91b1236941488da71b952fbe2ad823117dd2bc64e68d4915e227346a485c713c60ef42918acb178a09dc5a34af193c61fcc69183bd1caa2b2c521831704ee24345208af105f62e344d0800d147a2c1c4ed8afc95e325146df8cc293971ba46c4490d877a171c5e28b478d022d1c569890d11292c8e4e68abf164538266538cb296473524590848915fe3a7c5918b37138e227c4398a4f1c1235f631b8b0d9a8e391a4e6cb21169e2afc2448aff16c227346598ca7170a2c8a4e6cabf0fe62d3c5b08b21139a2cdc5868e9e939b266c44f8d7d1399273e4e789cb15e130f66bb8a6f15a9335e563848915fd247e1688cfc91ab13e424e88d4941323e447b8a09128a234448f8cd70b0a303c61e4c53969e2984548891518a528f64d083411479236657585931542236460588e711c1226e6bb87f31092157c44d83f705a233f45c088c3057a22b244dcd770abe1fcc44d88bf1bea34d445d8a5b170233f469bc51f1a6d24be15e8e02919b18ac5884953826223826f8ca91170a3422531c9330fe6213c60689b71c06291c5318dfa9c4b38946d98b369a8f05ec34a8cfc9b6722646d98a911be6) (ReplayFast.packedGroup 6 0x16545758aa11b720d245278da516022f9c531489795fe2d32531c3d301b60fb42d44be78a7e2f9a5afcabb169e2afc2448b5f112e298a5afcaff1699225e44b87f3109e0af44638b5e9187228c4618c2094c724e45318c051c11298e5a78abb145e1fcc55f8489128a298c5278aff179e230c5578b4d1b2e369444e8b0111f2388c17c83d301b634f45cf8b8d19fa37847234a638fe60af45314e09969e2aec55f848915fe2b1a6dcc00b1b71251655d8b4f157e122457f8ac695772aec517c2fb0fe628bc4a286f71c1128be5178bed1aee31845818b4f142e2b1c45183930956230c47c891f170235a43f94c6198c22fb46bb8df509562e043f9884f057a3042630cc61169e2fb46bb8a1710761fcc42782bd187a26d455f8cd698c3285c6308ab3117e1fca630cc6111aa282c5a08007160a217449b8b6c90bb2fb45a78a1710ba2fec45f87f290bb21746bb4bed969e28bc50b83a717da2b1c58188d5141631845a08007082a325458287171a8e24ac48e8967196d351e5a78a2f142e2fb45638b03141623541d38c611682001c5828b6c97db1fcc45fc2bd11460e4c45f884f16bd245648a826317d928be6308a2f109e1fca517ca2f1a8e2e043f982bd13120b2c70189b7181928be5a788c3145e285c6ba89a71362271c5fd89af0da613dc0358aa7131230bc17c8d78935f269c4d787f3057a30324d3cb4f145e285c6ba89d31982269c36984ab1cd235dc69a8aff09122afc5a783a70e3a28bc50b8d75118623844438dbb072604fc5638bfb13a219047378aad0b2609dc56989029b77221c69e8dbb15a934d65a78a17158e2d341c987d116a5269e5a789a7118628bc50b8d751a6a2a9c1c988bd117623cc5fd89890de22e046a88cfd00d630ba668c8c31c4634d46688cc091ef2b7c47b4a17942e254c72288e0942f25143f986f71c11254e4a98a17141e236250bcd77142e34b45de8ac5160635dc50b8d2d158a12ac4618637114e34dc69a88bd159218dc4538ea914922ef450b88e115fe122455f8da7141e12ac4438df51c2236945c083f10c8225a445786f5148231c40a68b4095932b244c48b8119fa26b44b681bd07aa25c24c4cc11109e1fca562cb4f1aee2abc5a6885d90ba37d45c04a17977a285c6d34d2d9a5a24d45de8da7141e14f45624da7969e12ac6d34d2d94f6004449a8d2c9b4f230c4a28da70dee34d44c4889d16062d325dec8d51266281c5de8aeb00162db242ec85d113537d66fa8aca977b24cc5de8a171a952b2e48f8acb19f934de4ee8d36942f1d4c4704bbd928a276437b892f0fe523661d388d8968323845a08bbd0892285c48e4e119c222c0a423c6371d51221e4438d770fe62d3c52788c30956211c69a889d114e30045c58d2b11a22c0c5a6488798020714112891c91ab300446888d51a55211e5a78c01117a211c443889d114e2c2c24e8b031699211e3f98b4f108e293c25588c3154e22f45658c01109e2e2c5858b81093a33f458182f91699211e52784ab11862a9c56589a713a6211c3f9884f171635445c08cfd05f226b467c8a8e95132a24555483d907a1fca41dc83b0fe52e2e4278c01057a304458584ab038a35da600c9450fe61bdc70448f9918612ac69a49899186229c0638d349c2338444c448f791ee23e460048e7874e239a52eca5d196127264e487871715297652e8aae95c32b845584aab95562d3a52eca5d15fd2d3e3f98b4f14c221645488e1510ca358442488a89c2b2d3c530885915221fcc4248e15057a267242cc8591c2a35847468937169e266c17d87f3091e3664416801102ca390c4c68a73171a00346738c431b5e367c5058bc515ce2cc465d8b609b3f0e8c2558da71b3e2e9457e80c51aaa2d82621cc4310bd339e0b28a73105a24543138ce713e6348c72c485f9c8e350c42f4c4394162b9c5988c4290b33a344cd82fb0fe62d3c42c8b210702303c5b08999091e22541de858b105a00446348a6915b628243f98d63041a391c69982bd047e350c2d484b710bd282669d8b8c9a470f8418f8c4293371fcc15e8b4f14c2266c54887f3109e26744548d6093372d3c4cd8b611a4634ac74687f314121bdc704499b8fe6266c42782bd1819247e1fb891e936b0e4c45189b49beb230c2558df4933b26746064e8d9d1a2d3c5308d491be62a42579c62715e537ce55d82fb11c208fc6918b810fe62d3c15e8df316c2044c486885f096e148c41f8b4f0fe62aec17d82bd1be62d846918b8111c2243442f8d2b1b82284241fc83f1c2a2ac41a48ab7178928462918a11096e044c11f8ab115a627f2486c7f3057a350a565c8c713ba147c6174d498fe63a3415e8b4f1a922d844278860987b2aec17d8a41074e119c61e4d499a92348c55d82fb17021fcc15e89e3077a350c42f8a110a462b2c13b890c9a93123c6a48381112a2d8c008865b131a2e425e2c9e31422148c5e24b91969e298455d82fb1c2a20fc548848f1aee35246918b810fe626645b083cd17221c3c2918ad51b5e217a41fcd77107e1fca44dc89b152138264ec892e9d1b348c7468b8105f638245a78a610fe637745b083d31a1e391c38e8d9b0fe62d3c6ee8b611c122afc530891b122e3a7c5098a809d3f2a4472b8e9e9b37352470a8d9b152224d448a83811c5225cc2c5882d002231a45348a8114f6358c4f78901171a))) (q (ReplayFast.packedGroup 5 0x1fcc55f848915fe2abc5a68df1126621944d28abf09122bfc5a68aaf141a1cbc52b8933150a27646be896b04a2399252bcd6f153a04ac52b8d0912662afc2448d6f153a04ac3978a0d11321b947098a270d0204844b58aeb10de2602684cd091522278c3408aeb1302291c5e749e3950a278c74749a58fe62afc2448aff155e2d346f8886512661fcc42789a5157e122457f8b4d11322abc506872f1aa234644998a851afa031c0bd86951cca094468b4d199ade2a7452b8e471a32229c68486f115220f546634a57950a278c52b8a8513c62bca6becd7d1265384e54289330dca22644f18abf0912384c4df8e8f1539384e49988731c262c3268cc9331c8e18dc68c4df190ca24cc55f84891afe37c46228d271b6e2a426f8c93310ca2f546f849d393a624ce49987f3109e231c45182bd1d8524ce4998a07194d24ce55f848915fe2b1a503ca851426281c49989e9122e2544599859511022f9c61f873310ad25464a887f3057a350c4998acd18821b842ca8dfa959b25ac5664951950a284c48b89e9126625440108dfb0b2a220461f486590ca2a12509ca131509276600f812f12752a1654289d90dee24bc3f9493b92aa24ea5afcc411059230e43f884f11852a1655f8a8516be2a2459b889f138e0e4c6664ced913e271c43f8d5119da02641c98cd0914f229c4234a85957e12245428a5d0fe62d7c55f8489153e283c55f848915fe2b1a54fc96b15fe2b1c65388c7159a1a3454f8a4716de24ba54fc1bb126a2a7c53d80111c512a1657f8b4c941f24d45078a850dc20e0447b890094bb1fcc55f848914ba2afc2448a41157e12243f98b5f194e2bfc55782bd116e2aec50783d30dc2389468a8d6f1b662a74291812b11b6301c4c04e259576283c3708e250a46236c5664e2596be329c55d8abf09121fcc57f8aaf057a38945668e450b2a2a8431b834915f5290657f8b4c94bb25ac57f8ac7169a297456687f3057a283409888db1482196c387885f14de2e3252eca5d16be329c6588a9117aa3a1c4be4d158dc20f4c68a8d331c8a08fc550834915620e9c5864d338dc20f4c5078c411a66165412b83a71302243c5584c079542301a46dc3d311b608fc5704afb916e391c1d3871d15f631025b7cb6f13ba345a658c899157e122457f8aaf19622c3c6228d531392213460b8d1695772afc2448aff158d218642782bd10c1297655d8a5c994f2aec6538aaa9a072dcc6814ced96e633b25c6ca2f17192afe55d8abe958f2b1c5a74a9d953a2aaa5a6cb4d169d20f65b9883d1825391e5228e4696bf2d7c1c98abb169e2afc2448897145e2d7c5238939128a27a44998a071202) (q (ReplayFast.packedGroup 3 0x169c50c8cd5116e324c20a8c8b15da399a55fcac712661fcc55f8ced1266274c4e3889f158e1fcc55f8cc111861f441c98b5299db213c6764abf92662a1455f848f077a293c31b8695018e05ec7238d170c4e0e9c45b8a771796295423a81a10e2e2964649898f1c7a239a55fca850fe62afc2448aff155e35fc72a8a129aff21944e38933109e2afc2448d7f10c2349c6228e171521284e69d8b8c913f2b1c44f8932938f2b1c4e3893290ff21fc563cabf09122b1c5098a85126637c455f8489122e2bfc5a68d6f150a37c40dd89351afa394448a88b716bd35be6b78a9d14022e4a563caff158d2d7e3468b5e9be3) (ReplayFast.packedGroup 2 0x138e24cc43289d3113e1fcc55f898713b221cc41e8d03138e227c4e9887f12662b1c3f989d919822afc54a893b109e232461087d119d5340e681884f1cd127664998abf13b225ac6be8a4f0fe62b1c4998a850c4e245c55e8d3b148e2e344f38e351c86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5040000002200040040050000008000020460000021040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5040000002200040040050000008000020460000021040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j19.mpr trivial)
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
  exact peel_all [8,34,58,66,72,77,101,102,106,113,135,160,162,174,186,201,205,234,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b38,b50,b51,b53,b56,b67,b80,b81,b87,b93,b100,b102,b117,b120,b121]) rfl
