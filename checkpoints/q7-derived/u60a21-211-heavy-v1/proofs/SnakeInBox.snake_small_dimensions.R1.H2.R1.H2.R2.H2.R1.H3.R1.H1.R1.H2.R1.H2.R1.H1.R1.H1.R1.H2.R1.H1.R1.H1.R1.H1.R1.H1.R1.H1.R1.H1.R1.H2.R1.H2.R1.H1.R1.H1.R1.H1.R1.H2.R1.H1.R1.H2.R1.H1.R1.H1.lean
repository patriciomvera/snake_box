import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 62129856716879)) (leaf 29140078370853)) (.fork (leaf 1104319288916514748262704726078) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 54139323) (leaf 1049843277800703140339202981928)) (leaf 95111044505643)) (.fork (leaf 4588027) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4211019)) (leaf 53332555767885)) (.fork (leaf 48051224604) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4292941)) (leaf 24740957888517)) (.fork (leaf 665) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 35736342749209)) (leaf 35736342749201)) (.fork (leaf 1010214688548219814063071363096) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4374829) (leaf 66528037642313)) (leaf 74225826193411)) (.fork (leaf 473577759523) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 53331750395921)) (leaf 4473241)) (.fork (leaf 443643552467) (leaf 451160662759))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4489665)) (leaf 43488321625)) (.fork (leaf 767577834835439090877182820374) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1049828770395719859609753681960)) (leaf 137997233119347)) (.fork (leaf 4571573) (leaf 4235779))) (.fork (.fork (.fork (leaf 53598585) (leaf 4473303)) (leaf 911196409186092209084383756336)) (.fork (leaf 105015642808479) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53328528744465)) (leaf 51944013910)) (.fork (leaf 53332689936415) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 450892194535) (leaf 53332287348761)) (leaf 56351433)) (.fork (leaf 80823433846787) (leaf 140202699579599))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4489645)) (leaf 136905775440087)) (.fork (leaf 457201197817) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4456857) (leaf 29139004465157)) (leaf 87421577486363)) (.fork (leaf 4555177) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 577)) (leaf 101717107974313)) (.fork (leaf 57613155) (leaf 4505999))) (.fork (.fork (leaf 118208171532423) (leaf 55024167)) (.fork (leaf 54303183) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 466060649233)) (leaf 4497955)) (.fork (leaf 130303739125805) (leaf 4342113))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 4407711) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4358445)) (leaf 4260161)) (.fork (leaf 44) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 1105924)) (leaf 39033669476355)) (.fork (leaf 35737953558581) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1163730740281207899548793618518)) (leaf 56171187)) (.fork (leaf 4489679) (leaf 4506023))) (.fork (.fork (.fork (leaf 435992208065) (leaf 57629541)) (leaf 123710025162911)) (.fork (leaf 48856629288) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1124114240803434059977488121926)) (leaf 62128917192777)) (.fork (leaf 66527500738601) (leaf 4391245))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4555257)) (leaf 1168690358751333830316596461656)) (.fork (leaf 141304358772929) (leaf 136904298930391))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 85222151577731)) (leaf 124808194449539)) (.fork (leaf 1064685864255900868649226977326) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4227393) (leaf 46173003905)) (leaf 136901614280857)) (.fork (leaf 70927023611969) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 16084304263614980227)) (leaf 822024830477183337389646970892)) (.fork (leaf 4374789) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 33538661785629)) (leaf 476799378221)) (.fork (leaf 732911281978543928618877485064) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 43431850270727)) (leaf 1005271996146377638875499642902)) (.fork (leaf 575) (leaf 4571545))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 58384705)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 56875785)) (leaf 131407143362735)) (.fork (leaf 29138736029701) (leaf 55417431))) (.fork (.fork (leaf 67626206978075) (leaf 452771472107)) (.fork (leaf 62129453998121) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 762606125262424593148619816980)) (leaf 4407731)) (.fork (leaf 54663675) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4506029) (leaf 48934106112023)) (leaf 841863303177095435342177665044)) (.fork (leaf 118208171548823) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4227369)) (leaf 120407194820635)) (.fork (leaf 137997233119323) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 51129505521691)) (leaf 121510062301261)) (.fork (leaf 4424149) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 57072417)) (leaf 57088803)) (.fork (leaf 124802288099427) (leaf 47245819920))) (.fork (.fork (.fork (leaf 55450203) (leaf 140202699514015)) (leaf 135805190037671)) (.fork (leaf 83022322917507) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 105015105904783)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4235779) (leaf 58384765))) (.fork (.fork (.fork (leaf 57056031) (leaf 4456849)) (leaf 136905641074869)) (.fork (leaf 114912724033613) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 139105067032699)) (leaf 58384717)) (.fork (leaf 53330676293661) (leaf 55777923))) (.fork (.fork (.fork (leaf 4424193) (leaf 1208304440598833875863278780520)) (leaf 53332287332425)) (.fork (leaf 100617059360903) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 851768033450251791294591041560)) (leaf 629)) (.fork (leaf 911196409186092210184164016208) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 58384741) (leaf 136904835899561)) (leaf 57727649128487)) (.fork (leaf 4309265) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 66528037642341)) (leaf 4587989)) (.fork (leaf 4587981) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 54843921)) (leaf 792339655980340863884071403552)) (.fork (leaf 55530505150469) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 34636696870927)) (leaf 579)) (.fork (leaf 4432411) (leaf 58384657))) (.fork (.fork (leaf 140202833862871) (leaf 4325717)) (.fork (leaf 58186665) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 55531042054213)) (leaf 46732801122309)) (.fork (leaf 51407077454) (leaf 4210983))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4260209)) (leaf 599)) (.fork (leaf 76425118900227) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 42334217674757)) (leaf 4522491)) (.fork (leaf 50601672770) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 48453926946) (leaf 931005867666333557036501762104)) (leaf 35737416605713)) (.fork (leaf 121509793341517) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 62127843434573)) (leaf 87420906365063)) (.fork (leaf 131403384971431) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4465183)) (leaf 67626341195803)) (.fork (leaf 4497955) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 649)) (leaf 70927023743073)) (.fork (leaf 31339638497305) (leaf 463107498759))) (.fork (.fork (leaf 44535523156041) (leaf 1109271653573446052925511303232)) (.fork (leaf 1010224360840251973481320841240) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 40266702889)) (leaf 53332690001951)) (.fork (leaf 123709622509781) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 4358521) (leaf 58039191)) (leaf 727958917284696619459446849542)) (.fork (leaf 655) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 673482905652448238364382052364)) (leaf 4456879)) (.fork (leaf 68727060930605) (leaf 4243813))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 138003542139035)) (leaf 15976151900248694787)) (.fork (leaf 940910596906454227163330347068) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 67626072694811)) (leaf 35737953542169)) (.fork (leaf 4440475) (leaf 133))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 135805726941411)) (leaf 4407803)) (.fork (leaf 70926889525345) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 55040553)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709085556881) (leaf 84122371432583))) (.fork (.fork (leaf 130307497500845) (leaf 139103053717709)) (.fork (leaf 668530540958600925356459376646) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57809787)) (leaf 827006209981051255601953816590)) (.fork (leaf 792339658304644129070137147440) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 72018481422339)) (leaf 1049843277800734667185996464168)) (.fork (leaf 70927023825015) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 46574649350)) (leaf 4325661)) (.fork (leaf 990414902064898750246514917392) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4276569)) (leaf 435857973953)) (.fork (leaf 473846227747) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 112705378295821)) (leaf 911196408632676376074215096368)) (.fork (leaf 673482905652448238364382035976) (leaf 56711925))) (.fork (.fork (.fork (leaf 4325757) (leaf 643)) (leaf 4473301)) (.fork (leaf 583) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 127005338443943)) (leaf 673482905652376172523805573128)) (.fork (leaf 136905775308983) (leaf 4522489))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 55531042086981)) (leaf 440690401997)) (.fork (leaf 434515632827) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 26)) (leaf 1247920940039705215139034103928)) (.fork (leaf 92918464454791) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 470893077275) (leaf 68726792429613)) (leaf 4424093)) (.fork (leaf 931005867408065628105368862776) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 67627817787491)) (leaf 87421443301511)) (.fork (leaf 53008689) (leaf 4440565))) (.fork (.fork (.fork (leaf 4342099) (leaf 70926889590881)) (leaf 113811198828687)) (.fork (leaf 86322065793051) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4522453)) (leaf 4555181)) (.fork (leaf 53795217) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4374849)) (leaf 125909315919971)) (.fork (leaf 95111849844781) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 141303956119769)) (leaf 53942691)) (.fork (leaf 99509359501333) (leaf 4260217))) (.fork (.fork (leaf 17043571204103) (leaf 1247920940039705221737177612408)) (.fork (leaf 53331750395977) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1109252612881106658073752371264)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4292909) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53025075)) (leaf 4571537)) (.fork (leaf 4227417) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 43435608825863)) (leaf 4276521)) (.fork (leaf 95115071037453) (leaf 57730333745223))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 54499815)) (leaf 851768033450220264447797690392)) (.fork (leaf 970605443289509498214958530568) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 56154801)) (leaf 45501833335)) (.fork (leaf 100617059377319) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 57285435) (leaf 4588033)) (leaf 53582199)) (.fork (leaf 55073325) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 136904835915945)) (leaf 58383297)) (.fork (leaf 1005271995260933923337441165334) (leaf 136904298930389))) (.fork (.fork (leaf 44964896879) (leaf 52228882915351)) (.fork (leaf 68726792233005) (leaf 4227401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 134702859460661)) (leaf 98416693764227)) (.fork (leaf 141304224751841) (leaf 53746059))) (.fork (.fork (.fork (leaf 54696447) (leaf 443777786579)) (leaf 671)) (.fork (leaf 16079734143533146123) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4424089)) (leaf 469282267927)) (.fork (leaf 141304358969569) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 4391269) (leaf 473711993635)) (leaf 70927023808625)) (.fork (leaf 138004481663099) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 140202833862863)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1168683104938148213610415063128) (leaf 4227345))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 1158785629363652716749034913876)) (leaf 58384669)) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 46734412161093)) (leaf 56892171)) (.fork (leaf 4325697) (leaf 41743278143))) (.fork (.fork (leaf 107211712913411) (leaf 69825498701855)) (.fork (leaf 4407703) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 78624276406403)) (leaf 99509627953173)) (.fork (leaf 136905775554777) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 23641312026627)) (leaf 95115071070253)) (.fork (leaf 437334549187) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 72019286745091)) (leaf 4407743)) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 56515293)) (leaf 122606218076311)) (.fork (leaf 455456154355) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 66526963769429)) (leaf 66526426865737)) (.fork (leaf 113811198697607) (leaf 4374825))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4440525)) (leaf 1084509830362490931463398277174)) (.fork (leaf 30238247673863) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 70927023808609)) (leaf 445254361817)) (.fork (leaf 4489725) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 140204577906811)) (leaf 38655893521)) (.fork (leaf 1064700371365736244199323451438) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 50064736314)) (leaf 95111849811981)) (.fork (leaf 469013799703) (leaf 43085619283))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 106115557138605)) (leaf 85218258313243)) (.fork (leaf 53332287348809) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 136903762043093)) (leaf 53330676293649)) (.fork (leaf 4571549) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4571561) (leaf 871577492225609516479219892256)) (leaf 62128917192781)) (.fork (leaf 792339658304644129070137081888) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 118209782145159)) (leaf 693292364427837485998026178568)) (.fork (leaf 57662313) (leaf 4276553))) (.fork (.fork (.fork (leaf 4587983) (leaf 137997098901595)) (leaf 54680061)) (.fork (leaf 4506001) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 112706183602251)) (leaf 4596271)) (.fork (leaf 120406926319643) (leaf 4243757))) (.fork (.fork (leaf 53565813) (leaf 18144022437911)) (.fork (leaf 105015105904807) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 451026428647)) (leaf 54876693)) (.fork (leaf 453979579121) (leaf 475322802985))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1064700371882249584611597336622)) (leaf 91819355463811)) (.fork (leaf 4260169) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 92919001325703)) (leaf 4358525)) (.fork (leaf 14844279480323) (leaf 44025258081))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 7129)) (leaf 812149115899509319876720771140)) (.fork (leaf 57449295) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 57990033)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4276505) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4325659) (leaf 120406926254107)) (leaf 4227357)) (.fork (leaf 58384761) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 827006209981051255601953849414)) (leaf 55958169)) (.fork (leaf 439213826761) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4440533) (leaf 48185458718)) (.fork (leaf 5014110) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 109411541508227)) (leaf 965653078595662189055595044870)) (.fork (leaf 812149115309177476872504115208) (leaf 4555265))) (.fork (.fork (.fork (leaf 58384681) (leaf 4555261)) (leaf 140204444672231)) (.fork (leaf 53959077) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4260159)) (leaf 4342043)) (.fork (leaf 4325729) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4538769) (leaf 56924943)) (leaf 55827081)) (.fork (leaf 24740152582149) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 107212249784323)) (leaf 439079592649)) (.fork (leaf 99515801968661) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 437468783299)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 137996964618331)) (leaf 42336097181701)) (.fork (leaf 136905641238745) (leaf 53328528777233))) (.fork (.fork (leaf 56548065) (leaf 18143888220177)) (.fork (leaf 4505993) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1238016210762704572061983604852)) (leaf 4506061)) (.fork (leaf 7194383321030331514884) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58384737)) (leaf 4456953)) (.fork (leaf 1158785629363652716749034520660) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 87421577420827)) (leaf 955748349207967563039883952259)) (.fork (leaf 127008828317795) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 53926305) (leaf 57432909)) (leaf 41877512257)) (.fork (leaf 123710025212113) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 911196409186092210183895384112)) (leaf 121509793849421)) (.fork (leaf 461496689413) (leaf 4391243))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 119311441272983)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 1242968575382764907675556167798)) (leaf 461765157637)) (.fork (leaf 1143928535577249675705230868558) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4276581)) (leaf 85221614641283)) (.fork (leaf 139103053652125) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 58384753)) (leaf 48934106603603)) (.fork (leaf 623) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 86322064891931)) (leaf 112707257376845)) (.fork (leaf 1188499817268455153417153937504) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 130306155323469)) (leaf 47833655336967)) (.fork (leaf 139103322218653) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4374827) (leaf 1262776220732490710621275799678)) (leaf 673482905652448238364382052360)) (.fork (leaf 4391241) (leaf 53614971))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1257824460501553204927940493436)) (leaf 58006419)) (.fork (leaf 647) (leaf 4243789))) (.fork (.fork (.fork (leaf 56367819) (leaf 47380054034)) (leaf 463241732871)) (.fork (leaf 140204713140347) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 99509359386645)) (leaf 653)) (.fork (leaf 53332555767837) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 55614063) (leaf 4309291)) (.fork (leaf 4407759) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 47830836387863)) (leaf 52229017165851)) (.fork (leaf 1252872095844639916863203786938) (leaf 681))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 121510330736797)) (leaf 4555235)) (.fork (leaf 4506031) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4292989)) (leaf 4588001)) (.fork (leaf 140204578660475) (leaf 4407751))) (.fork (.fork (.fork (leaf 4538779) (leaf 1188490447982663666200514658400)) (leaf 1064700371882249584611865968782)) (.fork (leaf 123710025162959) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 70926621089889)) (leaf 4260193)) (.fork (leaf 44535388905489) (leaf 58384695))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53332555702301)) (leaf 970605442699177659059233914888)) (.fork (leaf 46734143692805) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 15971647750865510403)) (leaf 4407799)) (.fork (leaf 53823291506) (leaf 470624609051))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4473257)) (leaf 4538755)) (.fork (leaf 35737416605737) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 55237185)) (leaf 134705812644067)) (.fork (leaf 851768033450251791294590943256) (leaf 4424073))) (.fork (.fork (.fork (leaf 4563499) (leaf 113810124972175)) (leaf 871577492225609516479488393296)) (.fork (leaf 85214097530891) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332287299657)) (leaf 122608365592731)) (.fork (leaf 66526426865689) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4571585) (leaf 53975463)) (leaf 141304358985919)) (.fork (leaf 72019286728707) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 66524279136309)) (leaf 43432789811215)) (.fork (leaf 99509896388629) (leaf 56498907))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141304224768237)) (leaf 141303956300009)) (.fork (leaf 91818818592899) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 1109271653573455062323789299776)) (leaf 4571547)) (.fork (leaf 4522431) (leaf 24740957921293))) (.fork (.fork (leaf 123709622493337) (leaf 14844413698051)) (.fork (leaf 54494462076) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4473305)) (leaf 68725718556749)) (.fork (leaf 4276601) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4538837) (leaf 117110136348821)) (leaf 139105067163771)) (.fork (leaf 631) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4325753)) (leaf 45631544647683)) (.fork (leaf 1247920940039705221736103870584) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4571523) (leaf 87421711769627)) (leaf 4391281)) (.fork (leaf 69827243729007) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4243717)) (leaf 4309253)) (.fork (leaf 70927023349823) (leaf 4358465))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53762445)) (leaf 455590388467)) (.fork (leaf 56908557) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53332287348821)) (leaf 985462536780692576485103419406)) (.fork (leaf 53332690018391) (leaf 437737251523))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 95115071037483)) (leaf 68725718491165)) (.fork (leaf 4309361) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 124807791796355)) (leaf 98)) (.fork (leaf 4358513) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1010224360840251973481320742936)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62126769446957)) (leaf 436126442177)) (.fork (leaf 112707257344069) (leaf 39192829977))) (.fork (.fork (.fork (leaf 122) (leaf 106115288703129)) (leaf 4506063)) (.fork (leaf 80814775779332) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53286355050)) (leaf 69827243532351)) (.fork (leaf 136905641205941) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 54352341) (leaf 737863646672391243276268879882)) (leaf 4522465)) (.fork (leaf 4473315) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 70926084202601)) (leaf 99513654485013)) (.fork (leaf 4374813) (leaf 95119232573485))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 742796666782183246296282071052)) (.fork (leaf 4301323) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 990405230067978467210733617168)) (leaf 129208120270947)) (.fork (leaf 47834058006599) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 42817151055) (leaf 112707257475149)) (leaf 123709890928845)) (.fork (leaf 18143888236565) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 625)) (leaf 1158785629363639204299945443412)) (.fork (leaf 99516339658901) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 127005338427527)) (leaf 4243739)) (.fork (leaf 68727329169461) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 140204444672215)) (leaf 443509318355)) (.fork (leaf 141304358985951) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 18144022454287)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424105) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 85221748859011)) (leaf 85214231765019)) (.fork (leaf 122609976598687) (leaf 4342033))) (.fork (.fork (leaf 4424109) (leaf 57731139264581)) (.fork (leaf 139100905971885) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 139103322218709)) (leaf 139103322218701)) (.fork (leaf 4210971) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4268551)) (leaf 1143928535577245169356555534414)) (.fork (leaf 112711552868493) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 2163392811492445440261135065858036871672676356)) (leaf 141304224555201)) (.fork (leaf 56187573) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4506083) (leaf 112705378295877)) (leaf 4522391)) (.fork (leaf 55401045) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1267728283084220674327277469824)) (leaf 140202833862815)) (.fork (leaf 464852542219) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4374809) (leaf 118207768879239)) (leaf 4309293)) (.fork (leaf 85214231748619) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4358443)) (leaf 64328209031237)) (.fork (leaf 137997098901619) (leaf 53188935))) (.fork (.fork (leaf 120407060602907) (leaf 53002939)) (.fork (leaf 645) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 39058595863)) (leaf 57645927)) (.fork (leaf 4489697) (leaf 4456919))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 68727732084829)) (leaf 250)) (.fork (leaf 52212482138) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4538849)) (leaf 4292939)) (.fork (leaf 4292907) (leaf 4522487))) (.fork (.fork (.fork (leaf 38790127635) (leaf 99517815234611)) (leaf 35736342700049)) (.fork (leaf 1059748007188411278803332268172) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4440477)) (leaf 4522397)) (.fork (leaf 106115691372719) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 51809779796) (leaf 66524279119897)) (leaf 69827243728959)) (.fork (leaf 101716972740661) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 58219437)) (leaf 140200686117039)) (.fork (leaf 58022805) (leaf 4456873))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4407779)) (leaf 827006209390692394298373619726)) (.fork (leaf 35736342732817) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 841863304062557166928214507588)) (leaf 128104447402121)) (.fork (leaf 53205321) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 812149115899509319876720754696)) (leaf 4227333)) (.fork (leaf 62127843385361) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 469148033815)) (leaf 454248047345)) (.fork (leaf 53330676293663) (leaf 57826173))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 85218258296859)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 69827243663455)) (leaf 4440573)) (.fork (leaf 55528894341157) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 125909316690019)) (leaf 46440415236)) (.fork (leaf 4555201) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4563499)) (leaf 861672762837928402911926845468)) (.fork (leaf 136904298930329) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 31339772813353) (leaf 172)) (.fork (leaf 99517413531813) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 881482221023039860632889884708)) (leaf 464718308107)) (.fork (leaf 4243837) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 455724622579) (leaf 35736342732825)) (leaf 452368769771)) (.fork (leaf 123709622509721) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 454113813233)) (leaf 58384685)) (.fork (leaf 70926889607261) (leaf 55990941))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 732911281978543932467369508872)) (leaf 141304224751809)) (.fork (leaf 437603017411) (leaf 48934106505287))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 443375084243)) (leaf 69823350956063)) (.fork (leaf 58203051) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4407727) (leaf 99509896421429)) (leaf 470758843163)) (.fork (leaf 935920755438411884356153589818) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 457335431929)) (leaf 4399639)) (.fork (leaf 641) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 35738356211743) (leaf 4489627)) (.fork (leaf 4424169) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53332690001999)) (leaf 55253571)) (.fork (leaf 62125695672361) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4260137) (leaf 4260135)) (leaf 69823350956087)) (.fork (leaf 136901614297269) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 461630923525)) (leaf 39035280089091)) (.fork (leaf 4407767) (leaf 4456897))) (.fork (.fork (.fork (leaf 49796268086) (leaf 585)) (leaf 4325657)) (.fork (leaf 4227373) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 438945358537)) (leaf 639)) (.fork (leaf 4530727) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 70927023824991)) (leaf 72018749874179)) (.fork (leaf 4432411) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 990414902064898750246649167888)) (leaf 30238650343447)) (.fork (leaf 4358441) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 5021748)) (.fork (leaf 457066963705) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 140203773255855)) (leaf 1168690358493065901385463300184)) (.fork (leaf 58384665) (leaf 460288582399))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4440501)) (leaf 4325755)) (.fork (leaf 68727597867061) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4440571)) (leaf 46843117578)) (.fork (leaf 58384725) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4260113)) (leaf 57269049)) (.fork (leaf 635) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4522495)) (leaf 123710025179351)) (.fork (leaf 444985893593) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 69827109511223)) (leaf 31339772813337)) (.fork (leaf 4424129) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4342041)) (leaf 931005867666333555936184696888)) (.fork (leaf 693292364427837485998026178580) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 841863304062557166928214392852)) (leaf 99513654550581)) (.fork (leaf 66526426767385) (leaf 4489647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4588003)) (leaf 4440531)) (.fork (leaf 21441483431939) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4366867)) (leaf 56138415)) (.fork (leaf 140204578824383) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4292891)) (leaf 67627683438675)) (.fork (leaf 57105189) (leaf 4587993))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 657)) (leaf 96218610196615)) (.fork (leaf 54532587) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 55630449)) (leaf 62129454227497)) (.fork (leaf 4473267) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 836910939368709853920291733522)) (leaf 732911280207620468745741565960)) (.fork (leaf 101716973494325) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4522395)) (leaf 52231030431771)) (.fork (leaf 464449839883) (leaf 4440469))) (.fork (.fork (leaf 57465681) (leaf 117110136316053)) (.fork (leaf 127008023044231) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4473337)) (leaf 4210987)) (.fork (leaf 42334217707533) (leaf 4522493))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53332287234073)) (leaf 18144022437905)) (.fork (leaf 53331750035473) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53221707)) (leaf 121510330736837)) (.fork (leaf 1079557465668652625655670014100) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 105015105872015)) (leaf 4506089)) (.fork (leaf 4243763) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 76424849481731)) (leaf 70926621139049)) (.fork (leaf 4473239) (leaf 53401953))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 464584073995)) (leaf 139104127393965)) (.fork (leaf 130) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4571571)) (leaf 4210959)) (.fork (leaf 123709890896077) (leaf 4456929))) (.fork (.fork (leaf 53017886822) (leaf 990414902064898750246649135120)) (.fork (leaf 96217938911367) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 52642485)) (leaf 52822711)) (.fork (leaf 4473321) (leaf 4440451))) (.fork (.fork (.fork (leaf 4489723) (leaf 693292363247137775041065943048)) (leaf 473980461859)) (.fork (leaf 4211023) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 445120127705)) (leaf 138004616012003)) (.fork (leaf 45636067449) (leaf 4424081))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 47832447000599)) (leaf 668530539777937239348428750854)) (.fork (leaf 615) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4243741)) (leaf 4530727)) (.fork (leaf 64328477483107) (leaf 54483429))) (.fork (.fork (.fork (leaf 43756789853) (leaf 66528305913909)) (leaf 55433817)) (.fork (leaf 871577492225609516479488393248) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 1247920940039705221737177874552)) (leaf 55056939)) (.fork (leaf 130303739076653) (leaf 4334095))) (.fork (.fork (leaf 4374801) (leaf 4227441)) (.fork (leaf 53778831) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd41fb807696d72dac0904b9d8f320a625cdc3b907e52e665ae87c506fa206c3068b9780262e4e1ac84c096a32d445a6899d007214fc16382d304ae05cc3458b5696c31de45af8a5514a22d825c1c33d155a2aac5538b810e56258c2aa89df16e6197c5c1848e972b2c44435864509ea2e342ab8407172a2d344ce8b51161e095c0b98b890d160c1c5ab841705a60d2c29f844904da04945c94b95858e0e1452f82d2972712d40ef4b8d90922c3c5c64b9184c61ca457e8b0110a12e3e4248b8d914e077a5c4cb4d133a2a0c53f825702e61a2c5aa4b8b96e2283c5068a07171628345038b8105022b4456a8b890bb92e2e4b18ad315b20a042ee86a301792e265b186a3044e2e1e4a58b858aaa25f25c1c89f07892e065b8833d017a1cac35185550bba25f456d822716c52dfe2c78557080e297c1c282d296fb23842e6828496c724545b189d513ae22142478081087d2d8e5a5883f01d61da4040888513b6123a5bdcb7716e22dec272894b0aaa1ff405e8b5b12fa089c0408b63091e280456a828096c718d4272894b0aaa02f43fe8b6296f72dc45bb87fd09ca02f45028a0b16f30a0456885dc96ef18d45b8c1ed16eb1f1c113891516e62dd44eb89db16e12dd65ba82a50df61f1c186822712c60204554848e96eb03ac21f883f169627544428aa3154a123c4b185fb061a1bea5b9c9d913ba2dc64c88b4b110a2dbe3b4883e96db0b1c1c2840696d70ffc19e81010e2626542b680cf11f203844164b6987fe2b7456b89b3006e17145b3c5dd14020a025b2c3c5091d2d8e2ee8b5b15b625f4247822701012d86114806496bb24445ae4b5f8bee2d7638883dc96b72d6c5008a0905022b4c4b14b5b8bba2b4456c82811406258a5acc3f314f61c8a5abca7d15022d561f98b290e452d4e1698a7d10d62cac1f94b5192722d3e4638b4d933a0caa5a5c6790acd2d263468506968f0cbc2834b458fda141a5a1c1770a0d2d062d98506967f096c2834b3d8e3e141a59dc03d0a0d2ce64b98506966f19542834b358426141a599c507076a06aa598c507052606aa597c5070ea606aa596c507105206aa595c5070a1606aa594c50706c606aa593c55f0bcd2c960fc85e696471d3c337850696431d3c3eb8506963f1d3c25f8506963b15243a74b1b92f21d3a58cc65b0e9d2c5e3df874e962b10cc3a74b138d7a1d3a588c74f033a10aa587c74f050610aa586c74f083610aa585c74f12ce10aa584c5070386035a583c50706e2035a582c5070036035a581c5071372035a580c74f0eb20d7a57fc74f08620d7a57ec74f01ba0d7a57dc74f10560d7a57cc92d0bcd2bde1c385e695eb179c01d829095e7179c17f829095e3179c108829095df179c375829095db179c038829095d712cc06b4ae98b1a035a573c70101ad2b9600f80d695c7105406b4ae181ae25744124adf81ae0bb44124add81ae12244124adb81ae220c4124ad981ae15844124ad781ae07ec4124ad581ae0e944124ad381ae016c4124ad181ae262c4124acf81ae1d741af4acd81ae10d41af4acb81ae037c1af4ac981ae20c41af4ac78d42179a562c33b0bcd2b0e3fd85e695830d7c0c080d6957f0d7c46d80d6957b0d7c2e180d6957720f41af4ab98a3a0d7a55bc37306bd2ad600e835e95671ac41af4ab186920d7a557c80d06bd2ab61af887d00012aae1af81f500012aa61af83a100012a9e1af805700012a961af866900012a8e1af831900012a8623581aa953f04340d54a9d90ce06aa54dc54703552a661c581aa952f25dc0d54a958cb206aa549c30503552a4648381aa951f0a5c0d54a8d8eae06aa545c1ab139a141a544c1ab0d86141a543c35703552a160d588fd0a0d2a0e0d582890a0d2a060d584210a0d29fe0d5896d0a0d29f60d582fb0a0d29ee0d587b50a0d29e60d587c9085529de0d584af085529d60d588a5085529ce1ea829094e3024c1484a6f924a0a42536c60b052129ae15c829094d31df41484a6789f610aa532c5db0855298e13f842a94c310ac2b2874e94bf10ac124874e94bb06ac093882494b706ac43c882494b306ac2ac882494af06ac0f8882494ab26c41484a5382b20a42528c8ab0521293e2cc8290949b08dc1484a4b8e0e0a42524c3d30521291e14880750bcd29162f5829094870a4414a85e694830a4421685e6947f0a4428685e6947b0a440d785e694770a441b285e694730a444e585e6946f0a4428085e6946b0a4406885e6946710041484a3189de2092517c18d104928b64748824945717544124a298e7e2092513c4131049289606388249447256c4124a218c82209250fc98910492876335882494370c6c4124a19904a1c2406b4a17904a024406b4a15904a248c06b4a138c122092508c8250ef6035a507c82501f6035a506c8250a5a035a505c82506f6035a504c8250056035a503c825134e035a502c8250666035a501c8250fe2035a500c82509b6035a4ffc825091600024fec14b052127ee44c829093f3160414849f7843e0a424fac6f3052127ce1de829093e3000403d882493df0004486882493db00042f9882493d7000414e882493d312dc00049e78b2200024f2c22f0001278e000885f06bd2786000854106bd277e00087b706bd2776000888d06bd276e000857706bd276600083b306bd275e000806f06bd2756000890506bd) (ReplayFast.packedGroup 6 0x34e63ec8d3788fe000a54bcc650d362a5c0e94d35870a3462699cc6f0ab534c65968b3307e60b4c43585b10da6118c4da89509a5f1fd41fb4d2d89861dfa53bc7230fd21c6a53aca7514ee0012695c13306c12b3e62c8ace996b32d45bb4d1d95022cb45988b3307e61c8c68e886a96af13541f485b10fd22d5a5aac46307d216c43f48b549a53260c11681de9a4f09dc30f4c5398a61b5a692c359124131e663c82d29a470b043514d21828e01dc261826108a21a5a677ccef05a5347e2618450996f1e4436f4d038d2e340a65fcb77197e2dd465b87429a3b31d42ab85b1080e118c3534d1b8da61c0a68cc4070aad32ce65988f89a2f30c44314cb796ca32dc1a84b65980a2d9268ac377056d344e160813500d2169a688c13500d222fa5afcc4916bd2d764af898c96bf0f0437b8b5f02562d72687c9bd16a30abc0aa8b5396a62d441364d0d822e1144685c6970e4934261ff833d058233d667a85a69a0f1a5c1d38d058b4211425c7cb8f1022010a681c26100ed2d3e1c28b4f016534062d084510d2e098403b4cff98460a3267ec4ed0ce133ee4ba8c170cad33e63a287b099ef252c272845b117e33d6034882d026a1d7c27f841c99e7107409a806899e30ddc0ab4cef965a2ccc1f98b6d90d62d345b68556996b32d41274acf959e2c0458381b099db23e4675c713019e15b44ca4b5383de04945a9840699d30ddc1a74ce78bba33744164ce583b62bda671c5e119c325a4104867f07c22dda66fc99111093376639845b0e2626542b680cf11f2038437881e30a9615fc21b875f06aa13fc3a2841d0f6204d41d7806902d6169c49a82c1006e1a8c1ff894b024215545ad889f16e6258c4be822719560a6266dc8550fe9336627681ac99af30140d34cd58266042a669c24719a320b40db875f1039330e66189d5110a10fc5bd845b0e2626542b680cf11f203844164ccf95120ee2666c843147e0aa2665cc0716160d3c35b82e912b21e9c2a18bf7157a2b0457b4b8196e22e04351896315b21772664c50515660a32663c9f3187a0c9c662c16514460912661cb4b107e03ac5bd845b0e2626542b680cf11f203844164cc19902258a65fc94b09ca116c65ec713105a2654070856d11f2033a65dcaa3091d32e62aa872b050132de1278cb5932a15b406788f9196703844164c8f991e274a658c3670266221a5b2cc2910412dce4ef8b6516e532be5f382a70ef20eb25adc33d0cbe0e5c2aa894b0e561a8c5ad4ca3989a328a656c5af104132ae5538aab16c5326656282f91952326447b4ca9958a2c9c21d82f90f49329e1ac89d2994b1e444a64ca382ce2052650c1c7108e256436f84c8993f1afc64ec37707c5326e4738366993325343c889c8992f13b428a4c958d0a0912649c79103b9324636f888712b2239c4238367038e303c2ec4c8f86b2004a646c36d08fe002a645c9d319130d644e04b83955a2aac4b189df14122dcc2478b83078a2d6c44f86a3190a197a643c97d12c52e1e5008a030bba258c3518b86990b252c2aa4c8396e2139422d8198990325f41134b778332215c0c18b7696a721ac5958b2f16a631d43918a7b150231fa5a9c6a708c6095c2d882c7070a2d4a63fc3f305a62d3463ec2c7070931ee63a872298f3095c1638385080e0e742ab895110d626d45958c7788c616c41f94c75933a1a2a5a6cb4d02e52d3e5a780a898e71ff45bb4b71817a2dc25bac87716e931c633c88ba98df027c4984c6d8c260afa635c78308a931a629a81d498cf0e040194c65935e1a72631c3390ff13186271817e98bf23642e04c5d84c61ca262dc3fb017531664a2862c98af0b5c3ce4c5588ee046a629c38f0091314618587c2989f12a40a64c4d9136160a625c2230de931261df807e988f039c41c4c458a320702621c9b70d5531061a28806987f13a40c34c3d91c2173261dc2710e7130e60c28b5c986f17245ae4c3584d62d72619c73316b930c65ae83db0bcd30be5ae809b0bcd2be657c8b5c985b14c45ae4c2b83a22d72614c37d16b9309e0178b5c984b26ac5ae4c238d322d72610c33716b9307e3fb8b5c983b13845ae4c1b82fa2d7260cc29f16b9305e5ae876116bd30565ae80e316bd304e5ae883516bd30465ae81bf16bd303e5ae836f16bd30365ae801516bd302e5ae86a916bd30265ae834316bd301e5ae87190bcd30165ae83e70bcd300e33c80789803242c5ae4bff8bde2d725fec29b16b92fee33c855297f319e41ca4bf78cf2120c1af4bf58d9e2d7a5f9c39b16bd2fc60278b5e97df25fc5af4bed8cc22d7a5f5c30f16bd2fa65af80350521295652a8b5e97cf2d7c34f829097cb251c5af4be38c5e2d7a5f0c2d916bd2f7e3cf8b5e97bb11e45af4bdb823a2d7a5ecc87316bd2f5e2a78b5e97ab079c5af4bd387222d7a5e8cb5d0d5a2d7a5e7cb5d068e2d7a5e6c80916bd2f2e5af84eb16b92f265af818916b92f1e5af88e316b92f165af85cf16b92f0e5af827316b92f065af873b16b92efe5ae840d16bd2ef65af80c316b92eee5af895716b92ee65af82e516b92ede5af898716b92ed65af826705212ece5af872d052128ce5198b5e97632d7c13e8b5c975f10645af4bad81962d7a5d5c96116bd2ea63238b5e974f0bc45af4ba58f5a2d7a5d1c67903952e865ae8b5f0c26103427582bf0e5e1a0a5cfc70f10aa)) (q (ReplayFast.packedGroup 6 0xfcc41685b10ebe135427f8903083a04d40cc80691a1233742d385dd058217d45c1897d08fa16b42998031015a1d0c6ee8de3028d37be3918c750fd216c436483f317d229ac5f88cce9bd72c0457d8147180230dc24d4b9b98de2e1437880470c52137429780990ce62b5c6f0830705de2c444358b4d058e35e4408804309ea257c4c6870f10aa1fd405b824311e2359c23183e9166a15e417483890a4a2c0457d8de90e4631d43f485b10d920fcc5f48a731bd62e6a6f6c3e916022bec63a87e90b621b241f98be9199e37ae5e88bf3028e300424d4de983c615fc6b38463185e2b4450a8cab044e2ab45558a7b07e620b42d8875f09aa13fc481841d0b5a04d40cc80691a1233742d381210bba0b046db85f51706379c299803112fa1924056847d1586071c5fe87429bcf1dac46080309bcb2e1437880470c52137429780990ce62b5c6f0830705de2c444358b4d058e35e4408804309ea257c4c6870f10aa1fd405b81e30afe090c4788d6708c62cd42bc82e9071214946178ad1142a32ac5808afb155a2aac31d87cb09020fcc0a385b119f6300426a8c7518be240c391882d0332342466e81210bba36dc2fa89ad0ed6071c56186489bc714a403b4de195a229fc1f98b850de2011c31484dd0a5e02643398a83105a1c8c6f08c7511e216c42318d669bc32b5c56a8ad30f560bbc4c683070e1e28340cc88550bba1fd405b8cdc9bbf315429d4ddd98b62c0457d812d186e1eea6edcac315ae2b545698c05187a2dfc6ec83ed133e206c35f89c905d225643d385790a862fdc57b8b1116722cd26eccc47180a363c4108c8f0d8e23244ac854311462bda5bfc7850b5e323a6c2c4491b0a2dfc4354c8f988e301461e8c8f10352d9e2f883549b632a145418a7f1b612dc65b8828098e72afc5608592997f310c1204c8794c22ecc5e08c86996b2a9c14c854b0de2310c0cc8cb5197e22741a84c8383322b7456b845b190631cc5b34ce181c233826ebcc6d17962efc4cc4dd5942a07da6e9cbe915121a445f58b9a9ba31c34607892a9b9f1c4c4ca856d019e23e4070857f112e1d7c3ad84ff17b634426e6ca5d14ae29b427e84b09b9725f42c24c87902e2efc0da8ba309ae0ac25c0c9d713be278c5028a0b13222de45b18b810aaa089c5698c86970328145058b810501372649d86ed1489371e444849505920fac11d87af040a01945128a1d142537160428dc38ae212526e0c7ab131936fe3878854969f2d3c1694dbd8cf207aa6d4cc2f17fa2b1c3b281c699b702dc3878cda971719141d385a108a21a5c3928b3113c20a6408b81990afe330c378854b016e1fd442a870f131a257c1838b8b1b5220b26ddc46d177e188a6cccc471b3136e65028a0b16f2040438989950ada033c47c80e1105936de02584ab02a22dcc1cb8962971b163c224834b019207f40b182bb005a16f443787990e4a0a6434b8b8d08a213d42d08645074d36d6075843f107e22144ea8b4a9b67297c6d8cc791a832db463d4b5796ae35026d7c6ff075136b62a5821c9b5729846238bb3132e04dc49d884b0d722e8c5e588169b531d7c1608d3589fe33ce67985a696f30cf44a5872b0d462de26bccd791a6a2e326d3caf9189a20526d2cc69011531f657f8afb164e17e43d24b89950a2e2463e82d29b47078c2bf4b85954e330c0cc4b8795f231344794b5b95c22b7c56e8ad7067a2d6c5c3889f05022dcc3958b8512c536860358bc10fc12d665988b2d169b095c5a68c7516b133b60708cec9b3f338c4164c9594a61dac64a4d9d99e21afa6cdc47f06d9323e64788209b331f145b24d97884a304447f4d95988e1f146c74d91989a2f9c6c84d938f2617b40874d9190822f742b44d8f980a20846c6cc8f16f933a667483e29b17316c5808afb19f6264c65bccb703b9362644b875a9b0f095c30e4d8588922d4c58681de9b072be42ec812f10293606618843b164e218a6bfc2e9138e2c4a6bec16b126935ee6268af91029341e1ac881e973b0c1c68781fd02c60aec01685bd10de2e743928b951a0d2db65948b2f07e62db41694d7994be0b4a6bbc1671ab535d622d8c730bb935ce5c989c09a9b313457c84bb087635326a3cd4714f631e26b8cad915b6059c6ad834f13820ba420887a713a62fdc2d78b649a3b2ccc43585571a3a101a688c41d1a220d426b7c377017134765988d1d14f629f439182d318ea33be1c28257058d347668e8cee9adb2fcc4e74d6989aa35a26b5c46307d235a62d887e916b1359e588886b161e072452f82d3136a077c4a88d658da608b26b1c70f01f935861648009150d357e42484f49abb313440a4d5b95f2313440a4d479a82101c1ce855712a221ac6a382d29ab3316c4e74d5789da06ca6aac4a70eb5354e5c684f49a1b168468682989aa331ac38b4d4f8b421dfc10c4d199a3221aa6a6c4c9196217626a5c82d0ebe13fa6a4c0b307e62d3430e4d47936a2cbc6a2c4630e46350e3f483e89a83135412b82c7070a0b4a698cc790b1e11241a58645082e13d418388491a621c0a53acc5b14e9338e28b8ce299c306846704b5196a200825bbc24f16ed343e687827a96a72d4c25a4a7794ee217267bc951136a0b4a65ac1e30afe10dc1aa87450f620ebc2668cb519ee0b0437885550a960a646558c81170534fe14c8d3d8a961bc269dc3590a89) (ReplayFast.packedGroup 6 0x34c652f8d309bc337841d54db787ca066c4934da998b6295c52d8353175e14225afcaf9184a2e6a6f1ca3317c2265a67fcc3d15fe2bec30b8c989a4f051c45b88549b032a2457f8afb1952360469384029a6b11fc2d54d1398b623d422689ce99ab3134032824b0ad137765ff8ddc9ab72c0457d8c251ab62ffc1b38cd509352de65b9855516f20b040cc4b5b98921e6a5b4cc4908e92d2e67686f1105a078c2a5857f16962da43af8227024213fc5ad841d1a260662656cc05188e08946564c899912207a5b4c82d16d21d7c69a878697030d643934cdd846a0ad45a64db58942215436c870e99bf2fdc1bb87a693b731540814cbb8bf60a9421f8cbb13b6275c66f4cbb997636d26bec7450f620ebc6be4de5805a0aec5acc1631b0b07f4687cd0f01920d2c6c282c716b211246f2858e99c7338c4164d098696105a676c82d19da320a5c1c67316f702645cec52f1b3f13743148d3d9a7a0eec6cf4b8d8292278e4f18b8d1b622e726f2cdb1060d278e68e8b8c9a7b011c378838d1a79330e66186f10a962ab414c4cc383322a946614d3d970a0a625abc6a716ae118a5a5ccab053132066408d3d169532065558298969706645518cc296df2dbc5a54db99ad236e42aa4d699ad232044f189d71acd35a64ef8de112c5359e4c88b629bc337846b380d711620d7a6b3cd67104a1fcc06b4d678002234c1af4de19bc2359c00085b906bd359e412833501ad378606b815f06bd35e6636828a96e732ac1138aad1556197c4be889f16e6258a5a6cb1110d62d341638d7909ea2e1437880470c52137429780990ce632ac1138ad7166a15e41748de1060e0bbc4788d6708c618744af898d0e1e090c42a87f5016e0fdc0f1857f1ad237945bd882d0ebe13fc20e813500d2169c0cc82c1170625f4684847d03c615fc416875f09fe107409a80690b4e06641608ad115562ab466e85dd1702374c45f8713132a15b4067881d06ba083c1c4834f185e33fc6f18c6f141231341078b0115f62e6c4798c0f1822308c612862b184e312c1a88743036e02cc27b8b5f04062e9c3c98c5f05661eec0a34cff905a374c1a78c2f19fe309c3328b9a99ff14941a781e30afe1d7c27f841d026a01a445f8713132a15b4067881d1bc60f5c1c4835b0c6602cc67f8525142a36a267fc74319fe2c0457d8db717de0acc05884ce9b6f051c0748cfb1802126c62f8bd1099e1c8403b4cff86a2301467f8ad1155a2aac6db82b317521e4c0878a210bba33740cc4db7985e2854553814701d230040e38ac317f533fe67f8b0f1616319c4944b7b9bca2e1437880470c52137429780990ce62b5c6f0830705de23c46b384631ad21b241ae8971162221ac5a682c71af213d44af898d0e1e21543fa80b703c6225c2bf83f70486187459a857905d20e2429288b515a22a9c6da8b7b1956089c5568aab0eb62f9c6db8b8503c6225c3ad8d6708c631d42d883f317ce2c0457d81cf14d637a46f68a910816051c6f58cfb0166317c5ef84cf128201da6dbc723105a1d7c27f841d026a0664034845b1a1233742d381210bba0b046db8457170625f423e8ce7170a225c3f7875a99cf339c5e78dcf17ba2f7c3a180b317fa0b9c3068a510f8a0eb4220864899cf115c5f38a150dba21046d4874296bf28cc329813d0ffe0ec422f8b5e9ba72a9c6da8b7b08b606626f7cbef0566133a6aecc671251378e6178bcf1bc619940598bd9036e091c6ae4de3979e30bc5cd4de998c203a46678bf3028d37965c286f1008e18a426e852f013219cc56b8de1060e0bbc4788d6708c635a43648971162221ac5a682c71af213d44af898d0e1e21543fa80b703c6225c4088ad1155a2aac0218de518c237a46f18ad7170a1bc4023862909ba14bc04c86731bc20c1c17788f11ace118c6b48c2f16222b5c59a857905d20d3c4358b850de2011c31484dd0a5e02643398de1060e0bbc4788d6708c62d3430e82c71af213d44af898d0e1e21543fa80b71022010c6f78de51bd22b445568aab12061b246e983f30b6231d4391819919ce318405b81e30afe32ac1138aad1412258c4be8d0908fa2b926f1c75b17ce378c5c281e3112e1d6c5568aab105a29440cc8cdd0bba115c6574de38e4631d42d883f3105a29ac5288199199e33745e085dd054e01926b4cd6907d1374e6308c2f14f61c8c63a85b114d6374c0598c271735379e1538a4f075a28c46f34ae58bea2b945cd8c25184e1d0c05980ed011a0dfa572c5f5170a02dc0f188970de2011c1fb875b054e0dfc01888b300ed2e6e62685d89bcb2e1437880470c52137429780990ce62b5c6f0830705de2c444358b4d058e35e4408804311e2359c2318de51bd313643918c750b620de41f94de5970a1bc4023862909ba14bc04c867315ae378418382ef162221ac5a682c71af2204402184f512be263438788550fea02dc12188f11ace118c59a857905d20e242928de51bda37a43914ded98ea37b42d88a6b07e537be6378def18c237926f7cc6f170a1bc4023862909ba14bc04c867315ae378418382ef11e2359c23183e91bde2e6c5728b1115ae2cd42bc82e9025231bc43d8b850de2011c31484dd0a5e02643398de1060e0bbc4358b4d058e35e4408804309ea257c4c6870f10aa1fd405b81e30afe0fdc12188f11ace118c1c48ad11956089c5568aab14f6))) (q (q (ReplayFast.packedGroup 6 0x2b2c62086269ee32bf462888d09edf28cc62383b09edb28cc62386e29ed728cc6238996995f29446268cae9ed327b461d83f89ecf27b461d85be98a729746294f6594ae31842734f63989602827b0cbe7189a1b727afcbe7189a01927aecbe7189a0eb27adca33188e265a7acca33188e15ba7abcbe7189a08127aacbe7189a15a2635cc6b11853d4e5658c4108e13d4662286e69e9f311429c4f4d989a2be427c4f4b989a2be44794f49989608027a3cc4d15f2065a7a2cc3b157e132a7a1cc05188e208266bcc4719ad3d066028c47120133266238c0519913cfe6238c05051927fe6238c050a09316662c89ff12dd3cf6031848f110a197c62d4c0397621e443778c02971b20b40db8b8d0be21b02670c82d19c206da5b3c82d171a2d9a67cc35119f20ebc2664b7786a22ddc067856c9a47066469185dc9aeb35d40cc4d7d9afa066279dc19905820cf279cc19908b6139279bc2810e86171423e4b7585021d0c3958b749e6b0a042e2812099df33bc1694dad85a60d041704b7b860e12845bd895f00b92d46183804316a2105a684c307089234225aecb5d060d2e0e5c182ef060d34b60a382191b0a34b26cfc1470432367c45b80fc973b2e7412181469a3f051c6c28d1e96b32d6430782189ac708646b18d9e9bcb0a6403b8de511ae045a671c2990eb636b46714d0b8532342c08b4f33806e1772798c3f3016616c43c74a7794ee0fca6a1c0b30e46350c3c74d879b0e02ca687cd0f0ac61282797c6d9094134be03b8d2f1a7935964358d6503bd346e68d886a9e5b21ac02980889e57229c0ef4b5396a6077a794c04308921aca4f1c043109220426aac9e31aa9291637f857b14892e8e37f844b17453c9e37f83ca9e4b1bfc3d94f238ae203cc5d14f218ae2082a78fc57113093c762b8866c9e3715c412e4b3582661ee459a4b138266144c5894af78266119457b4f19826618f278bc13313a13c5623f81bb16253c4e23f810915ed2fde23f873d17ed3c4623f859e9e1f11fc1894f0d88fe1942785c47f0dc13c2623f83fc9e0f11fc2014f0586b20dac5894c1986b201f460c4f0386b203145fb4f0186b208fa77fc35910153bf61ac87549df70d6412f4ef9819a05045224a13819a1f4c5094dd5819a0bac6ea4ef7819a0ac45d14ef5819a2592779c0cd0c993bc6066817a9ddf03340ff4eed925e22445224ccf925e12746674eeb925e08aa774c92f02713b9e497864a9dcb24bc17b4ee38a22088460c4ae38a2213cc5714ee18a22062c5fb4de986ee00946f44edf86ee15e459a4e4186ee0c447204edd86ee1d0457149e186ee1d9c4f04edb86ee134a76cc3770d253b5e1bb848c9dab0ddc1fa4ed38c4208ec5094ed18c420cfa767c62111013b3631084de9d9718843a44ec98c4218625e6c57d00322f32763c57d0b36284a762c57d042e333a761c57d10fe3752760c57d10962e8a75fc57d0ea13af62be86629d771d0c13282dc9d731d0c1ff847c9d6f1d0c4a58b749977258c324839702a1372e4b186491b9632ea75ac791111e2cd2759c79100222c4a758c791121e3062757c7910a862bda756c79104f22b8a755c7910c7e2fda754c791085d3a9e3de8cce9d4b224c6674ea3828a333a750c6c9199d2a1e06d8a869d3f143c5434e9d842a291274dc3b714893a6624b8a449d2f12146ea4e958f523752749c55d1ba93a462ba8dd49d1f22bc5094e8d82ba284a745c4bd14253a263b98ba29d0f149c5d14e8580da2e8a741c84f1bd13a0609f8b349cff0c0459a4e7d89322cd273dc0b5022539e64178b129cef218457b4e7580a23902739c19315c539c62eb8ae29cdf23bc5714e6d8ba62fda735c80512a139a64c187029ccf07244784e658fea02da731c83309fd36ae1ff812096ef26545bb4b6f89562dba62dc89f16df0f145b74d5b98b6356a643cc871b5535366328d4c993330f464c4de3988e378a6c5cc651b15344e5f78d129b27310c6c94def98da37ba662cc3d1989398663289929adb316c6b64e5f98b6001272ecc5f081d396e63280669cb331941914c5598aa0b0a72bcc5508b9395662a87889ca7310c49f4e5198be09d2727cc3d11ed393661e85de9c9730f440d4e4998be1652723cc5f1151391662f82329c87312408c4e41942e1f3271fcc3d0fb5317662e80269c7b31242a64e3b98861e4a71ccc6d099d38de62d849a9c6b30bc0e34e3398da1d2a718cc5b0f7538be62d81429c5b316c1814e2b98ca19f2714cc650fb9389e62183d89c4b310c04b4e2398ca1322710cc651325387e62e80f69c3b310c30649e193c210f270dcc6d13313866624814e9c2f31b42f24e1598da034a709cc5f0ba1384663289ac9c1f310c0874e0d98860b3a705cc6503a5382663285329c0f31941bf4e0598da0c92701cc6d0d0538065e888029bff31542024dfd98de21ea6fdcc650d3537e663280309bef30f41224df594c2205a6f9cc3d117137c661e84c495cb30f42d14dcf987a0592673cc550b8d37ae62a88dc952331543984ded987a067a6f4ca8b134533565f38cd497372be45cd4dd594aa37526c1cc4d1b052d966238b6496c331345b04cfb98b633ea6cbcc6d1b2d31d66218dd098072b246014ba397662e8a667cbe9199d36866368da09b77310c6dd4a2198b6209c5e58508998f294c6634ca395f2328a6bbcc251aed) (ReplayFast.packedGroup 6 0x340c5058a09155a2a9c6638c5b03ca2b92840caad19562a9c7d3ccbb13b227744ef8fa6a0ff34145568cab1e762de46d58a091976340c4fb8a0b14121ba46f881e5040641f65d390689b232e142bf8d911b1141ee79d8d4b19e5364650a8b73155a2c446558d191a962d5c67986e912e23cec5bc8dab1d72282465d8a4f13ee36445168df29913309c42d86051af232248225077a0ee33ea83ccb0f1fd532565b98eb91e7633cc6a5857f03c62b5c5ca83a71a0a14a46814af395ae2e541d38d0515a22dcc6a9907314be2bcc8368d6519ee2b5c5ca83a71a0a2b4462f8b8516022bec67d8c951fae3f3c73289a1011a36fc7e590771e5d325662f8afb160233ec50a8ad716e62d746df8e6503c615fc6a58cf31e762de46d58eb9134202345bd9077195628245568cbb20da359467b8d8709aa1ba44fb8c9495e73b8c07a8fcf1d722d7479d8dbf19e6368e7328da31a953b8e5ca83a7170a2e746938fe59fca2d7283bcc37071234540858f171a7611a46178aad184e41dc162885b169a165c7c28af31dc541de613905d1af22cfc83ac597169941ce8368b0f1e56278a838ca4d07e21482837cb731ba633cc6888f3b149a0fc46f18eb8a0db2e146e08b831b7e3f92835cb0115f630e471b506989fa3a12771cee31f372edc7cd50679f1a27247255065980a30bc56287c51f1a3de46ca89c91e261c747254d659cce2c3c5888d64a0c734144118e651a06353c088819b199a3e2402c8bf11b6541867298f1b0f5d417e12a89fea0bb2c0457e8e1ea0b72b6c56c8eaaa0b33f0c4d98a0f141a281c7d58f3315b62b645688d671e6e330282bcba91c75415652f8b6d0b1d414e6d8858ea0a32934528903d1a21396e1e48e5aa09f04f43128f8917823dba826c63b0a563a82825cc2b13fd412658f8d19164e31fa823c6171c9541162638f4ca0872b545698bf69f573ae47d58b74a08323144ff503f940e28346918b70a07b35546a5503b967a2d1472c4b4996922d0472c503995ba3b7a81bcbb706b209bc05f5035965a39ba819cbef1c0540c679c8d751d6e2b4448b8b70a05f1fbc0e78d40a05b089444e8eb91b9540ae6978dbf0c8a2d741d38b4b205334146814c5993e626ec6624e459ab2397c7228423062a3b2c62c4e459ab2397c2118e449a7b348c5b84d219e7235d45688b709b0b36140dc86bb1a412e7e5cf8d3ca04f19740b8889d1852408c1908b6518120d6c812cd6f16b5408e2d78c29113a3d0c69c8cbe9fbb3cec7ee5019a0322d92810ccf71a35407e5f98fe8a03b349c6974e078bea381a80dcbdd1c1d40664f0835aa02f2f6c7ac50159f32021c6e45013958e3e32731cc851cc633cc8088ad11a45404679d8cb8a01f29b474c500d88820f1c805cf331971401679d9004a01330ac66450079aea3ce45008b70a00b2dd47fd8eb6a00730ac65650019b5626cc7998a011e693ffe4ec89dd1ffb264479e4ffb9402348a5c1cdc1170636fc7fcce6516953fde4348f889feb25c4539863b095a3a845e08f5e999f172c6674ff397ea3e227f8c9fb175e3a127f7c0a31c9d3fb61bc8ea09ad713546b54feb96a63ca27f4ce5f1ada108c62c4fe7996633aa7f2ce651fad3f8e4b884d51dea31dc6c3802917d63a9a7dccbfd15a232fc7dc8fd29cd33ebc5428a8314fe39a468d8dad16562cbc53b4faf9f5e2a1467b4fe19e7628345038fdc9fbf3ae479b8ad11e653f7675b8b7515a2348a7edca5d14ae29b42584fd9941a35d45038ad11e722dc27ebc1e31a7e15fc7eaccf51f653f4e5fe8e1c9f8f3f1c63f4fd1940e2dc47e18a0d1e6632e45b98d0b1a4615fc67a4fcf9f8628347998eb71d72348c5b98fc199e6342c7e04fcd95922b2c65f4fcb950629fc7e4cd871a923f1e5948c7a955335546a58cf3141a281c6428fb19f62348a6e5cdcb1552192432f815095532a945548b629f8b3ccc5ba4fc396ce35f27e0c57f1a953efe22c84a51f7b392c5cb8cbe9b2b2ff45638b651b2a1b1c2c48f8c9f77308c7a14fb992863dd27dbcc2304aa091c7dacf431916369a7d9ca0d140e2de27d8cf3b15a232e2638ca11141e37841018c709f5f2a0c53f84d516a93eb67d68a0f141a281c79d8d2315b62b645688d67197233027d6ca0f140e32145b88fab95aa2b4c6608d669f5328345078dcb1a463212650ca15185e32825b7c063091e22144b1864904ca1e8c3658b6e9bcf31346328de69923313457c8c9098e326440318c709733310c5cc4d8f988e363a6b8cc47184635c262dc063091e22144b1839718b53e9e031848f110a19240258b6e9b2b30a46ca4df5976a1bfc0068df49f4b28d437f85e312d53e8e5da8571138637d268bca89026624f468b4fa1946a03340d1896a9f3f28d449788fb12d53e7628888df017d38d650a8511055a38d27cdc377081202fa7ccca350c42107c4b54f97976a15f435c8df49f2b2edc2be839f0ccd3e4e51a857d0e8e25aa7c8ca890f22119c68b4e018f221a947004f8f8f221cd405f4f8d942a1e444238e349f172ed40da8df49f132ed40d48df49f0f28d4143896a9f0b2a241668d169f072a240558d169f032a2430f8d169eff28542928e349efb28543b88e349ef728540788e349ef328542238e349ba3310c37c84a51ba137be5f28dee9b9b1c544fd8dcc9eef2b2c62082d49eeb2b2c62081149ee7)) (q (ReplayFast.packedGroup 6 0x340c8a4c7152265451e5f78a6d081644b63488ea09adb23d46b650839942388c60b82071a0e35e2872c8f5124d45168a18ac315a241e45888d531a322d5c4b8820f14be33bc5b98c85170a374c57f8afb19e63cec69191451d72433c17c876521ca450c83c82f916e633cc79d91451d72354c5688c851a462b0c68e8b95074e341473290831a0543960f18d89227632446c882690d5e001c72c8c5f19521e9422790f9169a2bc46888b4920762d0c6118f4b00161adc6cd8f0f1f1a2df43828c171802109c70b8e5ca257216c82e51459aa62c445368ac320f234645ab882314be374c57f8afb17fa0be43b28ca11f1a38d417389c90d6e09a45a78ca918fe1a445f58b7d16be3a843e281c51a2241440588520a06f40dc60c4d919922388a841cd1d172a0e9c5888d1916ae443462f87751a4e44a660080e91941450e83c90c91366450c8948d5321062c4468c8b570dd236444fb8a5302de37da894cf35210227dc6a98b111a322d5c3748a5302de37da8a1d0c91366450c83c90831622354c68c8b5712e2297c677912919ba2d3c892912f207944a65888d531a3241e4841912916ae1ba48a28a6d158e297c5888d531a3234745ca83a71a9615fc0f18e6522562b445ab897119de43244d98dab1d763ccc5fe8f8d1c6a1adc2348b5f207a29448728f5f1eba2d3c5e084571bba31ec8968d26a28b42044fb8a5302de37da8a1cf35210227dc6a98b111a322d5c3748a5302de37da89bd13719dd450621d8e7ea27f354c68e8aad1556355c57181671e9544f61738b4ea277355c71a8c0f173544e65348111088944de1e884bb215141de5f28e0ea1eb27dc1298df69b23354c6a5857f03c6399468e8b95074e34146818c431aa61c546c850cf94a2433a6c8cd9121922b448408dab1e66354c68e8b95074e2c4468c8b5714be43d462f877506ea0f3c6938b4f180203a483b51358b6a1a446a051339622354c68c8b5710460444290513194da2c446a98d1916ae34745ca83a720c543368668e1ca25f2944872512d96da102c750512b96ae318415180e918fe349c53990baa253354c83c9083162234645ab86e9225227dc529816f1bed44a66378d5314be2c4468c8cef219226cc8408ebb17fa40bc81e8ac70eca3e3435b8b5ea24f3c1c7bc50839aa633cc79d8dab21064202892c3d109762d32841ccf316e6420c808512398462e6a841ccf316e632145688d23162234645ab86e914a605bc841512183c6362288fcd4b0afe078c7328dbf16ba2cb4598909ea23b315c3408e110ec6353a88dcd4b0afe078c7328dbf16ba2cb4598910ea23303045358ea0a22f13641bc8d40a19f2f748674ff99fca353c7fc511592e242845e58bbf1ebe3d8451f8aa1222741346a050eba21e16b4875511189a238445158dbaa21f13641bc909ea1d738446fd85f50c76427a87cca0b141243e46dd8ba721d544365058a09041e43bc8798202a16742cc870510b941628248778203174e406a884cf3b1d713f9632283a7170a358c6a78fe4993f327c72b50e79c2237ec2fa90e6a20f2eb439b8e90a20b12046ac50fb95ae43ea881ca5914ae382a880cb731f66404456b8b5ca15f2e145b98d551b122aa40f18e651b7e2d7456b90aea1ff432c86f8d4aa1fb43244d98dab1e6a3cec56b8ad119e63ccc87dca0d21c143e65f08e0ea1ef2e9485050f59416282410790c913662ab455390ef16de43ce5d390f193f641a2877c1951b7543b65938c7ea1d7065410150e9a07a33ca873cc7b0c762db2872cbdf19aa3d7c63d802916d9438e56e90e196ba352c86fcdbf21bb15fc73281e2a1b7318428d8e91175a2e72842cdab1a96421286ccd0303c5435e630851b1d222eb4693507795ae2e541d38b0115f636fc69390771e5d43563f781cf213d434e5df8e84a1a321d45a650cfa05e3d7a866cc171c29432e6d88d1d16b94236527908ca1932d9c6be50c789b20de44298fc895cb2b9451e8df09eeb41747ba50c5a0da35945888b571f5e34646a58d530afe078c7328dbf16ba2cb45988d6aa18727d46fb50c194da111285fc5cb217142f620590bb97e63a8285ccba513fa3a4285bcba7040542d67af8a491a963442859cb31165a42c667790a9a15231fa7eacb73215a3212857d0af15ba3f545ae50af96e632146a58cf3215b348c5009010a15735246c390a994f631ea853c9b31e6e3ae4852ca011e65428e5268520a14327f44a98e90a13f31ec63b4a318ef232bc5188df8a13b29b4290509b962241cc68c8b5712e2294466a8f5f039e36ca84cc13d1b8642443d78f5ea12f27dc6624de7941627dc5278be71bce282c50489f7149e2f9c5168a2f03ca3d74101813105ea3b9c5d98f99148a184484a4de79be619d436d898f1dde3b9c04e8f5f1bce2ef448d9014a12b246c6fc509394b2295c6fc509189aa14ac1988b54a11f3e442818e14a11b422c6a9890312e23d7422b8a311bf218ec6d9508b9aa614ac1988db2a1132d5c68c508795ae2c445ab8d191a96354c66dc57f16ba336c0f1508599e63cea83fcad116e632146918d4b19e5420e4fb8cc49b232b5c5ca83a71a0a2b445b98b111a322d9c5ab8d7d0dd226cc6c881e3210636440f18b111a322d5c4b88ad7172a0e9c50a907f19e640f45ee8a5119aa3d7c0e78db2a1073ae475d8f3b1e664204679903d149e) (ReplayFast.packedGroup 6 0x34645ab86e922262b8c6798d4b0afe078c732908b22fe44fc23491431a3a2e541d390c9136645b46a98b111a322d5c37489f714a637da8b6d0811e6a254c88390b922d945ee5a78f511a0231fc8b58b2718c212048bd4ae396e63cec8088dab15c545fe5888d531a322d5c3748b731aaa40f48428cf315c64042889cd53162229b452f8d1916ae2854889917f22262b1c6a98a5f22862c4468c8cef222e2d5c4818d1d172a0e9c613918119e6352c2bf8b9b03c61adc4e08e6522c2349464a8dfaa3032b446a98b111a322d5c3748b73190a3cec6918dab2102294c84b517f969e2fb47fb876f16f1444e5688d531622422c52f91431a3233bc88b8d1d172a0e9c6828b5712062dcc642908d207a078c6798e651a4645f48738b4f0c06340a845ca6d1aa6297c8a18b111a3233bc88b8b57104625c4528908b1ebe03bc5e08a9f222545f65638ad11aa6297c8a18b111a3233bc88b8b5712061ba468e8b95074e2dcc6428f3b1a4636ac873908118be27dc529915d1be6349c51784811bf145ee7c18c391a4d45de8a18d531a3a2e541d38b111a322d5c8509177176245e62fc906aa2ef240c4a991071bf21d8c6cf51759e6a42028b9cb111aa6346452f8b57228634745ca83a71a0a240c6778b732022254c8b586031a0544564818953222a37e2846cad122862c446a98d1916ae2dcc6428b850afe36246a58cf31e76348c6d5908d210133a672b8ce91735417662f8603109a41746938d2ea2b739945618d0518be45748ad8d269a03180c680517197263f4a82ecac716022bec489913b08d233ea64acac718be45748a18b111aa634645ab89031a3a2e541d38dbf1a4e036446580f5192a37e47978bfd18c63e3482e83c310b62d328b7cb73123e14a48b18eb89a8326944668d40a2db458c75d516b952e37ec63d89a516d945a661c8c7d0bf23c1c7c0516798663e428b2ce41069d2de68a18a5f1622354c68c8cef16ae3d445b68c7b119a2b444818d1d172a0e9c8648b73152e37e4046884d0bea2de47998cf31d72352c5fe8b5f0afe1adc0f18c931cca453c69351639bba349a8b0cc6109023e346008d26a2bb3004489915d22a5457e68b8f7ca2bb38d4234515b8a52340a8a7d1431aa634745ca83a71a0a2c4468c8b571206297c6778b0115f637745a78f5116da31fc63d8c391c62317c54b83e51a05451631d8ea0a1af34143018d02a27b326c7be508ba2862c446a98d1916ae25c48458f5c9ea318ec53989a51ea1454e5808afb180230dc71851439622354c68c8b5712e21ba452f8cef15fe2bec83c9143142a454c89b914b169e44bc8ac903d1aaa31fc67990851faa2b8c30b8c98a297452c6774f5197d63a828a9d143142a41e46a98d1d172a0e9c5888d1916ae297c5b99153220e3d4489e8b111aa634645ab8a5f0daa2d3c8ac8c7f1872360289ecd271cca078c2bf8d4b19e63cec7ea8cff18fe42fc8ac913c9ea3354c58891431a322d5c3748f511622354c68c8b572286441c4fe9153142a41e44b88d1d172a0e9c52f8cef21ae349c36a8b4f225e451489f915918fe2c9c8a7515994da172c896cbeb225945466799108a2a7450c50a90791aa634745889153158a0be48a88e6503c615fc6a58cf31faa185c8ab8cff1c9e366c73e51578c2e11ec7278e2922ab325c24951539aa62c448a18d1916ae1ba48a88f519cca078c2bf908515c74204529816f218545465888d531a322d5c8a1910713fa285483c8d1d172a0e9c5568b0115562bec8a890d71a4e228c67d84690216324c57186df1c5611ec59a8f0d9872345a83bcb731d722e9483b5151962234645ab910713fa34745ca83a716022bec86b91511a4d452e15a8235215144f689e8eb8a19f37745a7514f98723e0a8a2cc5f228641e46a98d1d172a0e9c5888d1916ae083c52f8b8516e640f46c48cf303c63cec7328d270daa07cc5a78eb917ca2e9470751519c4632de65b8cfaa20f27f48835143a0f2297c6a98b111a322dcc8a19151228641e45888d531a322d5c4b88a5f19de451466e9125169e44bc81e9125170a354c52f8b111a3233bc5ab897119ba2d3c8978d8903c639943b282f915a234745ca83a71a0a083c5b98c8515fe2bec6798f3b1a46453c1348ca9169a31fc867914718be349c0f98d03221a3ae2867cd531a3a2e541d38b111a322d5c52f8b6d167e451c6c58d26a28b450c5618ad120f2354c68e8b95074e2c4468c8b5714be2c3c57f8afb154e45146a5857f03c6399417c8765219e452c81e8c91227639641348007089e32a43d28b4d18fe2bc45a4903b16863d2c00586b71382366c7868f0f1f1a3bec5c08b7d181e305c6048c0117fa3ddc6938e43228e1c145a7914d1ea1433e83c876505f229b46a98a5f1a9615fc0f18e65158634745ca83a7162234646778b571942305c6008d811a4e31fc5f9840b1d423644817903ca2a340446799151226e40f456282f9219d454617c8ac51aa62c445b9901119e634745568aab15fe2bec867903d227e09a46548e7f098e3d2c00586b71b363ab430b8e4ea19f2dcc8088cf31622354c68c8b5712e2297c5b38cef219226cc81790cf14a23d7c79b8bcf17a62f6c5c68cf90f8a09546c7514f958638d45d88c0117fa349c75c82b320ed45362138e16a29729b46a98d1d172a0e9c6828b111a32297c677902f14a2)))) (q (q (q (ReplayFast.packedGroup 6 0x43fc5e98bdb1b7e453c6888e6522d541fe88e907ea21713545ab8faf210e346467990731e76348c8858b1116ae346483982f90eca13545638a5114da2b5c8898aff15f62ff48be8f791942361c78381f317be03e46548ee31ebe3f8c2058c76a2173ae45ee8c7102620bd43d791731e4e3c6c29088692216361a68bd113215e29445368a1521fa2b445f3906d1aca2dcc642908113ee446437486750db6263c7d790871dce33cc6918a0b22e63d7c7cc8bbd1b91448656b911320da35947d78b5d1b7e39940f1857f16e6421c6798f3b1ba633ac6388bd317b62f746688d111d72095488ac7c51b293e4e2d6877914a229b48368d6519ee444c4b8890310463d7c7ae80ef17822a7c8268f9319e6424c88f4f9394da29443bc89711ebe2f0482685ad104603bc7ae8a9f177a240c5f38b73190a3ecc6918a87141628c47d080871d31379e2d6877914da2b448368d6516e632144fb8f631f5e421c6798de71a453d8e5288be70dd225c44118df31ebe3d7407789ed177a2f4c5168a9f1d323d8c7c988bca1af444c83f8b7298e313545288f5f19aa073c5aa507fa0e6426c87f8bdd22a144764b8820f158e29448368d6519ee2b4488990c916e60be488e8cf321f63ccc83f8eb90afe2f740f18f5f19aa39940e780f91b7e447c7e48b8514ae296c1478429041e2b5c88986451b9a31c486b91291dc61dd447a8a20a1af317c3e88dbb0d6a3cba88eca5115a22dcc6428fb31e76348c75c910b17ba3d7c66a81cf01f23f22868c2f90eca2b1c57f8afb1f1a3de436f8f071cb232a4868516b9b2a078c2bf917784aa33426a0cbfd01aa2b1c56b911315fe2bec3b282f91f1a3de465086df1e0e317c0f983171cb232a45c28ee3169a23d443a8fe5047a3fc410d889518e22dea8b9c1cf0fde358288cc16f13ee37da6cfcd3916c9420e87d8d22970b19141d38d05170a340c7eb902aa2bb2b5c8898b8916ba2e7a7e3ccef066214ac7e3510b8eca0be45618ad722262dcc588917d1d722f74885915d1942388c7718c0f182e2ec444390831c1e360459a885b0fd62dea885cc5f221545f65fe82e7194142365248bdb19a9453e6e987c5205634445248bdb0c4a3d6a8bfc765158e32828a1cc0f1f19422e1238da6a2272c446a98d1914be444c84590a9169e31bc8a18b571046240c6778a6d0b5a3d445b68c7b10d22fb47fb8ccd0ede2a746fc50a999de18142cb90a8a0eb181483a508ba28616b4845917f222631bc8a18b111aa634645ab89031a3a2e541d38b8516e6362481e81e319e6399479d90111faa36fc8508953220e2ec45d28dfb1bf2349c75c8c5f18c60b2c8a78f2f07120c2468a8b90a2ff450c2d6917f228616b48468cf3211640f2846d11318de450c5888d531a322d5c4118a5f1e7636ac84088c1211a078c7328a6d22fa294c5a788690a41444e8a185ad22862c446a98d1916ae240c68e8b95074e297c6778aff15f6444c5628d9f223245cc5a78f511a822db463f8c7b164e45dc6798d4b227e15fc13481e31cca34048b5911d18c21e928bbca5f1622354c68c8cef16ae450c8b98b4f1ea22db463d8c7f1a82444c88c8d9f158a2dcc79d90111faa254c85c8eb916be002c35b8d9b1926185c8bb86811c9d45ce88991191b3e2b148a18d531a3a2e541d38b111a322d5c52f8cef155a2aac6138b9b00161adc6cd8c931d5a45cc6798d4b0c2e15fc72781e30d02445c5369062a2e72b148a18b111aa634645ab88231a3a2e541d38a5f19de2dcc6e98f3b2022254c88390b91d7237746938e6503c615fc6a586171c961f146978d11222e29b48385119a2862c446a98d1916ae240c4b88d1d172a0e9c52f8cef22322d3c7a88d4116da31ec8b98cf31a9640f42bf8bdf03c63d8486b8aa11c2145ce6a98a5f16223464677914322322d3c6a08d9f16ae2e145b9901122e6445489051199b3e450c6a98d1d172a0e9c52f8b111a3233bc5ab8b8516e6445c8458d89207a078c6798e651e7640448508953220e42e45e58d271d72446461b8ddd18fe042c59385f91a2d367e8898ac522862c446a98d1916ae240c68e8b95074e297c6778aff15f628548bf8d9f19e6352c2bf81e31cca445c82e8d5314be450c5888d1919de445c6cf8cf31a9615fc0f18e65222645fc5628b57120634745ca83a7184e2e6c35b916122b637ea82ecb4f1ea241745bc8b6d18fe318463d8b272276447413487a49b3f444c8bf8ad1158a450c5888d531a322d5c4818d1d172a0e9c52f8cef16e6321457f8afb1e76348c6cf911322fe450c5888d531a322d5c4818d1d172a0e9c52f8cef1a8241748734d9f969e309c5cd800b0d6e366c783911714da439c62f915d22f6393c0518d9f18c218ec8764d9fa22e240c6fc85f5054231ec6cf916d16d943b687687a4a2db2fcc7f6517b958a16247c68bfd1d72247c07a901ca2ff2c446a98d1916ae25c452f8cef22fe2d3c8bd8cf3225e40f28bdcb111aa6346452f8b57228645fc5a78cef1a822b444818d1d172a0e9c5b98c85170a348c873908b1b1234040f1517fa2fe33cc845903ca2ff2b448a18b111aa634645ab89031a3a2e541d38a5f19de2dcc6428b851a46445c84590e71b12456c0f15113a2862c446a98d1916ae240c3748d1d172a0e9c52f8cef2116444c8bf8ae319e6352c89f857f03c639948bd8d531622) (ReplayFast.packedGroup 6 0x3b3e5f187211eb541de88990771d9e42944609080a14b36ac87e90a51e76281c8718cf29d9f444c7678add15a2336c840907720da359467b8d1716e627dc5c886e9131e3bbc26a90c519e63cec808895322163b0c7718bcb17622e9475c8c9908d2355c6bb4b91a2263b3c56e8ad119b642044fb8a531bed32666ee91791b0e31dc4d28c989d7b2eac27e8f0b97463a5a767d113214a42048368d6519ee2dcc6428b111d9e444c8528f0b21013b3e26a8b57218a34646798fd51a463b3c5c286db1dd629b4529907720da359467b8d171d7a31bc83a85211282361a849cf8d0d8d2bce26c83791ac13b3e52990969d7b3bbc04e805f1e3a3c6c4c78ebd0cea3b3c5058ac715ae33cc79d89f718ca444c579805f1e36263c56b911316e630045fe8ee321263ae2579caf318c20f0c4898c771dc629cc47a8529096208f4705812318a52bce6798f3b1a2e2dcc6e98f8d0d6e2e6c5af8c231d722bcc87c8d109ff319141d38ff89e171ba44fb8a531bed435e2948ee295c7180c4668e109bcf2b5c6f35077a22641dc5718add15a2336c0b7908095c741dc88990a502de420283bd07720da359467b8d1716222b8c86b907695c72d5c68c907315c62b961e884bb1ad541de88990a5210241dc88990a5210241b46b28cf71a2e2dcc6428ae51f5e43146798fd51a464494785898f00be3c6c5c88b84a0ef41cc4fb8b111a322d5c3748a531bed3e4e50390e295c7444c56e8ad119b642045b990c519e640444fa8f3b09aa2c0457d8ae3131e017c7c9910b1e363b8c83b8cfb0216324c36f8e231c56228c23d8f0d1ad52b8e56890c519e62b8a83bcc5f0daa07cc83b8d86a1af444c56e8ad119b642044fb86e914a637da66eca1121c52e464fb8765158e33cc79d8ad71a2e2dcc89d846917223ae45fe8f45a27a2d7a572c6e9222642948408a5313ee37da785cad7222642948408f0b22261f7c5724f0b8eca2b1c50a8d1715fe2bec553913b192209a43d28e5915e22c9c5a684c710ea40ec7a5800b1e163c3c7a2808a95cb3f942398ae49723444c5808afb21263b8c67d8c5f04723d8e7b18dbaa127282c50488f517521dd476090ef040542968648dab214a43f285dcb57217631fa7c9d11318c2146c7618bad1dc544663e28c8ea0ff2c0c5828e589a2f297c68b9113215e41b46b28b7319ee41fc88c907f1a2e444c8578b7312e2240c52887790b5a3d7c7c98bbf21424044679909321c544668628cf320223f542d6895313fa28148368d6519ee43146798f3b21223ebc26a8be722322b744a989fd22262dcc5808afb09223b9c77a8ec30c222f2c5d88bad174a37e46fd8ee31d72318c1658c5f16f60c2464c8b9118ee181c61c8c931c6144665368a5118e22ef45df8e9521b73e7c776515d9baa027264cca731d4d447686489b316e6247c2948f371bba3b8a507ca0f21c541fe83f91130e2a2e12861cee71d2941fe8368d6519ee345c88990af16e62c4457f8afb14da41fc8368d6519ee345c88990af16222bfc57d820f12e2430c87f9073223a2b7466d8c990dd229444fb8df69933420417c8ac50c2e393c64c89c9192e3ad4249847b22ba281c4fe90db2232396288ec823222642bc5288a6d1a2e19141d38d051fa2447429081111709430e3749113215e294468b8b731ba633cc8088fd515c6185c88390c315ba33745628ee320e6435c84d8bff225e2f6c0968b991a2141fe26a8b57218a2d5468c8cf320e640447ea8a0513fa41fc5288be70cea1b6c7cc8ee7210d41fe5718617193231dc2e58ccf18e212447628bcb1d85333e2e589fd17822efc6678e94a10f3bb45de8c70a2bb11ec30b8e4f0d7e01847208c412226345c56e90af14a243244d98b731a9615fc0f18e651b7e2d748ae847b0c2e393c35f80611c8229443e08b8d17a63d7c63780f922ae0b9c7e5515d9e6e2f747af8c6f22ae317c6dd50d197ba3d528b5cadd22d544760e787ef223d442e39b8bad1d8545ae7d990e099bb0be4562911316e62c4457f8afb19e63ecc808861713fa436c64c8e4f0d7e272464b8cf120723294249806121971e9481d8af1011544861e78b849bcf283c8704cdba19226cc79a9085140e336a86dcb0316ba436a7b1c81316f52d5626a81cf0fde2d5268bd113215e345c6378f6314be16b45288a6d2226285487e8ad120da359467b8de721023e4c89082f51e4e14840888b84a09b29cc8264f639a2e444c8578f6314be432c38a8b84a197444c6e98ceb219641b46b28cf714a229b46378cdd223213548908d8705ea3c9c4348520a19741cc84d90d7219643fc5e98bdb1b7e344473287c522d544665288a6d18de444c411852102222e12897cb111a322d5c6778b4f12e244ba7b1d113215e345c5288a6d18de285487e906d1aca2c4484089f702de3d8c26a8b571a32297c8398cf719ba361c88c8bdf0db63b9c6384d1794be444c50a90fd15a242bc8368d6519ee29b45288d170ef216b46f390811f26448417a8f270a4204445c24d17a22642bc536906d1aca33dc56b8b731a2e442c42c8715038a3f9488e8b1117fa4344839915d1a31447686b911d21a213547d79087182e30046798d811dc63cec63b8eb917e6073c7628bdd092231c2885ca5114da41b46b28cf715a22dcc6428b112216444c5b9907f027a444c6e98ceb1a8241cc84d8db12196)) (q (ReplayFast.packedGroup 6 0x1adc3b28f8ca0df41b46b28d1719ee43146798fd5224a3ebc8898ad716ba36fc73281e30afe2dcc6428d231416282483b8ac3142a135457f8afb154e2e148378b9b00161adc4e08d571b363c1c7848f0f1dfe341c2498b7d17f21d946548d910f4a39647c68b4d1ee62bc45a18b45182e2d2470b84270e0941be5b98cf31e763ae468b8dd319d6308c6138c1b20de361c6688ee5079e233c85b4f739cb23e340f48c011cb9440683b906d1aca33dc8898645074e34148648b73104644047b98fd11faa2d9c6798deb14da446c562917b20ee444c8368d6519ee44045b990c91ee619141d38d051fa23f546798ac516ce446c5368deb1046240c68b8953214243e485c8dfb17623fe48538c5f014630947218e1d172e393a8bdccb91e6645ec0058d9b16fa390c853910d170945ee889910116e643247b9917b20ee444c8368d6519ee44047b98645074e34147e88fd519e62b145b3911b14da37ac4118d17155a2aac6128e431b4e360c5be89c91b363ab481a8b4b1cca2e1468b882314da41c467c8c23120641dc61e906d1aca33dc57c91130c8a0e9c86489b316e6280488690eb1e6e317c2948e431a4e37645ff899f173145ee853910d170937ae8898f731faa33cc32283a71a0a3f445b990c92202208c481874d20ee41b46b28cf70d023fe45c2911b21f232e479982a11c2237e431d88ed223e016466686951bd543e688d8a6d1206254c8508df917961d8c7f6911ea2bf18946434f7396ce41dc56191011046240c09e911321922dcc6428f7321f63ccc6918a6d22be444c83b8ac315ae208c481828f041e19141d38b730b12228c5c290f90d6e3e345d88c0117fa45ec7718eb9090223d46ac8bc11c1d457e8af800b0d6e27046cd8f071a4a393c5be80a31ff235045a690a315ae240c8898b730f8a3ae45c2891f22062d746df8da2a14733e452690a316ce2b5c83b906d1aca33dc8898e4321ae431c52c8c63106e2dec02a912aa1473ae45f090a2a2bf29b45b38ac322be345c8898c231736360c5a68b39167643e45c2515f99f229348af8c6f224d3dce83b8ac32202240c8898b73190a2a9c6798f3b1a463dcc635800b0d6e366c7848e4f16fa028c7fc82a118ba435c5fc50a388de3d6a6a0caff15f60f0c59387a4a24f11bc290515f9a2e2e6c7a58c0f1822131c5a683c3164e457a7bbcbe1149a0fc47ad50f9a2262b5c68b8b7321f229b45b38bfd16be41946378f76a1f33ae448f910316ba36fc73281e30afe352a845cc1b2115435e5618ad722262ff47c68b8518c2244c86b8e0a98bb444c62e8b7298d733cc79d8ac3041e444c5b98dd318d6344487c91271d7244345c250f995ae345c8898b7316be3d2c75c84c721f22d3407a8b2722d23b8a893cd1715fe2bec5fe8c251b062d3459c8b3b224e1e92635cd1715f2444c5b98c231736369c6c18ddb18bb1f1462e4f7399e63cec83b8ac315ae240c68b911316e616243408ff9170a0a848868eb917fa30947c68e350d6e11a45af8d8318de2d34708917921ad317675c910d170942de6dd8bd7069a42dc707510d923e4432880d11322023f5467990ff20e62d9c4118d1720ee41b46b28cf721922dcc57f8afb158a0be45368c5d00161adc6ab8d9b1e0e124c5be8ca91ee631bc33283d11c8642ac8538c6b17093dce17c8aad155641fc7564c5da2263f548368d6520ee0be45628645074e34147e88b6716e64324411813d1a2e33dc62e8c6f0cca0f4425d90ab1ee633cc8898b6706ba208c68b8c251b4e091c6a58b8d0afe2f640f18e651b7e2d745818b051c862df44e48c971926124c6a08e6117de2e1462f89411c713dce8538be51ee6366c69b8f111c9e428c68b8b0f1616308c6d38d5d133e27fa851cb9119f13dce7b98da71846428a62eccf322262d9c68b907720da359467b8f4b1736131c6088c23184e360467c90ab149a02c429085b50d22447a635cbe506ba083c4a083cf1c722f2c70750a3a14633e27b9c6870ad6023c2dd8b732192429c5f28fd519e60d741078d172226191457e8aad161e2c045558aa7048e39bc5c68f7318d62c0c5828b4b18ba39847328c5f1b7e3cbc4df8ba11c192e4652680b11eb5390e3e28b851eef41c467c4d418c8a0e9c5808afb1b7e349c5ae81f3160633ea880d0772226440467990ff20e6345c89290c9222643ec7998ac3142a083c5b98aff15f62a9c17c87651a82364489d8c911cb23ae462f8269089e32a45a68b4916863d2c35b89c11f1a3bec5c08c0f176230247bb8e0f1c862f5c5c65101942a444c5b98c851f663cec69191011b7e39940f1857f222643ec5058a0920ee2b5c1078d1716e62c445c8800b0d6e355c6cd8c930926454c5618ad701aa444c6e98bfd1f1a244c2c48ee31c9e2df405187c51fca2e1468883f111ea438c38551539d72454c68c907305f244943b28e231cb2317c2278f629723345c83b8b111722444c87d8823027a083c5b98dd31bc6345c83b8dd317fa30945af8d8318de41d45a68b4f16722cec8328a6d214634426f1ceb91bc6345c8898dd319d6308c6d38b9b19a641d427b8b4f224236ea6f1cde31a212e4668c9073224a3d2c5cd84c71721454e889915317092e466088d811699378e526846f1bc5336e3b28d90a14702c485150e3912a3fc4101515395ae444c8868c5f079e1dd45a791531dc5) (ReplayFast.packedGroup 6 0x2fec6008f3f1a4e319c872c77521c941de88990c916e6321483b90a5210244cc83b90a52102444c8648b73190a2dbc83b90a5210227dc8368d65216e42948409113088242bc5b990fb158e1d948928cf31e763ae46128bfd1f1a1adc5cd50b79faa33cc52f8cf7218a294c0b786e919892dbe7998d231d7233cc5b7906d1aca297c67b90c501aa1ba40b78a5313ee2b5c8708de7158e1d945fe8f7b1a7642dc7718b8511ea04446e78ff10e16279c1014b6f9972280c5028a1b078e42bc6128ce9170944ce89989f722262c443b590731a322d5c3748a5302de3312899cf331a463ae467990ff20e60c7c25686fd215e32e456b8ac717fa29b4529917d1f1a244c7719113063e33cc8368d6514be33dc86280d5170a04448444a23801e3fc28bec6b719e641b46b28a5f19ee43144118b5f18de14840888b8499d333cc8368d6514be33dc86288230dd205bc5298a6d13ee2bf457f81111b9e41a422285211876080c6348c6f10e23fe43ef8ce8a0ef444c5b98c851622354c52f8d1d1a3233bc5ca83a71a0a41dc8be90771622354c68c8d1d14be444c8648b73190a2ab45558a6d02de288c83b8d53162205bc52989f71a322d5c3748cc494473ccc6918eb919e6288c6a98a5f19e6352c2bf81e314a62c4468c8cef158e1d945fe8f8d0d6e44cc637902f16be40f2899cd531a3a2e541d38d052266340a511ccb91ce60f1c64d903d226e2d7a8bed079063e1dac6918cf31a9615fc0f18a6d14a6445c8998d02a0ef354c68e8b95074e297c5888d1919de444c86489b3210236ac75d8f3b1e6633cc5008a271a963cd42bf8bfd03c6399483b8d5314be42046d58f3b19e6352c2bf81e31cca43244d98f3314023cd45638bfd1a3a2e541d38b111a322d5c63287651ef638d469d8269216e349c8be8d53210236ac79d8cf31a9615fc0f18e651a3a2e541d390c913663ccc5008f3517fa2b1c88987651ef634ec85b8d271446289c5058a0918ae1f7c6a98d1d172a0e9c68290811b563cec6798d4b0afe078c68188f51cca353c5888d1916ae1d3406a90c913662ab45538ff116de22546ff870b11d644c28becd4118fe451c5a7914b22f941de83c82a7207a3094536911720ee31841e189132176349a83bca5f1aa62c4468c8cef222e16b47328ac716ae240c68e8b95074e3e347bd86b71a762e6c6c19075169a2d3c83b8d011c11356e8898b73190a3cec6918dab0a3e4202885cbe3169d422647a8529124d41de630848120d6349a867c79515c729c47c450b796022bec07481f319f5458e8b18b4ea2030b8c7484d1789263962889ca5f22262e1468b910116ce444c85b916b16e62b8c56890c913663e4c79b906d1aca33dc862813d1eee33e461190cf20ee185c651800b1b362b1472750b796e62b8c6798f3b1d721c5453690cf2202345c83b8dd302ce185c5628e4f037a326c6518f4b184631bc6888f771b8a41c2571d0cf2202345c83b8ac521f3185c6bb8c8d1c9d390e64d8f4aa19f444c5c28c5722022b4483b906d1aca33dc88990c913662dcc86790ff218a044406a82f920e6390c3408ff9223a3cdc50390f8a23b247c6db4e43a226433c87f907720da359467b90c510460be483980d5022244048b58a6d18ae2d9c5688add1a2e2b1430b8d7700161adc6cd8c931c961f147218db719f2431c88e8a4d15c5433e62b910115a22dcc6798fb31e7640444fe90cf1d722e9485b8953123e3b0c749845315e637ea85bcb7319e63cec8678eb920ee2c4417c90b7211241ca85bd1011a2e059c5b98ad119e640445d28a03140a2b748898fb316ba36fc73281e30afe27f46e98ceb161e2c0457d8b0b041e04f48838e911eee3b8c6308d111846328c00586b7138234dc7888c93170233ec62f8dbb216e3104668825520be38f409d8d5ca19f2dcc8808ad119e640444fe8a05140629b462b8add1a2e41dc8368d6519ee444c6e98b0115f6433c4a98ac50d0216240b386171aee3fe400586b71b36324c72587c51d7a344410183f1149a225457184d522163b8c5ff8d5b22f2377467d8bd118ee431c6c38c5f1d4a333c7908e38a21727f447a852922160c742ce4ae3827a42845df8f5aa19f2dcc8808ad119e6404468b90771ba62c4456282f90c2e35dc839800b0d6e34646cd8c931c961f146888a4d219d3bc63e28f3ea223355c7c1506f94e23fca867d10115ba444c5ab813d220e3b3c8678ee2a203444c88087151709438656b8a1121c144068368d6519ee2dcc6429101218a33cc7ea8d2320de4444837906d1aca33dc88090c519e62dcc6428d231e763ebc8898ef120de41b46b28cf7220243146798fd516e632146918bfd20ee2b0c8898b8515c61adc2c48f8c9de33ae45c2891f1de144465b9906d1aca33dc8628cf31e76444475c8faf22262e1448f8ef09dd3369c6c18ddaa223444c5368b8520da35945fe907715862b5c67b90c509aa444c6e98ae30222002c35b8d9b1e0e3e345be8c610f8a34445268d41122631dc771837917e614847938ea29de304446db87d507463c745798ef10f024442571cd17184a13548368d6519ee2d7c6c18c6f20ea35146c385f515c6250430186111dd23bac6f5cda11ee72a64666506fa0da359467b9101218a33cc7ea8b1116ae3464839906f05f241da837d06f1a2e2c4468c9073224a41dc5618bfd16be))) (q (q (ReplayFast.packedGroup 6 0x46746b351979b6234745ae8dbf1cca32046618d3f196633ac79c8c851ffe2d8c6dc919721ae2dc45638fe92172469c6d88d1d16ba36fc73290651a7e3fa485c8cb319d63ce486b8b711aea31e44b886e91902330c6428fff1ace27ec5b191970b5e368c65a8ce306b611045278cf1234a358c126880f123a312c33b8f5517a633828d3cde721f9469608284731be53fa66d88d1d16ba36fc73290651a7e32cc6758f3921ae2dc4563919717fa31e41478c81198632147ff8d6713f62ecc5b18db91fd232cc6758d7518f21ba46d88d1d16ba36fc7328c8119863ce46428fff1ace27ec525816f19893fa687e86f92346338c5f38a490f0a419c6308913173a003c5d78a7516da29cc5f98fe91d323e7c0d251a397fa467c8d04d47983e351a8d0cc251b05467e563800b0d6e366c7c6858916f9419663c8db11a3a2d746df8e651986320469f8cb319d63ce46428fff1ace4194568919d20d941966d88d1d16ba36fc7328d3f196633ac79c90d716e22b1c8cb8bfd185e35d46408cc3190a3ffc6b389fb17662d8c6dc8c790dd241945638bfd1b6234745ae8dbf1cca32046618fff16c6359c63c919f13f631e43748db114963314129902aa33f43f437c878520ce244c5118b9ca0cb42e460285af1b4632d467186c7194e2f9c7908eb5164e0f0c73b9065146a43f45278e990a4633128cecbab13f636c4834902aa33738fc5168f54a3332ad465f5171922604b48b84d478cba32fa63ccc7914fa351a8cbcdb11a3a2d746df8e65198632048cb8b2f1a7e32cc6758f39190a3adc7ff8d671a322d5c879902aa3232ae448e51979b6234745ae8dbf1cca34fc6598ceb1e723adc8cb8db11a3a2d746df8e651902330c69f8cb319d63ce46428fff1ace4644879902aa32f36c468e8b5d1b7e39946408cc31a7e32cc6758f39190a3ffc6b3839d19ee29f463c90f3205546565d389fb0bfa3a143b78e90a327292c62c51919ad62a2463c518f99e20d6a8c6cc231b0527d66118cc8a3171f8c8c58df7212e27d4805518b8ed61bf4805517f97fa45fa8c4cef50139461e11482a71a79461622083c71a793b1e3b586fd1d8d37fe0058d351ca935ce6418ceb19a2334c8458d73138230245c08dfea3072f0c7604c958ed61bf469e4ff19fe241fa8c0c0ed0106402a8b6cf33122e32e282bc77520ad36a63ba8da8a1db383c4848e52a1cf2cc45968d6b1b82278c5998d1b14be33da6a1ca851a8636b2890cbaf22412de661485af1e86367c69b8fd10fb23f4a8adcacf1c59458662f8dbf074e0cb42948f2f1a4e25ec5ff8e24a0bb16bc7a1517197fa45c47bd4fe39ae2368c7e84ca18c8a0e9c682914f16ba2b7c5708d671ffe3cc4685857e9fff3ffc4ef8cc0a29f3eb46798d4b1a1615fa798cc85225e281c5008d4b16ba33cc56e8d229a5329dc6944d4389aa2a0c53f8d4316523cc28aacac505f239848aa8e4ea25f44bc5ae8a0d1a96421e6798fb0a25f2b5c67a90109bc72b1417c8de30d7e393a786d09b207e2b6c56c8f0ca1372b545698f0d9ffe2d8a89ecba71b4e44f435b91211933454c693512186a636a477b80729f633ec46424fa994ae34147e88ad322a63ea469389f30eea45026f1c1e10aa2390289ecac71b7e370448f877513c6349c3b28d7b180244f28b2d1651af539ae85b8b5d197a320a5ebcbd7069a394a63ccb5709aa0e7468c8c791cd62cac5978a8114ed351e26a8d46a2871d945be8d8f228627227b1c22518462dfa871ca631eb53f965eb84f71ca5454e5638c0112263e32830c84109ee2f748308f549c1b04f47ad4c5d98ba392a5d0cac505f22df262ecd9b184a002c6d34c6b98ee00a46c351279a7e34966928eb6a2572ac471350d7940234fc8864dff8cba37fa6b9cc25048e19746d38d73197d368e5638bfd184a2be460285af1bb21b1c6538d371e423e344e083c31b0639f27c7cbb71f1d3f9e7f3906ca20732f483650a3990a34967f38f38973322742d78b649bb322745b2510d997a35d285cccb316ed45ee1a98e849e432c8c58f8eae999f264462d4d0197fe07cc70e513182f235126ffc32916b53fc63328d5c9ae322746b84d299b5a34a26cfc89d094a16bc6cf8c74a2832ebc8a051759c520b7c7154ce78436339a674c17918f545061a98ba30bd22fd46ac51578c2e2b1417c8e4f192e124c8ab91411c4541b679c8b70a23330a488c51339eaa1b347ab4de78df230a45bf4b97979e2f6c6568d109fff3ffc6604dd18df237445cb8e4aa19334fc6dc90fd190a32cc6758f38a1fb3ffc6e550b7997a3f627efcd3f19653f0e7e189b3141a281c7ef4f4597fa2b1c3b291251e89356e1e18f8ca0ef41dc6ad8cf3216e285487e90771ab633cc6a991132192379c6798d5322262104076903d226641e26f3cf331b564204450858720f244cc81e50fd96ce43f48708de721022e1488989f719e641b46b28a5f19ee43143748a5302de373c2c390af21fe228483980d5027a3ddc088907d19f2080c61189e719d2010404a50b7a22643245b990b7222643244d98a010a3e45d285bcf331b5632e45b7c5fd210144ce5888cf314be346489b8765158e352c2bf81e31a3a2e541d38d051a061c546798a5f1a9615fc0f18e651a3a2e541d38b6720da359467b90c501aa04f46218aa71eee33e46118b9b00161adc69b8f091f1a) (ReplayFast.packedGroup 6 0x450253bd0d71cca36fc79891d6a1b732846df8e651902330c83291d19ffe359a85acc4717b642d2542d1c5140e19141d38d051a1615fc50a8a011aea2eac52a8d25150a2d7486b8d4b16062c145848b2d19e64014562878523a219141d38d05175627ec04189531d2e32d468151d1a1ce0be472781bd192e3c64249907f1c422394699878505f22b1472789c9194a27ec5d989d71ec634445368a4d23a21e9462790da950b47146df8e6521ad474e5d58a5513f62ecc4eb84fd1d7a3c8c48d8f871d393ed611285af18463ed28e2c645074e3414685857f13ae34948e28e651b7e37047988e671cd6475c52f8ac523a6283453f8a831fa22a146a58f2d19e636b4691878514ee0f0c8ec8a8314fe39946df8dc1150a399c7968dad14ee0f0c5938785185e3f6456289fb17662e9c5cb82f91c9e27240098c9722a63e346538d27181e305460b800f195a3abc7c18d11146a12ec6c48f2317ce29245368e9c972f39946df8dc11cd2278c5d389fb1a0a340c27e83e51dee1b447ed51d99d6e1be45fe9066a3a734948e28e651b7e2b144eb8645074e3414685857f1e62475c5ae8b03160a320c6a5878523a61be46f38e4b1a22325c24991d905f2388472c902b03e631bc69391ab123242528eccd2513ae47147328dbf0c8a0e9c6828d0b0afe3cc48eb8b5d1906297c6a58785158a474c37c8e4b037a326c0098ca71bce344456b8b7119e6348c5998dc11cce3cb46d68b2d1cd6439c8ec8cf3230e2e5a8eccd89184a2d7c6b98c6f17aa40ac1f28d28a12b29b438a90709a5329b452683f120e237147ad51d39a4a275c8e28e651b7e19141d38d051a1615fc79891d716ba320c6a5878515ae2dc46798d23165a2c145818ac5200a474c52f80ed1a5240aa8e9d0e705f2393c0de8c971e32124c7108e5918be23946998ba71ec634445f091d31b25470660b8f82972f2e5c8e08a491a2230a465651c1a382425453b4d29974e13f44fd8e87123e0f945798d28a3af19141d38d0521363f445ae8adf15c247567ff8b62996b2e9c4fd8cb4a3a72e9c4fd85b706d22e8a694cba7174616dc15e8dbb14563842542ca85150629fc7338b0d165634a28e8c9fb148e0da48e7c46f190d47365918b210115472e6788c25197e2ae476f916196462c841e651c59a4a320466190651ffe2d8c69f91c5158a3d8c85c8a4d238547166718d251902330c8328fff16c634fc3c28fe7185e2b145a591c5217208948b08b7f1c96303c35f906707863b7a8e4c785158a301411285af046212e46788eaf0d7e228c6f651c797ba29247ac51c59492470e85b915f205545865908b23180a16bc79084b9079947065f389fb1766275c8e0509597ce27ec5d989d719aa17d41988ee7235a18442919094a38329cc29591ad1ebd46ce81089e29d130cc42958a76a37f329c00987851bd93b965868b8ea37b1e147264d259a4a46f46928a050c8a0e9c6828d0b0afe3b947328dbf1e6243f45d58bb313fa281452a91bf09fa3c8c7448f8714da294c77651bf8c8a0e9c6828d029dcb435c69251bda1ae39946508dbe956b2ae455a82309e172eac4fe8f0b1bee263c760876f1d853c2e5d589fd038a26ec7854d259a4a39946df8ca11a4a39946df8645074e34144eb8d0b0afe3cc487e91bd143228347ec8fd11a9630bc84d8cf31a463b9475b8bfd158e340c8df8a4b22bd46fe6888c05113a16bc5b286c71d020f0c7c651bd9a4a39946df8645074e3414685857f16ba2b5c5b88d4b19e6348c8de8e651b7e2d745708645074e3414685857f1e622b7c7ff8b6313ae43f48df8e651b7e15fc6a58c830c8a0e9c4c7805f236646ac78e8d111a4e30a444e85af1bb234dc3ec91b509fa470446091610222249a8e0cd0121cd46fe4fd816f14a633128dece651b7e2d7456b8b710afe352c6798d231e62275c87e9005237a2e9c4fd898f06d23b028deccc7205546ee52589fb1766275c33a86db131e3e641b48ec1178629c477651b9a242349a772c645074e341452e8a5713f62e9c681825309fa3c8c4c08a7109613da64fd89d51c7e37dc08289bb1ed23b3474351b78872232c70551b59a0a340a692cc81198641947ff8d6713ae43f469290651902330c7ff8d671a7e42dc5b18b4b205646d47f38da32172292c8db8a4b09fa27ec36d898f1dca3b045df86251eb546de8ce8d75196633aa8dad1a919c546ce52589fb1766275c36d898f06d23b045e18f9f14e23bb28d8c8c11be546a68d48a4f17ce094c4fd8bb313ae37dc36d8f9f14da3bb28afc4fd13f629c48af50dba1b63a228d7ca2d221946b609882f51f3229128d5c9fb001e2ebc76051a9888235d46598ceaa0cb34fc8514d2593ae34fc69291a721fa34fc8328cb319d531664fd8bb313ae0aac62c86db1f3e3bb265ac4fd1745419669f90b71aea41945d389fb131e3b0427e902aa0cb294c8324e818d8e329c7908e80a0cb46748154ec9946a08c28c9d10d14962f845d389fb0a3e464c28f8a4b17c22e9c4ea86750db6017c7648ee51e3641947ac51939c7e464c5148ba30b6e394a832cfe51e9d469e69f90a29fd30aac7604aef894a01841ef8c291bce16bc6568aef06b633c47208b450b2546764fb82531989465e6d88d1d16ba36fc7328cc31a7e32cc6758f39190a3ffc63c91971b6234745ae8dbf1cca33ac568906d1902)) (q (ReplayFast.packedGroup 6 0x330c7ff8b6321ae3f9c4fd89d9174e32d479185b7235229248e151a997c236fc7328d3f216e338c5598b9d0eea364c7474fe5a24e1be48d18ce31492457a85cd0b91fca36fc5618e651902330c8d38fff16c634fc3c282251a5e43d467184d5216e2e0c5d38cb50b6e17a45bf8e4b181e30ac4e48f8d22a631843b28b9d1a261dd46c391a920353f966f39126a353054c77250f595863d8a559c4c70f0a2b0c600891322a6419c25c86b71566247459e8f4aa32741947f18dbf1cca435c69f9193224e34bc6408cc3234e3ffc5b190f52352338a87acfe71662368c85c8a4b22bd464e8328dbf1a5e13f47328c8119863f8c8d38fff16c634fc4fd89d913ae435c5d38cb51d82263c8c990b921ea16bc2db8253216e131c6118e8d216e2cc428f8fe51be2338461d84731452358c6dd880f06ea24745bd87cf014e21b45c08e3ca1eb338c527858721e93f8e7f190db1cca32846df50dba1b62b6456d8fe31ace3ffc69f90a2a19327ec77b86d11fb53f8e7f190db0c8a0e9c6828d0b0afe43247328dbf1e62275c8eb90fd15ba2d746a58adb15b23ffc5b18fd91cd629346888fb514a236227f1d0db0c8a0e9c6828d0b0afe43247328dbf1e62275c8eb90fd158a2b6c56c8fff16c62b745ae8d4b19e63f645038a171a063f8c27e89fb174e3bdc3688dcc9fc73f746f3915f1a21475e86d8645074e3414685857f15ba43247328dbf16ba352c6798adb15b23cc47ff8b631fb2297452b8a071cd627ec50b91d7147e292c5278d111b123f8c7ee8ba71fd2340a8ebd0db15ba43247328dbf16ba3f6432283a71a0a342c2bf8d4b15b62b647988fff16c633cc73591d71b12439c6888a07142e474c7ee84a51a0627845d890229fd3094c27e8ef70da212c24f0c4fd04a60f7c25285af113a37641ad89e118a227ec77b83a3047a317c6cf51d397ce27ec5d989d7174e474c33a86db131e3e647f48eeca1cf0e9c5b2cd0522be340a8e9cba70b0e3da28ebcadb15b23ffc5b18645074e3414685857f15ba39946df8b5d1a9633cc7ec8a07142e475c32283a71a0a2b747328dbf16ba27ec5d38d0309fa3bdc3688dcca3af3f746b88d1122be340a4f1c9fb13c63ebc1b48e84a193436c56c8adb1a7e469c7ff8b632192475c8e98cb31f6a29345bb51d394a2338a8ebd0c921b6469c69f8ac523ae32cc6758adb15b23ffc5b18e6b1b7e285c69791d31f6a457c5bb51d399c6457c5bb8de72062474a8d9c9fb0452254c75e4ee59dca46ca7dac1671f69278e7728d1b13c5475e86d8d3f15a241b46598cea98832fb47c550c9a1b6469c69f8adb15b23ffc5b190c9188232cc8eb8d731496293c5b28b76a3af436c69f8c41196633ac8648ad123ae294c7854d739a7e2eac52a8e6b1b7e27ec5d989d71a5e13f47918f8714da3a728d9ca5f23652d966b88ce29883436c69f8ad120da32cc6754d5b997a3ce28eccba71d092a166118da722ca002c55c8d371f75475e79c906d0bfa3ada86dd0db20cb32846df8e651902330c6b390651ffd34964fd8d24a38b29c474c50db8c8a0e9c6828d0b0afe27ec4eb90db0ca647147358f311a7e475c54291d921fa1be45628d5b190633ac6a587851bce392c6888013037a2e4c64d8d0309fa41a45e58bb117722efc6a38cd122be28fc5248d89184a369c65f8c4b188238642d48f889ab72b144eb8f3123ae1be473289fb0c8a0e9c6828b5d1fa22ff43c290671226349c5d790691a05476654291c51cd634fc73289d70c8a0e9c6828d0b0afe3cc48eb89fb21b61ba48ec889d1852356c56b8b2d0b5e2d9466c8ca71a6e25544e087d91a0641a45118bb11756349c70e8e81025a07cc8ce8a4f1b1237f45cd4d5b913a301432283a71a0a2d747e88c2f17fa2b1c2d78d5b16c947664fd86e90c8a0e9c68291d908520e9c6828dcd1a0547665ae8ad71906352c6888a4b1a0641a48ce8bab1d012a168e28645074e34146858e6b1a7e2a1486d4dad8c8a0e9c6828dad1a0a3f3c8798d029b5b2d7456b8d4b19e640148798d02950b15fc32283a71a0a2a145ae8ad71a9633cc80290f31a052a166828fcf174e27ec1b48e84a39726a446a8eb29d032dc467a8d2294ef3c2c69e51c59b7e399486b8d3f1902330c8d38fff16c63f9c5a591c5224e2ff453b8ac30df21e1472590670d7e004c6cd83c319e23b5c5c98d471d022ff48e54e819e92473473e4a779b7e399486b8d3f1fce47148938bfd185e320466191a71ffe2d8c5a589d721b643f45638a771fce42dc6df8e651696368c85c8a4b22be40aa53bcce314ee42e460285af1bb2356e3638d5b1d0129de4fd8a4f12e21ba453b84411aea32cc6754d2584a637da53bcbdb1c7e46bc7aa51c59b7e399469f90b721b643cc81550dba1b619141d38d0513ae342c2bf91c514ee297c6928ac5150a1be48e28a011aea33ac5038b831cce19141d38d051a1615fc5d589fb21ae352c6598e651b7e1e146f38b5d1c9634445818b05165a2ccc64b8f2d092636b48ec86f9158a1e1472580131726281c6df8b5d160a2c0c32283a71a0a342c2bf89fb184a35cc5ea90e71a0245548158d2718be1cdc8a050e78df22b143c28e4b037a326c5af8c6f140e36fc5ae90e720560f9469451d99b1247646a58cf3140235d450a8953230e3a2486190b4a3b3439c17c8e212056317c0f98d270e6e) (q (ReplayFast.packedGroup 6 0x2b8a6d6cbff0df2387265ac19b15c53f166be8add15ae08a41538fc49f9f08942d78cd6a37b1be48de5065990a2b7456b90ac94b7346c5988b2d1ad6297c67b4ff794d22fb47fb51b9984e19945cd4d438d8a385277ecefd1a762b3c67d50fd9ad243f25b2cc851c8233ac79c5085a10a4202796cd091a32163a6e5cd751e722b6c56c8c851e7a372c6608fb516c5399e5058a0114123ce48368c851b9643d484d50d7a1ae34fc7f349df9b621c548154d6598463e3435b8d829a370e7468d8b0d1b8235947f18f2b1abd346e6e08d651fc6346c6af50b795ba35f456b9000970726cc6becb671af937066e08dbf1cca2e0c7ebcfd7216d3cf64ee89d91322277c79e4b139902330c8e8502194be4082735ca0514163f067e08fb09c8332cc6858d889a2f325c68b515d93fa2eac834500b854e08a480550bd94e642f2898c4d518d6361c5949130952f2e944fe83e5123e254c8ae8a969b3b367411851d383b2225404a4e81958a0be4727516d908245b2897c84121dd450e561914297171c545aa8d2894eb31d462f8e089c8b29d47224e3f97aa1ffc7ac50d392e21ba45278be713f63164869919b949e11048cd51bb949e2f9c4fd8bb313ae2f6c8dd8cc51c7e148c51691ad1ea93f8e32283a71a0a3f8c5988b2f17162d745038a111a1615fc8978d4b19e63c3474091d321fa116456280611c8219141d38d051fc62cc45c58b5d229e2e9c7358d3f13f6340c27e8f2313023732720cfe1094a1be472586bf037a33c47208b45123a266c5308b12a3a73f8c7408b3117162d7432283a71a0a453c685857f1a963f640308a11140e44bc6798f0d07be39ac69f8a0d23a63f8c5988b8b16ba19141d38d05229e342c2bf8d4b1fb239ac69f8e671a22292c8af8d02a3a7362452791d31fc212947968a4f16c93cb668885af1bb20d6c6788e41168a24728c7d18f1239399e7408fe316622e2c5ae8a110c8a0e9c682914f140e342c2bf912f1a9633cc7868e6b1a7e39944fd8b2f1b82399c7968c231a06360c129800b0d6e270469b8b931992319c8e58d431fc2129444e8cbf18ea2ffc62f91b89a8713f44fd8ba720fa3b046a1831d079e249a740cb8b0c8a0e9c6828fe316622d748a78d0b0afe28345038e81142244bc6a58cf31e1a39ac69f8e6513f63f6452b8a5b20ca1e147e790651fc62cc45c58b5d0c8a0e9c682914f1a1615fc6a58fd91422281c8978cf31e1a1e145068e81158639ac69f8e65196a2e9c6218b3116ba15fc6a58a11140e44bc6798f0d0f0a28347408ac31cca295c52d8e6b0c8a0e9c6828dad22422e9c4fd8b2f1b82399c7968a5714b60e9c5598d27001e2e8c2f48a211cbe317c3f582b317a23cbc6448d42a243362452491211a4e454c4e48e4f1a06315c27e90c8996b34441128e4b1392340c8a98cb51a4e17a46d44fcf9f9e1be45fe91a321723f946c48d11122629245ed8d27001e2ebc8d58ba3026e17a45bc512197c22e9c4fd800f23562e8c09b85e916f33d6c5318e5ea0cb2e2c32283a71a0a3f8c5988b5d229e342c2bf8a0d140e3a04508912f1a9633cc7868e6b1a7e39944fd8fd921fa41947e78d0316f2292c8af4b799a2222742d78b791bb2317c3639121193141965c58fe30c8a0e9c6828b3116ba453c5038d0b0afe44bc50890fd141a39ac8328fe316622e2c5ae8645074e34148a78d0b0afe352c7ec8a07225e284487e8a0d1d0239ac69f8e6513f6465c263913d0afe352c2638ba719e639945068dc1074e341452591bb1ed222844f183d11e961adc7d48d02a27b34446118d0320fa39a489e50659b12293c8e94b8b9fc62e2c6df8e651902330c8328a171b723f8c6df8e65234e34fc4eb912721fa2b145c38ce317ce41940308c8119863ffc5b183df216e27ec5d98a1717162cc45778fe31b7e39948d38d3f13ae449c87e8b8719c641940308c8119863ffc5b183df216e2e0c4fd89d9142e2ca45989197174e2f74697907d196a13542db8e8d122e46cc75e90ed0b962dec63b8de31dc92bbe6ad84a50df22bbc7258b9d0d7e29246788e4118c618c44a48b4516f6358c045891d146a311480b8889026e3b347688dc91ece2e7c291818f19cd36e66b38fff1a7e26446dc8e6314062dac62d51279b7e39945c38ce3149e4194568912720da3f7c6754b879fc636fc73291a71a7e32046618fff16c641941ef89fb13ae2e1c7f18dbf1cca469c69f90651902330c7ff8b63232e2cfc6b980611cca32046618fff16c60f7c85b8b8313f62ca48ca85fd09aa3c2c5258b9d184634bc75e89530b9631dc772847b150935ce6ad8d71173a292c6b94b3f9b7e39948328ad120da3f7c6754b87a1fa2b147da8b9d170e392c37c8d5b1a5e2e9c27e8ec1026e3dda5c3c06107be1afc0de8cf119362e1c59f8b3d23223902542ca8515624592893c3c71e152e766598b769ab7356c75b50b99586379a886c1d72219464e5c98d46a03f102c80f5065a0ca36fc73290d71a7e3f9c8d389d7232643f46408cc31ffe2d8c85b89fb2172288c5ce8c0112261e147f2912720fa40aa7f2cac30df2419a85cd0651b7e399486b8d3f1fce469c4eb919321fa2b0c6408cc31ffe2d8c8cb90b91fc636fc7329065234e275c8c990fd1a7e32046618fff16c6435c7f38d2f1fca41946df8d2f09fa3f8c73291a713ae464c87e8d3f1902) (ReplayFast.packedGroup 6 0x2cb47f18a5f19ee38ec8558a5b19062b7456b8d0d14ca18946964d0d9a22352c2bf8d0b1446347c0968d0d1bc938ee5b38deb216e2b8456f8e3b16ce317c6f58a5b1526352c2bf8bef177e2f8c67c906521fa27cc8348de497df2d9c62f8a931a9615fc5f78d1b18be297c7028cf697df33e45f68d1b1bd6419487e89f31a3a342c6828c5f1fc6297c67b8a5b06ba0a3c2c78b31165a2b7456b8a8d1e522fbc7a88e211a3e31dc71c8e0318f6299431b91d91a1e056c8024e3b9322359c7ff8fa720ca33e452590eb97c6296c09e82d11eb52a366858de514b62b7456b90f3144640140f98d1e9527346c52f8cf719063444702cbe314b60d745988b2d17da0b4471c8e05152631ec63b8a8d06d23e22696cb4b1a062b848328f3d15be33046b38c5f14b60a3c68e858f15ba2b5c4fd8d3b200a0b9c0968f291a5a347a69dcba71d0937ae68d8deb1a3a3f8c52f8cf714b6208c2c78c8316622cb469d90eb1a2229345348e3b21562e8c794910f0b5a148271dca4d027a2f8c7ad4ba3a1d634ec6f58ba305ce38ea875cfe31a3a163c8758f2915c237ac67990651e7a2b7c6608b63044a2cc45968b0516062b1417c87851a2e16bc6f68013037a366c6538f190ad63eec6998e58a1d7346c5708deb19e6419479e8adf19822d8c6b38ba318be297c67b8a5b19da2b7456b89fb21d6461c5628f631bce3624802907d1bc934ee68d8ae11bd633cc8328f3d15be33045b18a5f19ee320c5988b2d158a21a4855846f1a2208946158b7ea1d716b45968b31221e296c4818add15ae37ec87589531a79432631d8fec9a2f0be45628ae11bd633cc8328f3d15be33045b18ba311ca345a6f5cd4b0afe342c6f590c91a3e296c6f28b0997ea29a440c8fc582223e226f5cd1b1a3a3f8c52f8d4b0afe342c67b8a5b1046163c5988b2d18ae1a0417c8b591e5237948878111199a016465a8c7b17e231da864cd1b1a3a3f8c52f8d4b0afe2e8c67b858f16622cb48648d1b14be2e8c62f8cf714b60d744118b31165a443c6f58d1b14be2cb45988cf7221e3f146a5857f1a1634145d18c5f160e2c0c09688ad186e379468784d1161234ec71b8c0f1a362b7c5708f031322329c5968b3114be33dc8878b3314c229a4782907111aa3322584ca5b104603545848b0504a2066c0888ccd0b3a31a4628821b18aa2d626f5d0ab0b5a3d4463b88691bd631ea864cf290daa42ac6f28a5b03363fda6d4c6911b513f1668d8ac51a3a3f8c52f8d4b0afe342c6828ba318be33dc52d8823120603542c78b31165a2c245828ae115be313c6f28a691fee04448558f890daa04b44568bf11e52343c63b910f09a231ec666859d01ca31a402c8c511c222d647e28c551e0609427f9c4811a3d34b61b48baf09022fd46ac4d17960a2c0c68b8c889c3f30a479f4bef975e003c5f74e2194b62cc459688cd1ea2427a882d0f31a052fbe5f7884d22094486528852097472b145d18d1d1fc6297c8908a5b0b1e2d2c6418ae115be29a47108c5705f21a047948e1f1a362cb45988cf7221e296c4118b4b1cca04446668cb517ea2fc46968c7700b231ea70fcd031bca347c2bf8bf51a9633cc8328f3d1982359c6c28f8908de34446158e1e9c4334747f18d5f1e5629a45628ba32242296c09e8c8316962b8456f8e2114d2448452d8d1f1fe62b145d18c8315c22b7c23781111bca15fc6a58cf31a2241946158f3d19822d8c8648225194e004c3c28dec9fe727147f94e219a16340c2bf81111a9633cc8328f3d19822d8c6b38d851f122f0458e8d1118561f9c1128d8e9c3f2b8467990651e7a2b7c6608b63044a2dfa86acb31165a43525d1cd1b16622cb452f8cf72156448452d8ae115be2e8c68d8b31165a297c67b90ab1322296c1b48ff697472d8c7ff906519e6352c2bf8d0b1a3e27147fb4da998ee16d463d51219a36297c67b8a5b16622cb489089911b5242ac1b48ff69b5330dc89089911a3a3f8c6af8f2b160e2c145818da9181e30ac6108c2d1c5a2e8c1c4846107de345470f4da99b52324c5838c37160638b45d88cfb189e44844c88a5b13f63a126d4c5030dbe34747f18a69186e44844c88d5f1e56163c5828b031b52319c58b88d51af231bc71081611b59388671d8d4b0afe37948388f2905f238826d4c5030d8e058468e8fe3186e44844c88d5f1e56332471984610f1a36b45d150c99906319c23781111bca15fc6a58cc91a213f16534899115ba2b5c7e290c914b62b7456b808301da2dc46918cf31a9615fc8798de4a19340146798d4b207a15fc6f28f6320e13f160a98fc49913393c5578b7c9cbf35e458b8e1494432c1458182f91c4138ee52d813d19062b7456b8cf31a2240145f08b1ca0e32d9c52d882315ba2b5c268907119f234368799004974729a452d8ba30afe379435d81111a1a2f2c7c44d0d94d2296c09e8c8302223e245e08b1d1a2234345b38a5b041e320c56e8ad71a2233e471d8b8c9a1b352c6878d0d0afd2e8e52d813d190633ac6a58cd11a222f54559ca4d08de3d6a58eca4d1eb538ee80289bf06ea38ea890cd7d1a362d9c68e8fe31abe3cac52f8cf714b604f45988b2d160e2c0c5708adf15ba2b5c7558b6317ee1b1c2818fff10ca419467d8cf3189e352c2bf8de5224242ac61b8e2d181e2ffc8538f7719f223544ff8b1d1c65448652d8bed0f2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c71d8fd5223e33e468e8a5f19ee354c83b8a5b10462cc45968b05160636a468d8b6715ba2b5c71d8fd5223e33e45248a5f19ee296c4118a6d08de43542904da9a15e2934536846f05f214846378da91cb232c4855511f9a36347471d8a5f19ee354c56e907714b6208c50c911f14da28846be8d1d1c76447c56e9077180a2b5c8898d5316e6460480590a7215e366461487c515f22b143638d372232363c00588a31a2a369a510d07305f2288471d8b0f1616308c890800b193634dc78888871fe227fa890cd1b1afa308c56e8e3b20ee2b5c7ea8cf31a3a297c67b8d5316e6296c1ae8a1916622cb45cd91b9211631bc8558b8d17b22b146c787c52056429c08883cf17da38e2510d0af21aa29442908111205534564648eaea23f447c68e8e3b1aa6308c8578d1b1c76347452f8cf71aa6296c4118a1914a243545368521022240aa88fcd1b223e38ec68e8d1520e62b7483b8ac514be29b467b8d5314b6208c50c902b022228842b584931b36355c727899f1b4e42bc86a9120944338ec0888add20ee296c06a8a2118be066c4934d159afa347471d911f15ba41dc56b91131aa62dcc5538b31165a2c1463291812016429c8578c290f8a2b1412a8b7d0d7e004c0de8ed51a2a2e4c6538c9b1e323cfc5af8dfd0c9e15cc7ba8c74a23f370468d8add15ae38ec7ea8cf31a3a297c67b8d5320ee2c3c52d882314320be43408b8f1ff240ac88d8111199a016488f8bf1196938ee56b8e3b0afe352c6798add14b637ac83290fd15c23cf456f8cc11ace33b485b8d89230a293c4f986e91bee29dc5df89bb1d0929de6f58e3b0afe352c679906521fa33b485b8d89149e2b7456b918515c23cf456f8cc11ace27cc52d89710dd2466c53b50b7a16e315c51f8c2315c238ec2bf8d4b19e6419479e8adf19822d8c6f590fd1a3a3f8c2c78add15ae41fc6418c95200a3ca444e8a93001634dc2d78f42a0ff42dc5708e3b0afe352c67990651e7a2b7c6608d671bd643f462b89f314b61ba45298df6a16f37ac71d857f1a9633cc83290fd15c23cf456f8cc11ace27cc52d8add15ae42dc802836923b142de51f8ae11c7615fc6a58cf320ca3cf456f8cc116c622746f590fd1a3a3f8c2c790b71c7615fc6a58cf320ca37ac0b790fca16f42dc64a8f2914a62a4c0058c9b1a6e221c70f907f18ce31bc8c550b79c7615fc6a58ae119e6419479e8adf1982359c6f590fd13e6296c3748a531bed2a4e68d8deb1c7615fc6a58cf320ca43f45298a3f14be33dc5988b2d2372448c8558c6f10d2462a71dcd1b1bd638ec54989fb14be33dc52d8b31165a42dc8558de509fa41a45e590cea16f342c52d8deb1c762a4c5118d1f13f62b8485b8adf13b232ec5b190fd147e2fbc6f28d7d185627ec52d8b0716062b7456b90f320d2429c5d8889d025a38b443284691a6e33f47128ab91bb1350e69b8d429c77346c68e8fe314be33dc2c78b31165a38ec7948a53221e42740888de49c77294c71d4fff93e60c9c6fb4e3b9bca38ec52d86e9064e27dc6fb4da996622cb46d44e3b9afa346c71d8cf3147e297c67b8b31165a2b8456f8add15ae3ffc5a58de49fff26446b38eab1ffe1adc806903d2372448c8558c6f14a621a40b7918b94b6208c53685209697294c4f98a5b0dd2331c5d989d913ae296c50c8a6d20d245745e18e8d1f4a3a6264acadd15ae325271dcae120ca3cf456f8cc11ace2b5c56e8a5b0dd237946638d2322ba2dc2641cadd15ae147c2fe8d3c996332c48dc4a3f96ce2b8451f8cf920ca3cf456f8cc11ace37ac87e89f3190634446a5857f14b61ba456e8ad71bca38ec6638e851a462eac5b8512d94d644b271dcb6715c228fc67c90651e7a2b7c66084fd1acd28fe68d8deb14be33dc5988b2d147e38ec1b48b4a9c7738ec6be8adf15c2359c7ff906519e6352c2bf8d1d13223aac36f8deb1526292c7f18a5b027a1ba42c78b0516062b7456b8de50c4a462c7ad8f2917b640f43328e2a947f42ac51f8a93149643aa51fca5b21d628fc702cbed05a20da47c44b4b94b604f42378b4b1782381409e8e8517962efc7c48a3f1eb5381651e8f5a96972b8c52d4e2193f641a45e58cb497df296c61b8d1f175e06e4742509d94b6208c342909c9c77346c52f8cf716622cb471d90ab17de38846be8bbf1bd63f8c52d86e91a3a163c56e8ad717c22d2c6798d4b0afe342c70290a705ce04b47948d1f1bca2a345498a4b231538166f58a5b15c22b7c79e8cc121fa359c4f98e850d7637925a5cdeb14b62d2c5708adf15ba2b5c83290051e7a330487e812d1ace27cc6c28e849c43346c5b38b31165a297c67b8e3b2156320c6888cf91a9615fc57090651e7a2b7c6608d6714b62b7456b8e21200a43cc6f24e2195c2419479e8adf1982359c6858a5b025a288c68f4a8d9446296a5f7cd1b16622cb452f8cf71c7642ac5f78a8d1afa37ac7108a931c0a41946798d4b0afe342c52d8add15ae288c68f812d1bca43cc8534a8d96ce2fbc68e8fe318be37ac52d80d50b1e320c5708adf1a2233e46a590650afe3cf466090fd1ace2a3479488c11a1a3792710ca5b027a292c7ad4e0594b604f487e8a4b1eb5343627e892697df2d9c5f786251bca15fc6a58cf31a192fbe67c8d0c952742dc5708adf132234b67d38d669a1b346c57090651e7a2b7c6608d671662) (ReplayFast.packedGroup 6 0x374c6888d4b0afe078c6818111172a0e9c6e98d1122d6354c6a5857f03c639948598dc519f241e487c8d2720de31e2827cb4f0f2a2fb465a4edf98663b7a8bfc3e52111303e8898c1116e543e61738c2d17fe37742348c9319fa1b7c7138e291c462ba40748fd4a21737148598b95074e3414588910b14be354c68c90f91a0634bc0f18c0f20f240ac1688b4f05ce2e541d38d051a06078c2bf8d4b19e645fa815cb73214631e409e914720563622607cd53172a0e9c68290f91a06078c6978b73214631e409e8c0f2056362264cca4d0b5a29b488b8520a0572d7c35b8c7908de2e541d38aad155640ac8378c991d5943e66a98c7901aa2c4468c8a5f0c4a43e47108cb5033629c48588bd117e2413c63f89e91b021c2c1f29078a2ff2c448ab917f1fa9474e8588c5f23a543e66a98cf31a9615fc0f18e65158a31e406a813d172a0e9c5568aab228e40f45af90f90d6e3ab48a98f451a4e41e42689088a16345a48198202971731147b6510ba1662e146e28d8b16ae442c5c24d8b9622346452f8cf71b16431467984d50c4a2c3c562871514da2e2c8578b5f2056002c35b8fd51e0e2ff48a98f451a823e347718b8f18ee3184844837917e63b1418e4b8b97b62e2a684ce3b14be34245a98b0d21623cb26bece3b1e59402e6be900aa30335f48c050019afa40025c7cb8f1b81455e71d9156948f38ec6848a5f0b1e291c58f8d1916ae066c8248bf102223e22771ce3b1dc5429e6be90a696a338ec3228b5120a63ca27d7cfaf1a353aee5c18eba9cdf38ec7374edd9c763b72799cd7d1e6533e65b38cf89ce338ec7384b359c762cd273ece3b1cf939fe71d8e7e9dbf38ec76f4eb59c763ad2739ce3b1ce53cd65c18f3496f738ec5bd4ead9c763ab26b1ce3b1a113cde5c18f3699ef33dc68d4b5d9c762d725cace3b1729362e5268625027a3d6c5e08cb4a0672dcc5018a091f6145a65b98a0514163ec25b0c9fb20d1442e09e8a4d07e23d6c5e08cb4a28f2f6c5248f5aa0572b1487c4dc59c7637148158c6f172a0e9c6828dd320a2451c71d8b73214631e44118971162234646378b95074e34148899095170a340c52f81e3221615fc6c4914b1a962f6c7ab907919e628945b08fb0a28f34448b58d4b0afe078c8a48d0294fb2f8c3018f6f13d20252607ce3b172a0e9c682911316e62f6c5248229054e3d6c7d88cf31a961894598d0d90afd304611482a71f61452653691489b8b346c8158a5f1aa633dc8b590af170a2f6c52486251eb604f45c5502ba0563ecc6e28e3b172a0e9c6828dd3162231e468c80d5182234448b58a5f1a9644dc854857f20f22d3c0f18d0309a22504301819b124d37166a9916b170a41d6637907514f629ac6e288232129371668d8dc1149a189452f8cf718de2c3c26a8d4507a218145c78d8709a23b3c6e28520a0eb346c5268a5f19ee31bc83a8a8b1662346c52f8cf718de165c6b5882321292cc684a8823010a13546e18ecf1b0d41d668d8e3b19ee2c446b088891d9e3f24302859702d12e465f18b9098232c4468c8a5f1a3b42a4885502b96ce2c4467c8a5f20563464854910aa057354c5c28b671a3633cc52f8cf7218a208c67c8c6f212942ce68d8d7d17062dcc859902b223e45ac68e8cf314be33dc87f90c5027a304450c907517c22cc268ecd1b223e45ac8598b7316223cec75c8be11a3a303c53e8a5f2151303e68c8a5f143241cc67b813d15c940ae5538ad71736002c7848bf8a23f2d9c8598b731622297c6a98c791a3204f489b90a920f2304467c9108a1672d9c6e98b732166346c5b98a4d223e3ae479d8cf314be33dc862813d207a2f6c2378f5aa167344467c8f3b1d72420c81e4c1b9a36297c67b90c5027a42bc87f8bdb1431447e5268be1223e04f42378f5aa23f346c63c8a5f1aa633dc85790c519e6420a884cd1d221145465b9907b1d71304668d8cf716e62c448858d19143230445f09150a217442c53e4c119c76354c50c8be31f962d746df8e6503c615fc6a54ad796ce346c5b98b11179e309c56b8d1b1c76309c5e78c111ba62c4488f8d1b16ce306c6138bcf1822444c5b98b1114be33dc862813d143234646a58b4f0afe078c7328ac5172233e45c68f3b21662db43488a6b17d640ac71d8a6b0d222fac7508c611822303c5ca83a716022bec89d84691c6e451c69350b39c76346c52f8cf7218a0d745ca83a722262e248598cef169e352c63d85b50afe29ec4a781e318fe39945628d81164e41e48b480ad2066349a88fccf31a223ecc68e8a4d14fa346452f8d53143211bc8398cf716ba04f409b8dc31e4a1354042888b1b0e447c3488a6b17d637bc71c85210eda3b147718c5f039a20046308d8b16f60e4c6b1511f9a3633dc6c08c7695af3ae479d8cf319f2297c53e8cf71a32431409e8a1895bb29b43b64a7d8d4e2d5c09e8b91169e29f45408fc8a0573a8450f8cb89433354c8b5846f163934768898b73010603b47d85083a2262dcc48b88411f61421e5b9911302a6020c076903d210d45ae5b38b73190a374c6888cf922d6420c7ea516d9afa444c8b68b729663429c7c98f369c7738ec5988d1d1aa6286438a902aa0df27148374b319a362d9c6e08e3b161e34745988b8f15ba2b5c7ea911f19f233cc52f8cf71aa6296c4118a19149a29b4237911b0a412cc668d8b6715ba)) (q (ReplayFast.packedGroup 6 0x28c72786bf139232746528e551cae35045a28b4c96bf2e541d3916919e6297c5b990e11a9615fc0f18e651a0a340c67b90c519ba41e436a8b091a4d33765368b95074e45a46798a5f16e643846a98d4b0afe078c7328d4f1a0a340c0ec8b111a3233bc67b90c5222e418a89cd16919e6297c67b90c510461e2c89c50e1941628148708cdd16bd437e7e58d4b16ba437a706ce0d1aa6458c5c24e0da2c62e147068b111a32306c52f8cef205641e45ad8c9919f145ae83b8ad122262ab46558aa722d5326663c882319312e2e0b785209d9f21c485850759622124c7148e2308f610ec73f502b9c1a458c5b98c1b21462e541d38d051a0634bc0f1857f1a9633cc8448b6f205636228b5c083114245aa6ded07715a2444c5568cab154e12b4114916a9c1b458c5ca83a71a0a374c2378d111a9615fc68181e2a2d73cd47d35163983641dc5688b7322c642948b590811c1a33cc8088dbd18f20fc483a4dbd98363834679916322d642948408a4b1b7a458c8b58c1b214a420483b8ad116e6383467990110c4a41d426a8b5b20e63ecc5ae8dbf1cca078c2bf9089215e29545b791691496094c4fb8a331d9e222409b8dc31de6017c1d18dcf13ce3e6438582ab1b913b3e52f8cf70c4a30946e98ceb1d9e38fc6c38cd119a635dc1738b8a9b7b457c85850759496094c4fb86e9027a36f483a4e0da2c645ac60d90a52102292c12989f720ee297c7068cdd141e33dc5df90c50c4a2d84374813d1eda080c4f28dcea2c7458c6a590dd1aa631e409e86e9183641dc5688b731a262dbc67c8625223e306c6a98c791a262dbc67c813d1eee3aea88fd08113ee094c5258dcf1eb63db45f089e520ea3cda8b1cd5318f204f43748c1b20ee2b448898dd316e633cc6888f3b202218946d58a1d20ea42041298a4b1b7b373c4f28f6c96df41dc568911316e63cec8088dab16de3ae2689cd131b7a41e2844d07715a2444c5b98f3b202236ac1e3908094fb297c5888d531a3233bc81791489a27354c63c80d5027a2c4468c8a5f183641dc5688b95074e2d6c1f28cf90c4a451c81e8167184a369c35b8c931a2618941f28d5318f2035409e8b111a32297c5ca83a714fa42248b14d13a0ea3cd48408a4b21123b3c8b15075a226286c5b090749b7b354c63c813d1b7a3cec67c8625228e40ac81e4dbd9aa631e41478b111a32297c5b98c1b20ee2b445ca83a722262a9c6d58cb92102286c50f83c7207a059c89b8c251b4e44fc00589c109263c245c98dbd1a02349c6898a19169d40ae6a98c79183641dc5ca83a7154e059c6128da7001627047848b931b7a34048378d2694330b9c8ba8ae918e941d65018a0504052e2e4e08b8117262e2a5add07715a2444c5b98f3b202236ac5ad4b8b8f822e2a859d07715a2444c5b98f371d762d6e37e90809717389c6048b8b16b5371647a8d269837306c52f8b111aa634646778dc505f241e488b90b30d0231e44118c57172a0e9c6e98a6d0a4229346888d4b0afe418c0f14c1b983637148b5907517822efc5f18bd517c2286463c8b85216632d250cc46f215e28648158b849433286452f8cf71ba633ac5b984d51f5e43146c38b5d19e636fc79d8e651d72078c2bf8cd118ae422c35b8c931bba3b8c2408b85211223d4294911e94330be48395075970a45ac83a8cf3149a383283ad16b1b8a0fc483a8fb3143222245268a5f18ae34a417c8af3221541d663c813d1639447e6ac8ebf0639306e6e28c1b1ba6447c688907514922f6c7d98c5722262e141f88d29228e19ec8b9511f981e447c17c9078983733cc67c907514922f6c706508396e63cec8418eb89c1b2e1452f8cf70c4a3834862510ba0e631e409e86251eb537166e2910b22d629245ed911318363ecc56b8dc322e6021433d909517092b5e885916b08de3714885916b14922f6c7ad51739112370c3d78a5f22e63d5a88fcfb316ba36fc73281e30afe352a60dcdc5221645ac6268c1b19e52d7e7998cb8a217354c52f8dd31b8a2c4483a8d111a9615fc0f18d1919de40bc5288b95074e34148a48d02a0eb354c52f8b111a3233bc8178a5118f2208c5ed846f15ba2db45358521038a2fc47504add94a231e44b8902f1eae208c63d8a9f15b927be4f789eb1d3138165388e049c9b2ab455581bd16fa393456186171ce537166e28dd320ea344467c916b207a442c0de8d9b19362d7c88f8ad717352d7e64d8b11184a328c5af91a11faa2cd45618bfd16763de2885cb7d1c9a2b0c8855075a16641d452f8a4d18f204f47ad8bc1196a347283acd53170a42bc8158a5f19ee37147d790c520ea33cc6c58ad71736002c6cd8b7d1c9a2b0c885c6171fa9362e5ab8d531b1540ae526813d1eb62f0465a4d1d949a31e409e8f5b17c22dcc8518b111a322e541d38d051a0634bc0f1857f1b12352c68e8cf31e7640ac75c50b3972a0e9c6828dd30222340c0f1857f1a9611bc6884dc59b8a42cc5ca83a71a0a374c588910b1a2233e48b58a5f1e76354c63c8d191a9603542bf81e31cca340c6df904f22de354c63c80d50c061e546db516f969e30b4607903d16be1adc4e0834f1926341c8b78ddd1a4e0f9447a8a2322fe08f48588c6709463cbc02a8d971c2a216c76f504f972a0e9c6828dd32216344452f916b1aa6352c2bf81e31a062c4468c8c79209e442c5ca83a71a0a) (ReplayFast.packedGroup 6 0x36f481e8d770016270469a8b9322ca14846668db314a631a46a78fa70b4a377c79a8c6315d2287c53a4e71a0ee39c47398ead20162b143e28ca71936272481e8e4b1b32267c6d35087a10e308c8c081671b4e002c6cd8add1cca2e541d38d05158a185c7278d030d0204446d98d4e95bb45ac8595181a2262dcc8c090a69caf16b47068b73214631e44118b95074e2bf457f8fd516b644246078ac50c2e1f147258c5d0d7e362464e81e322ca39946668db318d2353c3408e569ba7467c5368e0d162234646778db12226374c6758b7321fe2d746798dbf1faa40447328a1f03c615fc56e919f16e643fc67990111faa3cec7068c7901aa2c0457d8c2302ce369c00586b71b36324c8e991131c1a308c8cf90ff19e63f540b38da70016366c4ef8b732022287463c8c9f214a03543748e0d144642c46ca87c521022e14529811111ea373c4f3870a9b2b3cec5b98eb9170a04448724c9f993e383461181671b4e002c69b8f3f18ce277c87f8cf3214a31e406a86e918ba42045298b8511ea288c3858dcf13ce42c264fd04716dd474e771917916de3ae456286171c9e2e142c48681022243cc67d91d31ff12b76857902f2112420c562861718521f147258c8f1392004c12a8c93194e33448bc8ef117a63b8c6338add165242ea8bccb111a3231e46ee8bff169e45e48ac8c7ea08f2b148234c5d82ce2b1430b8c5ca33f2dcc8518c7901aa38345689077233e2b4483b8b111a3233bc6d88b95074e34147328dbf16ba41e488b8c9f0d02353c68181111b65327e2d68e6515a241dc4f88c7910462e541d38afd15fe33746668c691b66353c0518c9f1fdd467e0f1857f1a9633cc8cf90791b2a1f145c2915121061c5408890af20d643947714d95a2262dcc50a8d4b19e63ec45128ad120ee2c4468c8cef18f225c47068dd319d63ba48578a51205e420c7ab8d9517a645da835c9f11c1a244c6008e351aca11a48358b4c9dd32b4483b89f1185e38346028c231dd2002c64d8d9b1a6e39347258f4311461c747894ee99c1a308c5689077185e3ba4891519f95a241dc6178e0d2212303c61487c517fa36248d1919f2246376c6d34db38b5a31e44118ccd14da01646d98bf1219133765ca83a71a0a04446815165972a0e9c68281111a053bee7068c231b4e270477d8aa722ca45d43e88f52a1d340f489b9122a21344245b9508796e6444c8438eb91e6e3cec11490e898372f7c7ab4b7b89462dea5afd07721122dbc6bb90aea10b40bc3b64b31972a0e9c682816f0e2a2cc484249f195a22b0c83b50d9972a0e9c6828d4b207a15fc53e90d8a1c345246814d839c1a30ac5ca83a71a0a340c0f18d831b113636706908921062b1477887c51b1945a65ca83a71a0a45a46798b7321c2352c2bf81e31a0627c45af8a0518362b4479a9081149e29f25afcb95074e45a46798a5f16e643846a98d4b0afe078c7328b5f1a9e33745028c1b15a23cd44f89081162234647068afd15fe40f461189ed0d0a41e42d28167023e44dc6ff8f4693db281460d8ad11e6a27c4840916919e6294c52f8cf7218a1ba44f689eb1b9d2d7e5028c1b15a23cd44f89081014a2d7a8e2cbb523892d7e8b48cf314be281460d8ad11e6a27c48408cf7218a1ba44f689eb14a6373a66ed16919e6297c5028c1b15a23cd44f8908118ae33dc86286e913d627b45298dce93e32dcc8b48cf321c227c417c90790d0233724f8d16919e6352c2bf81e3172a0e9c6828d0313e2383460d8c0515fa2c4457f8b5f12662b1472786bf1392004c0de8c9d194a3bfc72a8e57023e252416d8eb518622c9c63e8af71ca2096488c4b5f93e22c445b9916919e643846a98d1914be2d7c8158b4e93e3383460d8ad122d233cc52f8b731a9615fc0f18e651b7e33dc86280d5140a2e541d38d0515fa2bfc4f88f3718521f145628b7d1a061afc0098c9d1726329c70e8c751c3e2ffc1848ae915ce319c6938f2f1caa05d46a7821b11ea07642ce49f196222dcc8b48cf321c2354c52f8d4b0afe078c68c8b95074e341468189f118de44e48549137169e41e41e79162a27331bc8b48cf316e643846a58d5514a245224f8d16919e62dcc8708b111c1a306c4f88ac51836002c6cd86171c9d27c6891908722ae41e260dcb95074e34148b48cf316e643846a5857f03c641dc5028a0b1e6632e45618c1b1a0638344f8913918362d1483b8a0516e6282c7998cb9158645a46798a5f162243846a98d1919de31bc88b902f20f2336c81e5139a292294481e8c230146393c4e481bd194a326c6a08d83169927c65ca83a71a0a45a46798a5f16e643846a98d4b0afe078c681871514da39945888d1919de33dc862842913e227ac6a7913900b231ec5b6819b20c62a3c2585139940a2dcc5058f33197245a467990e120ee2b0c5a28c1b19ba41e43b28b95074e297c6a5857f03c639946a78d051a061c5467b90c50e9a27c44f6913915222944631903d1cc244946484c1ba0ee45a46798b7321c20be43408cdd20f12d165ca83a71a0a45a46798d4b0afe078c6818b7322d233cc8708d5314be2c4468c8b45169e1e5467b8c1b218940ae8b48cf314be33dc862879518372fb465a516396e645a467990e11aa6297c67b90c506ba208c3ca84d11b42333454c8f511b652d165b99077140a282c7998cb915862bf457f8b5f0d02))) (q (q (ReplayFast.packedGroup 6 0x27c48cf8d5319ee38345808afb0eca0be48b28b85022238d48cf8d53170a45943b28cf718023b8c6a08269219627c4892913aa19742bc8418cf3161243126a0d19f1aa630047718bb115a241dc5c2811122ca0be44f88cf716e6350438a88f5169a2a2c8658cf31e763ecc75c90e50faa0c747658d611d7e407a71acf791c6a3c1c2348d4114da1c545a68d65215e29448418cf3218a432c4118ee30a4233ec07c86d521bd432e5688b73218a43ec06a8f3321ca3ae28b2c7651c1a2b4483b89f117fa45928cfce0d233e432c63c8ad113e21d945fe916520ed31e6865919f14da38345888d1919de31e441190ff19e63cec7ea8dab1b1a44dc6bb8ee91382355c8408b9314a605bc83a82e7169e44d443485209b1b43fc6798e0d219630a48cf8a6d162234646778c791046363487f8cf31e7636ac5b990111faa432c8cf8b111a3233bc8518c79172a0e9c6828cfd05ce2d3c89a915918fe33fc84490811b12294c87081e299fb2dcc87f8cf32022432c8518b95074e33f4234917914fa467c5b990a321fe33cc8089113143e3f545368b111a3233bc5ca83a71a0a40bc5848c78a05f340c0f18d89205e422467f90ba94fb349c7328d2f03c636245288a7c9b1b42bc528902f21120be46c68b8518ce2cc28b2cf8d0f8a27245d04b318e2a148267ed11316e643fc6799011143a286c79d8dab1faa432c8cf8a6d1c1a2c4468c8cef214631e441180d50dd22e541d38d0519fa1f148449081166236245298dcf03c639948b28d030a4211148348c6f226a2a548588b4f18f6279c23d870b196e371267ecc9719b233f48898b7321fe33cc8088a1f14363cec6d58fd51c1a432c614919f14da2c4468c8cef214631e4411828f172a0e9c6828f3f1a0231d45d08c67061242248408d8914a605bc0f184450a42399454a8dbf1a4e31ec7978b6d1a0605d46b650ffa1fe43646a5857f03c6399487f90cb233e383463c80d5162234645ca83a71a0a2ab45559137227e448c35b89c11d5a2e4c8b28d030e2a41d462f81f31b8a249a86cd03d14a2436283ac4931c1a30a4588917520ea11ec5748383114639fc8e08e26943338345878b0b1c3e28646ae4ee98f8a3172865d19f1c1a2dcc5888d19155a2aac8658ee919e639cc7748cf31a9615fc0f18e6518f22e541d38cdd214e3ba46798db120d640f452890d8a14f41bc6934e739ce6429c64d916d21d13ba68cf90cb20ee2b145b990a318f20d745888d19172a0e9c5808afb1e763f548418eb90eca3ba4637914b224a2d3c6c48be503c6399466e8def1a4e300471a846919f638dc62f8bd11c713ba65b98f3b1d72420c8658fd5233e41dc8518c79172a0e9c6828ee91b12078c7328cdd1a0636fc3b282f9158a319406a8b95074e1c5487990b121ca349c8a991290dbe396462f844f012a128c7974ee98eca285417c8ac51c1a2bfc57d8c231dd241ac89d91231922364413486af000e002c35b8e5919521e947878f8d089e2d345788c171cba2d2481d8b43229a1c126d8d19f219641dc17c8ac518f203545888d191b6243fc6798fd5210628543b290af226e41ac6488d911dc639645c28c5f1446113c38a88f5047a2dec85850cba1962dbc67990ff21962dbc6798ad1233e2c4468c8cef1ee62d3c8a58dd3162234648cf8f73169e452c5fd90cb16de33cc6a5857f03c639945688cef18f20a3c5ca83a71a0a2db423d8cb71a4e2ea485e840b205e40f489f849322ea340c62f8d6c9ba731ec53d8c7f164e10ec6198f83227e374a65bcb0115f6146c36a8cb722e93dce8cf90cb16de33cc6a5857f03c639945fd8f7315a238345ca83a722262bf45568aff19562a9c62b816f10b23e9c6a78f350b4a047c48b8e55207a05b461181671aae369a7b9cb111a3233bc63c913517ca3dcc5888d1919de44d48658b6f19e6352c2bf81e315a231e45b691591e6a420452991489ee731ec1ae882310d22fb47b98e1aa197467c5368b111a3233bc63c8aff15f62b1430b82f919fe3a0463f86bf1392366c6789039194a15ac03090cb233e2c447068cff0c2e3a0435f903908f6366c0308e75037a326c8c6856b0026329c6788ed51a3231fc17c8ad114da33bc63c8823051e2a9c615914b22ae396401f87d118c23d4c12a905f123a319c6348d8314a242126c1cc5f16e6428c5ca83a7222640f46c48cf303c640446c18e6514363eda865cb4f226a2fac7508c6121953ede6b68d2697f7467c7068b7316223ae479d8cf317f6185c67f8e810d7e06f481c8c9b231a374a5fdcb731d723cec6798d4b0afe078c8898ad11e6e287475d919f14da38345888d1919de31e441186e9172a0e9c6828aa72102294c0b783c7207a44dc0b39123227e002c2498f09229244d45a78bfb1a063edc08884451b9e2a5461d8c7b08f63bea6e9d03d14a243628a4cb95074e34148a48d02a33f38345888d1919de467c6e99079222e395c6798d4b0afe078c843919f1ba641e45888d1919de445c72b8cf31c1a2dcc8898aad155630a4738919f1ba641e45888d1919de445c72b8cf31a9615fc0f18e6518f203547068b95074e34145568cab154e36cc3e28dbd1a0640f48a4811122fe35dc5298d270d6e3e9c64991791e6936ce7328e5719e616b45368c791046240c5ca83a722262bf45568aff19562a9c6d98c5d207a29448b285209b67) (ReplayFast.packedGroup 6 0x38ec54d8f2914de361c5ef91311b861ebc5208a2514a23d5a54dc2a704522902537cf3d18662c9c11a843b22ce1b1c3f285031c2e385417387d11d6e3ce4688904120be3542895d19f17fa410c8958fd29fdb3ce464290fc9483467c09e8b571f5e3e546be83a71a0a342c2bf8d4b19e634644448bb71da53c368cf813d16ae297c7d78f951afa0e9c6828d0b0afe352c4448d6114e633cc68c8cf71de631345aa8f0d13fa021c5db8a4117823a9a786c13d14be3ebc4448d6114e6370c68c8f87026e2f9c5288bb51b913f064c891d12136401a79ecc2d18563adc6888f389e4b467c09e8d1916ae3ebc7ca8d7d074e34147928841122e3a347e08f3c976f28245db5099827a297c67b8dc30f5e2f6c6389099143a2924519813d1a32370c09b8be71f0e29c46e45099a13204f468c8a5f1f5e3cf45ed8a4919ee370c3d788891da628945aa8f56a133467c7f1813d16ae297c7d78f951afa0e9c6828d0b0afe352c6798bdb149238ec67b9099233e321409e8b5714be3e547958faf1afa0e9c6828d0b0afe352c6798f3b1e1a26445ed8a4919ee3c944458dc30f5e13547f68a011a46416c2818a6f151633546b589171d723cdc8988d871eae2fb41688a9b1c3529be8cf813d16ae3c344c88c8514be3ebc7ca8d7d074e3414685857f1a9633cc7f68a011a462b6c56c8bf71e7633dc79288891a8a35845378bf11822287c48b8ea31d722c2c8984c11827a2f6c52f8cf71b861ebc63850999e52304484c4f37846a30cc61682e71cbd3fb609e8bdb14be33dc6e187af1e7640447d88c71233e2b54786899115a6337c6b38a091b5621042208fab19762ff456187651efd34668cf8b571f5e3e546be83a71a0a39ac6b451d195b62b648e84f9594be33dc5958b2f1ad52ede7d88f3c9e1b275c5248a331b862f9c7c389fb14da3a72667cb291a8a33da53fca7f1ea22d5c6be4a5d94ae29742584dc79a12427e53f8a83213d408652c8a571c113cce7998b0d2042297c5a78fcb1af9438e5e090e29483290451e8dc69f7f1be47df4b7f844a2dfa7faca4f0a563fd2867cbed0336433a778cc291de137866f08cce942328447864f9d976e3e7253cca791f293e3e5668f8e9e573ccc68c8f2a9c7734642c750679586419a518c2a71461450e17c91429fcb2ff47f251a593ee46926e8c4591ba1368e71d8da2a0c3075c8304bad87e22c727ffca531ffd44065d6910094d729ac7f64e218c4a38828ecc9f323b13eae7d58f371e793ff66b48ffca13735a484d50a58c4a32d2585c2b505ce11ec2b5917495f71bf474850ada15a3212809cbfd0786404a57fcd630b1e2d4c63f8b0d1a312c4626a8faf1a612c3e706906d1a963442706ca011a9634446ba5073874e349a799cd5f1fc7467c7f14f379d72280c5048f3715a23cca82fcc1d20bd467e52f919e971f3bac222519fa33e2e3c8398e0d161e2c4457f8afb161642946a987c517421afc4e480131b3632945c98ca71e0215ac6548e1f1aba2c0481c8a189603467c8528b8f20e6354c70687c517421afc5808aad15563b7281cc2b52071354e8cf8d5316022e541d38d051faa467c6a98b8502222e3c83990a505f22b145368cb91c1a2c0467b8b7316222bfc57d8cff0c2e3a0435f89c9037a33c481c8ca5193601848c690af14a2420c67990c51f26283c06a8f371b4a43945788ee30a361e927eacfd51fa233cc5ae8dbf1cca078c2bf8d4aa14b467c6a98b85233e354c852908113ee294c5368cb9160233dc8b48b730222444c7fc9033218a33cc8088a5516be17fc48c858b1f323bbc6e48dcf17663b3a5afd19f1aa633dc85290810222444c7fc9033218a33cc5af89c11726355c5b784d514a641dc5368cb9171e41cc222852100b231bc6a2907516520b9c63b86911b0d40ce8cf81111aa62c04819916913ee294c5368cb9214a2ab455386e901aa208c6e7844510e218e462d84fd0e15444e8cf8d53214a4204529907714da32e45c79073160233dc8898b7315fa2bfc3ef811f0b4a39540b68d351aae15ac5af910919e642bc8628f930b0e208c79b852118de03e471482e721bd44267068c2302ce369a507d19f1aa633dc8628823088a04445c24cb9a33e354c38a8b84a0672dcc5018a09206632e47998a0f19e52e3e5c7919f1aa644246de90af22d642cc5ad9113214a420418f8a5314da45f46498cf719e643144118521218e37748378ee2a2132c048cf8d5319ee2dcc8848b01233e354c67b8b95074e34146b28ee90b5a29b45288c0f0ef21484679882321893ba68578ee91faa3f446798b5d1b7e39940f1857f1a954426884918119e643147c980d51e6e2e14088911c9dd33ba47064d659aa604445c24b8fa33e354c0888b849603467c6a98b0f16022e3c2d68d6502222e126b2d19f1aa62c3c5808b8f15a241dc67b8e0d1aca467c6a98b0f16022e3c56890771c1a208c81b83c3169a3dec06a8d53223a2e127bdcf7b0f8a468c53690af14a21de42905037904603548cf8d53161e2c045c78ad116e640dc4f88bfd221233cc87d8f331d72354c88e8b84a06f42bc528877914da14826b2d0c519e644246078bfd0f8a42bc4f883c323462d327bdcad116e6442475c8cf321f63cca89dd13b1f0527c67068c2313e230bc6028aad1efa3dec6b28c9b169a448c6d38b37048e40da580cad120ee)) (q (ReplayFast.packedGroup 6 0x42e469b8e809c6322743f38f40944b28947af4acf9f3e3a2a512ca251ead32ee65d8b629d53324c754915b159e127c7184da5832239ea507ca4b1182425a6aecf39190a426c6ae4a198bf228627c9c9f70ed646c2862c53d056a365a8ccc6f917fa2b0c5cd800b1382366c5c991991c95420e5a98d62a15f30840838e16a31b2b6c56c8bf695832b0455e8eae9d032a8c5528e6e99a7334c7a64cff95063caa5b9cc3f14be433c7998b5319ee3f2c6b14cb993aa3ce46428fc09a5b264456d8ad91a5931d626884d919993f4e5528aa31fa631d483684a51572344475686c71e85424e563876521253e363b28ac71a0a342c7c68f7902c22e147328d2703e644ac6148c251b122e725c2cce31a7e368c5ce4fd58f2a249a5cacba713f613f47604c8b9846411464590409f3b14f47954f3797d63b12724cbcf18de30fc1d38d0516ae3e545f08d031a7e338c6ad8e491e6e3caa724c0071aae2e6a80ec6d52039394e076891f1c21304661f83a71a0a342c2bf8d4b19e626447d58d531c1a304470f8ca92246322c7784a2b944e37e421c8a2b1ca63922513cdfb144e38226dacaab0a052ede61f83a71a0a342c2bf8d4b19e6280c5db49dd987e0e9c6828d0b0afe352c6798f3b13b940167868bdb08de3daa6b5ca5f19ee0ad411a8d6a9fdb34447f64c1f8df21e145618e4a9ecb30ac8204df5984e41128adcea91926456a539c4fd09aa297c67b8dd7199e31dc5f58a730f2a37d2604c4d514be33dc6eb8ccf18ee2fac5398795134a18ec6fa8ea29baf1e546eb8c090f2a2ab43724c0998122f046eb87150b6a29b43ca8da11532066c7cb89191999375e38a85b514da2a045938a7b0f2a3e545ab8e3b1a32317c30183cf089a008c7948bed03363e5c7d18f8b0dca24644c08017090e42542908ccd147a294402c8a9918a6375c70d84b1179e3d9450a8c1f180a401477b8990a00b3c946a990051cca2b946da4c1f987e0e9c6828b77183e12ec7204c19987e0e9c6828d0b1b122d946ad90fd18522b145bf4c1f987e0e9c6828d0b0afe352c5f18bd91a222ddc79c8cb319a23adc69f8c1f1cc92ab65388aac9aa730fc1d38d051c822d946a94db5986230fc1d38d271b6a30e441d8aab17fe3e0c7c2816118322b347ce80451c4d307e60f83a71a4e36d45558bff008a05847134aab987220ec7c84aad97da066c7cb4c098b6a302281ccbed06d23e5a735cd191f5e03b47354fe3987e0e9c6828c27185639045bb4e6b81063b4a7ffceef13f634647d7919d1ffe3b4c50d8ef6a33f467c73550d7a33e435a5b2d19f16c939068cf8e40a397467c8e551a7a33e469a8a7d19f229d35c68cf8d70a0b7467c82d5043a33e410a781d19f1e05337e8cf8cde9e533ca47f14d0ba33e342a73cd19f1cf135fe8cf8d7e9d67467c7594f15a33e3c52736d19f1cd92fde8cf8bf69bcb467c6f24eaba33e3aaa69fd19f1a7d338e8cf8ce29aa733ac6388d5293bb27748024a19964e3e42580ccb319d63482572ca5f15ca33da833cc0101d2419a7c7cf8f1d61376664290fd0f0a321475b8fe521f9424e5fe90931bb1406644e90189f7f307c7df5025958a379a7dfc3290642129456286f91f7e411a604cbed1c713efe7df86bf181240926aecc71200d332e6038cca9c3f297c67b86050b2e35aa654cf9516ae23547954ccb8d6e332c780cac9159a3ac2652ccd91cf52e868cf905b0d6e35da802d19f187e0e9c6828d0b0afe352c6798f3b200a3ae46384ee1a33e3b826a9cf39200e321484d4c11a33e30fc1d38d051a1615fc6a58cf31e7636ac87e90ad142644c656d8fa716c52a6e7cb86e49e4b467c6408cc3234e4752770cad515a63b828a3cf0d228d30fe7ca8c3e971b2eac11490a0987f2d5c7d78d7c9ff7002c6cd8c88a32b3ce46908c851d6e465487e4e43958e1d9472151d1911204dc7becf991b91390e7218f7c9c1b344479c8c851c1a426c8364fab9e763ae475b8fab23a23fea521cb7513bb3ae484d5099940628245b84feb9fd63f8a856d0ad21f92a0e5a98b891ac5284e56c8ad319eb33d48564ec3a33e34fc8518b1295032a045458b119ad633da846cf5d233e2a7c22b8a7b17ce42344b882f5092234645888f27074e29b40778d05038a211468591ad0afe2ecc5e38d4b1d8633cc69e508d953e14dc22b8be7211a33545de8a131506281484c4a83a33e208c54189dd1486211407749dd94da1db474c89ef18ce3e7c74589d913ba30fc4c880631a7a39b46798cf91a56417c5c64a13a33e2ef453d8a831a322c441d38a6d1a0a342c2bf8d4b19e642645db8a131d1a3a2c2c58fa501de21147764a4193b2275c54182a704523a2a706cd111c1a3ce456d8ad9190a47525b8cfb121362dc46918c7195b62b648ea4e9d950229ec5958c7e9a7b26447d891d1213634f284cca6d177e27f484c8f990bfe3a74749509993fa29b45df8bbd1dda3be474a858b1d3b07140774f879f0e3a72786cbe7027a04dc6e187af14be33dc68c8f0d1f0e42645288b5514da31c47ae8bbd08ae37244fe8a40a13342646338dc3027a34647c38a5f19ee021409b8be714a22d545368521108a3c9284cd09913fa370c09e8d191f0e04dc5f38a5114da3c965da8dc8a1333f8c8cf813d09aa2d5c52f8cf721323ebc7ca8d7d074e3414685857f1a963c345458d6b1e4a) (ReplayFast.packedGroup 6 0x352c7ca8e3b152e13546eb8d8714da044438a85211dde309c68c85ff1f32162c48c8b3d187e0e9c6828d0b0afe352c5db8f271952383468889911e7213f47ff8ef5190a3adc52a90fd233241b2793c4d51bae361c53681110e2a14847778c2715022c9c79382bd1a3217fc7cc858b167a2edc7d7908f09aa375c6c38a6d02221c542908eef150234642ff8f991232297c59e8bb71f5e3b1c89d84fd1dea2f147cb513b986644ec608508fa11e3b4c52a89fd12a637545e38ef8952f3ca421d8a6f22ce32a435b8b77173639026e4cd6117e23b143b78f969dd7021478e8dc31a3217fc7cc89190e2a04445368c3f074e3414685857f1a9633cc79d8dab176e28cc7758de11ed62eec7b68dc913d218043854e6b9e4e0af42ff8bb71a323ebc48f8e6b01062a5a735ce6b1c0e3a32847cc330bea381c6fc8c5f18c2423a77aca6d176627ec6e44a5f96ae1c540888a6d187e0e9c6828d0b0afe352c7ca8e3b1f5e13546268be714a214842ff89190b163c9c52f8ef51efa3a8c53681110e2a29442908aad12313a8e6c38ca91d463bd468c8f9914a22f9c5368bb71f5e2ef453689fd0b963be45e48ec4977b3a345128bc1177a4052751cc771d3e2ca48468ea3187e0e9c6828d0b0afe352c6798b9510823f42751ceef14de3ca280ad0151d892cf65ab8715022229b47ca8e3b176e34647d784d518de2cf47948d6b1b0e375c6678c771d4629445ef85211232162c7938f371dea172c5128e8c9d4713547ca8b571c762cf47948d6b1b0e375c6678c7717d62fa45728c6f14da34646a98991176629cc75190670bfe246452f9015172a3df45298c18a0cf30fc1d38f9516ae38ec59e8f2915ca338c73284d51ad6361c6eb8ccf18ee31bc5368beb1aa626445398ea30816349c6828e4119d6172c8368b6517d2044484a8b8b1efa43f43c2822520cd2cf66378715022229b461f83a71a0a135459e8dd71b0e387c77790950a422e2c6668a3b14a201647be8ce316ca354c6548e6521fa40246a78ac5044a1a048df4b3d98de13546a28ccf167a2d0463b8be90c76302470f918f022229b45269095123202147628dc317823d6a8c7cf7d1952302431d8a6d231e24645f88ec4a31f1c540888a6d187e0e9c6828d0b0a422e2c5288d8916ca354c7f18b9d21fa16bc6648785231d3bbe38a8c3f074e34146858bb71a323ebc2ff858b1e4e3bbc77a82bd14be28c44a98ed30bea394c5798a51054e4232579cd8916ca354c5ce8fe71ab6264485c8cc721f928c626a8dd71b0e30fc1d38d05146228ec5298a511efa2d946a98fe321fa2b145bf4a319e4e0af42c58ef50e2a30fc1d38d051a1615fc6a58cf3146234642ff8f990b1624645368c3f074e34146858bb7176627ec27e8dc91ffe2f9c52a8d891c82338c5b28d5319d62ddc87e91ad20d928c64c88d53211a28c41148b7094bf29347758991200a354a775c0851b86162c4fd84fd175a2efc77b4f7d8e2a04445368c3f074e3414685857f1a9634647068b77132239045d989fb14a214842ff8f7d123130260cd8c089e1b3c345249060a307148c4dd89fb1766346409b918323a136be5298a6d11821dac4fd8bb31a323ebc66286750db6263c02f8daf1f323bac52f8af29dd73bac8d58f1b1e3e0af46e4852117862eec43481111d821dbc51551ad8b5e264461f83a71a0a44546ad8d0309fa0f945ca891f063a04444935091854e27ec5db8d191f5e42448d6891b0a463eec5d58dd51d2a02747738e9a9f773eec76985f508ae37e48c48f5ca35b42445f389fb176634648d68f5d1ebe115c5df8fa512a63a4c74b8f9914893eee09880ff1d3737e45508f5c9f4b27ec5d98bb71a323ebc7698e8d1f4a3a6a89dcb27158e0f0c89d508ba086002c8454c0989aa30246c350819846301484085af19e23eec6118c2f180a1b1c69b800b1cd236fc75a8ac71e413eee7dd9009155e26a446a91611afd42061ad900911aa42046178b23163e2b1c6725081869e3cac8548b9a9b7f34dc0058597173539a63029044994746340058ca2a2f72ebc4f9917a941f283c87e4ce9984a2e6a5c5ca5314da2e2a6b3c99121fa34b450990ad1f4e2b546b34abd957a2afc7254c6ba15633a46354ba197421be462e4d3180162e6a57fcb2b165e31ec63b4e6f954a2a8c6178e6ea13f2ca463f4a8794be25c45f38a6d14a233547af8e99039e3e845434cf7a13e33da6e3cdc719ed357e52f8d5f15fe10a452e4d5f8c8a357c26a8e691a61333e52f8cce98d731ac67b4fc794be3f1a855d0ab19ed2d565aa8cf6a297297c8a550c7a18e33da854ca5f215144de52f9136a123424467b4c7f94be31fa6a4cd4919ed31de63b8cf699df297c6774d459a8a33da74fca5f1d3d2d7652f8a869ac3297c6b04fc99f9233da6c3cd8719ed2d3e52f8b4e9b972ff4758504da09a338a87bc08321ed438e6198b2708763e027a6c5971e9938465ef8a4f1ebd381e2fa8e070f9638425e6cbe51e670f3c71c4fcb99ee3f2c7998b531ac539166028e76a0e72d44722907294f3297c57f4cf794be33da7a7cfeb161a3ad2588ca5f162127564fd89d51e9e24dc1b48ec09e1b2f845d38bb313b227545f38f0d1492471c7a7893714f2438c5e64e679cce372a8d8c9f723613de64898f78a3ab320466191a723a934e669c8fd29fa3245c69e4ee39732)))) (q (q (q (ReplayFast.packedGroup 6 0x2efc5ea89d4976f2fac2378bb7178a2eec7c58ef316393e2e2378a4d14da162c29089bb1f152ede5f5846f149a29b480a858b0a4226ec4fd8beb08de29345368c86953730fc1d38d0514be340c7614dc99e5216b451d8521010a162c6e18dc917762c726e4ca5f187e0e9c6828a4d202a340c7615005949a40125f5ca5f187e0e9c6828b771966340c69f4b9194da18ec5f88ea6a07313546208d871ad6438a620ca5f187e0e9c6828c41149a40e46208a5f187e0e9c6828e6719d632cc6818d3ea0732ddc6598d031a7d31064348a5f14da30fc1d38d051882246481c8d031d8531066208b9117762f145f58dc910d229b4290876d13762a6454d8e1a988337244348a6d0b1614844dd8c409723297c61f83a71a0a40546818ec297d737244348a6d09aa333c63b8beb17222edc5c884d5199e31dc6e4886914da1dbc4dd8f37123214825dbcbb71f462fa468c8fa114da021c5da8ef89f473e8c7524bb7972213546678c7717d637244348a6d0b163a9c0e28520a02b27ec5d98a6d1a323e8477c4b919722297c61f83a71a0a399c6758cb31a0634fa733ca5114a6297c61f83a71a0a399c6818ce2972313546678c771722297c61f83a71a0a2ddc6598d031a7d2e465f58dc9172229345198be914da34644449015026d372626a8dc894bf135452f8bb7187e0e9c6828d0b0afe352c65c8f0918da3f0459e91231952309c7ca8b57001634dc8208f2a98db27ec6368a4d1a2131b678484fd176631b452f8a3b0e2a04445368d191f5e3c740428f8721822f0c5f48a951ac23a1a5dbcd871b9316d43488dc89e133f046138b3d173627045c9800b1e1234dc6cd834f176e3f0461f83a71a0a342c2bf8d4b184e3e545ab8e3b14be28ec7948cf31e7636ac4c88d67231a410c56282f916fa393c55f8edd15922b2c7478bf9195241047954e8f85ce389a5dbccb919d632cc69f8e651f8230fc1d38d051a1615fc6a58c2718da3e545ab8e3b14be28ec7948b3d0e2a33cc79d8dab176e34644fb8a531d1e37846a68c6d1d1e3e6452989f714be1c540888a6d187e0e9c6828d0b0afe352c67984d514aa2fa469e8c77198a333c36d8a95171d3e6652989f714da346433a86db1f322ed47764d4d9b9e33146fb88711a7a353c2fe8b9b0fbe3eac64d82e7110e35348ba887516213a3e5298bb713ee297c51d8715022229b468c8faf176613f47474cb99f82309c6368a5f14761c540888a6d187e0e9c6828d0b0afe352c6798f3b1b562edc68c8faf197237845d989fb09fa3fec5298e8e9ff73ce46428d5d1f823e545ab8e3b14be28ec7948b3d21fa2b1417c8ffb17353a3e78e805f1f0e331c52a8e8e9e3b3c7478f8f23124e1c2c5d78ba70f2e391a7e0cf9516ae38ec52f8a3b1e522d5459e8a6d187e0e9c6828d1909aa39045b28d5319d63f045d989fb1912297c5aa8c3f074e34147208ceb16ca3f0427e89fb1f1a2f0c52a8f231a42017c6634f8d96ae294c52f8b55187e0e9c6828e4119d62d947e084fd13f62ecc79c8d531f2a38ec51d8f29022229b468c8f8723a23c8c5d88bbf17562ebc5d38f5b20da3e3475b4c89a1fa2b1417c8c890026366c8af8a5f1f5e16d43488a731d3d457e6538d872006457c8718b77179e31dc5268bad17d247428afca5f16aa30fc1d38d051c8233ac5b28fc11aa643f45628b7f16ee29348af4a3b89aa13641bc8dc9999e31da52fcb3d187e0e9c68284d514be372451d8a53149a2a5c5408dd7164e361c7f18f7d14be372452684d5152e375c6c38fe3150230cc5938c3114a62cf47ca8c1919523ccc5cd800b1aae332c69b8f651cf13df65b28d531efa43f45628225195a46fc363858922cd3cce65490091a6e002c8914c19964e30fc1d38d051a1615fc6a58e0d1a223ce464290fd158a2e6c00586b71b36459c2c48c88952f37245268a5f022230fc1d38d051a1615fc6a584d5199e31dc54b8bcf1fc6361c5f58c19184a308c7068d1113223ce45398eb711163cca60cc4d514be37245268a971fc6361c5298a3b0e2a30fc1d38d051c822d946a98f7d19d63f0460c84fd17292a5e6e48a4d14a628ec52f8c3f074e341454b8d4516ae37245268a53167a30fc1d38d051a1615fc6a58f95208a002c7878e6b167a3514822800b1e1e355c26a8ccf18ee1c540888a6d1f2a2fdc5788b251cf2066c5f88f971232333463484c7118a1c125fbcc0515f213546678c771b92294c00586b7138234dc5608b931cce33ac6598d3f1cca2fdc5298715187e0e9c6828d0b0afe352c6798f3b176e13544c889f520ba13f4654902d172a361a5fbcbf713ba2fc45648acd1d6243940888a6d09aa333c63b8bf11d8a1dbc7cb50e58e2a044461f83a709aa0c7437290e51a4e30dc5e68d8693bb30fc1d38d051a1615fc6a58cf3231a410c5fb89dd215a2b2456587c5197d39ae7068d111e72131c64290fd0f0a3bac7954a9796ca354c7be90fd158a2dfa775c191133624727eacf391aba321464490fc972b2e541e7831d1fa9372638a811114da3ebc29085ff123237245ab8a6d02221c542908eeb1232297c59e8c3f074e3414685857f1a963e5471d84d51502375c5938d87152e2e5473589911e5238346a9843b22ce1adc5729122952f297c26a8dd71b0e2d5c53681110e2a14847758fe315022c9c5458b3d187e0e9c6828d0b0afe) (ReplayFast.packedGroup 6 0x33cc4c88d211fba33ac8798cb31bca36225bfcb7f1a21451681290fc943b294c50e4d5f987e29c46378dc7056a2d442d68d5f17e2451250eca1d187e39a44c88afb118227cc4ec89d71d0a2f0c53891c514ba2b3a50ec369132139a652f88c1132227cc6624fb59fee30fa8b0cc3f0b2e3fdc7e54afb987e27cc4a98bab15f5384665484ad1c2139f669b8b98a347357437c91a3184a466461e8f3917fa310c60f87851bb21afc0098d9b167633c45c98e7d197e2ae48b05103965e38ea8dace671802410c1d38d051a1615fc6758c2522a61adc6a58cb31a7e368c5cd91b51a2231bc84a4f7994be294c0b78cc498032b1c6008f78a20b441461f515da2ba30fa531ccef213f427c63d4fed94a629347f64c81987e2c3471d91d91e5230ac5389041118a0d6c6788c810b5a26444fd836914ba35f41d38d051a16298c1ef910314a629447da8d0321e639a46c48b651ab6409487e4fb5a34e338c7da90fca20730fc50b8ad114e216b44fd836914ba27644eb8bb5178a04446818d3f22063a6451a8f9f04623a2c0b38b8d19c5298e61f8b0d14e238ec8ec8f29185641042d68c81132227ec1b48a5d1afa0e9c68289d70d8e30145da86c51cde3a045638a6314a6294450e90fd21022d92531ca631cce2c3453889fb06d229746be83a71a0a340c6988111186e30042908c6f1f09298e5e28a631f423a645f3908119c539a60058e6902ce3d3473e510394aa440a7d0cc3f001628d47d08eaf164e39f45458e69209a2d725e2cc3f14e216b452e8bb515c62f145f88e0e943b30fc68589911dc643d46718d891a0643cc6ad4c81961a38ec8ec8f291856410436386c51aba320482d8ceb1cca300c50e8c3f1cce2a6c6158a711a163794682819b07ca0e9c6b18a5d147a2c240888d1f0a4230dc6378e5f18be36da50ec57f207e0e9c6828d0319ea32cc61f8d690b5a29c45da8b0d0d8a002c0cd8b09022232d45e28bf11bda29746be83a71a4e383c5288d891cd239f459385f90b2e459a81fcd631a9633cc81f4e0f987e399c2d68e990a423e8426c8b5c9bdb30fc7338a9b022232d45e885ad14e228f42908c6f1cbe317c6db4c0395aa2b4c7554a5d9ad629728ecd1d9188230fc5868e3b18be1b541738c031bda34fc8518d5b16262e9c5ce836917c234ec6c98e0f143a2c028ecc6c5218a2c348ec82351cf9476636290c5161a47627cac78d16d13f1661f8a690d763f125d7cc33046a38528ecd0e31cf937b66f68c3f06d247645d78eb71a16340c79c857f1c42352c6884ded9bda0e9c6b1914f1a3e27147ca4ded987e26446ae8e651a0a349c6858d0320de15fc3128d4b1a21476661f836921e62ebc6814c03980630ac8208ca700260b9c36a8c5f161a38ec4c88369175e34c469f91d9158a08946f64c038d8a239461590410d8e1b541738c031f0a08345868c331cfa06441ad8ed90fa233644628e7b1ee221d47418c13193a329c602856b13b630ac82086c720b60d6c6788ca7118a30144728b0d0d8a002c30a91b9163630ac820835b1db2336446287d1032214f473d87df1ee12c6e75a8b1b186230cc55f8e171d561e345648f8e93b739644ed88c9009a0e6473b49db8886276a7c2cc2b180a2c3470b853d0f1a3ad46188f8e98072b246018ad51d552c6e58686c505e62c6c75a8af19866385a58dcb0d0f1a2c6c1068f490b262bc47c28eb49f2b341468f8f95074e2ea482c8d62990332046618eaa975f347c5d78f94a3b330fc8518d5b23b243f2698cc3f1ad639946818b091b9a349c6be83a69f2b3b0c6828d1f074e2fd46b18a571ab137b63c282f91bd940e61ae8c3e9ccf208c61f4f25920630fa761c28f187d35ae2148c3e9537035461f4ca992e230fa5f5c653187d361e09e8c3e9883083c61f4a5f8dd230fe26a8c3f074e34145368a5f1882361c5f58c2b19522a6c6b58ec31a063c9469f8cb319d640247338d3720723e546988c77203a338c5f48bf308162d5480a8ea69d87297c61f83a71a0a340c7614f9589aa31046c38a9b1ad62fac6548f9516ae1b1481c8d971f3a2c4254dca5f187e0e9c6828a9b1e663e545ab8e3b1e5229b46678a531b5e28ec7d28a55202928ee4fd8f331f2a2d5c71d8f29147616b45368d191f5e1b442c5864317222d74077805918a60da425889531f4a36bc6e48c3f074e341452f8d031e49333e52f8c3f074e34146e48d031e492a6e6818ec29b932fac52f8c3f074e34141128d03234e43f2799cf9516ae38ec7948a3b0b5a2fac5368c3f074e34146858d1909aa3ccc6e489fb153631dc66790911b9227ec799901517860da477b50918da2162c32180ef00b2314c1b484b112a63e946d790911c3e354c6c48ce316ca3f9c8d690fc953737247998a3b17d240545c84dc9987e0e9c6828a5f1a063b0a70fc4d51882361c5f58ca918563cfc69b800b1c3d3cce26a8c411b0e2fac6548c2b1e663cfc69b800b1c3d3cce5288beb187e0e9c6828e4119d6399a70fc4d51882361c5f58c2b1c3e2e6a7d2cfa517ce13546208d8717d630fc1d38d051a1615fc6a58cf316e234846758e411c3e3cca5f5cb5714da3e5471d8beb149a11bc6e48a9b17d611bc5268a3314da346426a89fb176e47446678a9508de29346e1900509aa31046c38a5f1c91370e58e8dc32306021486051d198ee2fa48e88f5b1eda)) (q (ReplayFast.packedGroup 6 0x42567339094a203440461f51b79e4a46da5ebcc4117ad469652f91a4a33b297c8ce50d199524342878d0f1187d43ce8798c3ea0af310482b509794be425a7a8cf51187d42868508c3ea20f441c61f50ef988243ba85fd0bf187d3a167428c3e9447288c61f4f899f1230fa7facff5187d29ae5358c3e9b0b36145c24e659a4e399266acca919a936de54d8db69a9f353c7324d039a062e126b5cd6b1fb5406e620901a9b2731046c94ea19d4230fa662ca5f198937366b58dcc9edb361c7b64f6b9b0e3daa657cca9195d3d866548f609ebf32a47af4f5d99523d727adcd871eb540e681c8e389eaf32a47ab4da1a072368270dd0391c3538665f58e189d873b0c6ac4e099e4a382265eca9b124d435e54d823c9627399c0774c499cce14826fdcf251bf537e67928df89bef297c6fb4f5595361c2a666ce671999409e733876c9b9f297c6e74cc794be331a652c53d194a412a69fcb891421350e46a8f6518561b546a151d58fb21b1470e8c171cbd338e1b489fb14b9472661f812d1bca2c2468f5029987e2e147948b5123960e9c8679028952b399c2908a9508893c367618bc1177e35627c9ca5f1f2539967328b85970a2b147868ca9170a47246258ce323aa34fc8138f5518922c4c69f91d519c62e1486b8225173a292465e9060a1af32a45c28ac52392312c67191d51a7e409c3c28c4d1c961afc76b90d7142e40c46548aeb00c22b143c28e4b1b3615ac62590271bce37445ce8a491eae44cc7a78c6f05f20b9c72c843b18d53d3e7948f4f15121fbc5315031a06232cc67550d7a1ae3d245458d9d1ab6379c7f28b9d0eca29247ab91331e52073c5314f5594a23d527a7cf4f139147266718b1317662e148ea8d3f204e472451a89fb201f30fc5f38a51201d3c366c38b13170a338c8ea8d3f1e1a33843c28e4b0026329c60e91d51f7e2e1260ecd5b174e30745ce89d5238d307660e8cac9f7f464c7df90d69b3b210448b8d21196633aa813cbd3204e33828e4d1c9170a47543c28d3f1b3a3ca47ac82f91fa93d666c38ce323aa34fc62285af173a29247ac4fd5987a08c45628cf10d7e32f47ea4d9d9b3a2e1458991d51a7e338c7eb91a694c72bfc53151a7a34e266c5a951a7987e29443c28bb313ae08c44fd8ac519e21afc6598a8719d641847254a6394c638ea830c6f91ab640c45d390609b3b2e1458991d50f0a34fc6718ce1065208c45628cf10d7e392c786cd87044a1be45ce8d5b238e2e9c4ea51938df2307c5fe91930025472669f91d519c62e148e48bdd17b6356c8128b9ca39330fc5c28ce316262e3469f91d5239230bc8368cb319d5472661f8b8d0f0a47245ce8a49226632cc6758d2120da3c340eb8d5b19c2307c1948d9ca04f2f745ed8d5b173a409c7715133995244ca786cba723923c345ce4ce399c62e1458991d51a7e469c8238c3f13f606f464d8d771ab60da469d5047a08e1be46ad8c3f13f60da469d51a7987e2e1458989fb1a7e435c8d38d5b06d234ea8d3d1a3196633aa5c2cb851626469c87e8bc31d2234fc8dd8c3f17862c4c8d390fd13e62ecc4eb8fd7150e297c5898d3f234e43f44f98bc31d22293c88690a3235e05bc6f950a394be32a461f8ec317be2efc5e08b1323aa428c5cc8d37176634fc8d390fd13e62f0c7488a4f1a4a1b1c7128c5f221a39bc60290d7158e3c842d7909318522f9c4eb8c431fae3d745dd812d1a5e32cc6758d2118b23a6452f8ec31e4a148c48d8df320e628bc7054e999d3228d47d08eaf1e5241cc5938e3b151e31fa8ddcb9d23762c025c2cb8519c54436568906d196633aa712cb1323aa428c5cc8d370fb2227461491a721fa293c5e18e911a7e3894568906d196633aa712cca91a7e475486b8bfd1c4a19746708bd3221a3d525ddcca91eaa3d745ef91cb1e520cc42958fc89787469c87e8d3f170a338c1e384411a4232cc6754b859a7e47548518c4d170a2c4c8d390fd13e634fc8ea90a319662f0c67581671ef235d25e1ca5f187e30946d3800b1e1e43f452589f317662f0c5dd8bbf17aa3a1467089bb05560ca46e78e9918763b225e1cd8721fa292c4f98f59188a30fc6128da713822e4c0058f0f06d23a145e18bb1238a28d455a8231155e32fa5c2cb9d170a35c486b4e91987e27cc5d58e910ede3a12851cb13234e34fc87e89f3196633ac8518c3f162634fc6598ceb142e4652851cf791ae92c4e5898d3f2145472e5a791cb169e2a2488190aaa39735245958e3a9713281c5068fb09d1734846758cb30afe36246a590039a4233cc6888fb121fa30fc4c8836914e229845f389fb176627644eb8a1d14a23fdc74c8fcb1f3e400c74586c71a6e2e2475991cb190139a6690903d1a2245147344a1d96562cbc6e35021987e29444c889fb22c240f48108bab1d0a0da44c85021a042293450e85ad16763fb47928c6f228a289c62f905c9fdb34447f6906d0f0a3f928b0c36922c1417644e8c291a7241728a2ccf31f624512810cf2514a2293450e85ad16522cac637902113223f0c7928a51149a28742d68c6f0b2e40f46798f3b1ec630fc6798f3b21ee3cf475c8eb721fa3ce45628b7e9ec739a42fa8df901da3cf475c8eb716ea43f479c8ac716fd3f0e7e583691f69408663d8cef1afa29645038a0d204237e473480ad1f863f7487e8cf9158a3d8a734cc3f207a) (ReplayFast.packedGroup 6 0x3f2c79d8cef05ce33e463d8d9f231a2c2a5c2cb8523460e9c5a88a07045228144fe90a1178e2efc54351a39b563cec6798d4b0afe34146854b85970a40f46a5857f1a1634141d38a271bc92e166d58cf31e75399e67a90fc974f3c8478a4d5d99d6321679c8c851aba43f45d383a71a0a399c6814afba396352425d8f289abb35744c88f3915f63adc5d383a71a0a2e1257dcafb2346357437c8afb18ba401a5d3cd5d13220da479c8c85174e43f46ae899113f62eac7bc8d20974f3ce45d38eb71fb228746be8afb1aba26448cc886913f12e9e6ae8991174e27ec1b48e8495f73ce46ae899115f63adc5d389fb15b63a1263ac4d918e92b6e6ae836913212bee57d8d5d13222b6c68283a706d2310c5a889fb13ae3b8c5e28afb158a357437c8adb1a0a0e9c6218b511ba2379450e8fd91afa26445ce8e4b1b1227245c68fc720da3a848098a789dc735747719115200d2f162378a4d17892bee56d8d05074e3f646b18b5318862d446e88de51aba264479c8c8521fa2bec6908ab914be36245ce8ed718ce23544fc91ca9daf2e641ad8ed719e21f9c3b58a1713220da47fb8a5323963e4c8d28c3b16b202bc2788ca52032247432e8f489c971e147254c439fb22b6c68283a71ac635744c88c4323aa30b44fc91caa3ab310c56d8d05074e28747ec8d7d1ac63ce464291d521fa452c6ae899116a60da4571906f17da2fc468f91cb14f22a745938db497572eac7424c4398ce2b6c68283a71fb2358c237886923962d4c61682e715b634141d38baf1e7232148ea90fd143a3f646be8d63229637446f2857f1a9635746218e31173a3dbc6c44c43985a310c68283a71fb229bc54490bd1a12347c29e8bff0a3630dc36a8d790a063c5c649915b110e38bc0f48e5a94df3f646b18a7920aa29ba8a5cc6f2296472c4348b8aa3ab2b6c68283a71aba1be44c88fd91ac628746be8a8306d23fdc8e58c2d05ce452c8ea8d9b05f246f46ae4dd195b63ce46428e6721fa357437c8d05074e2dcc6168b091a3e04b45628dd122e2401a750ca7117e218ec75050259756428257dcb5115f626424fccbed141d2b6e56d8f3913f240946ae899121e6340a812ceb71aba264479c8c85204a43f44f9889d185216bc5cc90931a6e41b43ec8bab1a0236147425025a04a35724fcc9f915b635744c88f391dc6401c6ba90b91d6e43cc6814d7595b635747718d75132227ec79c8c851ef243f255cc76b149e3fd47c98a63145a0cc47ae5115844a2b1c6148bfd222a2ae455b8fbc9dc735744c88f39190a2b448368afb21ee43f48128eb693f32b6c4fc8d031dc6401c5a883a71aba264479c8c8521fa45ec73290f31d6e39f46004ee39aba264479c8ee31d6e43cc68149f99aba2644568906d175627e47428d5d06d2264256dcd5d13222b6c568906d175627e41b48e84a05304b481450c78b5a431c5bbca6d18912b6e6ba8f39190a2b6c87e8b77233a340a5bbca4f14962dda58acb151c01301e6038b2515ed307e50e8d7c95b72b6c8038d5d0df230f45fe8c43154a3ce43c28c1f1bb2464c35f89c90026366c64b83c31f3633c476b8b93239a3ad470e8eff185a32fc55d8ab9156a2bb473782fd186a08346d28eb2956b2ae455a8b4707993bfe6ae8adb200e310c61e8f391bb21d94489804d183e004c77f89c91c3a2e4c68186f915862ff46178e13128632fc6068bcf1d5e28d456c4e1d95b6401c6ae8c1f1392310c61e8f391bb2004c5c9804d1a061be45618bfd185e38746068bcf1d5e28d456ccd5d132227ec5d9900f175a2dde7208b7699771de47b78f28a39b2cbc7a491cc95b73ce475b8d5d132243cc68150ada15a2b6c56c8cbaa15b42b456a8ad3197532367d68f6b19f133de25d83d119ed3fbe6468fee944f289c5128aab1a4e28948a78c2722222d445cd871514da28744e08d0719fe066c6f68a5c953b30dc36a8e5e98eb0de45314d278c0a165c67b4aaba19e3f2a888cc27022228745cd89c11aae341c88886b7164e2aac69351119cfe287467f8cb520de14f45e88d1f0daa35e2693d06f1a3d28965238a251a4e309c88881111741444653c8c332222349c53c8c331ac6298c6138a25148e1c5408884d918ea2a745a98b9b0d6e27048b38d07153544465a8843b22222e6a54dcc611cbe317c7044d27a19e3f2a512ca1d1afa42a45b94a27a1e22f2c7e24ba197e232d28cccaa5154630947e590a919d2466435b8ba11d59399e6ae8991198e457469050c59bca15fa6e5c57f1a9633ca737caa515463ab47378dca975f34dc3628cd9143a2ebc73f90c519fd29ae31d8a6a941f0da457149e999aa298a816c9911bca15fc6a58cf3113a3cec4ec89fb1d0a2e9c5d5902d1ef23f728cdc9911e7622744ec8e85177e2e9c5d5902d23363f726a1cc371a853dbe0e787ef14c544165f688690d2240e25c2d1051709361e6c389e91edd45ee8bd8c3e94bf297c5074b8b9cce2e2a792cf25144d2a1e5438c3e995332a45124c1b9952306a8d8ca5f236143de87b8c3e98eb399c63a4b1d9b0e2c72852d0a5187d44b68968c3e9567361c559508d995242325c6cb8d187d27be4f78c3ea17b42f461f4e219c4230fa571cae3187d41be8378c3ea19f433c61f4ff79fee30fa584cb09187d38fe6c38e3e975b361c5d64cb5996a30fa8cdcca914be466a869d0d3187d))) (q (q (ReplayFast.packedGroup 6 0x3d826b5cd6b13f63eb25a9cde51f9616b45a98d8894d7416c35b8b9a97e32fc45354ac198062b02605cc0b13f2308c50e8f011abe28743638d37001637d46df8eb49e033d9467f4ac195823c0475649f9943a235467f4c0b9f9621a460589f91321302e7e58ff710d2287467f88c518162c9c5448bed1abe31347e290c51a0637942bf8d4b19e63cec69f8dab1ac6298c2da8b8b20de26ec8568d1f199a17e461c8a991f06386c66c8d571b3215fc5e78bd917ca3adc6ad8f391b12334c6754c0b9816371c50e8cff1846357c57c8c05118a4114263819100161adc69b8f0f1e023cfc6398eab155e3baa605cd5d1b8e287467f8fcb17da308c6af8c471f8a302c60b88c5208a131c0c88c8b0d6e27041a78c67162e2c545c08de916d2340c6f28a691a0a15fc6a58cd117b240e47fb8c4f1abe146c721847b03d240fc77e905518be441281ccb5110a6386c81c872f011a343c3d08b590c3631245298fe11ea1365e50e8cff1b2e385429e8c331b8d409648b8b70a1ef43dc8128faa94f3347c53c90bd839e42f27a8cf5114f1467e6428d5f233e2d448288a1d19fe295c46a8c2b208231bc53685ad176a31245288ea114ae1b1c51e8d5d18de29b42d68bb51892294452b8cb31f8a44dc60f90a91bca362251ec99120b6300c51e8a7920a6349c6aa903ea0a341446378bb52289467e52b8235056a371a6afca572152349c60f4a3d94ae30ac6028c31164e2cdc5608f011d552ed66ae8a5719663f145328bb5147a29446af85971bca36225dacd5d14ae32cc7e28bb5233e35745da8a6514ae32cc7e289fb1abe165c6f28d88a33f467c60f90a91bca36225dacc6f14da3a845da8be713de2a7c4fd9137201e358c531908d1f3e290254fcc6f0b5a29b45898fc5233e358c5318a9f211a32bc1148d3d19e6352c6f2857ea33f3f147d68cf31a9637942bf4f35996635724ecc9d9143a0e9c6828d0a93b315fc6a550c5940634141d38fc5218a2762501c9d91a1615fa4ecca091a9633ca504ca0913b2280c69e51a3a3463cd26b4d19f1ad144de4fd8a5706d235ac6af85ad046a2d4252bca571f8a340a52bcfcb1f8a295c6f28d5d18de21a46b18c1b183e32cc89b8d5d190a15fc6a58cf31e7636ac50e886918de2e2c6b18cb3228a29fc2d68a51149a29e45318ccd1f6a420c6c48d1100b22a643b79161118a2d646d090211ace02345008ac5223144de6c4913716a1306e5368a5118362d4c81381c5153e44b453151198146446252bcfcb14ae2d444348c6f171633dc5068a0714b2311c7048a51207a2aa47348cf3142138264348c6f14da31244dd8ff694b332144348c6f14da414462489bb1fed295e52b8a591f9621a46378fc5171616b48a28e09149a02347f08d4b1bca15fa8a2ca6d0b5a31227f0cc85141a281c6798d111a7e45147f04aa18d0a31225efcd5d1f9632cc2bf8d891a962f7c70890031ec2115c5508df912a63a2c5b85003854e08a48018b709f8b32147e28a71144e40f40888a6d0e2a414454a8c49039e298c6b18dcd191a3eb45ed8cf894e33f146a5857f1a16287467f8a2714e240f408887151612294468f8c4918de1de407c8b511a863f2a5a9ca6d14a203e46244fc59f8a33cc7d68d6316a6321458e8d5d033629c46798fc51f5a291c6b1899118e2289c6028c2b11aa42640888b091f122e845e88a7914c630c45e38a5120821b1c69b8ac118061b147198e411a3e416c81a846115923aa258ecd110c4a42945e08b1ca13335740cd8fc519e63cec6d58991213228146f08c71144e317c8788f0d1aba43c462f819b19e63f147d68c1f1322289c1f289fd1aba31c47e28cf318be43bc7d5805507ca43c46158fad183e289c8db8d5d19660a9c72091c91b1146de8db8e4116323f1c6308f2493fb2dc44fe8953220208a450d8ec2a20335748808dfb1a3e3f1c7204f0d96a20b9c3e88fab1e1a35745d28a1f2036441c5054f0d9a7a3c34620912e9e1b06547208d051a3e343c82b84a31e1a071486b4a0b9a3e390250fcd5d174a245c50f8ec39c823b0c68f51b79a0a347c6878481236d43be79d8dab1322426450290ef1bc143c662f8fc519e63cec6d58991213228146f08c710daa04b45a88fab21df43dc69e80ed21dd3f167e28bcb21e131c68678fca94033cec5218eb91d6e28046388d22940b28145058d3c98431a248578c210cee302c7ca4baf8daa2eba58ccd5d1a16340c2bf8a271c822c646428d4b143a33fc5938c3317ea3e447c18f810d8e140c8048c6711aa34445288bdb1ed540266ae8d4b1c2e1e348048cd11dc2463467a8ffd1c4241047064ffd9ffa41047068a491c7d2c6658c8fc517e2373453c4b199a1615fc6a58cf31f5a29e40888ba0a01332144c88e21201234425facc6f046a2d445288a69022213446244ec397ea3b0a79fcf3f16323d0a8d1cdab23460e9c6828b0aa34736ac79d91a319e640f46a5857f144e37928d1cdab234634141d38f3b19e6352c2bf8a1d140e35f45438c7f217e3aec5c28de4a17f245c85f4b85a34634141d38a1d140e35f45438c7f0b962e1450a90011b56073c84a8a7b225a367a543ca87234634141d38a1d140e35f46778b2918f636ac79d8cf31a9615fc51c8a37178e3792543cbb513fa403a5e3c1110e2a2a528d1cdab1617342c2bf8d4b19e63cea6cfca1d1afa) (ReplayFast.packedGroup 6 0x3cac38a8aff14a22dda877ccb521de33cc4ec8f6519023caa7b2c9d91eca3caa877d0ef1a6e1b141ad8edb19e21b1c82d8ac5185630146858f351b12294461b8b2316422c345978aff1e42304c70a8e170eee354412a870518963d747ab918717ba38ec1738a00986f43bc6408f2aa0af075c5b84c819a6e3202877d1a31a1615fc6158f351b12417c7788cd114022f4c68190f321de35a471d834d05f2415c7328c370daa146c70a8f17110e388a7aecc2b1eba43443bc8a011c761f147788d370fb21b1417390cc96a7283c67a816f1a1632d479a8d8919ea15fc6a58cf313ee293c7bc8b52998b293c1298cc504a6293c6964cc5998a2dc261acc2b180a417c3638d370d8a30d267ad1a31a1615fc87e8cf5142644c2696c3c71bed27de8d18d0b0afe27ec4fb8d2d1ccd3ace759878d18422bc261ad05b186a2c948578ac118623ad257fc7ef15fd283e50781111a052f2e0888d0295e32bc475a515d9a0629b438a8a51152a31247e4c1cf1f912dd6879915d16e9283e4c889fb06d2283c5e58e8495ff073c57f4cb5996a309c8a3846f239629348635147996a11bc6138cb5228e41bc7328be119d21adc68190a517422f425f0ca0117c22aca5e8cbd114323522613ccb5184e31bc2378665215229348a28e3a984f32d48a3846f2346309c5358d031c4235a464d8e211ad22f848528d8714ce3d545628c5703b22e6c7f78d4e9937280467486b71382326c5c98d07110e4294837819b17822f447328d87025a2ffc7aa8d791cbe389c62b83e51fd63aa43478e2894d7468c685857f184e29ac67a90fd14963db47ad8bc1177e27cc6b489e513ee2b8c4dd8dce93e727cc1b48e84a1df43cc48f90ee9a0b34145854c85990a30fc6128c0122a60584895812d208626448da8fcb16e638146f2857f1a96368c6884b659a0a2d92720cd051c823572732cfc51cc9342e6828d0a940734446424d4f9f8a353a681cd051a0535a66b48a031bc133466688d5c965734146428d0b0afe352c6884cb59a0a32d40888d02996b321468291471a1615fc65a8c6f1a9634446028c23165634147e28c23180a31bc685857f0cca42a46518cf51c762e2c87e8c7711aa340c79584d1199a3a8457f80591a9e028c3408e4e98ef3f1433290a90c0a165c71d8c23180a31bc2d68ea1199a31dc63d80591a9e028c3408e4f1cfe3cac66c904096572d3c5958a691e5623146bd8cf52396294c87e8db71af62be436390ab23962ca45f88d48a1572ce48554db79b32340c500891f1b6d32d66428d05228e342c2bf8cb51a0a2be4685857f184e29ac5878c051e2a23546818ba722453c567e28a61184e29ac57c906f1cca30dc78a9122996b352c6888c051846340c8918a6b15f21adc65a8ba117a235245938ac096732ce459b8ac094a7294c55051cba3962bec5448f289af7416c0b386b71af52a2654483d1215538ee7f58f29161a38ea727cac515f23c844e48e4e96572cac59790aa974f3f1453086b7174e2bd45608c371612399278acc0500161adc69b8ac11eca3c525d3c00b174e1ada500cd051a1615fc5008d4b19e5451e8a3846f1d013a766778b2f1d3a31ea740d14718ce3a046428d05228e319c685857f02ce352c6888c23199234dc0058da69d033414685857f1d022c3c69b89f4a28f26444fd8369141e2f2c7424f15963e3c52501cd05140535a66b48d059a0a3f161d38c851f8a37942bf8d4b228e3f2c6058d1117c621a45268f6aa28f3f146f2857f1a96451c5a88c8518163444526846f19e616b4536914518ea358c6718faca28f321460591471a223f146a58de50afd451e8a38369149a11bc53489fb190d451e6ae914719663f1462389911f8a340c6f2857f1a96347c237906e9a3f33cc68f8fad183e3f146f2857f1a9633cc6138d5f15062acc54e8be1000e28046ab8ce8988f37946c451479f8a451c6f2857ea28f32146058d4b1a2211bc8a34c0b9aba32cc7e28c0b188e340c6f2857f1b12352c679919f143a34fc60f8d431aba302c6598fc51bca36242bf8d4b19e6287469f8d631ede319c4fc8c1b1f95350e54188c51a8635746058cb31f8a37946c4857f1a9633cc50e8d3f1ac63dbc4348c1a9a873f2c8258d431a6e29e250ecd5d132228746058cb31f8a37946c48d03188e467c1b48cff1fee40b43f38fcb185627e47a08d37175e438c8ec8d1f217a31fa53cd0e314f12d4e6fb83c716e1311e6ae8b51181632cc7e28c4718ce27e45a94c479aba2d446058cb31f8a37946c48c471e7612b46ae8fc51bca15fc6a58cf3181632cc6c48d0316a228242d68d370d8a467c79d8a4f1c2246c47ae8f5f1f9628b45e78bbf17ba365c8508fdd18be04b47f98dfa988f1de45a84f3b9aba3cec6ae857f1a9633cc6058cb31b122d442d68c47187a400c3bc8a5117e245148468a6514c635ac6b14f3b8afe352c6798f3b1b56302c6598d8916a228242d686c7233e311c87e8d6717122e3460f8d631d42404463f8a6307862c9c8b38bde941335745a88c0b188e32cc7e2905f141230f47e78ef11bca15fc6c48d4b19a233cc8018bd31a7e43dc60f8b711f8e3d82504cfc5141233cc6a58de50afd28266ae905f16a2302c6598fc51bca15fc6c48cd117a628244c885af13f6335c1b4919a94133cec6d58a09215a34fc52784ad1fea27a46b14f6183ae)) (q (ReplayFast.packedGroup 5 0x94c84b4dcb9a16372c5b8507b9a06473c5288cb5142a473c685857f1a9641ec5018b991a6e1f642d79093113a33cc5fe89fb21fa3ec465d8ca917a6351c66849fba39e28545018b991a6e1f64614899109fa27ec679919b22f639946fb8d0120523f4a84fd09f169d37de8e787e3095a37da65dccbb239d41ee50a91cf1322342c2bf907b1a9633cc75c899121e6340a75cceb91fba434c87e51cfa39e34146d551cf996a473c5b2908b144635a4685857f1c8233445268e3e944732d48e790431446300473251cf9c8226444fd8a6d149a0da48e74e419c822cac5b28cb5142a308c60186c71e0641046818b9b18ce235438a90cf20de066c8e58e65197a3414642891f14853c0e5698ad5196a3c0c7368ee1185e2c8c5308e78973732d4821800b17352d9665a8b65213539067208cb515a22644685857f158e368c68190f31d6e348c65a89911a0643d4685857f20f6368c8798eb9198e43f2691cd231a9633ca563cd0b0afe352c5014c2f996a30bc5638c071c8a2c7c73c4ad195a232d250aca1519692b4e5698cb4985f30bc65a4ad595aa32d284fc02902f2427a65accb5219e340a84fd09f19dd32d66858cb51e6a36248d1846f14922f6c7b551a3a34632d45078b53165633d46858f351b1231bc66a8c2b1a163cd46c4904b18de29446534cd5946a335267acd0b196a2d4c79a8d8919ea27dc685857f1a9633cc6628d02946b319c6818a511469329e685857f1a9633cc7af8a010f8a329a7afcbdd204a3d7a825d04b14a231bc7784ca79a6e329c69587d900262af25a9ca0f16a632d47208d05132227ec5d98aa5154631bc2d78b750d8e0d6c7568cf107be403c6814a3594da1c54624500f94a229b48078715146a2c4c63483cc96eb26445cc8b751a053bc65368c6718921c546814b539a1615fc6a58a02941f32d46858a0f1e6a2cac6c48b531de2342c65a8f351b1243bc74e8c671a0633bc5288a6d0e2a312454a8f2a9d3b468c68590ef196a3cd46c48d0b0afe352c6798e9d185629448688d37194e34ac3ec80131ade33445e98fcd204a28043e28abc9de33bc4633915c9de32cac66acd0b0afe352c6798cd5140230a43e28ef11a6e329c69587d900262af266aca5117ba409466a8fc91ebd412e685857f1a9633cc778904b20be28046228cd117ba409468190f31ad20d345eb8bb9174a415c70c4d6f9a6e1b141ad8d6f0d8e30ac61a8eb29f9b29446778cd51e563d7a868cd0b0afe352c6798ef120be28046688d0321e635a481290d117ae075c7e65025908240927e6cba516e12af655e8fcd1cd93cae0e7909ea1df342c65a8f351b1243bc63388d51a06) (q (ReplayFast.packedGroup 3 0x41ee83d8b2b20f6342c2bf9143196a342c2bf907b2172352c5015143a286352c5014b2b9656473c6018a0117ba372c4208fcd15aa2b4c65a91cf2086337c6018a011b962b0c685857f1a9633cc71d877914a23d7a561d1cf196a2f74561876518023dfc7328bb11b261dd46814dcb942a372a601ccb518061b1c82187d90b7630a46cc87c504aa3ee28a1ca15239e2644685857f1a9633cc8a18d0321e63f745288cb5044a16bc3c28ac3191e473c5e78c2b213e32a28a1ccb5239e08942d791431a0638ec1f2877914a229b45e58c48a0f741ec56a8ad3142a473c685857f16c634146a58dab19e63e9c5b88a4f1a06) (ReplayFast.packedGroup 0 0x41ec8e78bad1a05473e83d8bdb239d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002100040180050000000000020460000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002100040180050000000000020460000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j16.mpr trivial)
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
    exact eq.mpr (j14.mpr trivial)
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j18.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,101,102,106,113,160,162,175,176,186,200,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b56,b80,b81,b87,b88,b93,b100,b102,b120,b121]) rfl
